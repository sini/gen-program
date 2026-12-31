# ONE VALUE OR TWO. Two firings give one name: a reader is handed one value for both only where something
# shows that they are one. Nothing here calls a function, and none is taken to be another because it looks
# alike. Every test that a value can make throw answers no.
{
  hashIdentity,
  identityOf,
  isExact,
  conservativeEq,
}:
let
  inherit (builtins)
    all
    attrNames
    attrValues
    elemAt
    foldl'
    genList
    isAttrs
    isFloat
    isFunction
    isInt
    isList
    isString
    length
    tryEval
    ;
  holds =
    v:
    let
      r = tryEval v;
    in
    r.success && r.value;

  # The mint follows `==`, which passes over a string's context and over an integer beside a float. A value
  # that holds either has no digest here. Asked only of what the mint took, so the walk ends.
  plain =
    v:
    if isString v then
      !(builtins.hasContext v)
    else if isList v then
      all plain v
    else if isAttrs v then
      all plain (attrValues v)
    else
      !(isFloat v);
  digestOf =
    v:
    let
      minted = hashIdentity "supplied-value" [ "value" ] (_: v);
    in
    if builtins.seq minted (plain v) then minted else null;

  # What a value shows of itself: "marked" for one with an identity of Gen (a minted one, or a construction
  # from a registry, whose arguments must have a digest), else its content's digest, else null.
  evidenceOf =
    v:
    let
      r = tryEval (
        if !(isAttrs v && v ? __mint) then
          digestOf v
        else if isExact (identityOf v) || digestOf v.__mint.unmintable.subject != null then
          "marked"
        else
          null
      );
    in
    if r.success then r.value else null;
  # Both take records `{ value; evidence; … }`, so that a value is walked once.
  proved =
    a: b:
    a.evidence != null
    && a.evidence == b.evidence
    && (a.evidence != "marked" || holds (conservativeEq a.value b.value));

  # An integer of 2^53 or beyond and a float: `==` compares them as floats, where it is not transitive. The walk
  # looks at 4096 positions of two values that `==` holds equal, and answers -1 where it finds the pair.
  beyond = 9007199254740992;
  straddle =
    left: a: b:
    let
      apart = i: f: isInt i && isFloat f && (i >= beyond || i <= -beyond);
      into = foldl' (l: next: if l < 1 then l else next l) (left - 1);
    in
    if left < 1 then
      left
    else if apart a b || apart b a then
      -1
    else if isList a && isList b then
      into (genList (i: l: straddle l (elemAt a i) (elemAt b i)) (length a))
    else if isAttrs a && isAttrs b && !((a.type or null) == "derivation" && a ? outPath) then
      into (map (n: l: straddle l a.${n} b.${n}) (attrNames a))
    else
      left - 1;
  alike =
    a: b:
    # Two digests answer for `==`, which the mint follows.
    if a.evidence != null && b.evidence != null && a.evidence != "marked" then
      a.evidence == b.evidence
    else
      holds (!(isFunction a.value || isFunction b.value) && [ a.value ] == [ b.value ])
      && !(holds (straddle 4096 a.value b.value == -1));
in
{
  inherit evidenceOf proved alike;
}
