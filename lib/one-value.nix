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

  # `==` passes over a string's context and over an integer beside a float, and the mint follows it. Asked only
  # of what the mint took, so the walk ends.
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

  # What a value shows of itself. `key`: the digest of its content, or of its identity where it has one of Gen
  # (a minted one, or a construction from a registry, `marked`); "" where it has neither. Two values with other
  # keys are neither one nor equal, so only values of one key are compared. `exact`: the key passes over
  # nothing that a reader can tell apart.
  evidenceOf =
    v:
    let
      marked = holds (isAttrs v && v ? __mint);
      minted = isExact (identityOf v);
      content = if marked then v.__mint.unmintable.subject else v;
      key = tryEval (
        if marked && minted then
          "minted:${v.__mint.minted}"
        else
          hashIdentity (if marked then "supplied-construction" else "supplied-value") [ "value" ] (_: content)
      );
    in
    {
      inherit marked;
      key = if key.success then key.value else "";
      exact = key.success && (marked && minted || plain content);
    };
  # Both take records `{ value; evidence; … }`, so that a value is walked once.
  proved =
    a: b:
    a.evidence.exact
    && b.evidence.exact
    && a.evidence.key == b.evidence.key
    && (!a.evidence.marked || holds (conservativeEq a.value b.value));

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
    # A digest of the content answers for `==`.
    if a.evidence.key != "" && !a.evidence.marked then
      a.evidence.key == b.evidence.key
    else
      holds (!(isFunction a.value || isFunction b.value) && [ a.value ] == [ b.value ])
      && !(holds (straddle 4096 a.value b.value == -1));
in
{
  inherit evidenceOf proved alike;
}
