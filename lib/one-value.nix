# ONE VALUE OR TWO. Two firings give one name: a reader is handed one value for both only where something
# shows that they are one. Nothing here calls a function, and none is taken to be another because it looks
# alike. Every test that a value can make throw answers no, and none goes on without an end: a value is
# looked at down to a bound, and one that reaches past it is a value of its own.
{
  hashIdentity,
  identityOf,
  isExact,
  conservativeEq,
}:
let
  inherit (builtins)
    all
    attrValues
    foldl'
    isAttrs
    isFloat
    isFunction
    isList
    isString
    length
    tryEval
    ;
  # What `v` is where it can be read, else `other`.
  orElse =
    other: v:
    let
      r = tryEval v;
    in
    if r.success then r.value else other;
  isDerivation = v: (v.type or null) == "derivation" && v ? outPath;

  # What is left of `left` positions after a walk over `v`, 0 where they do not suffice or `v` is nested more
  # than 256 deep, as one that holds itself is. A member that throws is one position. Each member takes one, so
  # where there are too many none is read.
  reach =
    depth: left: v:
    let
      into = foldl' (reach (depth + 1)) (left - 1);
      members = orElse [ ] (
        if isList v then
          v
        else if isAttrs v && !(isDerivation v) then
          attrValues v
        else
          [ ]
      );
    in
    if left < 1 || depth > 256 || length members >= left - 1 then 0 else into members;
  bounded = v: reach 0 4096 v > 0;

  # `==` passes over a string's context and over an integer beside a float, and the mint follows it. Asked only
  # of what is bounded or the mint took, so the walk ends.
  plain =
    v:
    if isString v then
      !(builtins.hasContext v)
    else if isList v then
      all plain v
    else if isAttrs v then
      !(isDerivation v) && all plain (attrValues v)
    else
      !(isFloat v);
  # `v` with a mark for what the mint refuses. Two values that `==` holds equal have one shape: it compares
  # derivations by their `outPath`, and a function or a thrown member with itself alone.
  shape =
    v:
    orElse "throws" (
      if isFunction v then
        "function"
      # Beyond 2^53 `==` rounds an integer beside a float, and is not transitive: there the two are never equal.
      else if isFloat v && !(v < 9007199254740992.0 && v > -9007199254740992.0) then
        builtins.toJSON v
      else if isList v then
        map shape v
      else if !(isAttrs v) then
        (if builtins.isPath v then toString v else v)
      else if isDerivation v then
        shape v.outPath
      else
        builtins.mapAttrs (_: shape) v
    );

  # What a value shows of itself. `key`: the digest of its identity where it has one of Gen (a minted one, or a
  # construction from a registry), else of its content, else of its shape; null for a function and for one past
  # the bound, which are like no other. Two values with other keys are not equal, so only values of one key are
  # compared. `exact`: the key passes over nothing that a reader can tell apart. `sure`: one key is enough
  # for `==`.
  evidenceOf =
    v:
    let
      digest = kind: x: orElse null (hashIdentity kind [ "value" ] (_: x));
      marked = orElse false (isAttrs v && v ? __mint);
      minted = orElse null (
        if marked && isExact (identityOf v) && isString v.__mint.minted then
          "minted:${builtins.unsafeDiscardStringContext v.__mint.minted}"
        else
          null
      );
      subject = orElse null (if marked then v.__mint.unmintable.subject or null else null);
      built = if subject == null then null else digest "supplied-construction" subject;
      content = if marked then null else digest "supplied-value" v;
      of = key: exact: {
        inherit key;
        exact = orElse false exact;
        sure = false;
      };
    in
    if orElse true (isFunction v) then
      of null false
    else if minted != null then
      of minted (bounded v && plain (removeAttrs v [ "__mint" ]))
    else if built != null then
      of built (plain subject)
    else if content != null then
      of content (plain v) // { sure = true; }
    else
      of (if bounded v then digest "supplied-shape" (shape v) else null) false;
  # Both take records `{ value; evidence; … }`, so that a value is walked once.
  proved =
    a: b:
    a.evidence.exact
    && b.evidence.exact
    && a.evidence.key == b.evidence.key
    && (
      a.evidence.sure
      # An identity says nothing of what was written over the value since.
      || orElse false (conservativeEq a.value b.value && shape a.value == shape b.value)
    );
  alike =
    a: b:
    a.evidence.key != null
    && a.evidence.key == b.evidence.key
    && (a.evidence.sure || bounded a.value && orElse false ([ a.value ] == [ b.value ]));
in
{
  inherit evidenceOf proved alike;
}
