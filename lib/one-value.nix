# ONE VALUE OR TWO. Two firings give one name: a reader is handed one value for both only where something
# shows that they are one. Nothing here calls a function, and none is taken to be another because it looks
# alike. Every test that a value can make throw answers no, and none goes on without an end: a value is
# looked at down to a bound, and one that reaches past it is a value of its own.
{
  hashIdentity,
  identityOf,
  isExact,
  conservativeEq,
  declaresSubject,
  hasDeclaredSubject,
  comparisonSubject,
  sealedCollisionEq,
}:
let
  inherit (builtins)
    all
    any
    attrValues
    foldl'
    isAttrs
    isFloat
    isFunction
    isList
    isPath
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
  digest = kind: x: orElse null (hashIdentity kind [ "value" ] (_: x));
  isDerivation = v: (v.type or null) == "derivation" && v ? outPath;

  # What is left of `left` positions after a walk over `v`, 0 where they do not suffice or `v` is nested more
  # than 256 deep, as one that holds itself is. A member that throws is one position. Each member takes one, so
  # where there are too many none is read.
  reach =
    depth: left: v:
    let
      into = foldl' (reach (depth + 1)) (left - 1);
      members = orElse [ ] (
        if isAttrs v then
          (if isDerivation v then [ ] else attrValues v)
        else if isList v then
          v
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
      else if isAttrs v then
        (if isDerivation v then shape v.outPath else builtins.mapAttrs (_: shape) v)
      else if isList v then
        map shape v
      # A float cannot enter the untyped shape. The mint declines a function at any depth.
      else if isFloat v then
        shape
      else if isPath v then
        toString v
      else
        v
    );

  # No function, no path, and nothing that `plain` refuses: on these `==` is an equivalence.
  inert =
    v:
    if isAttrs v then
      !(isDerivation v) && all inert (attrValues v)
    else if isList v then
      all inert v
    else
      !(isFunction v || isPath v) && plain v;
  isRegistered = v: isAttrs v && v ? __mint && declaresSubject v;
  # Whether `v` is inert but for constructions of a registry, each as it was built and over inert arguments.
  # Such a one is compared by its declared subject, so all of `v` can be.
  comparable =
    v:
    if isRegistered v then
      inert v.__mint.unmintable.subject && hasDeclaredSubject v && plain v
    else if isList v then
      allComparable v
    else if isAttrs v && !(isDerivation v) then
      allComparable (attrValues v)
    else
      inert v;
  allComparable = vs: !(any isFunction vs) && all comparable vs;
  # `v` as gen-algebra compares it: each of those constructions stands as its subject, in the form that
  # `sealedCollisionEq` reads, and a set of `v` under a name, so that none spells one.
  subjectsOf =
    v:
    if isRegistered v then
      { compared = comparisonSubject v; }
    else if isAttrs v then
      { set = builtins.mapAttrs (_: subjectsOf) v; }
    else if isList v then
      map subjectsOf v
    else
      v;

  # What a value shows of itself. `key`: the digest of its identity where it has one of Gen (a minted one, or a
  # construction from a registry), else of its content, else of its shape; null for a function and for one past
  # the bound, which are like no other. Two values with other keys are not equal, so only values of one key are
  # compared. `exact`: the key passes over nothing that a reader can tell apart. `by`: what the key is of,
  # "identity", "content" or "shape". Only content is decided by its digest, which the mint makes of all of it;
  # any other key finds what to compare, and gen-algebra decides.
  evidenceOf =
    v:
    let
      marked = isAttrs v && v ? __mint;
      minted =
        if marked then
          orElse null (
            if isExact (identityOf v) && isString v.__mint.minted then
              "minted:${builtins.unsafeDiscardStringContext v.__mint.minted}"
            else
              null
          )
        else
          null;
      subject = if marked then orElse null (v.__mint.unmintable.subject or null) else null;
      built = if subject == null then null else digest "supplied-construction" subject;
      content = if marked then null else digest "supplied-value" v;
      shaped = if bounded v then digest "supplied-shape" (shape v) else null;
      of =
        by: key: exact:
        if by == "registered" then
          let
            # A float can be admitted only inside an intact registration.
            project =
              x:
              if
                isRegistered x
                && x.__witness.completion or null == "__intensionalSelf"
                && builtins.isFunction (x.__intensionalSelf or null)
                && plain x.__mint.unmintable.subject.registry
              then
                { compared = (x.__intensionalSelf { compared = x; }).compared or (throw "unverified arguments"); }
              else if isAttrs x && !(isDerivation x) && !(x ? __mint && declaresSubject x) then
                { set = builtins.mapAttrs (_: project) x; }
              else if isList x then
                map project x
              else if inert x && !(isAttrs x) then
                x
              else
                throw "opaque supplied value";
            compared = project v;
            mark = digest "supplied-construction" compared;
            fallback =
              x:
              orElse "throws" (
                if isFunction x then
                  "function"
                else if isAttrs x then
                  (if isDerivation x then fallback x.outPath else builtins.mapAttrs (_: fallback) x)
                else if isList x then
                  map fallback x
                else if isFloat x && !(x < 9007199254740992.0 && x > -9007199254740992.0) then
                  builtins.toJSON x
                else if isPath x then
                  toString x
                else
                  x
              );
          in
          if mark != null then
            {
              by = if isRegistered v then "identity" else "shape";
              key = mark;
              exact = true;
              inherit compared;
            }
          else if built != null then
            {
              by = "identity";
              key = built;
              exact = false;
            }
          else
            {
              by = "shape";
              key = digest "supplied-shape" (fallback v);
              exact = false;
            }
        else
          {
            inherit by key;
            exact = orElse false exact;
          };
    in
    if orElse true (isFunction v) then
      of "shape" null false
    else if minted != null then
      of "identity" minted (bounded v && plain (removeAttrs v [ "__mint" ]))
    else if built != null && plain subject then
      of "identity" built true
    else if subject != null && v ? __intensionalSelf && (built != null || bounded subject) then
      of "registered" null false
    else if built != null then
      of "identity" built false
    else if content != null then
      of "content" content (plain v)
    else if shaped == null && bounded v then
      of "registered" null false
    else
      of "shape" shaped (shaped != null && comparable v);
  collided = x: {
    name = "a given value";
    mark = x.evidence.key;
    sealed.value = subjectsOf x.value;
  };
  # Check the typed subjects even when the caller supplies a colliding digest.
  proved =
    a: b:
    a.evidence.exact
    && b.evidence.exact
    && a.evidence.key == b.evidence.key
    && (
      if a.evidence ? compared then
        b.evidence ? compared && a.evidence.compared == b.evidence.compared
      else
        !(b.evidence ? compared)
    )
    && (
      a.evidence.by == "content"
      || orElse false (
        if a.evidence.by == "identity" then
          # An identity says nothing of what was written over the value since.
          conservativeEq a.value b.value && (a.evidence ? compared || shape a.value == shape b.value)
        else
          sealedCollisionEq "gen-program" (collided a) (collided b)
      )
    );
  alike =
    a: b:
    a.evidence.key != null
    && a.evidence.key == b.evidence.key
    && (
      if a.evidence ? compared then
        b.evidence ? compared && a.evidence.compared == b.evidence.compared
      else
        !(b.evidence ? compared)
    )
    && (a.evidence.by == "content" || bounded a.value && orElse false ([ a.value ] == [ b.value ]));
in
{
  inherit evidenceOf proved alike;
}
