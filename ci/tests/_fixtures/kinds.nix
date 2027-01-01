# VALUES THAT ARE ALIKE OR NEARLY SO, and what gen-algebra says of two of them. Each maker is called anew for each
# use, so no two are one by reference but `opaque`. `established`: `conservativeEq` on each construction of a
# registry, `==` on the rest, and never one for what `==` passes over or compares by reference: a bare float, a
# string's context, a derivation, a path, a function.
{
  algebra,
  identity,
  T,
  v,
}:
let
  inherit (builtins)
    all
    attrNames
    isAttrs
    isList
    ;
  inherit (v)
    bare
    built
    drv
    withContext
    ;
  inherit (T.term) lit;
  plus = n: built "plus" { inherit n; };
  of =
    revision: captured:
    algebra.mkIntensional identity.hashIdentity {
      inherit revision;
      members.plus = a: z: z + a.n + captured;
    } "plus" { n = 1; };
  opaque = z: z + 7;
  inert =
    x:
    if isAttrs x then
      !(x ? outPath) && all inert (builtins.attrValues x)
    else if isList x then
      all inert x
    else
      !(builtins.isFloat x || builtins.isPath x || builtins.isFunction x)
      && !(builtins.isString x && builtins.hasContext x);
  admitted =
    x:
    if builtins.isFloat x then
      builtins.toJSON x != "null"
    else if isAttrs x then
      !(x ? outPath) && all admitted (builtins.attrValues x)
    else if isList x then
      all admitted x
    else
      inert x;
  caught =
    x:
    let
      r = builtins.tryEval x;
    in
    r.success && r.value;
  same =
    a: b:
    if builtins.typeOf a != builtins.typeOf b then
      false
    else if isAttrs a && (algebra.declaresSubject a || algebra.declaresSubject b) then
      algebra.conservativeEq a b
      && admitted (algebra.comparisonSubject a)
      && admitted (algebra.comparisonSubject b)
      && builtins.toJSON (algebra.comparisonSubject a) == builtins.toJSON (algebra.comparisonSubject b)
    else if isAttrs a then
      !(a ? outPath || b ? outPath)
      && attrNames a == attrNames b
      && all (n: same a.${n} b.${n}) (attrNames a)
    else if isList a then
      builtins.length a == builtins.length b
      && all (i: same (builtins.elemAt a i) (builtins.elemAt b i)) (
        builtins.genList (i: i) (builtins.length a)
      )
    else
      inert a && inert b && a == b;
  beside = k: _: {
    f = plus 1;
    inherit k;
  };
in
{
  established = a: b: caught (same a b);
  makers = [
    (beside 1)
    (beside 2)
    (beside 1.0)
    (beside withContext)
    (beside bare)
    (beside (drv 1))
    (beside (drv 2))
    (beside ./kinds.nix)
    (beside (toString ./kinds.nix))
    (beside null)
    (beside "function")
    (beside "throws")
    (beside (throw "read"))
    (beside 9007199254740992)
    (beside 9007199254740993)
    (beside 9007199254740992.0)
    (beside opaque)
    (beside (z: z))
    (_: beside (plus 3) null)
    (_: beside (lit 1) null)
    (_: beside (lit 1.0) null)
    (_: { f = plus 2; })
    (_: { f = plus 1; })
    (_: { f = plus 1.0; })
    (_: { f = built "show" { s = withContext; }; })
    (_: { f = built "show" { s = bare; }; })
    (_: { f = built "show" { s = plus 1; }; })
    (_: { f = built "show" { s = opaque; }; })
    # one coordinate with other bodies, and another revision
    (_: { f = of "1" 1; })
    (_: { f = of "1" 2; })
    (_: { f = of "2" 1; })
    # written over, marked by hand, a subject on another function, and data that spells one
    (_: {
      f = plus 1 // {
        note = 1;
      };
    })
    (_: {
      f = plus 1 // {
        args.n = 2;
      };
    })
    (_: {
      f = plus 1 // {
        __functor = _: z: z;
      };
    })
    (_: {
      f = plus 1 // {
        inherit (plus 2) __mint;
      };
    })
    (_: {
      f = plus 1 // {
        __mint.minted = "one";
      };
    })
    (_: {
      f = {
        __functor = _: z: z;
        inherit (plus 1) __mint;
      };
    })
    (_: {
      f.compared = algebra.comparisonSubject (plus 1);
      g = opaque;
    })
    (_: {
      f.compared = algebra.comparisonSubject (plus 1);
      g = plus 1;
    })
    (_: {
      f = plus 1;
      g = plus 1;
    })
    (_: { f = opaque; })
    (_: { f = z: z; })
    (_: { a.b.f = plus 1; })
    (_: [
      1
      (plus 1)
    ])
    (_: [
      (plus 1)
      1
    ])
    (_: [
      (plus 1)
      opaque
    ])
    (_: plus 1)
    (_: plus 1.0)
    (_: plus 0.0)
    (_: plus (0.0 * (-1.0)))
    (_: [ (plus 0.0) ])
    (_: [ (plus (0.0 * (-1.0))) ])
    (_: plus 1 // { note = 1; })
  ];
}
