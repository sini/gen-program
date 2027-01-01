# One process per shape and number of givers. The runner counts actual peer comparisons separately.
{
  arm,
  libSrc,
  genPreludeSrc,
  genAlgebraSrc,
  genGraphSrc,
  genIdentitySrc,
  genScopeSrc,
  fixtures,
  n ? "0",
}:
let
  prelude = import "${genPreludeSrc}/lib";
  algebra = import "${genAlgebraSrc}/lib";
  graph = import "${genGraphSrc}/lib" { inherit prelude; };
  identity = import "${genIdentitySrc}/lib";
  scope = import "${genScopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  genProgram = import libSrc {
    inherit
      prelude
      scope
      algebra
      identity
      ;
  };
  T = algebra.term identity.hashIdentity;
  size = builtins.fromJSON n;
  views = import "${fixtures}/views.nix" {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  processValues =
    valueAt: show:
    let
      bodies =
        builtins.listToAttrs (
          builtins.genList (i: {
            name = "g${toString i}";
            value = { desk, ... }: [ (views.give { x = valueAt i; }) ];
          }) size
        )
        // {
          r = { x, ... }: [ (views.say (show x)) ];
        };
      settled = views.settle 24 views.names null (views.apps { } bodies);
      fired = builtins.filter (f: f.view.policy == "r") (views.rowsOf settled);
    in
    "${builtins.head (views.both (views.solve settled))} ${toString (builtins.length fired)}";
  asSet = f: { inherit f; };
  showSet = x: toString (x.f 1);
  opaque = i: asSet (n: n + i - i);
  whole = opaque 0;
  changed = algebra.mkIntensional identity.hashIdentity {
    revision = "new-builder";
    members.plus = a: z: z + a.n + 1;
  };
in
if arm == "float-beside-mint" then
  processValues (_: {
    f = views.built "show" { s = 1.5; };
    g = T.term.lit 3;
  }) (x: builtins.toJSON (x.f null))
else if arm == "float-in-set" then
  processValues (_: asSet (views.built "plus" { n = 1.5; })) (x: builtins.toJSON (x.f 1))
else if arm == "float-in-list" then
  processValues (_: [ (views.built "plus" { n = 1.5; }) ]) (x: builtins.toJSON ((builtins.head x) 1))
else
  {
    overwritten = processValues (_: asSet (views.built "plus" { n = 1; } // { note = 1; })) showSet;
    opaque = processValues opaque showSet;
    float-argument = processValues (_: views.built "plus" { n = 1.5; }) (x: builtins.toJSON (x 1));
    registered-again = processValues (_: asSet (changed "plus" { n = 1; })) showSet;
    shared-whole = processValues (_: whole) showSet;
  }
  .${arm}
