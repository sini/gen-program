# THE PER-PROCESS CELLS — a policy body of n admitted clauses, constructed and forced deep. The
# verdict is a process exit and the evaluator's statistics, read by `tests-process.nix` (one
# fixture per process).
#
# Sources arrive as ARGUMENTS rather than through `fetchTree`, and every dependency is rebuilt from
# its own `lib/` with explicit arguments, as gen-bind's process cells are.
{
  arm,
  libSrc,
  genPreludeSrc,
  genAlgebraSrc,
  genGraphSrc,
  genIdentitySrc,
  genScopeSrc,
  # The suite's own programs of bodies that give names (`tests/_fixtures`).
  fixtures,
  # How many clauses, or bodies, as a string (`--argstr`).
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
  t = T.term;

  size = builtins.fromJSON n;
  # Clause i: a guarded member whose payload concatenates a literal and a covered context read, so
  # each clause takes the walk's whole success path (skeleton, `when`, payload term, mint).
  clause = i: {
    ctor = "member";
    kind = "tuck${toString i}";
    when = t.has "thimble";
    payload.description = t.concat [
      (t.lit "tuck-${toString i}")
      (t.readCtx "thimble" [ ])
    ];
  };
  admitted =
    let
      r = genProgram.body {
        name = "cell";
        declared = [ "thimble" ];
        clauses = builtins.genList clause size;
      };
    in
    builtins.deepSeq r (r.refused or false);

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
  # `size` bodies at one place give, under one name, equal sets round a registered function, each built by the
  # body itself, and one body reads the name. What the reader is told, and how often it was fired.
  equalSets =
    let
      bodies =
        builtins.listToAttrs (
          builtins.genList (i: {
            name = "g${toString i}";
            value =
              { desk, ... }:
              [
                (views.give {
                  x = {
                    f = views.built "plus" { n = 1; };
                    k = 1;
                  };
                })
              ];
          }) size
        )
        // {
          r = { x, ... }: [ (views.say (toString (x.f 1))) ];
        };
      settled = views.settle 24 views.names null (views.apps { } bodies);
      fired = builtins.filter (f: f.view.policy == "r") (views.rowsOf settled);
    in
    "${builtins.head (views.both (views.solve settled))} ${toString (builtins.length fired)}";
  # `size` bodies at one place, with `supplies` and `suppliedFact`, each of which gives one name and reads
  # none: how many declarations there are.
  namesGiven =
    let
      names = prior: {
        inherit (views.names) fact abnormal supplies;
        inherit (views) suppliedFact;
        inherit prior;
      };
      app = i: {
        body = genProgram.body {
          name = "b${toString i}";
          declared = [ ];
          clauses = [
            {
              when = t.always;
              ctor = "member";
              kind = "k";
              payload."x${toString i}" = t.lit (toString i);
            }
          ];
        };
        context = { };
        at = "p";
        when = t.always;
      };
      first = genProgram.instanceDeclarations (names null) (builtins.genList app size);
      done = genProgram.instanceDeclarations (names first) [ ];
    in
    builtins.deepSeq (map (d: d.head) done.declarations) (builtins.length done.declarations);

  relOneJoin =
    let
      ids = builtins.genList (i: "s" + toString i) size;
      res = genProgram.relationalProgram {
        domains = {
          s = ids;
        };
        facts = {
          a = {
            signature = [ "s" ];
            tuples = map (id: [ id ]) ids;
          };
          b = {
            signature = [ "s" ];
            tuples = map (id: [ id ]) ids;
          };
        };
        relations = {
          j = [ "s" ];
        };
        rules = [
          {
            name = "j";
            head = {
              rel = "j";
              args = [ { var = "x"; } ];
            };
            pos = [
              {
                rel = "a";
                args = [ { var = "x"; } ];
              }
              {
                rel = "b";
                args = [ { var = "x"; } ];
              }
            ];
          }
        ];
        complete = true;
        prior = null;
      };
    in
    builtins.deepSeq (map (d: d.head) res.declarations) (builtins.length res.declarations);

  relTwoJoins =
    let
      ids = builtins.genList (i: "s" + toString i) size;
      edges = builtins.genList (i: [
        (builtins.elemAt ids i)
        (builtins.elemAt ids (builtins.bitAnd (i + 1) (size - 1)))
      ]) size;
      res = genProgram.relationalProgram {
        domains = {
          s = ids;
        };
        facts = {
          a = {
            signature = [ "s" ];
            tuples = map (id: [ id ]) ids;
          };
          ref = {
            signature = [
              "s"
              "s"
            ];
            tuples = edges;
          };
          b = {
            signature = [ "s" ];
            tuples = map (id: [ id ]) ids;
          };
        };
        relations = {
          j2 = [
            "s"
            "s"
          ];
        };
        rules = [
          {
            name = "j2";
            head = {
              rel = "j2";
              args = [
                { var = "x"; }
                { var = "y"; }
              ];
            };
            pos = [
              {
                rel = "a";
                args = [ { var = "x"; } ];
              }
              {
                rel = "ref";
                args = [
                  { var = "x"; }
                  { var = "y"; }
                ];
              }
              {
                rel = "b";
                args = [ { var = "y"; } ];
              }
            ];
          }
        ];
        complete = true;
        prior = null;
      };
    in
    builtins.deepSeq (map (d: d.head) res.declarations) (builtins.length res.declarations);

  relChain =
    let
      ids = builtins.genList (i: "s" + toString i) size;
      edges = builtins.genList (i: [
        (builtins.elemAt ids i)
        (builtins.elemAt ids (i + 1))
      ]) (size - 1);
      res = genProgram.relationalProgram {
        domains = {
          s = ids;
        };
        facts = {
          seed = {
            signature = [ "s" ];
            tuples = [ [ "s0" ] ];
          };
          edge = {
            signature = [
              "s"
              "s"
            ];
            tuples = edges;
          };
        };
        relations = {
          reach = [ "s" ];
        };
        rules = [
          {
            name = "base";
            head = {
              rel = "reach";
              args = [ { var = "x"; } ];
            };
            pos = [
              {
                rel = "seed";
                args = [ { var = "x"; } ];
              }
            ];
          }
          {
            name = "step";
            head = {
              rel = "reach";
              args = [ { var = "y"; } ];
            };
            pos = [
              {
                rel = "reach";
                args = [ { var = "x"; } ];
              }
              {
                rel = "edge";
                args = [
                  { var = "x"; }
                  { var = "y"; }
                ];
              }
            ];
          }
        ];
        complete = true;
        prior = null;
      };
    in
    let
      v = res.model.resolve (res.atom "reach" [ "s${toString (size - 1)}" ]);
    in
    builtins.seq v.included (builtins.length res.declarations);

  aggOneGroup =
    let
      ids = builtins.genList (i: "s" + toString i) size;
      res = genProgram.relationalProgram {
        domains = {
          s = ids;
        };
        facts = {
          active = {
            signature = [ "s" ];
            tuples = map (id: [ id ]) ids;
          };
        };
        relations = {
          q = [ "s" ];
        };
        rules = [
          {
            name = "q";
            head = {
              rel = "q";
              args = [ { var = "x"; } ];
            };
            pos = [
              {
                rel = "active";
                args = [ { var = "x"; } ];
              }
            ];
          }
        ];
        complete = true;
        prior = null;
      };
      agg = genProgram.aggregate {
        source = res;
        groups = [ "g" ];
        tuples = map (id: {
          group = "g";
          member = id;
          rel = "q";
          args = [ id ];
          value = 1;
        }) ids;
        comparison = {
          measure = "sum";
          op = ">=";
          bound = size;
        };
      };
    in
    builtins.deepSeq agg agg.groups.g.count;
in
{
  # "2 1": told 2, once.
  equal-sets-round-a-registered-function = equalSets;
  # Twice `size`: what each body gave, and that the name is there.
  names-given = namesGiven;
  # `false`: the body is admitted, not refused.
  body-admitted = admitted;
  rel-one-join = relOneJoin;
  rel-two-joins = relTwoJoins;
  rel-chain = relChain;
  agg-one-group = aggOneGroup;
}
.${arm}
