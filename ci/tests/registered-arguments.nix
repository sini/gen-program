{
  genProgram,
  prelude,
  scope,
  algebra,
  identity,
  T,
  ...
}:
let
  v = import ./_fixtures/views.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  make = s: v.built "show" { inherit s; };
  give = x: { desk, ... }: [ (v.give { inherit x; }) ];
  read =
    a: b:
    v.ask {
      a = give a;
      b = give b;
      no = { desk, ... }: [ (v.strike "a") ];
      r = { x, ... }: [ (v.say (if [ x ] == [ a ] then "a" else "b")) ];
    };
  same = x: read (make x) (make x);
  distinct = x: y: read (make x) (make y);
  one = [
    "b"
    "b"
  ];
  two = [
    "b"
    "a b"
  ];
  p =
    n:
    if n == 0 then
      1.0
    else
      let
        x = p (builtins.div n 2);
      in
      x * x * (if n - 2 * (builtins.div n 2) == 1 then 2.0 else 1.0);
  max = (2.0 - builtins.div 1.0 (p 52)) * (p 1023);
  tiny = builtins.div (builtins.div 1.0 (p 1022)) (p 52);
  negative = 0.0 * (-1.0);
  finite = [
    1
    1.0
    1.5
    0.0
    negative
    0.1
    (builtins.div 1.0 3)
    (0.1 + 0.2)
    tiny
    max
    (p 53)
    [ { x = 1.5; } ]
  ];
in
{
  flake.tests.registered-arguments = {
    test-independent-registrations-share = {
      expr = map same finite;
      expected = map (_: one) finite;
    };
    test-readable-distinctions = {
      expr = [
        (distinct 1 1.0)
        (distinct 0.0 negative)
        (distinct 1.0 (1.0 + builtins.div 1.0 (p 52)))
        (distinct 0.3 (0.1 + 0.2))
        (distinct tiny (tiny * 2.0))
        (distinct (p 53) ((p 53) + 2.0))
        (distinct 9007199254740993 (p 53))
      ];
      expected = builtins.genList (_: two) 7;
    };
    test-inexact-stays-separate = {
      expr = [
        (same (max * 2.0))
        (same [
          1.5
          v.withContext
        ])
        (same [
          1.5
          (x: x)
        ])
        (read ((make 1.5) // { note = 1; }) ((make 1.5) // { note = 1; }))
      ];
      expected = builtins.genList (_: two) 4;
    };
    test-shared-inside-data =
      let
        compare =
          wrap: get: x: y:
          let
            a = make x;
            b = make y;
          in
          v.ask {
            a = give (wrap a);
            b = give (wrap b);
            no = { desk, ... }: [ (v.strike "a") ];
            r = { x, ... }: [ (v.say (if [ (get x) ] == [ a ] then "a" else "b")) ];
          };
        inSet = compare (f: { inherit f; }) (x: x.f);
        withTerm =
          term:
          compare (f: {
            inherit f;
            g = term null;
          }) (x: x.f);
        inList = compare (f: [ f ]) builtins.head;
        beside = compare (f: {
          inherit f;
          raw = 1.5;
        }) (x: x.f);
      in
      {
        expr = [
          (inSet 1.5 1.5)
          (inList 1.5 1.5)
          (inSet 0.0 negative)
          (inList 1.0 1)
          (beside 1.5 1.5)
          (withTerm (_: T.term.lit 3) 1 1)
          (withTerm (_: T.term.lit 3) 1.5 1.5)
          (withTerm (_: T.term.lit 3) 0.0 negative)
          (withTerm (_: T.term.lit 3.0) 1.5 1.5)
          (withTerm (_: T.term.lit 3 // { extra = v.withContext; }) 1.5 1.5)
        ];
        expected = [
          one
          one
          two
          two
          two
          one
          one
          two
          two
          two
        ];
      };
    test-replaced-float-fields-stay-apart =
      let
        a = make 0.0;
        b = make negative;
        changed = a // {
          inherit (b) args closure __mint;
        };
      in
      {
        expr = read changed b;
        expected = two;
      };
    test-unread-argument = {
      expr =
        let
          a = v.built "show" {
            s = 1.5;
            unused = throw "unread";
          };
        in
        v.ask {
          a = give a;
          r = { x, ... }: [ (v.say (builtins.toJSON (x null))) ];
        };
      expected = [
        "1.5"
        "1.5"
      ];
    };
  };
}
