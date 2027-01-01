# ONE FIRING FOR EACH VIEW: `supplies`, `prior`, `supplied`, `settled`. Bodies at one place give names to each
# other; whether a giver holds is the model's to say, so a reader is asked in each view of the name and its
# rule carries the condition. Each program is asked at two places: `p` with every body, `q` without `no`. An
# answer reads "what is true | what is open". The messages are on the error plane.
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
  inherit (v)
    ask
    askWith
    bare
    built
    drv
    give
    gives
    say
    says
    strike
    strikes
    t
    textOf
    withContext
    ;
  inherit (v.cl) nothing;
  cell = expected: expr: { inherit expr expected; };

  gave = payload: { desk, ... }: [ (give payload) ];
  other = { desk, ... }: [ (say "other") ];
  reader =
    {
      desk,
      x ? null,
      ...
    }:
    [ (say (if x == null then "nobody" else x)) ];
  # `x` from two bodies, one of them struck at `p`, and what a reader of it says.
  two = show: one: another: struck: {
    one = gave { x = one; };
    two = gave { x = another; };
    r = { x, ... }: [ (say (show x)) ];
    no = { desk, ... }: [ (strike struck) ];
  };
  # How often a reader of `x` is fired beside `bodies`: once without it, and once for each value.
  readingsOf =
    bodies:
    builtins.length (
      builtins.filter (f: f.view.policy == "r") (
        v.rowsOf (
          v.settle 24 v.names null (
            v.apps { } (
              bodies
              // {
                r =
                  {
                    desk,
                    x ? null,
                    ...
                  }:
                  [ (say (if x == null then "nobody" else "some")) ];
              }
            )
          )
        )
      )
    );
  readings =
    x: y:
    readingsOf {
      a = gave { inherit x; };
      b = gave { x = y; };
    };
  # Both rows of a pair: the second struck, the first struck. `q` strikes nobody.
  pair =
    show: one: another:
    map (n: builtins.head (ask (two show one another n))) [
      "two"
      "one"
    ];
  # `x` handed round two bodies and back.
  ring = show: x: {
    s = gave { inherit x; };
    p = { x, ... }: [ (give { y = x; }) ];
    q = { y, ... }: [ (give { x = y; }) ];
    r = { x, ... }: [ (say (show x)) ];
    inherit other;
  };
  hand = from: to: [ (gives (t.has from) { ${to} = t.readCtx from [ ]; }) ];
  applied = f: toString (f 1);
  plain = n: v: v + n;
  twice = x: [
    x
    x
  ];

  # Nix and Determinate copy a selected function, so a set written anew round it is another; Lix keeps it.
  keepsReference =
    let
      one = {
        f = plain 0;
      };
      anew = { inherit (one) f; };
    in
    builtins.deepSeq [ one.f anew.f ] (one == anew);

  # Two names, two unequal values each. What strikes comes last, by a chain of names.
  pairs = {
    a1 = gave { x = 1; };
    a2 = gave { x = 2; };
    b1 = gave { y = 1; };
    b2 = gave { y = 2; };
    c0 = gave { j = 0; };
    c1 = { j, ... }: [ (give { k = 0; }) ];
    r =
      {
        desk,
        x ? null,
        y ? null,
        ...
      }:
      [ (say (if x == null || y == null then "lacking" else "${toString x}-${toString y}")) ];
    unread = gave { z = throw "a value nobody reads was read"; };
    inherit other;
  };
  every = "1-1 1-2 2-1 2-2 other";

  # The giver of `x` struck by a body that takes `x`, or by one that acts where `x` is lacking.
  loop = {
    closures = {
      vat = gave { x = "v"; };
      no = { desk, x, ... }: [ (strike "vat") ];
      inherit reader other;
    };
    terms = {
      vat = [ (gives (t.has "desk") { x = t.lit "v"; }) ];
      no = [ (strikes (t.has "x") "vat") ];
      reader = [
        (says (t.has "x") (t.readCtx "x" [ ]))
        (says (t.not (t.has "x")) (t.lit "nobody"))
      ];
      other = [ (says (t.has "desk") (t.lit "other")) ];
    };
  };
  lacking = {
    closures = loop.closures // {
      no =
        {
          desk,
          x ? null,
          ...
        }:
        if x == null then [ (strike "vat") ] else [ ];
    };
    terms = loop.terms // {
      no = [ (strikes (t.not (t.has "x")) "vat") ];
    };
  };

  first = v.names // {
    prior = null;
  };
  call = names: genProgram.instanceDeclarations names;
in
{
  flake.tests.views = {
    # ── a giver, its absence, and what they strike ──
    test-a-reader-is-told-the-given-value-and-what-takes-it-strikes = cell [ "v" "other v" ] (ask {
      a = gave { x = "v"; };
      no = { desk, x, ... }: [ (strike "other") ];
      inherit reader other;
    });
    test-without-a-giver-the-absence-holds = cell (twice "nobody other") (ask {
      no = { desk, x, ... }: [ (strike "other") ];
      inherit reader other;
    });
    test-a-list-that-depends-on-the-name = cell [ "absent" "there" ] (ask {
      a = gave { x = "v"; };
      no = { desk, ... }: [ (strike "a") ];
      r =
        {
          desk,
          x ? null,
          ...
        }:
        if x == null then [ ] else [ (say "there") ];
      l =
        {
          desk,
          x ? null,
          ...
        }:
        if x == null then [ (say "absent") ] else [ ];
    });
    test-a-chain-waits-for-each-name = cell [ "" "3" ] (ask {
      a = gave { x = 1; };
      b = { x, ... }: [ (give { y = x + 1; }) ];
      c = { y, ... }: [ (say (toString (y + 1))) ];
      no = { desk, ... }: [ (strike "b") ];
    });
    test-the-struck-givers-value-is-not-read = cell [ "two" "one two" ] (
      ask (two toString "one" "two" "one")
    );
    test-equal-sets-are-one-value = cell (twice "1") (
      ask (two (x: toString x.a) { a = 1; } { a = 1; } "one")
    );
    test-the-value-given-here-goes-before-the-contexts = cell [ "d" "e" ] (ask {
      here = nothing (_: [ (give { desk = "e"; }) ]);
      no = nothing (_: [ (strike "here") ]);
      r = { desk, ... }: [ (say desk) ];
    });

    # ── a body's own firings do not count for itself ──
    test-a-body-gives-a-name-only-where-nobody-else-does = cell [ "d other" "other v" ] (ask {
      a =
        {
          desk,
          x ? null,
          ...
        }:
        if x == null then [ (give { x = "d"; }) ] else [ ];
      b = gave { x = "v"; };
      no = { desk, ... }: [ (strike "b") ];
      r = { x, ... }: [ (say x) ];
      inherit other;
    });
    test-an-equal-giver-that-is-struck-leaves-the-bodys-own = cell (twice "v") (ask {
      a =
        {
          desk,
          x ? null,
          ...
        }:
        [ (give { x = "v"; }) ];
      b = gave { x = "v"; };
      no = { desk, ... }: [ (strike "b") ];
      r = { x, ... }: [ (say x) ];
    });
    test-a-body-does-not-take-its-own-value = cell (twice "1 other") (ask {
      a =
        {
          desk,
          x ? 0,
          ...
        }:
        [ (give { x = x + 1; }) ];
      r = { x, ... }: [ (say (toString x)) ];
      inherit other;
    });

    # The value a body gives gets another giver calls later: from then on the body can take it.
    test-a-value-that-gets-another-giver-is-looked-at-again = cell [ "none" "got" ] (ask {
      a =
        {
          desk,
          x ? null,
          ...
        }:
        [
          (give { x = "v"; })
          (say (if x == null then "none" else "got"))
        ];
      c = gave { h = 0; };
      late = { h, ... }: [ (give { x = "v"; }) ];
      no = { desk, ... }: [ (strike "late") ];
    });

    # ── one value or two: [ the second struck; the first struck ] ──
    test-derivations-with-one-out-path = cell [ "1" "2" ] (pair (x: toString x.prio) (drv 1) (drv 2));
    test-a-strings-context = cell [ "with" "without" ] (pair textOf withContext bare);
    test-an-integer-and-a-float = cell [ "1" "1.000000" ] (pair toString 1 1.0);
    test-functions-in-a-set = cell [ "2" "3" ] (
      pair (x: applied x.f) { f = plain 1; } { f = plain 2; }
    );
    test-registered-functions-in-a-set =
      let
        plus = n: { f = built "plus" { inherit n; }; };
        noted = plus 1 // {
          f = built "plus" { n = 1; } // {
            note = "noted";
          };
        };
      in
      cell
        [
          (twice "2")
          [
            "2"
            "3"
          ]
          [
            "1"
            "1.000000"
          ]
          [
            "plain"
            "noted"
          ]
          [
            "2-3"
            "2-4"
          ]
        ]
        [
          (pair (x: applied x.f) (plus 1) (plus 1))
          (pair (x: applied x.f) (plus 1) (plus 2))
          (pair (x: toString (x.f null)) { f = built "show" { s = 1; }; } { f = built "show" { s = 1.0; }; })
          (pair (x: x.f.note or "plain") (plus 1) noted)
          (pair (x: "${applied x.f}-${applied x.g}") (plus 1 // { g = plain 2; }) (
            plus 1 // { g = plain 3; }
          ))
        ];
    test-registered-functions-over-a-strings-context = cell [ "with" "without" ] (
      pair (x: textOf (x null)) (built "show" { s = withContext; }) (built "show" { s = bare; })
    );
    test-registered-functions-over-an-integer-and-a-float = cell [ "1" "1.000000" ] (
      pair (x: toString (x null)) (built "show" { s = 1; }) (built "show" { s = 1.0; })
    );
    # A minted value: its identity passes over a float and a context, and over what was written over it since.
    test-minted-terms-that-differ-in-what-the-mint-passes-over =
      let
        inherit (T.term) lit;
      in
      cell
        [
          [
            "1"
            "1.000000"
          ]
          [
            "with"
            "without"
          ]
          [
            "plain"
            "noted"
          ]
        ]
        [
          (pair (x: toString x.value) (lit 1) (lit 1.0))
          (pair (x: textOf x.value) (lit withContext) (lit bare))
          (pair (x: x.note or "plain") (lit 1) (lit 1 // { note = "noted"; }))
        ];
    # What cannot be compared is a value of its own, never the end of the evaluation: a value of Gen without an
    # identity, one whose mark is no mark, one that holds itself, one nested past the bound.
    test-what-cannot-be-compared-is-no-abort =
      let
        entity = name: {
          inherit name;
          users.tux.host = entity name;
        };
        knot =
          let
            h = {
              name = "h";
              users.tux.host = h;
            };
          in
          h;
        nested = n: if n == 0 then v: v else { a = nested (n - 1); };
        asked = one: another: ask (two (_: "read") one another "one" // { inherit other; });
      in
      cell (builtins.genList (_: twice "other read") 8) [
        (asked (T.term.lit 9007199254740992.0) (T.term.lit 9007199254740992.0))
        (asked (T.term.lit (z: z)) (T.term.lit (z: z)))
        (asked { __mint = "none"; } { __mint = "none"; })
        (asked { __mint.minted = 5; } { __mint.minted = 5; })
        (asked (entity "h") (entity "h"))
        (asked knot knot)
        (asked (nested 2500) (nested 2500))
        (asked { a = throw "read"; } { a = 1; })
      ];
    # A set with more members than the bound is not looked into: a member that cannot be read ends any walk that
    # reads it, and no `tryEval` stops that. The first is a function, where the mint stops.
    test-a-set-past-the-bound-is-not-read =
      let
        large = builtins.listToAttrs (
          builtins.genList (i: {
            name = "m${toString (10000 + i)}";
            value = if i == 0 then plain 0 else { }.unread;
          }) 5000
        );
      in
      cell (twice "other took") (ask (two (_: "took") large large "one" // { inherit other; }));
    test-registered-functions-over-other-arguments = cell [ "3" "5" ] (
      pair applied (built "plus" { n = 2; }) (built "plus" { n = 4; })
    );
    test-equal-values-are-handed-out-once = cell (twice "one") (
      ask (removeAttrs (two (_: "one") (drv 1) (drv 2) "one") [ "no" ])
    );
    test-unequal-integers-beside-an-equal-float =
      cell (twice "9007199254740992 9007199254740993 float")
        (ask {
          a = gave { x = 9007199254740993; };
          b = gave { x = 9007199254740992.0; };
          c = gave { x = 9007199254740992; };
          r = { x, ... }: [ (say (if builtins.isFloat x then "float" else toString x)) ];
        });
    # The same inside sets that have no digest, for the derivation beside it.
    test-unequal-integers-in-sets-without-a-digest =
      let
        beside = n: {
          d = drv 1;
          inherit n;
        };
      in
      cell (twice "9007199254740992 9007199254740993 float") (ask {
        a = gave { x = beside 9007199254740993; };
        b = gave { x = beside 9007199254740992.0; };
        c = gave { x = beside 9007199254740992; };
        r = { x, ... }: [ (say (if builtins.isFloat x.n then "float" else toString x.n)) ];
      });
    test-bare-functions-of-one-header-are-two = cell (twice "3 5") (
      ask (removeAttrs (two applied (plain 2) (plain 4) "one") [ "no" ])
    );
    # One source supplies two names, as an entity does: the value read is given by the source and the name.
    test-two-names-of-one-source-are-two-values =
      let
        s = v.cl.sourceOf "one";
        asked =
          sources:
          askWith
            {
              context = {
                desk = "d";
                m = 1;
                n = 2;
              };
              inherit sources;
            }
            {
              a = hand "m" "x";
              b = hand "n" "x";
              no = { desk, ... }: [ (strike "a") ];
              r = { x, ... }: [ (say (toString x)) ];
            };
      in
      cell
        (twice [
          "2"
          "1 2"
        ])
        (
          map asked [
            {
              m = s;
              n = s;
            }
            { }
          ]
        );

    # A term that hands on a part of what it read gives another value.
    test-a-part-of-a-value-is-not-the-value = cell (twice "int set") (ask {
      s = gave {
        x = {
          a = 5;
        };
      };
      p = [ (gives (t.has "x") { x = t.readCtx "x" [ "a" ]; }) ];
      r = { x, ... }: [ (say (builtins.typeOf x)) ];
    });

    # ── a value handed round ──
    test-what-is-handed-round-settles =
      cell
        (map twice [
          "5 other"
          "1 other"
          "other with"
          "1 other"
          "3 other"
        ])
        [
          (ask (ring toString 5))
          (ask (ring (x: toString x.prio) (drv 1)))
          (ask (ring textOf withContext))
          (ask (ring (x: applied x.f) { f = plain 0; }))
          (ask (ring applied (built "plus" { n = 2; })))
        ];
    test-a-registered-function-built-anew-on-the-way = cell (twice "3 other") (
      ask (
        ring applied (built "plus" { n = 2; })
        // {
          p = { x, ... }: [ (give { y = built "plus" x.args; }) ];
        }
      )
    );
    test-a-set-with-a-registered-function-built-anew-on-the-way = cell (twice "3 other") (
      ask (
        ring (x: applied x.f) { f = built "plus" { n = 2; }; }
        // {
          p = { x, ... }: [
            (give {
              y = {
                f = built "plus" x.f.args;
              };
            })
          ];
        }
      )
    );
    test-a-registered-function-beside-one-with-other-arguments = cell (twice "3 5 other") (
      ask (ring applied (built "plus" { n = 2; }) // { e = gave { x = built "plus" { n = 4; }; }; })
    );
    test-a-bare-function-settles-through-terms-alone =
      cell
        [
          (twice "1 other")
          "refused"
          "refused"
        ]
        [
          (ask (
            ring applied (plain 0)
            // {
              p = hand "x" "y";
              q = hand "y" "x";
            }
          ))
          (ask (ring applied (plain 0) // { p = hand "x" "y"; }))
          (ask (ring applied (plain 0)))
        ];
    test-a-set-with-another-function-put-in-is-two-values = cell (twice "1 9 other") (
      ask (
        ring (x: applied x.f) {
          f = plain 0;
          k = 0;
        }
        // {
          p =
            { x, ... }:
            if x.k == 0 then
              [
                (give {
                  y = {
                    f = plain 8;
                    k = 1;
                  };
                })
              ]
            else
              [ ];
        }
      )
    );
    # `==` over a function is by reference, and Lix keeps the reference where a set is written anew round it.
    # Both answers are right (ADR-0034's stated divergence): hand such a set on whole.
    test-a-set-written-anew-round-its-function =
      cell (if keepsReference then twice "1 other" else "refused")
        (
          ask (
            ring (x: applied x.f) { f = plain 0; }
            // {
              p = { x, ... }: [ (give { y = { inherit (x) f; }; }) ];
            }
          )
        );
    # The value on the way has a giver of its own, and the first one is struck: what leant on it stands alone.
    test-what-leant-on-a-struck-giver-gives-its-own-value = cell [ "2" "1" ] (ask {
      s = gave { x = drv 1; };
      p = { x, ... }: [
        (give {
          y = x // {
            prio = 2;
          };
        })
      ];
      p2 = gave { y = drv 2; };
      q = { y, ... }: [ (give { x = y; }) ];
      r = { x, ... }: [ (say (toString x.prio)) ];
      no = { desk, ... }: [ (strike "s") ];
    });
    # The same, and that giver comes calls later.
    test-a-giver-that-comes-late-is-looked-at-again = cell [ "2" "1" ] (ask {
      s = gave { x = drv 1; };
      p = { x, ... }: [ (give { y = 1; }) ];
      c0 = gave { h = 0; };
      c1 = { h, ... }: [ (give { i = 0; }) ];
      c2 = { i, ... }: [ (give { l = 0; }) ];
      p2 = { l, ... }: [ (give { y = 1; }) ];
      q = { y, ... }: [ (give { x = drv 2; }) ];
      r = { x, ... }: [ (say (toString x.prio)) ];
      no = { desk, ... }: [ (strike "s") ];
    });

    # ── a name that a function inside a body takes ──
    test-a-function-inside-takes-a-name =
      let
        inner = {
          required = { x, ... }: [ (say x) ];
          optional =
            {
              x ? "nobody",
              ...
            }:
            [ (say x) ];
        };
        outer = f: [
          ({ desk, ... }: [ f ])
          (nothing (_: [ f ]))
        ];
        asked =
          declared: f: given:
          askWith { inherit declared; } (
            {
              e = f;
              no = { desk, ... }: [ (strike "a") ];
              inherit other;
            }
            // (if given then { a = gave { x = "v"; }; } else { })
          );
        all =
          f:
          builtins.concatMap
            (
              declared:
              builtins.concatMap (
                o:
                map (asked declared o) [
                  true
                  false
                ]
              ) (outer f)
            )
            [
              null
              [
                "desk"
                "x"
              ]
            ];
        four =
          given: not:
          builtins.concatLists (
            builtins.genList (_: [
              given
              not
            ]) 4
          );
      in
      cell {
        required = four [ "other" "other v" ] (twice "other");
        optional = four [ "nobody other" "other v" ] (twice "nobody other");
      } (builtins.mapAttrs (_: all) inner);
    test-functions-inside-one-another = cell [ "none-w other" "other v-w" ] (ask {
      a = gave { x = "v"; };
      b = gave { y = "w"; };
      e =
        { desk, ... }:
        [
          (
            {
              x ? "none",
              ...
            }:
            [ ({ y, ... }: [ (say "${x}-${y}") ]) ]
          )
        ];
      no = { desk, ... }: [ (strike "a") ];
      inherit other;
    });
    test-a-function-inside-that-takes-everything-is-refused =
      cell
        [
          "refused"
          (twice "other")
        ]
        [
          (ask {
            e = { desk, ... }: [ (args: [ (say (args.x or "nobody")) ]) ];
            inherit other;
          })
          (ask { inherit other; })
        ];

    # ── two names ──
    test-the-pair-that-survives-is-there-once = cell [ "2-1 other" every ] (
      ask (
        pairs
        // {
          no =
            { k, ... }:
            [
              (strike "a1")
              (strike "b2")
            ];
        }
      )
    );
    test-a-pair-whose-giver-hangs-on-its-own-value-is-open = cell [ "2-1 other | 1-1" every ] (
      ask (
        pairs
        // {
          no =
            {
              desk,
              x ? null,
              k ? null,
              ...
            }:
            (if x == 1 then [ (strike "a1") ] else [ ]) ++ (if k == null then [ ] else [ (strike "b2") ]);
        }
      )
    );
    # Each view once, whatever the number of calls: 9 of the reader, and the two values of each name.
    test-each-view-is-fired-once =
      let
        r = v.settle 24 v.names null (v.apps { } pairs);
        count = p: builtins.length (builtins.filter p (builtins.attrValues r.firings));
      in
      cell
        {
          reader = 9;
          once = 9;
          values = {
            x = 2;
            y = 2;
          };
        }
        {
          reader = count (f: f.policy == "r");
          once = builtins.length (builtins.filter (f: f.view.policy == "r") (v.rowsOf r));
          values = {
            x = builtins.length r.supplied.p.x;
            y = builtins.length r.supplied.p.y;
          };
        };

    # Two givers of one value open one view, and two of unequal ones two.
    test-givers-of-one-value-open-one-view =
      cell
        [
          2
          2
          2
          3
        ]
        [
          (readings { a = 1; } { a = 1; })
          (readings (built "plus" { n = 1; }) (built "plus" { n = 1; }))
          (readings (T.term.lit 1) (T.term.lit 1))
          (readings { a = 1; } { a = 2; })
        ];
    # A registered function is known by its identity inside a set and a list too, each built apart here.
    test-equal-sets-round-registered-functions-are-one-value =
      let
        plus = n: built "plus" { inherit n; };
        same = value: readings (value null) (value null);
      in
      cell (builtins.genList (_: 2) 5) [
        (same (_: {
          f = plus 1;
          k = 1;
        }))
        (same (_: {
          a.b.f = plus 1;
        }))
        (same (_: [
          1
          [ (plus 1) ]
        ]))
        (same (_: {
          f = plus 1;
          g = built "show" { s = "a"; };
        }))
        (same (_: {
          f = plus 1;
          t = T.term.lit 1;
        }))
      ];
    # Whatever the identity does not say keeps two values two: other arguments, other data, what the mint passes
    # over in either, what was written over the function since, an opaque function in its place or beside it, and
    # data that spells the mark of a function.
    test-sets-round-registered-functions-that-differ-are-two-values =
      let
        plus = n: built "plus" { inherit n; };
        f = plus 1;
        noted = plus 1 // {
          note = 1;
        };
        both = value: readings (value null) (value null);
      in
      cell (builtins.genList (_: 3) 16) [
        (both (_: [
          (plus 1)
          (plain 1)
        ]))
        (readings { f = plus 1; } { f = plus 2; })
        (readings { f = built "plus" { s = 1; }; } { f = built "show" { s = 1; }; })
        (readings
          {
            inherit f;
            k = 1;
          }
          {
            inherit f;
            k = 2;
          }
        )
        (readings
          {
            inherit f;
            k = 1;
          }
          {
            inherit f;
            k = 1.0;
          }
        )
        (readings
          {
            inherit f;
            k = withContext;
          }
          {
            inherit f;
            k = bare;
          }
        )
        (readings
          {
            inherit f;
            k = drv 1;
          }
          {
            inherit f;
            k = drv 2;
          }
        )
        (readings
          {
            inherit f;
            k = ./views.nix;
          }
          {
            inherit f;
            k = toString ./views.nix;
          }
        )
        (readings
          {
            inherit f;
            k = throw "read";
          }
          {
            inherit f;
            k = "throws";
          }
        )
        (readings { f = built "show" { s = withContext; }; } { f = built "show" { s = bare; }; })
        (readings { f = plus 1; } { f = noted; })
        (readings { f = plus 1; } { f = plain 1; })
        (readings
          {
            f = plus 1;
            g = plain 1;
          }
          {
            f = plus 1;
            g = plain 1;
          }
        )
        (readings
          {
            inherit f;
            g = plain 1;
          }
          {
            inherit f;
            g = "function";
          }
        )
        (both (_: {
          f = built "show" { s = plain 1; };
        }))
        (both (_: {
          f = noted // {
            note = plain 1;
          };
        }))
      ];
    # Two terms that hand on one value unread give one, also where the value shows nothing of itself.
    test-two-that-hand-on-one-value-give-one = cell 1 (
      builtins.length
        (v.settle 24 v.names null (
          v.apps { } {
            s = gave { y = plain 0; };
            p = hand "y" "x";
            q = hand "y" "x";
          }
        )).supplied.p.x
    );
    # The entries stand in the order in which the calls found them.
    test-entries-stand-in-the-order-they-were-found = cell (builtins.genList (i: i) 7) (
      map (e: e.value)
        (v.settle 24 v.names null (
          v.apps { } {
            s = gave { x = 0; };
            p = { x, ... }: if x < 6 then [ (give { y = x; }) ] else [ ];
            q = { y, ... }: [ (give { x = y + 1; }) ];
          }
        )).supplied.p.x
    );
    # Only a member of a kind that `supplies` names gives a name.
    test-a-member-of-another-kind-gives-no-name = cell (twice "nobody") (ask {
      a = { desk, ... }: [ (give { x = "v"; } // { kind = "other"; }) ];
      inherit reader;
    });
    # An iteration's `item` is its own, also where the context has a name `item`.
    test-an-iterations-item-is-not-the-contexts = cell (twice "1 2") (
      askWith
        {
          context = {
            desk = "d";
            item = 7;
          };
        }
        {
          a = [
            {
              over = t.lit {
                one = 1;
                two = 2;
              };
              emit = [ (give { x = t.readCtx "item" [ ]; }) ];
            }
          ];
          r = { x, ... }: [ (say (toString x)) ];
        }
    );
    # What is open about a given `item` says nothing of an iteration.
    test-an-iteration-does-not-hang-on-a-given-item = cell [ "o | 1" "1 o" ] (ask {
      a = gave { item = 1; };
      no = { item, ... }: [ (strike "a") ];
      l = [
        {
          over = t.lit { one = "o"; };
          emit = [ (say (t.readCtx "item" [ ])) ];
        }
      ];
      r = { item, ... }: [ (say (toString item)) ];
    });
    # The declarations stand in the order of the firings' identities, whatever the calls.
    test-the-order-of-applications-is-in-no-declaration =
      let
        all = v.apps { } loop.closures;
        heads = apps: map (d: d.head) (v.settle 24 v.names null apps).declarations;
      in
      cell (heads all) (heads (prelude.reverseList all));

    # ── what is open stays open ──
    test-a-giver-struck-by-what-takes-its-name =
      cell
        (builtins.genList (_: [
          "other | nobody v"
          "other v"
        ]) 5)
        (
          map ask [
            loop.closures
            loop.terms
            (loop.closures // { inherit (loop.terms) no; })
            lacking.closures
            lacking.terms
          ]
        );
    test-the-same-with-the-name-in-the-context =
      cell
        [
          [
            "other | v"
            "other v"
          ]
          [
            "other | v"
            "other v"
          ]
          (twice "other v")
          (twice "other v")
        ]
        (
          map
            (askWith {
              context = {
                desk = "d";
                x = "v";
              };
            })
            [
              loop.closures
              loop.terms
              lacking.closures
              lacking.terms
            ]
        );

    # ── a body that takes its whole context, applied last ──
    test-a-whole-context-body-last =
      let
        base = {
          a = gave { x = "v"; };
          r = { x, ... }: [ (say x) ];
          inherit other;
        };
        asked =
          w: stated:
          let
            before = v.settle 24 v.names null (v.placesOf { } base);
            taken = at: builtins.head before.supplied.${at}.x;
            last =
              at:
              v.app {
                inherit at;
                context = {
                  desk = "d";
                  x = (taken at).value;
                };
                sources = if stated then { x = (taken at).id; } else { };
              } "w" w;
          in
          v.caught (
            v.both (
              v.solve (
                v.settle 24 v.names before (
                  map last [
                    "p"
                    "q"
                  ]
                )
              )
            )
          );
        saying = args: [ (say "w-${args.x}") ];
      in
      cell
        {
          reads = twice "other v w-v";
          unstated = twice "other v w-v";
          gives = twice "other v | w";
          strikes = twice "other | v w";
        }
        {
          reads = asked saying true;
          unstated = asked saying false;
          gives = asked (_: [
            (give { z = 1; })
            (say "w")
          ]) true;
          strikes = asked (_: [
            (strike "a")
            (say "w")
          ]) true;
        };
    # A function shows nothing of itself: the `id` of its entry says which it is.
    test-a-whole-context-body-beside-a-given-function =
      let
        before = v.settle 24 v.names null (v.apps { } { a = gave { x = plain 2; }; });
        taken = builtins.head before.supplied.p.x;
        asked =
          sources:
          v.caught (
            builtins.head (
              v.both (
                v.solve (
                  v.settle 24 v.names before [
                    (v.app {
                      context = {
                        desk = "d";
                        x = taken.value;
                      };
                      inherit sources;
                    } "w" (args: [ (say (applied args.x)) ]))
                  ]
                )
              )
            )
          );
      in
      cell
        [
          "3"
          "refused"
        ]
        [
          (asked { x = taken.id; })
          (asked { })
        ];
    # A set round a registered function shows which it is, where no `id` is stated.
    test-a-whole-context-body-beside-a-set-round-a-registered-function =
      let
        set = n: { f = built "plus" { inherit n; }; };
        before = v.settle 24 v.names null (
          v.apps { } {
            a = gave { x = set 1; };
            b = gave { x = set 2; };
          }
        );
        last = v.app {
          context = {
            desk = "d";
            x = set 2;
          };
        } "w" (args: [ (say (applied args.x.f)) ]);
      in
      cell "3" (v.caught (builtins.head (v.both (v.solve (v.settle 24 v.names before [ last ])))));
    # One that holds itself shows nothing, and is no abort.
    test-a-whole-context-body-beside-a-set-that-holds-itself =
      let
        knot =
          let
            h = {
              f = built "plus" { n = 1; };
              me = h;
            };
          in
          h;
        before = v.settle 24 v.names null (v.apps { } { a = gave { x = knot; }; });
        last = v.app {
          context = {
            desk = "d";
            x = knot;
          };
        } "w" (_: [ (say "w") ]);
      in
      cell "refused" (v.caught (v.both (v.solve (v.settle 24 v.names before [ last ]))));
    # Where another body here holds the name from the same source, the context's own value stands beside it.
    test-a-whole-context-body-whose-context-had-the-name = cell [ "w" "w" ] (
      askWith
        {
          context = {
            desk = "d";
            x = "v";
          };
        }
        {
          a = gave { x = "v"; };
          no = { desk, ... }: [ (strike "a") ];
          w = _: [ (say "w") ];
        }
    );

    # ── calls ──
    test-a-long-finite-chain-settles = cell (twice "other") (
      askWith { calls = 130; } {
        s = gave { x = 0; };
        p = { x, ... }: if x < 60 then [ (give { y = x; }) ] else [ ];
        q = { y, ... }: [ (give { x = y + 1; }) ];
        inherit other;
      }
    );
    test-an-endless-one-is-refused = cell "refused" (ask {
      s = gave { x = 0; };
      p = { x, ... }: [ (give { y = x + 1; }) ];
      q = { y, ... }: [ (give { x = y + 1; }) ];
      inherit other;
    });
    test-the-first-call-says-what-may-hold =
      let
        r = call first (v.apps { } loop.closures);
      in
      cell
        {
          settled = false;
          declarations = false;
          firings = [
            "other"
            "reader"
            "vat"
          ];
          supplied = [ "v" ];
        }
        {
          inherit (r) settled;
          declarations = (builtins.tryEval r.declarations).success;
          firings = map (f: f.policy) (
            builtins.sort (a: b: a.policy < b.policy) (builtins.attrValues r.firings)
          );
          supplied = map (e: e.value) r.supplied.p.x;
        };
    # The applications in two parts, and in the other order, give the same firings.
    test-the-parts-in-which-applications-come-do-not-count =
      let
        all = v.apps { } (removeAttrs pairs [ "unread" ]);
        n = builtins.length all / 2;
        part = builtins.partition (i: i < n) (builtins.genList (i: i) (builtins.length all));
        at = map (builtins.elemAt all);
        whole = v.settle 24 v.names null all;
        parted = v.settle 24 v.names (v.settle 24 v.names null (at part.wrong)) (at part.right);
        ofFirings = r: builtins.attrNames r.firings;
      in
      cell
        {
          same = true;
          settled = true;
        }
        {
          same = ofFirings whole == ofFirings parted;
          inherit (parted) settled;
        };

    # ── one head, one place, one name, one value ──
    # A head that also stands for a firing that gives nothing, another name, another value, or the name at
    # another place would call a name given where nobody gives it.
    test-a-head-stands-for-what-one-firing-gives =
      let
        asked =
          head: bodies:
          v.caught (
            v.both (
              v.solve (
                v.settle 24 (
                  v.names
                  // {
                    fact =
                      f:
                      if f.ctor == "member" then
                        {
                          head = head f;
                          relata = [ ];
                        }
                      else
                        v.names.fact f;
                  }
                ) null (v.placesOf { } bodies)
              )
            )
          );
        byPolicy = f: "gives:${f.policy}@${f.at}";
        byValue = f: "gives:${f.at}:${builtins.toJSON f.payload}";
        nothingOr = {
          a =
            {
              desk,
              y ? null,
              ...
            }:
            [ (give (if y == null then { } else { x = "1"; })) ];
          no = gave { y = 0; };
          inherit reader;
        };
        both = {
          a =
            { desk, ... }:
            [
              (give { x = "1"; })
              (give { y = "2"; })
            ];
          inherit reader;
        };
        one = {
          a = gave { x = "v"; };
          b = gave { x = "v"; };
          no = { desk, ... }: [ (strike "a") ];
          inherit reader;
        };
      in
      cell
        {
          nothing = [
            "refused"
            [
              "1"
              "nobody"
            ]
          ];
          names = [
            "refused"
            (twice "1")
          ];
          places = [
            "refused"
            (twice "v")
          ];
        }
        {
          nothing = [
            (asked byPolicy nothingOr)
            (asked byValue nothingOr)
          ];
          names = [
            (asked byPolicy both)
            (asked byValue both)
          ];
          places = [
            (asked (f: "gives:${builtins.toJSON f.payload}") one)
            (asked byValue one)
          ];
        };

    # A head by value that two bodies share tells one of them of its own firing, where it reads the name.
    test-a-shared-head-of-a-body-that-reads-the-name-is-refused =
      let
        bodies = {
          a =
            {
              desk,
              x ? null,
              ...
            }:
            [
              (give { x = 1; })
              (say "sees-${toString x}")
            ];
          b = gave { x = 1; };
          c = gave { x = 2; };
          no = { desk, ... }: [ (strike "b") ];
        };
        byValue =
          f:
          if f.ctor == "member" then
            {
              head = "x=${toString f.payload.x}@${f.at}";
              relata = [ ];
            }
          else
            v.names.fact f;
        asked =
          fact:
          v.caught (
            v.both (v.solve (v.settle 24 (v.names // { inherit fact; }) null (v.placesOf { } bodies)))
          );
      in
      cell
        {
          value = "refused";
          firing = [
            "sees-2"
            "sees-1 sees-2"
          ];
        }
        {
          value = asked byValue;
          firing = asked v.names.fact;
        };
    # A view has one rule, however many give a value: three names, each given alike by `n` bodies.
    test-rules-do-not-multiply-with-givers =
      let
        givers =
          n:
          builtins.listToAttrs (
            builtins.concatMap (
              i:
              map
                (name: {
                  name = "g${toString i}${name}";
                  value = gave { ${name} = 1; };
                })
                [
                  "x"
                  "y"
                  "z"
                ]
            ) (builtins.genList (i: i) n)
          );
        r =
          {
            x ? null,
            y ? null,
            z ? null,
            ...
          }:
          [ (say "r") ];
        rules =
          n:
          builtins.length (v.settle 24 v.names null (v.apps { } (givers n // { inherit r; }))).declarations;
      in
      cell [ 11 20 32 56 ] (
        map rules [
          1
          2
          4
          8
        ]
      );
    # Nor with bodies that give the name they read, where each must not count its own: eight rules for each.
    test-rules-do-not-multiply-with-givers-that-ask =
      let
        givers =
          n:
          builtins.listToAttrs (
            builtins.genList (i: {
              name = "g${toString i}";
              value =
                {
                  x ? null,
                  ...
                }:
                if x == null then [ (give { x = 1; }) ] else [ ];
            }) n
          );
        settledFor = n: v.settle 24 v.names null (v.apps { } (givers n // { r = reader'; }));
        reader' =
          {
            x ? null,
            ...
          }:
          [ (say (if x == null then "none" else "some")) ];
        rules = n: builtins.length (settledFor n).declarations;
      in
      cell
        {
          steps = [
            8
            8
          ];
          alone = "some";
          two = " | none some";
        }
        {
          steps = [
            (rules 6 - rules 5)
            (rules 12 - rules 11)
          ];
          alone = builtins.head (v.both (v.solve (settledFor 1)));
          two = builtins.head (v.both (v.solve (settledFor 2)));
        };
    # The same for values that `==` holds equal and nothing more is known: a step for each.
    test-rules-of-equal-values-grow-by-a-step =
      let
        givers =
          n:
          builtins.listToAttrs (
            builtins.genList (i: {
              name = "g${toString i}";
              value = gave { x = drv 1; };
            }) n
          );
        rules =
          n:
          builtins.length
            (v.settle 24 v.names null (v.apps { } (givers n // { inherit reader; }))).declarations;
      in
      cell
        [ 5 5 ]
        [
          (rules 5 - rules 4)
          (rules 9 - rules 8)
        ];

    # ── with `suppliedFact` ──
    # A given name is supplied while its giver holds, and never a fact of the context it was handed on in.
    test-the-supplied-atom-follows-the-giver =
      let
        asked =
          bodies:
          let
            m = v.solve (v.settle 24 (v.names // { inherit (v) suppliedFact; }) null (v.placesOf { } bodies));
          in
          {
            said = v.both m;
            given =
              map
                (a: (m.resolve a).flag + (if (m.resolve a).flag == "T" && (m.resolve a).included then "+" else ""))
                [
                  "given:x@p"
                  "given:x@q"
                  "given:desk@p"
                ];
          };
      in
      cell
        {
          loop = {
            said = [
              "other | nobody v"
              "other v"
            ];
            given = [
              "U"
              "T+"
              "T+"
            ];
          };
          struck = {
            said = [
              "nobody"
              "v"
            ];
            given = [
              "T"
              "T+"
              "T+"
            ];
          };
        }
        {
          loop = asked loop.closures;
          struck = asked {
            a = gave { x = "v"; };
            no = { desk, ... }: [ (strike "a") ];
            inherit reader;
          };
        };

    # The same for a body that was handed a given name with its whole context, and for one that gives the name
    # it lacks: there the absence has no atom, and the declaration says so.
    test-a-given-name-is-no-fact-of-the-context-it-was-handed-on-in =
      let
        namers = v.names // {
          inherit (v) suppliedFact;
        };
        before = v.settle 24 namers null (v.apps { } { a = gave { x = "v"; }; });
        taken = builtins.head before.supplied.p.x;
        last =
          v.app
            {
              context = {
                desk = "d";
                x = taken.value;
              };
              sources.x = taken.id;
            }
            "w"
            (args: [
              (strike "a")
              (say "w")
            ]);
        own = v.settle 24 namers null (
          v.apps { } {
            a =
              {
                desk,
                x ? null,
                ...
              }:
              if x == null then [ (give { x = "d"; }) ] else [ ];
            r = { x, ... }: [ (say x) ];
          }
        );
      in
      cell
        {
          handed = "U";
          own = "d";
          unnamed = [
            {
              policy = "a";
              at = "p";
              coordinate = "x";
            }
          ];
        }
        {
          handed = ((v.solve (v.settle 24 namers before [ last ])).resolve "given:x@p").flag;
          own = builtins.head (v.both (v.solve own));
          unnamed = builtins.catAttrs "__unnamedAbsence" own.declarations;
        };

    # ── what is not read ──
    # A given value that nobody reads, and one that is taken and not read, are not opened. Two givers of one
    # name are compared, and one that throws is no abort.
    test-unread-values-stay-unread =
      cell
        [
          (twice "other took")
          (twice "1")
        ]
        [
          (ask {
            a = gave { x = throw "read"; };
            r = { x, ... }: [ (say "took") ];
            inherit other;
          })
          (ask {
            a = gave { x = 1; };
            b = gave { x = throw "read"; };
            no = { desk, ... }: [ (strike "b") ];
            nor = { desk, ... }: [ (strike "b") ];
            r = { x, ... }: [ (say (if (builtins.tryEval x).success then toString x else "thrown")) ];
          })
        ];
    # One that was written over stands for none of its shape: equal ones that come a call later still are one.
    test-a-written-over-function-stands-for-no-other =
      let
        plus = _: built "plus" { n = 1; };
        late = { h, ... }: [ (give { x.f = plus null; }) ];
      in
      cell 3 (readingsOf {
        first = gave {
          h = 0;
          x.f = plus null // {
            __functor = _: z: z;
          };
        };
        a = late;
        b = late;
        c = late;
      });
    # What a registered function shows beside its subject counts too: a name with a context and one without.
    test-a-registered-function-whose-name-has-a-context-is-another =
      let
        f = built "plus" { n = 1; };
        named = {
          f = f // {
            name = builtins.substring 0 0 withContext + f.name;
          };
        };
        asked = pair (x: textOf x.f.name);
      in
      cell
        [
          [
            "with"
            "without"
          ]
          [
            "without"
            "with"
          ]
        ]
        [
          (asked named { inherit f; })
          (asked { inherit f; } named)
        ];
    # Where a member was written is no part of a value: two equal sets round a function that each giver built, one
    # with a member written here and one with it generated, are one value, and each reader is applied once. It is
    # given while one of its givers holds, whether or not the positions are equal. Which giver's position a
    # reader finds is not promised, so nothing here says it.
    test-where-a-member-was-written-is-no-part-of-a-value =
      let
        written = {
          note = "a";
        };
        generated = builtins.mapAttrs (_: x: x) written;
        positionOf = builtins.unsafeGetAttrPos "note";
        set = meta: {
          f = built "plus" { n = 1; };
          inherit meta;
        };
        reader =
          name:
          { x, ... }:
          [ (say (builtins.seq (positionOf x.meta) "${name}:${x.meta.note}-${applied x.f}")) ];
        asked =
          struck:
          { one, another }:
          let
            r = v.settle 24 v.names null (
              v.placesOf { } {
                a = gave { x = set one; };
                b = gave { x = set another; };
                r1 = reader "r1";
                r2 = reader "r2";
                no = { desk, ... }: map strike struck;
                inherit other;
              }
            );
            applications =
              policy: at:
              builtins.length (builtins.filter (f: f.view.policy == policy && f.view.at == at) (v.rowsOf r));
          in
          {
            told = v.both (v.solve r);
            applied =
              map (applications "r1") [
                "p"
                "q"
              ]
              ++ map (applications "r2") [
                "p"
                "q"
              ];
          };
        orders = [
          {
            one = written;
            another = generated;
          }
          {
            one = generated;
            another = written;
          }
        ];
        once = told: {
          inherit told;
          applied = [
            1
            1
            1
            1
          ];
        };
        all = "other r1:a-2 r2:a-2";
      in
      cell
        {
          positionsDiffer = true;
          first = twice (once (twice all));
          second = twice (once (twice all));
          both = twice (once [
            "other"
            all
          ]);
        }
        {
          positionsDiffer = positionOf written != positionOf generated;
          first = map (asked [ "a" ]) orders;
          second = map (asked [ "b" ]) orders;
          both = map (asked [
            "a"
            "b"
          ]) orders;
        };
    # Two readers each name what they were given. Another revision, another argument and another closure keep
    # two values two at one constructor; one term, nested and built by each body, is one.
    test-what-tells-two-functions-in-a-set-apart =
      let
        of =
          revision: captured:
          algebra.mkIntensional identity.hashIdentity {
            inherit revision;
            members.plus = a: z: z + a.n + captured;
          } "plus";
        set = f: {
          a.b = [ f ];
          k = 1;
        };
        named =
          name:
          { x, ... }:
          [ (say "${name}:${applied (builtins.head x.a.b)}") ];
        asked =
          one: another:
          ask (
            removeAttrs (two (_: "") (set one) (set another) "one") [ "r" ]
            // {
              r1 = named "r1";
              r2 = named "r2";
            }
          );
        twoOf = [
          "r1:12 r2:12"
          "r1:11 r1:12 r2:11 r2:12"
        ];
      in
      cell
        {
          revisions = twoOf;
          arguments = twoOf;
          closures = twoOf;
          oneTerm = twice "r1:11 r2:11";
          oneTermReadings = 2;
        }
        {
          revisions = asked (of "1" 9 { n = 1; }) (of "2" 10 { n = 1; });
          arguments = asked (of "1" 0 { n = 10; }) (of "1" 0 { n = 11; });
          closures = asked (plain 10) (plain 11);
          oneTerm = asked (of "1" 9 { n = 1; }) (of "1" 9 { n = 1; });
          oneTermReadings = readings (set (of "1" 9 { n = 1; })) (set (of "1" 9 { n = 1; }));
        };
    test-overwritten-values-preserve-their-givers-and-shared-values-settle =
      let
        overwritten = n: {
          f = built "plus" { n = 1; } // {
            __functor = _: _: n;
          };
        };
        opaque = n: { f = _: n; };
        show = x: toString (x.f 0);
        readers = {
          r1 = { x, ... }: [ (say "r1:${show x}") ];
          r2 = { x, ... }: [ (say "r2:${show x}") ];
        };
        asked =
          a: b: extra:
          ask (
            {
              a = gave { x = a; };
              b = gave { x = b; };
              no = { desk, ... }: [ (strike "a") ];
              unread = gave { ignored = abort "unread supplied name"; };
            }
            // readers
            // extra
          );
        whole = opaque 11;
        relay = {
          p = { x, ... }: [ (give { y = x; }) ];
          q = { y, ... }: [ (give { x = y; }) ];
        };
        twoAnswers = [
          "r1:22 r2:22"
          "r1:11 r1:22 r2:11 r2:22"
        ];
      in
      cell
        {
          overwritten = twoAnswers;
          opaque = twoAnswers;
          shared = twice "r1:11 r2:11";
        }
        {
          overwritten = asked (overwritten 11) (overwritten 22) { };
          opaque = asked (opaque 11) (opaque 22) { };
          shared = asked whole whole relay;
        };
    # The author's obligation, and no right answer: a registry whose builders capture something else owes another
    # `revision`. Under one revision gen-algebra holds the two functions to be one, so the reader gets the
    # struck giver's 11, where the giver that holds gave 21. Under two it gets 21.
    test-a-revision-that-was-not-changed-is-taken-at-its-word =
      let
        of = revision: captured: {
          f = algebra.mkIntensional identity.hashIdentity {
            inherit revision;
            members.plus = a: z: z + a.n + captured;
          } "plus" { n = 0; };
        };
        asked = one: another: pair (x: applied x.f) one another;
      in
      cell
        {
          unchanged = [
            "11"
            "11"
          ];
          changed = [
            "11"
            "21"
          ];
        }
        {
          unchanged = asked (of "1" 10) (of "1" 20);
          changed = asked (of "1" 10) (of "2" 20);
        };
    # The digest finds what to compare and decides nothing of it: with a mint that gives every shape one digest,
    # each verdict is still that of gen-algebra's `conservativeEq`, asked member by member.
    test-gen-algebras-comparison-decides-and-no-digest =
      let
        values = import ../../lib/one-value.nix {
          inherit (algebra)
            identityOf
            isExact
            conservativeEq
            declaresSubject
            hasDeclaredSubject
            comparisonSubject
            sealedCollisionEq
            ;
          hashIdentity =
            kind: labels: valueOf:
            if kind == "supplied-value" then
              identity.hashIdentity kind labels valueOf
            else
              builtins.seq (identity.hashIdentity kind labels valueOf) "one";
        };
        kinds = import ./_fixtures/kinds.nix {
          inherit
            algebra
            identity
            T
            v
            ;
        };
        inherit (kinds) makers established;
        shown =
          make:
          let
            value = make null;
          in
          {
            inherit value;
            evidence = values.evidenceOf value;
          };
        pairs = builtins.concatMap (
          a:
          map (b: {
            one = values.proved (shown a) (shown b);
            right = established (a null) (b null);
          }) makers
        ) makers;
        count = p: builtins.length (builtins.filter p pairs);
      in
      cell
        {
          wrong = 0;
          one = true;
          two = true;
        }
        {
          wrong = count (p: p.one != p.right);
          one = count (p: p.right) > builtins.length makers / 2;
          two = count (p: !p.right) > builtins.length makers;
        };
    # To see that two registered functions are one, neither is built: this registry ends the evaluation when it is
    # asked for the function. Nor is the member of a set that no second body gives read.
    test-a-registered-function-that-nobody-calls-is-not-built =
      let
        never = algebra.mkIntensional identity.hashIdentity {
          revision = "1";
          members.end = _: { }.unread;
        } "end";
      in
      cell (twice "other took") (
        ask (
          two (_: "took") { f = never { n = 1; }; } { f = never { n = 1; }; } "one"
          // {
            alone = gave {
              y = {
                f = never { n = 1; };
                k = { }.unread;
              };
            };
            inherit other;
          }
        )
      );
    # A refusal of the interpreter is handed back, and a further call hands it on.
    test-a-refusal-is-handed-back =
      let
        r = call first (
          v.apps { declared = [ "desk" ]; } { a = { desk, ... }: [ ({ x, ... }: [ (say x) ]) ]; }
        );
      in
      cell
        {
          code = "policy-body/undeclared-name";
          settled = false;
          again = true;
        }
        {
          inherit (r) code settled;
          again = (call (v.names // { prior = r; }) [ ]).code == r.code;
        };
    # A call without `supplies` knows no views, and `prior` alone is refused.
    test-prior-is-read-only-with-supplies =
      let
        namers = removeAttrs v.names [ "supplies" ];
        plainCall = call namers (v.apps { } { inherit other; });
      in
      cell
        {
          keys = [
            "declarations"
            "firings"
          ];
          null = true;
          prior = false;
        }
        {
          keys = builtins.attrNames plainCall;
          null = (builtins.tryEval (call (namers // { prior = null; }) [ ]).firings).success;
          prior = (builtins.tryEval (call (namers // { prior = plainCall; }) [ ]).firings).success;
        };
  };
}
