# A CLOSURE'S DECLARATION HAS AN IDENTITY AND SAYS WHAT THE CLOSURE LACKED. Its registration identifier
# names the header, and nobody sees into the body, so: every name of the header is a source of the
# identity, every one the context lacked is an absence the firing rests on, and a closure that was handed
# its whole context rests on names nothing can list. The messages are on the error plane.
{
  genProgram,
  prelude,
  T,
  ...
}:
let
  cl = import ./_fixtures/closures.nix { inherit genProgram prelude T; };
  inherit (cl)
    app
    desk
    fire
    give
    grown
    idsOf
    late
    say
    single
    staged
    ;
  inherit (late) names named own;
  answer =
    m:
    let
      r = builtins.tryEval (builtins.deepSeq (own m) (own m).t);
    in
    if r.success then r.value else "refused";
  said = x: say (if x == null then "nobody" else x);
  mintsOf =
    a: map (d: d.__mint) (genProgram.groundInstances { inherit (a) door sources; } a.context a.body);
  distinct = xs: builtins.length (prelude.unique xs);

  giver = { desk, ... }: [
    (give {
      f = "gives";
      x = "v";
    })
  ];
  reader =
    {
      desk,
      x ? null,
      ...
    }:
    [ (said x) ];
  other = { desk, ... }: [ (say "other") ];

  # EACH VIEW OF A NAME A PLACE OF ITS OWN, one pass: `once` are the bodies that take no given name, and
  # each of `groups` applies its `takers` at every one of its `places`, `{ given; when; }`. A giver's head
  # is its payload, and an abnormality names the policy at every place alike.
  atom = head: {
    inherit head;
    relata = [ ];
  };
  viewNames = {
    fact = v: atom (v.payload.f or (heads v.payload));
    abnormal = { policy, ... }: atom "ab:${policy}";
  };
  heads = payload: "gives:${builtins.toJSON payload}";
  is = payload: T.term.has (heads payload);
  isNot = payload: T.term.not (is payload);
  at =
    place: when: context: closures:
    map (
      a:
      a
      // {
        inherit when;
        at = place;
      }
    ) (cl.appsOf context closures);
  told =
    atoms:
    builtins.sort builtins.lessThan (
      builtins.filter (a: builtins.match "(gives|ab):.*" a == null) atoms
    );
  read = m: {
    t = told m.trueAtoms;
    u = told m.undefinedAtoms;
  };
  views =
    once: takers: places:
    viewsOf once [ { inherit takers places; } ];
  viewsOf =
    once: groups:
    read (
      late.solve null true
        (fire viewNames (
          at "once" T.term.always desk once
          ++ builtins.concatLists (
            prelude.imap0 (
              g:
              { takers, places }:
              builtins.concatLists (
                prelude.imap0 (i: p: at "view-${toString g}-${toString i}" p.when (desk // p.given) takers) places
              )
            ) groups
          )
        )).declarations
    );
  oneName = [
    {
      given.x = "v";
      when = is { x = "v"; };
    }
    {
      given = { };
      when = isNot { x = "v"; };
    }
  ];
  gives = payload: { desk, ... }: [ (give payload) ];
  strike = target: {
    ctor = "suppress";
    inherit target;
  };

  # A door that answers `output` for the identifier `id`, whatever it is.
  answering = id: output: context: {
    body = genProgram.body {
      name = "b";
      declared = null;
      clauses = [ (cl.clause T.term.always id) ];
    };
    inherit context;
    at = "p";
    when = T.term.always;
    sources = builtins.mapAttrs (n: _: "s:${n}") context;
    door = _: {
      right = {
        inherit output;
        scope = { };
      };
    };
  };
  headed =
    reads:
    (T.refId {
      declared = {
        site = "b";
        inherit reads;
      };
    }).right;
  absentOf = id: context: map (m: m.absent or { }) (mintsOf (answering id [ (say "s") ] context));
  wholeOf = id: map (m: m.whole or false) (mintsOf (answering id [ (say "s") ] desk));
in
{
  flake.tests.closure-identity = {
    # `reader` is told `nobody` in the first pass, and the second supplies what it lacked.
    test-an-arriving-name-withdraws-what-a-closure-said-without-it = {
      expr = answer (staged named { inherit giver reader other; });
      expected = [
        "gives@p"
        "other@p"
        "v@p"
      ];
    };
    test-control-a-closure-that-lacked-nothing-stands = {
      expr = answer (staged named { inherit other; });
      expected = [ "other@p" ];
    };
    test-without-the-namer-a-later-pass-refuses-what-a-closure-lacked = {
      expr = {
        carried = answer (staged names { inherit reader; });
        onePass = answer (single names desk { inherit reader; });
        lackedNothing = answer (staged names { inherit other; });
      };
      expected = {
        carried = "refused";
        onePass = [ "nobody@p" ];
        lackedNothing = [ "other@p" ];
      };
    };

    # A closure handed its whole context rests on every name it was not given, with the namer as well.
    # `{ ... }:` binds nothing, but its identifier says `null` as `args:` does, so it is refused too.
    test-a-whole-context-closure-is-good-for-one-pass = {
      expr =
        map
          (whole: {
            onePass = answer (single named desk { inherit whole; });
            carried = answer (staged named { inherit whole other; });
          })
          [
            (args: [ (say "w") ])
            ({ ... }: [ (say "w") ])
            ({ ... }@args: [ (say "w") ])
          ];
      expected = builtins.genList (_: {
        onePass = [ "w@p" ];
        carried = "refused";
      }) 3;
    };
    test-a-suppression-by-a-closure-is-withdrawn-with-its-ground = {
      expr =
        let
          cut =
            {
              desk,
              x ? null,
              ...
            }:
            if x == null then
              [
                {
                  ctor = "suppress";
                  target = "other";
                }
              ]
            else
              [ ];
        in
        {
          before = answer (single named desk { inherit cut other; });
          after = answer (staged named { inherit cut other; });
        };
      expected = {
        before = [ "ab:other@p" ];
        after = [ "other@p" ];
      };
    };

    # ── A GIVER THAT CAN FALL ──
    # `cut` strikes the giver of `x` because `x` is there, or because it is not. Neither can hold, so each
    # view a place of its own answers undefined, for `x` and for its absence. `other` stands.
    test-a-giver-struck-by-what-takes-its-name-is-undefined = {
      expr =
        let
          once = {
            inherit other;
            vat = gives { x = "v"; };
          };
          there = { desk, x, ... }: [ (strike "vat") ];
          lacking =
            {
              desk,
              x ? null,
              ...
            }:
            if x == null then [ (strike "vat") ] else [ ];
        in
        map
          (
            cut:
            views once {
              inherit cut reader;
            } oneName
          )
          [
            there
            lacking
          ];
      expected = builtins.genList (_: {
        t = [ "other" ];
        u = [
          "nobody"
          "v"
        ];
      }) 2;
    };
    # The limit beside it: the same bodies with the name in a second context, where it is a fact.
    test-a-name-in-a-second-context-is-a-fact-though-its-giver-fell = {
      expr = answer (
        staged named {
          inherit reader;
          vat = gives { x = "v"; };
          cut = { desk, x, ... }: [ (strike "vat") ];
        }
      );
      expected = [
        "ab:vat@p"
        "v@p"
      ];
    };
    test-control-a-giver-that-stands-gives-its-name = {
      expr = {
        stands = views {
          inherit other;
          vat = gives { x = "v"; };
        } { inherit reader; } oneName;
        struck = views {
          vat = gives { x = "v"; };
          cut = { desk, ... }: [ (strike "vat") ];
        } { inherit reader; } oneName;
      };
      expected = {
        stands = {
          t = [
            "other"
            "v"
          ];
          u = [ ];
        };
        struck = {
          t = [ "nobody" ];
          u = [ ];
        };
      };
    };
    # Two names, a place for each combination. `one` takes `y` and strikes the giver of `x`: decided. `self`
    # takes `x` and strikes its giver: `x` is open, `y` is not. Each has the places of its own names alone;
    # split by a name it does not take, `one` hangs on that name, and the answer is open, never wrong.
    test-two-names-have-a-place-for-each-combination = {
      expr =
        let
          once = {
            inherit other;
            givesX = gives { x = "v"; };
            givesY = gives { y = "w"; };
          };
          both =
            {
              desk,
              x ? null,
              y ? null,
              ...
            }:
            [ (say "${if x == null then "no" else x}-${if y == null then "no" else y}") ];
          x = {
            x = "v";
          };
          y = {
            y = "w";
          };
          places = [
            {
              given = x // y;
              when = T.term.all [
                (is x)
                (is y)
              ];
            }
            {
              given = x;
              when = T.term.all [
                (is x)
                (isNot y)
              ];
            }
            {
              given = y;
              when = T.term.all [
                (isNot x)
                (is y)
              ];
            }
            {
              given = { };
              when = T.term.all [
                (isNot x)
                (isNot y)
              ];
            }
          ];
          one = { desk, y, ... }: [ (strike "givesX") ];
          self = { desk, x, ... }: [ (strike "givesX") ];
          readers = {
            inherit places;
            takers = { inherit both; };
          };
          split = payload: takers: {
            inherit takers;
            places = [
              {
                given = payload;
                when = is payload;
              }
              {
                given = { };
                when = isNot payload;
              }
            ];
          };
        in
        {
          stand = viewsOf once [ readers ];
          fell = viewsOf once [
            readers
            (split y { inherit one; })
          ];
          open = viewsOf once [
            readers
            (split x { inherit self; })
          ];
          splitTooFar = views once { inherit both one; } places;
        };
      expected = {
        stand = {
          t = [
            "other"
            "v-w"
          ];
          u = [ ];
        };
        fell = {
          t = [
            "no-w"
            "other"
          ];
          u = [ ];
        };
        # `y` is decided, so no view without it is left open
        open = {
          t = [ "other" ];
          u = [
            "no-w"
            "v-w"
          ];
        };
        splitTooFar = {
          t = [ "other" ];
          u = [
            "no-w"
            "v-w"
          ];
        };
      };
    };
    # One name with two unequal values: a head and a place for each, and the absence under `not` both.
    test-unequal-values-of-one-name-have-a-place-each = {
      expr =
        let
          once = {
            inherit other;
            first = gives { x = "v"; };
            second = gives { x = "w"; };
          };
          v.x = "v";
          w.x = "w";
          places = [
            {
              given = v;
              when = is v;
            }
            {
              given = w;
              when = is w;
            }
            {
              given = { };
              when = T.term.all [
                (isNot v)
                (isNot w)
              ];
            }
          ];
          on =
            value: target:
            { desk, x, ... }:
            if x == value then [ (strike target) ] else [ ];
          asked = takers: views once ({ inherit reader; } // takers) places;
        in
        {
          stand = asked { };
          fell = asked { cut = on "w" "first"; };
          open = asked { cut = on "w" "second"; };
          mutual = asked {
            cut = on "w" "first";
            cut2 = on "v" "second";
          };
        };
      expected = {
        # both hold, and the caller sees both
        stand = {
          t = [
            "other"
            "v"
            "w"
          ];
          u = [ ];
        };
        fell = {
          t = [
            "other"
            "w"
          ];
          u = [ ];
        };
        open = {
          t = [
            "other"
            "v"
          ];
          u = [ "w" ];
        };
        mutual = {
          t = [ "other" ];
          u = [
            "nobody"
            "v"
            "w"
          ];
        };
      };
    };

    # The place in the returned list tells two declarations apart, equal ones too.
    test-two-declarations-in-one-list-are-two-firings = {
      expr = map (l: builtins.length (idsOf [ (app desk "b" ({ desk, ... }: l)) ])) [
        [
          (say "a")
          (say "b")
        ]
        [
          (say "a")
          (say "a")
        ]
      ];
      expected = [
        2
        2
      ];
    };
    # Two closures of one body are two clauses, and what a clause's condition reads is in the identity too.
    test-the-clause-and-its-condition-are-in-the-identity = {
      expr =
        let
          a = app grown "b" other;
          fires =
            clauses: sources:
            map (m: m.minted) (
              mintsOf (
                answering "" [ (say "a") ] grown
                // {
                  body = genProgram.body {
                    name = "b";
                    declared = null;
                    inherit clauses;
                  };
                  sources = a.sources // sources;
                }
              )
            );
          onX = cl.clause (T.term.has "x") (cl.idOf "b" other);
        in
        {
          clauses = distinct (
            fires [
              onX
              (cl.clause (T.term.has "x") (cl.idOf "c" other))
            ] { }
          );
          condition = distinct (fires [ onX ] { } ++ fires [ onX ] { x = "s:elsewhere"; });
        };
      expected = {
        clauses = 2;
        condition = 2;
      };
    };
    # The list hangs on `x`: `second` stands at place 1 without it and at place 0 with it, where `first`
    # stood. So the source of `x`, or its absence, is in every identity, even where a source is stated for a
    # name the context lacks.
    test-a-list-that-changes-with-a-name-it-reads-gives-other-identities = {
      expr =
        let
          b =
            {
              desk,
              x ? null,
              ...
            }:
            (if x == null then [ (say "first") ] else [ ]) ++ [ (say "second") ];
          without = app desk "b" b;
          with' = app grown "b" b;
          stated = without // {
            inherit (with') sources;
          };
          moved = with' // {
            sources = with'.sources // {
              x = "s:elsewhere";
            };
          };
          unread = app (grown // { y = 1; }) "b" b;
        in
        {
          kinds = distinct (
            builtins.concatMap idsOf [
              [ without ]
              [ with' ]
              [ moved ]
            ]
          );
          stated = idsOf [ stated ] == idsOf [ without ];
          unread = idsOf [ unread ] == idsOf [ with' ];
        };
      expected = {
        kinds = 4;
        stated = true;
        unread = true;
      };
    };

    # A closure in the list a closure returned rests on what the outer one lacked, and takes its sources.
    test-a-nested-closure-rests-on-what-the-outer-one-lacked = {
      expr =
        let
          inner =
            {
              desk,
              x ? null,
              ...
            }:
            [ ({ desk, ... }: [ (said x) ]) ];
          whole = args: [ ({ desk, ... }: [ (say "w") ]) ];
          unsourced = app grown "inner" inner;
        in
        {
          named = answer (staged named { inherit inner; });
          unnamed = answer (staged names { inherit inner; });
          whole = answer (staged named { inherit whole; });
          unsourced = map (m: m ? minted) (
            mintsOf (unsourced // { sources = removeAttrs unsourced.sources [ "x" ]; })
          );
        };
      expected = {
        named = [ "v@p" ];
        unnamed = "refused";
        whole = "refused";
        unsourced = [ false ];
      };
    };

    test-a-name-taken-without-a-source-has-no-identity = {
      expr =
        let
          bare = names: a: map (m: m ? minted) (mintsOf (a // { sources = removeAttrs a.sources names; }));
        in
        {
          read = bare [ "x" ] (app grown "b" reader);
          unread = bare [ "x" ] (app grown "b" other);
          whole = bare [ "x" ] (app grown "b" (args: [ (say "w") ]));
        };
      expected = {
        read = [ false ];
        unread = [ true ];
        whole = [ false ];
      };
    };

    # A door may mark a row itself. Its identity stays, and the row still rests on what the header says.
    test-a-row-the-door-marked-keeps-its-identity-and-rests-on-the-header = {
      expr =
        mintsOf (
          answering (headed [
            "desk"
            "x"
          ]) [ (say "s" // { __mint.minted = "mine"; }) ] desk
        )
        ++ mintsOf (answering (headed null) [ (say "s" // { __mint.minted = "mine"; }) ] desk);
      expected = [
        {
          minted = "mine";
          absent.x = true;
        }
        {
          minted = "mine";
          whole = true;
        }
      ];
    };

    # The header is read off the identifier's own field: not out of a site, an outer identifier or a source
    # that spells it, nor off a name that needs escaping.
    test-the-header-is-read-from-its-own-field = {
      expr =
        let
          spelt = ''],"reads":["wrong"],"site":"'';
          nested =
            reads:
            (T.refId {
              nested = {
                outer = headed [ "wrong" ];
                sources = {
                  reads = "s:${builtins.hashString "sha256" "s"}";
                  ${spelt} = "s:${builtins.hashString "sha256" "s"}";
                };
                position = [
                  0
                  spelt
                ];
                inherit reads;
              };
            }).right;
          declared =
            (T.refId {
              declared = {
                site = spelt;
                reads = [ "x" ];
              };
            }).right;
          odd = [
            "a\"b"
            "c],\"site\":"
            "d\\"
            "e\nf\t"
            "gé"
          ];
        in
        {
          declared = absentOf declared desk;
          nested = absentOf (nested [ "x" ]) desk;
          nestedNone = absentOf (nested [ ]) desk ++ wholeOf (nested [ ]);
          nestedWhole = wholeOf (nested null);
          odd = map builtins.attrNames (absentOf (headed odd) { });
          # near the bound on an identifier's length, in the header and in what stands before it
          wide = map (a: builtins.length (builtins.attrNames a)) (
            absentOf (headed (builtins.genList (i: "n${toString (1000 + i)}") 900)) { }
          );
          deep =
            absentOf
              (T.refId {
                nested = {
                  outer = builtins.concatStringsSep "," (builtins.genList (_: ''"reads":null'') 350);
                  sources = { };
                  position = [ 0 ];
                  reads = [ "x" ];
                };
              }).right
              desk;
        };
      expected = {
        declared = [ { x = true; } ];
        nested = [ { x = true; } ];
        nestedNone = [
          { }
          false
        ];
        nestedWhole = [ true ];
        wide = [ 900 ];
        deep = [ { x = true; } ];
        odd = [
          [
            "a\"b"
            "c],\"site\":"
            "d\\"
            "e\nf\t"
            "gé"
          ]
        ];
      };
    };
    # An identifier a door answers for need not be `refId`'s. One that says no header reads as everything.
    test-an-identifier-that-says-no-header-reads-as-the-whole-context = {
      expr = builtins.concatMap wholeOf [
        ''{"declared":"w"}''
        ''{"declared":{"reads":["x"''
        ''{"declared":{"reads":["\x"],"site":"b"}}''
        ''{"declared":{"reads":[1],"site":"b"}}''
        ''{"nested":not JSON''
        (headed [ (builtins.concatStringsSep "" (builtins.genList (_: "n") 9000)) ])
      ];
      expected = builtins.genList (_: true) 6;
    };

    # Nothing a closure returned is opened for its identity.
    test-a-payload-that-throws-stays-unread = {
      expr =
        let
          boom = throw "closure-identity: a payload was opened";
          r =
            fire
              (
                named
                // {
                  fact = v: {
                    head = "${v.ctor}@${v.at}";
                    relata = [ ];
                  };
                }
              )
              [
                (app (desk // { y = boom; }) "b" (
                  {
                    desk,
                    y,
                    x ? null,
                    ...
                  }:
                  [
                    (say boom)
                    {
                      ctor = "member";
                      kind = "k";
                      payload = boom;
                    }
                  ]
                ))
              ];
        in
        {
          firings = builtins.length (builtins.attrNames r.firings);
          holds = answer (late.solve null true r.declarations);
        };
      expected = {
        firings = 2;
        holds = [
          "deliver@p"
          "member@p"
        ];
      };
    };
  };
}
