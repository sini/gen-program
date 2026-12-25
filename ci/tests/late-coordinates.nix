# A LATER COORDINATE WITHDRAWS WHAT ITS ABSENCE GAVE (`instanceDeclarations`' `suppliedFact` namer):
# solving pass by pass over a growing context answers as one pass over the final context does.
# The messages of the refusals below are on the error plane, `ci/tests-error.nix`.
{ genProgram, T, ... }:
let
  lc = import ./_fixtures/late-coordinates.nix { inherit genProgram T; };
  inherit (lc)
    app
    body
    both
    c1
    c2
    mem
    named
    no
    pin
    t
    ;
  agreed = answer: {
    staged = answer;
    single = answer;
  };
  holds = atoms: {
    t = atoms;
    u = [ ];
  };
  # The answer, or `refused` where the pass is.
  answer =
    m:
    let
      r = builtins.tryEval (builtins.deepSeq (lc.own m) (lc.own m));
    in
    if r.success then r.value else "refused";
  refuses =
    names: apps:
    !(builtins.tryEval (
      builtins.deepSeq (genProgram.instanceDeclarations names apps).declarations true
    )).success;
in
{
  flake.tests.late-coordinates = {
    test-an-arriving-coordinate-withdraws-the-conclusion = {
      expr = both [ c1 c2 ] [ pin ];
      expected = agreed (holds [ ]);
    };
    test-control-a-coordinate-that-never-arrives-withdraws-nothing = {
      expr = both [ c1 c1 ] [ pin ];
      expected = agreed (holds [ "f@p" ]);
    };
    # Only the rule that rested on the absence is withdrawn: the fact keeps its other ground.
    test-a-fact-keeps-a-ground-that-did-not-rest-on-the-absence = {
      expr =
        both
          [ c1 c2 ]
          [
            (body "pin" [
              (mem "f" (
                t.any [
                  (t.has "x")
                  (no "y")
                ]
              ))
            ])
          ];
      expected = agreed (holds [ "f@p" ]);
    };
    test-a-withdrawn-suppression-returns-its-target = {
      expr =
        both
          [ c1 c2 ]
          [
            (body "base" [ (mem "f" (t.has "x")) ])
            (body "cut" [ (lc.sup "base" (no "y")) ])
          ];
      expected = agreed (holds [ "f@p" ]);
    };
    test-an-absence-read-through-an-equality-is-withdrawn = {
      expr =
        both
          [
            c1
            (c1 // { y = 7; })
          ]
          [
            (body "pin" [ (mem "f" (t.not (t.eq [ "y" ] 7))) ])
          ];
      expected = agreed (holds [ ]);
    };
    test-an-absence-read-by-an-iteration-is-withdrawn = {
      expr =
        both
          [ c1 c2 ]
          [
            (body "reel" [
              (genProgram.forEach {
                over = t.ifThenElse (t.has "y") (t.lit { }) (t.lit { k = "f"; });
                emit = [
                  {
                    ctor = "member";
                    kind = "k";
                    payload.f = t.readCtx "item" [ ];
                  }
                ];
              })
            ])
          ];
      expected = agreed (holds [ ]);
    };
    # The last pass applies only `other`, which never reads `y`; its context supplies it.
    test-an-arrival-no-body-reads-is-still-stated = {
      expr =
        let
          first = lc.fire named c1 [ pin ];
          last = lc.solve (lc.solve null false first) true (first ++ lc.fire named c2 [ lc.other ]);
        in
        {
          staged = lc.own last;
          single = lc.own (lc.single named [ c2 ] [ pin lc.other ]);
        };
      expected = agreed (holds [ "g@p" ]);
    };
    test-random-programs-answer-as-one-pass-does = {
      expr = builtins.filter (
        seed:
        let
          p = lc.randomProgram seed;
          r = both p.ctxs p.bodies;
        in
        r.staged != r.single
      ) (builtins.genList (i: i) 300);
      expected = [ ];
    };

    # ── WITHOUT THE NAMER: GOOD FOR ONE PASS ──
    test-an-unnamed-absence-answers-a-single-pass = {
      expr = {
        absent = answer (lc.single lc.names [ c1 ] [ pin ]);
        supplied = answer (lc.single lc.names [ c2 ] [ pin ]);
      };
      expected = {
        absent = holds [ "f@p" ];
        supplied = holds [ ];
      };
    };
    test-an-unnamed-absence-is-refused-at-a-further-pass = {
      expr = {
        arrives = answer (
          lc.staged lc.names
            [
              c1
              c2
            ]
            [ pin ]
        );
        neverArrives = answer (
          lc.staged lc.names
            [
              c1
              c1
            ]
            [ pin ]
        );
        suppression = answer (
          lc.staged lc.names
            [
              c1
              c2
            ]
            [
              (body "base" [ (mem "f" (t.has "x")) ])
              (body "cut" [ (lc.sup "base" (no "y")) ])
            ]
        );
      };
      expected = {
        arrives = "refused";
        neverArrives = "refused";
        suppression = "refused";
      };
    };
    # With `x` supplied at both passes and `y` at none: what rests on `y` is refused at the second,
    # what another support decides is served, and the answer is one pass's.
    test-only-a-firing-that-rests-on-the-absence-is-refused = {
      expr =
        let
          payload = when: f: [
            {
              ctor = "member";
              kind = "k";
              inherit when;
              payload = {
                inherit f;
              };
            }
          ];
          on = when: payload when (t.lit "f");
          has = t.has;
          again =
            clauses:
            let
              bodies = [ (body "pin" clauses) ];
              ctxs = [
                c1
                c1
              ];
              r = answer (lc.staged lc.names ctxs bodies);
            in
            if r == "refused" then r else r == answer (lc.single lc.names ctxs bodies);
        in
        builtins.mapAttrs (_: again) {
          servedBefore = on (
            t.any [
              (has "x")
              (no "y")
            ]
          );
          servedAfter = on (
            t.any [
              (no "y")
              (has "x")
            ]
          );
          servedNested = on (
            t.any [
              (t.all [
                (has "x")
                (no "y")
              ])
              (t.not (t.not (has "x")))
            ]
          );
          servedFailedAll = on (
            t.not (
              t.all [
                (has "y")
                (t.not (has "x"))
              ]
            )
          );
          servedUntaken = payload (has "x") (
            t.ifThenElse (has "x") (t.lit "f") (t.ifThenElse (has "y") (t.lit "f") (t.lit "g"))
          );
          restsAlone = on (no "y");
          restsInAll = on (
            t.all [
              (has "x")
              (no "y")
            ]
          );
          restsInFailedAny = on (
            t.not (
              t.any [
                (has "y")
                (has "z")
              ]
            )
          );
          restsInCondition = payload (has "x") (t.ifThenElse (has "y") (t.lit "g") (t.lit "f"));
          restsInAFallback = payload (has "x") (
            t.default "x" [ "p" ] (t.ifThenElse (has "y") (t.lit "g") (t.lit "f"))
          );
          restsBeforeAnEq = on (
            t.any [
              (no "y")
              (t.eq [ "x" ] 1)
            ]
          );
          restsOnTwoHalves = on (
            t.any [
              (has "y")
              (no "y")
            ]
          );
        };
      expected = {
        servedBefore = true;
        servedAfter = true;
        servedNested = true;
        servedFailedAll = true;
        servedUntaken = true;
        restsAlone = "refused";
        restsInAll = "refused";
        restsInFailedAny = "refused";
        restsInCondition = "refused";
        restsInAFallback = "refused";
        restsBeforeAnEq = "refused";
        restsOnTwoHalves = "refused";
      };
    };
    # A firing the last pass is the first to make has seen the final context.
    test-an-unnamed-absence-first-fired-at-the-last-pass-is-answered = {
      expr =
        let
          first = lc.fire lc.names c1 [ lc.other ];
        in
        answer (lc.solve (lc.solve null false first) true (first ++ lc.fire lc.names c1 [ pin ]));
      expected = holds [
        "f@p"
        "g@p"
      ];
    };
    # The same rule stated by a declaration that rests on nothing holds whatever arrives.
    test-a-rule-stated-twice-is-refused-only-where-every-statement-rests = {
      expr =
        let
          marked = lc.fire lc.names c1 [ pin ];
          plain = map (d: removeAttrs d [ "__unnamedAbsence" ]) marked;
          pass = ds: answer (lc.solve (lc.solve null false ds) true ds);
        in
        {
          both = pass (marked ++ plain);
          marked = pass marked;
        };
      expected = {
        both = holds [ "f@p" ];
        marked = "refused";
      };
    };
    # What the mark cannot see: a declaration rebuilt by hand, and earlier declarations handed to a
    # pass that states it is the first. Each keeps the conclusion one pass over the final context
    # withdraws.
    test-exception-a-lost-mark-is-not-refused = {
      expr =
        let
          first = lc.fire lc.names c1 [ pin ];
          last = lc.fire lc.names c2 [ pin ];
          rebuilt = map (d: { inherit (d) head relata when; }) first;
        in
        {
          rebuilt = answer (lc.solve (lc.solve null false rebuilt) true (rebuilt ++ last));
          noPrior = answer (lc.solve null true (first ++ last));
          onePass = answer (lc.single lc.names [ c2 ] [ pin ]);
        };
      expected = {
        rebuilt = holds [ "f@p" ];
        noPrior = holds [ "f@p" ];
        onePass = holds [ ];
      };
    };
    # A head built from the firing's identity, over a condition that rests on no absence: the identity
    # records `y` as absent, so its arrival makes a second fact. The namer, or a source stated for `y`
    # from the first pass on, leaves one.
    test-exception-a-fact-named-by-its-firing-is-stated-twice = {
      expr =
        let
          byFiring =
            names:
            names
            // {
              fact = v: {
                head = v.firing;
                relata = [ ];
              };
            };
          either = body "either" [
            (mem "f" (
              t.any [
                (t.has "x")
                (t.has "y")
              ]
            ))
          ];
          present = context: builtins.intersectAttrs context lc.sources;
          count =
            names: sourcesAt:
            let
              fire =
                context:
                (genProgram.instanceDeclarations (byFiring names) [
                  (app context either // { sources = sourcesAt context; })
                ]).declarations;
              first = fire c1;
              last = first ++ fire c2;
            in
            builtins.length (answer (lc.solve (lc.solve null false first) true last)).t;
        in
        {
          unnamed = count lc.names present;
          named = count named present;
          sourceFromTheStart = count lc.names (_: lc.sources);
        };
      expected = {
        unnamed = 2;
        named = 1;
        sourceFromTheStart = 1;
      };
    };
    # The namer is owed at every pass: a pass without it states no arrival.
    test-exception-a-namer-dropped-at-a-later-pass-withdraws-nothing = {
      expr =
        let
          first = lc.fire named c1 [ pin ];
          final =
            names: answer (lc.solve (lc.solve null false first) true (first ++ lc.fire names c2 [ pin ]));
        in
        {
          dropped = final lc.names;
          kept = final named;
        };
      expected = {
        dropped = holds [ "f@p" ];
        kept = holds [ ];
      };
    };
    test-random-programs-without-the-namer-are-right-or-refused = {
      expr = builtins.filter (
        seed:
        let
          p = lc.randomProgram seed;
          r = answer (lc.staged lc.names p.ctxs p.bodies);
        in
        r != "refused" && r != answer (lc.single lc.names p.ctxs p.bodies)
      ) (builtins.genList (i: i) 300);
      expected = [ ];
    };

    # A body that only asks for presence rests on no absence: it is served without the namer.
    test-a-condition-that-asks-only-for-presence-needs-no-namer = {
      expr =
        map
          (
            names:
            lc.own (
              lc.single names
                [ c1 ]
                [
                  (body "either" [
                    (mem "f" (
                      t.any [
                        (t.has "x")
                        (t.has "y")
                      ]
                    ))
                  ])
                ]
            )
          )
          [
            lc.names
            named
          ];
      expected = [
        (holds [ "f@p" ])
        (holds [ "f@p" ])
      ];
    };
    test-a-firing-carries-what-it-read-and-did-not-find = {
      expr = map (f: f.__mint.absent or null) (
        genProgram.groundInstances { inherit (lc) sources; } c1 (
          body "marks" [
            (mem "none" (t.has "x"))
            (mem "asked" (
              t.any [
                (t.has "x")
                (t.has "y")
              ]
            ))
            (mem "rests" (no "y"))
          ]
        )
      );
      expected = [
        null
        { y = false; }
        { y = true; }
      ];
    };
    test-every-ambiguous-coordinate-is-refused = {
      expr = {
        namedAsAConclusion = refuses (
          named
          // {
            suppliedFact = _: {
              head = "f@p";
              relata = [ ];
            };
          }
        ) [ (app c1 pin) ];
        namedAsAnAbnormality = refuses (
          named
          // {
            suppliedFact = _: {
              head = "ab:pin@p";
              relata = [ ];
            };
          }
        ) [ (app c1 pin) ];
        twoCoordinatesOneName =
          refuses
            (
              named
              // {
                suppliedFact =
                  { name, ... }:
                  {
                    head = "ctx:${name}";
                    relata = [ ];
                  };
              }
            )
            [
              (lc.appAt "p" c1 pin)
              (lc.appAt "q" c1 pin)
            ];
        tornContext = refuses named [
          (app c1 pin)
          (app c2 lc.other)
        ];
        control = refuses named [
          (app c1 pin)
          (app c1 lc.other)
        ];
      };
      expected = {
        namedAsAConclusion = true;
        namedAsAnAbnormality = true;
        twoCoordinatesOneName = true;
        tornContext = true;
        control = false;
      };
    };
  };
}
