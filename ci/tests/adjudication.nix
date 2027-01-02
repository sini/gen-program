# ORACLE O6 — THE RULED CRITERION'S DISPOSITION IS A REQUIRED FIELD, NEVER A SILENCE.
#
# ADR-0020 makes stable-model existence the refusal oracle. Before this library nothing evaluated
# it, so every solved program was un-adjudicated by the criterion that governs it and silence read
# as admission. What the spec fixes REGARDLESS of which arm the fork took is the FIELD and its
# REQUIREDNESS; what the ruling then settled is that the criterion is BUILT and runs under a
# derived budget, past which the field carries NOT-EVALUATED.
#
# ★★★ THE ORACLE IS REWRITTEN FROM THE OBVIOUS ONE, AND THE ORIGINAL COULD NOT BE RUN. Its control
# was "a program that DOES have a stable model carries no such statement" — which requires DECIDING
# stable-model existence, the very NP-complete question whose absence the oracle existed to report.
# An oracle whose control needs the unbuilt instrument measures nothing.
#
# ★★ SO THE CONTROLS DISCRIMINATE THE CHANNEL, NOT THE PROGRAM, ON THREE AXES:
#   (i)   INDEPENDENCE — the field is present on a result whose `provenance` is EMPTY and on one
#         whose `provenance` is POPULATED, proving it is not `provenance` under another name.
#   (ii)  REQUIREDNESS — the field carries no default, so a construction that omits it does not
#         apply. The constructor is a door that publishes its
#         contract as data, so what a CELL reads is that contract, through the functor-aware
#         `prelude.functionArgs`; the door's refusal of an omitted field is caught and named
#         (`ci/tests-error.nix`). The mutant beside it is a constructor with the field DEFAULTED,
#         which reads `true` in the same call: without it the cell would pass against any reading
#         at all.
#   (iii) NOT A SIDE CHANNEL — the statement survives being carried across an evaluation boundary
#         AS DATA. Its mutant is the same result with the statement moved to `builtins.trace`,
#         which is exactly the shape a consumer can drop: a printed warning goes to stderr, which
#         the evaluation cache swallows after the first run.
{
  genProgram,
  prelude,
  scope,
  ...
}:
let
  fixtures = import ./_fixtures/workload.nix { };

  modelOf =
    declarations:
    genProgram.model {
      prior = null;
      program = genProgram.program [ ] declarations;
      # These cells are about the un-interpreted case; the interpreted boundary is
      # ci/tests/carry.nix, where the interpretation is the subject rather than a constant.
      interpretation = [ ];
      complete = true;
    };

  # A TOTAL well-founded model: nothing contested.
  total = modelOf fixtures.growingInclude;

  # A PARTIAL model whose program HAS stable models — Van Gelder, Ross & Schlipf 1991's `P1`,
  # whose two stable models are `{a}` and `{b}`.
  hasStable = modelOf [
    {
      head = "a";
      neg = [ "b" ];
      relata = [ ];
    }
    {
      head = "b";
      neg = [ "a" ];
      relata = [ ];
    }
  ];

  # A PARTIAL model whose program has NO stable model — the same paper's `P2`, `p :- not p`, of
  # which it says in as many words: "Hence P2 has no stable model."
  noStable = modelOf [
    {
      head = "p";
      neg = [ "p" ];
      relata = [ ];
    }
  ];

  # The exhaustiveness ladder's subjects: k independent `p :- not p`, each contributing exactly
  # one contested atom and none of them stable, so the walk runs to the end of a space of size
  # `2^k` and `candidatesTested` witnesses that it did.
  exhaustive =
    k:
    (modelOf (
      prelude.genList (i: {
        head = "e${toString i}";
        neg = [ "e${toString i}" ];
        relata = [ ];
      }) k
    )).adjudication;

  # PAST THE BUDGET: one negated contested atom more than the derived figure admits. The count is
  # read FROM the library, so this fixture tracks a re-derivation instead of going stale beside it.
  overBudget = modelOf (
    prelude.genList (i: {
      head = "q${toString i}";
      neg = [ "q${toString i}" ];
      relata = [ ];
    }) (genProgram.stableModelBudget.negatedContested + 1)
  );

  # ── NEGATED-CONTESTED GUESSING FIXTURES ──
  # More contested atoms than `budget.negatedContested` (19 > 16), only 2 negated: must adjudicate
  # (`admitted`, 2 candidates) rather than `not-evaluated`, while keeping `contested = 19`.
  manyContestedFewNegated = modelOf (
    [
      {
        head = "a";
        neg = [ "b" ];
        relata = [ ];
      }
      {
        head = "b";
        neg = [ "a" ];
        relata = [ ];
      }
    ]
    ++ prelude.genList (i: {
      head = "f${toString i}";
      pos = [ (if i == 0 then "a" else "f${toString (i - 1)}") ];
      relata = [ ];
    }) 17
  );

  # Odd 3-cycle + 16 unnegated positive followers: 19 contested, 3 negated -> refused in 2^3 = 8
  # candidates (never `not-evaluated` and never `admitted`).
  oddCycleManyFollowers = modelOf (
    [
      {
        head = "p0";
        neg = [ "p1" ];
        relata = [ ];
      }
      {
        head = "p1";
        neg = [ "p2" ];
        relata = [ ];
      }
      {
        head = "p2";
        neg = [ "p0" ];
        relata = [ ];
      }
    ]
    ++ prelude.genList (i: {
      head = "g${toString i}";
      pos = [ (if i == 0 then "p0" else "g${toString (i - 1)}") ];
      relata = [ ];
    }) 16
  );

  # Stable model exists ONLY through an atom (`x`) that is contested and NEVER negated:
  # `x :- a` feeds `w :- x`, and `p :- not p, not w` rules out `{b}` so `{a, x, w}` is unique.
  onlyViaUnnegatedContested = modelOf [
    {
      head = "a";
      neg = [ "b" ];
      relata = [ ];
    }
    {
      head = "b";
      neg = [ "a" ];
      relata = [ ];
    }
    {
      head = "x";
      pos = [ "a" ];
      relata = [ ];
    }
    {
      head = "w";
      pos = [ "x" ];
      relata = [ ];
    }
    {
      head = "p";
      neg = [
        "p"
        "w"
      ];
      relata = [ ];
    }
  ];

  # Unnegated contested atoms `x` and `y` positively trigger self-denials on BOTH branches -> no
  # stable model (`refused`).
  unnegatedContestedKillsBoth = modelOf [
    {
      head = "a";
      neg = [ "b" ];
      relata = [ ];
    }
    {
      head = "b";
      neg = [ "a" ];
      relata = [ ];
    }
    {
      head = "x";
      pos = [ "a" ];
      relata = [ ];
    }
    {
      head = "y";
      pos = [ "b" ];
      relata = [ ];
    }
    {
      head = "p";
      pos = [ "x" ];
      neg = [ "p" ];
      relata = [ ];
    }
    {
      head = "q";
      pos = [ "y" ];
      neg = [ "q" ];
      relata = [ ];
    }
  ];

  # Atom `x` contested in component 1 (`a`/`b` -> `x`) and NEGATED in component 2 (`p :- not p, not x`):
  # must still be guessed (admitting `{a, x}`); blocking both `x` and `y` refuses.
  crossComponentNegatedAdmitted = modelOf [
    {
      head = "a";
      neg = [ "b" ];
      relata = [ ];
    }
    {
      head = "b";
      neg = [ "a" ];
      relata = [ ];
    }
    {
      head = "x";
      pos = [ "a" ];
      relata = [ ];
    }
    {
      head = "p";
      neg = [
        "p"
        "x"
      ];
      relata = [ ];
    }
  ];

  crossComponentNegatedRefused = modelOf [
    {
      head = "a";
      neg = [ "b" ];
      relata = [ ];
    }
    {
      head = "b";
      neg = [ "a" ];
      relata = [ ];
    }
    {
      head = "x";
      pos = [ "a" ];
      relata = [ ];
    }
    {
      head = "y";
      pos = [ "b" ];
      relata = [ ];
    }
    {
      head = "p";
      neg = [
        "p"
        "x"
      ];
      relata = [ ];
    }
    {
      head = "q";
      neg = [
        "q"
        "y"
      ];
      relata = [ ];
    }
  ];

  # Carried undefined atom that is never negated (`guesses = 0`, `contested = 2`) vs negated in P.
  carriedUnnegated = genProgram.model {
    prior = null;
    program =
      genProgram.program
        [ ]
        [
          {
            head = "z";
            pos = [ "c" ];
            relata = [ ];
          }
        ];
    interpretation = [
      {
        atom = "c";
        verdict = "undefined";
      }
    ];
    complete = true;
  };
  carriedNegated = genProgram.model {
    prior = null;
    program =
      genProgram.program
        [ ]
        [
          {
            head = "a";
            neg = [ "c" ];
            relata = [ ];
          }
        ];
    interpretation = [
      {
        atom = "c";
        verdict = "undefined";
      }
    ];
    complete = true;
  };

  # ── AXIS (i): the two `provenance` states, from the engine's own verified figure ──
  chainOf =
    n:
    prelude.genList (i: {
      head = "c${toString i}";
      pos = [ "c${toString (i + 1)}" ];
      relata = [ ];
    }) n
    ++ [
      {
        head = "c${toString n}";
        relata = [ ];
      }
    ];
  provenancePopulated = modelOf (chainOf (scope.verifiedDepth.depth + 1));
  provenanceEmpty = modelOf (chainOf 32);

  # ── AXIS (ii): the mutant constructor, with the field DEFAULTED ──
  mutantConstructor =
    {
      solved,
      adjudication ? null,
      complete,
    }:
    {
      inherit
        solved
        adjudication
        complete
        ;
    };

  # ── AXIS (iii): the data boundary, and the side channel beside it ──
  crossBoundary = v: builtins.fromJSON (builtins.toJSON v);
  # The result's DATA, which is what crosses a boundary at all. `verdict` and `resolve` are
  # functions and no function crosses one — that is a property of the boundary and not of this
  # field, so both arms below are taken over the same projection and the comparison is about the
  # CHANNEL rather than about what `toJSON` happens to accept.
  dataOf =
    m:
    removeAttrs m [
      "verdict"
      "resolve"
    ];
  # The statement moved OFF the value and onto a channel a consumer can drop: a printed emission
  # goes to stderr, which the evaluation cache swallows after the first run.
  sideChannelled = builtins.trace total.adjudication.reason (
    removeAttrs (dataOf total) [
      "adjudication"
    ]
  );
in
{
  flake.tests.adjudication = {
    # ── THE FIELD IS ON EVERY RESULT, AND SAYS WHAT IT IS ABOUT ──
    test-every-result-carries-the-adjudication-field = {
      expr = map (m: m ? adjudication) [
        total
        hasStable
        noStable
        overBudget
        provenancePopulated
        provenanceEmpty
      ];
      expected = [
        true
        true
        true
        true
        true
        true
      ];
    };

    test-the-field-names-adr-0020s-criterion-on-every-result = {
      expr = prelude.unique (
        map (m: m.adjudication.criterion) [
          total
          hasStable
          noStable
          overBudget
        ]
      );
      expected = [ genProgram.stableModelCriterion ];
    };

    # Every outcome is a member of the closed vocabulary. A widened outcome fails here rather than
    # passing silently.
    test-every-outcome-is-a-member-of-the-published-vocabulary = {
      expr = prelude.all (m: prelude.elem m.adjudication.outcome genProgram.adjudicationOutcomes) [
        total
        hasStable
        noStable
        overBudget
      ];
      expected = true;
    };

    # ── THE BOUNDED ARM, AS RULED ──
    # A TOTAL well-founded model IS the unique stable model, so coherence is certified by the
    # value path and no search runs. Van Gelder, Ross & Schlipf 1991, Corollary 5.6.
    test-a-total-model-is-admitted-by-the-short-circuit-without-searching = {
      expr = {
        inherit (total.adjudication) outcome searched contested;
      };
      expected = {
        outcome = "admitted";
        searched = false;
        contested = 0;
      };
    };

    test-the-short-circuit-cites-the-result-it-rests-on = {
      expr = total.adjudication.ground;
      expected = "Van Gelder, Ross & Schlipf 1991, Corollary 5.6";
    };

    # A PARTIAL model does NOT short-circuit: the converse of Corollary 5.6 is not available, so
    # the search genuinely runs. This is the arm that would vanish if the short-circuit were
    # written as "partial ⇒ refuse".
    test-a-partial-model-with-a-stable-model-is-admitted-by-searching = {
      expr = {
        inherit (hasStable.adjudication) outcome searched contested;
      };
      expected = {
        outcome = "admitted";
        searched = true;
        contested = 2;
      };
    };

    # ★ THE REFUSAL, WHICH IS THE WHOLE POINT OF BUILDING THE ORACLE. Corollary 5.7 bounds every
    # stable model to the searched candidate space, so an exhausted walk is a DECISION and not a
    # sample.
    test-a-program-with-no-stable-model-is-refused-by-the-criterion = {
      expr = {
        inherit (noStable.adjudication) outcome searched;
      };
      expected = {
        outcome = "refused";
        searched = true;
      };
    };

    # ★★★ EXHAUSTIVENESS — THE PROPERTY THAT LICENSES `refused`, AND IT HAD NO CELL AT ALL.
    # The cell above asserts that a program with no stable model comes back `refused`. That is a
    # claim about the OUTCOME and it says nothing about how the walk reached it — and "no
    # candidate was stable" only means "no stable model exists" if EVERY candidate in the space
    # Corollary 5.7 bounds was actually tested. Without this, a construction that searched half
    # the space would return the identical outcome on every fixture in this suite and the whole
    # run would stay green: measured, a seeded halving of the candidate range passes 112/112.
    #
    # ★★ THE SUBJECT MUST BE A **REFUSED** PROGRAM, AND THAT IS NOT THE OBVIOUS CHOICE.
    # An ADMITTED program SHORT-CIRCUITS at the first stable candidate, so its `candidatesTested`
    # is a property of where that candidate happens to sit and is normally far below the size of
    # the space — measured, the two-cycle `a :- not b` / `b :- not a` stops at 2 of its 4. Only
    # the refused walk runs to the end, so only the refused walk can witness exhaustiveness.
    #
    # A LADDER RATHER THAN ONE READING, because a single number can be a coincidence: four
    # programs of k independent `p :- not p`, each contributing exactly one contested atom, so
    # `candidatesTested` must be `2^contested` at every rung and the RELATION is what is asserted.
    test-a-refused-walk-tests-every-candidate-in-the-bounded-space = {
      expr =
        map
          (k: {
            inherit (exhaustive k) contested candidatesTested;
          })
          [
            1
            2
            3
            4
          ];
      expected = [
        {
          contested = 1;
          candidatesTested = 2;
        }
        {
          contested = 2;
          candidatesTested = 4;
        }
        {
          contested = 3;
          candidatesTested = 8;
        }
        {
          contested = 4;
          candidatesTested = 16;
        }
      ];
    };

    # Every rung really is the refused path — otherwise the ladder above would be measuring
    # short-circuits that happened to land on the last candidate.
    test-control-every-rung-of-that-ladder-is-a-refused-search = {
      expr =
        map
          (k: {
            inherit (exhaustive k) outcome searched;
          })
          [
            1
            2
            3
            4
          ];
      expected =
        map
          (_: {
            outcome = "refused";
            searched = true;
          })
          [
            1
            2
            3
            4
          ];
    };

    # ★ AND THE CONTROL THAT KEEPS THE LADDER FROM BEING TRIVIALLY TRUE: an ADMITTED program
    # tests STRICTLY FEWER than the space holds. Without this, `candidatesTested == 2^contested`
    # would be equally satisfied by a construction that never short-circuits at all — which is a
    # different library, and a slower one.
    test-control-an-admitted-search-stops-short-of-the-whole-space = {
      expr = {
        contested = hasStable.adjudication.contested;
        tested = hasStable.adjudication.candidatesTested;
        stoppedShort = hasStable.adjudication.candidatesTested < 4;
      };
      expected = {
        contested = 2;
        tested = 2;
        stoppedShort = true;
      };
    };

    # PAST THE BUDGET the field carries NOT-EVALUATED — a named outcome. It states an ABSENCE of
    # adjudication and is never an admission.
    test-past-the-budget-the-field-carries-not-evaluated = {
      expr = {
        inherit (overBudget.adjudication) outcome searched;
        overBudget = overBudget.adjudication.contested > genProgram.stableModelBudget.negatedContested;
      };
      expected = {
        outcome = "not-evaluated";
        searched = false;
        overBudget = true;
      };
    };

    # The budget is never a bare number: it carries the derivation that produced it, the fixture
    # families that derivation reads, and the environment terms it holds under.
    test-the-budget-carries-its-derivation-and-terms = {
      expr = prelude.sort (a: b: a < b) (prelude.attrNames genProgram.stableModelBudget);
      expected = [
        "derivation"
        "environment"
        "fixtures"
        "negatedContested"
        "reDerivationOwedOn"
      ];
    };

    # ── AXIS (i): INDEPENDENCE FROM `provenance` ──
    test-control-the-field-is-present-on-both-provenance-states = {
      expr = {
        populated = provenancePopulated.provenance != [ ] && provenancePopulated ? adjudication;
        empty = provenanceEmpty.provenance == [ ] && provenanceEmpty ? adjudication;
      };
      expected = {
        populated = true;
        empty = true;
      };
    };

    # And it does not TRACK `provenance`: the two results above differ in their stamp and agree in
    # their adjudication, which is what "two fields, two disciplines" means when it is measured.
    test-control-the-two-provenance-states-carry-the-same-adjudication = {
      expr = provenancePopulated.adjudication == provenanceEmpty.adjudication;
      expected = true;
    };

    # ── AXIS (ii): REQUIREDNESS ──
    test-the-adjudication-formal-carries-no-default = {
      expr = (prelude.functionArgs genProgram.mkModel).adjudication;
      expected = false;
    };

    test-control-a-constructor-with-the-field-defaulted-reads-otherwise = {
      expr = (builtins.functionArgs mutantConstructor).adjudication;
      expected = true;
    };

    # Every formal of the real constructor is required, so there is no field of the result record
    # a construction can silently omit.
    test-control-no-formal-of-the-constructor-carries-a-default = {
      expr = prelude.functionArgs genProgram.mkModel;
      expected = {
        adjudication = false;
        complete = false;
        program = false;
        solved = false;
      };
    };

    # ── AXIS (iii): NOT A SIDE CHANNEL ──
    test-the-statement-survives-an-evaluation-boundary-as-data = {
      expr = crossBoundary total.adjudication == total.adjudication;
      expected = true;
    };

    test-control-a-statement-moved-to-a-trace-does-not-survive-that-boundary = {
      expr = (crossBoundary sideChannelled) ? adjudication;
      expected = false;
    };

    # The two arms differ in the CHANNEL and not in the value: the side-channelled mutant carries
    # the same reason text, and it is gone from the data all the same.
    test-control-the-same-projection-with-the-field-left-on-it-does-survive = {
      expr = (crossBoundary (dataOf total)) ? adjudication;
      expected = true;
    };

    # ── NEGATED-CONTESTED GUESSING: WRONG PROGRAMS & BUDGET BOUNDARY ──
    test-many-contested-with-few-negated-adjudicates-and-keeps-contested-count = {
      expr = {
        inherit (manyContestedFewNegated.adjudication)
          outcome
          contested
          searched
          candidatesTested
          ;
      };
      expected = {
        outcome = "admitted";
        contested = 19;
        searched = true;
        candidatesTested = 2;
      };
    };

    test-odd-cycle-with-many-followers-is-refused-in-two-to-the-negated-count = {
      expr = {
        inherit (oddCycleManyFollowers.adjudication)
          outcome
          contested
          searched
          candidatesTested
          ;
      };
      expected = {
        outcome = "refused";
        contested = 19;
        searched = true;
        candidatesTested = 8;
      };
    };

    test-stable-model-only-through-contested-never-negated-atom-is-admitted = {
      expr = {
        inherit (onlyViaUnnegatedContested.adjudication) outcome contested searched;
      };
      expected = {
        outcome = "admitted";
        contested = 5;
        searched = true;
      };
    };

    test-unnegated-contested-atoms-blocking-all-branches-are-refused = {
      expr = {
        inherit (unnegatedContestedKillsBoth.adjudication) outcome contested searched;
      };
      expected = {
        outcome = "refused";
        contested = 6;
        searched = true;
      };
    };

    test-atom-contested-in-one-component-and-negated-in-another-is-guessed = {
      expr = {
        admitted = crossComponentNegatedAdmitted.adjudication.outcome;
        refused = crossComponentNegatedRefused.adjudication.outcome;
      };
      expected = {
        admitted = "admitted";
        refused = "refused";
      };
    };

    test-carried-undefined-atoms-negated-or-not-adjudicate-soundly = {
      expr = {
        unnegated = {
          inherit (carriedUnnegated.adjudication)
            outcome
            contested
            searched
            candidatesTested
            ;
        };
        negated = {
          inherit (carriedNegated.adjudication) outcome contested searched;
        };
      };
      expected = {
        unnegated = {
          outcome = "admitted";
          contested = 2;
          searched = true;
          candidatesTested = 1;
        };
        negated = {
          outcome = "admitted";
          contested = 2;
          searched = true;
        };
      };
    };

    # Public `adjudicate` door handed an incomplete (`complete = false`) or mismatched model whose
    # `trueAtoms` omits derived negated atoms must refuse a program with no stable model where it
    # searches (note: with `undefinedAtoms` empty and an atom carried true, e.g. `z :- not x.
    # r :- not r. r :- z.` solved without and adjudicated with `x`, it reads admitted).
    test-adjudicate-door-refuses-no-stable-model-on-incomplete-or-mismatched-model =
      let
        progIncomplete =
          genProgram.program
            [ ]
            [
              {
                head = "x";
                neg = [ "y" ];
                relata = [ ];
              }
              {
                head = "z";
                neg = [ "x" ];
                relata = [ ];
              }
              {
                head = "r";
                neg = [ "r" ];
                relata = [ ];
              }
              {
                head = "r";
                pos = [ "z" ];
                relata = [ ];
              }
            ];
        incompleteModel = genProgram.model {
          program = progIncomplete;
          interpretation = [ ];
          complete = false;
          prior = null;
        };
        progMismatched =
          genProgram.program
            [ ]
            [
              {
                head = "z";
                neg = [ "x" ];
                relata = [ ];
              }
              {
                head = "r";
                neg = [ "r" ];
                relata = [ ];
              }
              {
                head = "r";
                pos = [ "z" ];
                relata = [ ];
              }
            ];
      in
      {
        expr = {
          incompleteTrue = incompleteModel.trueAtoms;
          incompleteOutcome =
            (genProgram.adjudicate {
              program = progIncomplete;
              model = incompleteModel;
              interpretation = [ ];
            }).outcome;
          mismatchedOutcome =
            (genProgram.adjudicate {
              program = progMismatched;
              model = {
                trueAtoms = [ ];
                undefinedAtoms = [ "r" ];
              };
              interpretation = [
                {
                  atom = "x";
                  verdict = "true";
                }
              ];
            }).outcome;
        };
        expected = {
          incompleteTrue = [ ];
          incompleteOutcome = "refused";
          mismatchedOutcome = "refused";
        };
      };

    # A carried-true atom enabling a self-negating rule (`p :- x, not p`) has no stable model and
    # must be refused; an unseeded `leastModel { }` drops `x` and falsely admits it.
    test-carried-true-premise-enabling-self-negation-is-refused =
      let
        m = genProgram.model {
          program =
            genProgram.program
              [ ]
              [
                {
                  head = "p";
                  pos = [ "x" ];
                  neg = [ "p" ];
                  relata = [ ];
                }
              ];
          interpretation = [
            {
              atom = "x";
              verdict = "true";
            }
          ];
          complete = true;
          prior = null;
        };
      in
      {
        expr = {
          inherit (m.adjudication) outcome contested searched;
        };
        expected = {
          outcome = "refused";
          contested = 1;
          searched = true;
        };
      };

    # Witness publication is an open ruling question and stays unpublished.
    test-adjudication-does-not-publish-witness = {
      expr = hasStable.adjudication ? witness;
      expected = false;
    };
  };
}
