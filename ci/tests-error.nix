# THE SECOND TEST OUTPUT — cells whose subject is an ERROR MESSAGE, and why they cannot live in
# `flake.tests`.
#
# THAT a construction refuses is a boolean and `tryEval` asserts it; those cells live in the
# suites. WHICH refusal fired is a claim about the message, and `tryEval` returns
# `{ success, value }` and DISCARDS the text — so a suite of booleans alone is equally satisfied by
# a construction with one refusal in it, and a reworded message regresses nothing any cell reads.
# nix-unit's `expectedError` is the assertion for that, and this is where it goes.
#
# ★ WHY A SECOND OUTPUT RATHER THAN A SECOND SUITE. The batch asserter behind `checks.default`
# evaluates `t.expr == t.expected` UNCONDITIONALLY and quantifies over `config.flake.tests` and
# nothing else, so a cell with no `expected` and a throwing `expr` CRASHES that gate rather than
# failing it. Hosting these on `flake.testsError` puts them outside that quantifier while keeping
# them live on the nix-unit path. The split is structural, not conventional: this file is not
# under `./tests`, which is the whole of `testModules`.
#
#   nix-unit --flake ./ci#tests        # the suites
#   nix-unit --flake ./ci#testsError   # these cells
#
# ★★ `expectedError.msg` IS SEARCHED, NOT WHOLE-MATCHED, so a pattern naming a PREFIX of the
# message passes against a message that says something else after it — which would make these
# cells agree with the very rewording they exist to catch. Every pattern below is therefore
# anchored at both ends and built by ESCAPING THE LITERAL TEXT rather than by hand: a hand-written
# pattern is one forgotten backslash away from a metacharacter matching something it was meant to
# spell.
#
# ★★★ AND THE MESSAGES MATTER MORE HERE THAN THEY USUALLY DO, BECAUSE TWO OF THEM ARE THE WHOLE
# CONTENT OF AN ORACLE. O4 asks that a same-pass reference refuse AS AN UNRESOLVED RELATUM and
# NOT as a cycle — the door is not told which identifiers the pass mints, so it can name the
# identifier and nothing more. That distinction lives in the text, and this file is where it is held.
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
  # The message, pinned to the byte. `escapeRegex` is the prelude's own and its metacharacter set
  # is byte-identical to nixpkgs', so what is anchored below is the text as written above it.
  exactly = msg: "^" + prelude.escapeRegex msg + "$";
  # gen-prelude's refusal text, composed with this library's own literal door, field and accepted
  # set: every assertion kept, none of gen-prelude's wording copied.
  inherit (prelude) refusals;

  build =
    { declarations, frozen }:
    genProgram.program frozen declarations;

  pendingFix = import ./tests/_fixtures/pending.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };

  declaring = relata: [
    {
      head = "h";
      inherit relata;
    }
  ];

  unresolvedRefusal =
    named:
    "gen-program: ${named} is not in the frozen set handed to this pass, so it does not resolve. A pass may name only relata that a strictly earlier pass has settled: hand it that pass's result as `frozen`, or move the rule into a later pass.";

  # `root.` and `a :- root, not b`, growing: `b` is not derived at this pass.
  growingNegative = genProgram.model {
    prior = null;
    program =
      genProgram.program
        [ ]
        [
          {
            head = "root";
            relata = [ ];
          }
          {
            head = "a";
            pos = [ "root" ];
            neg = [ "b" ];
            relata = [ ];
          }
        ];
    interpretation = [ ];
    complete = false;
  };
  notDerivedRefusal =
    atom:
    "gen-program: the membership '${atom}' is not derived at this pass, but the relation is still growing (complete = false), so a NEGATIVE answer is not yet sound — a later pass may derive it. van Antwerpen et al. 2018 §4.3 delays such a query rather than answering it; read `flag` and handle 'P'";

  # The two withheld answers on the resolved relation. Each is a FIELD that refuses rather than a
  # field that is absent, so what a consumer meets is a sentence naming the membership and the
  # reason — not a missing attribute naming nothing.
  resolved =
    complete:
    (genProgram.model {
      prior = null;
      program =
        genProgram.program
          [ ]
          [
            {
              head = "in";
              relata = [ ];
            }
            {
              head = "x";
              neg = [ "y" ];
              relata = [ ];
            }
            {
              head = "y";
              neg = [ "x" ];
              relata = [ ];
            }
          ];
      interpretation = [ ];
      inherit complete;
    });

  # `ruleEdges` over a model solved from the same labelled declarations, handed to `program` unstripped.
  ab = [
    "a"
    "b"
  ];
  modelOf =
    complete: declarations:
    genProgram.model {
      program = genProgram.program ab declarations;
      interpretation = [ ];
      prior = null;
      inherit complete;
    };
  edgesAt = complete: declarations: genProgram.ruleEdges (modelOf complete declarations) declarations;
  # ── the promotion fixtures ──
  # `u:a` is a promoted head on a negative cycle, so the well-founded model leaves it UNDEFINED;
  # `r:a:b` is a labelled fact beside it, T. One verdict map serves both reads, so each refuses.
  promoting = relata: {
    head = "s:a:b";
    inherit relata;
    promote = "s";
  };
  undefinedNode = [
    {
      head = "u:a";
      relata = {
        left = "a";
      };
      promote = "u";
      neg = [ "v:a" ];
    }
    {
      head = "v:a";
      relata = [ "a" ];
      neg = [ "u:a" ];
    }
    {
      head = "r:a:b";
      relata = ab;
      label = "r";
    }
  ];
  # The same with the cycle on the EDGE head and the promoted head a fact.
  undefinedEdge = [
    {
      head = "r:a:b";
      relata = ab;
      label = "r";
      neg = [ "h:a:b" ];
    }
    {
      head = "h:a:b";
      relata = ab;
      neg = [ "r:a:b" ];
    }
    (promoting {
      left = "a";
      right = "b";
    })
  ];
  nodeUndefinedMsg = "gen-program.ruleEdges: 'u:a' is UNDEFINED (U); a node has no third value, so the membership can be carried into the graph neither as a node nor as its absence, and is refused rather than collapsed. Read its answer through the model's `resolve` and handle 'U'";
  edgeUndefinedMsg = "gen-program.ruleEdges: 'r:a:b' is UNDEFINED (U); an edge has no third value, so the membership can be carried into the graph neither as an edge nor as its absence, and is refused rather than collapsed. Read its answer through the model's `resolve` and handle 'U'";

  # ── the operand-door fixtures: ONE good value per operand, so each cell breaks exactly one ──
  opDecls = [
    {
      head = "r:x";
      relata = ab;
      label = "r";
    }
  ];
  opLabelled = opDecls;
  opProgram = genProgram.program ab opDecls;
  opModel = genProgram.model {
    program = opProgram;
    interpretation = [ ];
    complete = true;
    prior = null;
  };
  opSolved = scope.solve [ ] opProgram;
  opAdj = {
    program = opProgram;
    model = opSolved;
    interpretation = [ ];
  };
  opMk = {
    solved = opSolved;
    program = opProgram;
    adjudication = opModel.adjudication;
    complete = true;
  };
  opModelArgs = {
    program = opProgram;
    interpretation = [ ];
    complete = true;
    prior = null;
  };
  # ── THE BRIDGE (`instanceDeclarations`) ──
  # A message that names a minted identity is pinned to the byte everywhere but the digest, which
  # is matched by its shape: `<tag>:` and 64 hex digits.
  shaped =
    tag: parts:
    "^" + builtins.concatStringsSep "${tag}:[0-9a-f]{64}" (map prelude.escapeRegex parts) + "$";
  idx = import ./tests/_fixtures/instance-declarations.nix { inherit prelude genProgram T; };
  bridged = names: apps: builtins.deepSeq (idx.B names apps).declarations true;
  bridgeWho = "gen-program.instanceDeclarations";
  late = import ./tests/_fixtures/late-coordinates.nix { inherit genProgram T; };
  closures = import ./tests/_fixtures/closures.nix { inherit genProgram prelude T; };
  views = import ./tests/_fixtures/views.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  waiting = import ./tests/_fixtures/pending.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  # One call with `pending` as it is written, beside one body that gives `size`, read to its declarations.
  heldBy =
    pending:
    let
      names = views.names // {
        inherit pending;
      };
      end =
        r: if r.settled then r else end (genProgram.instanceDeclarations (names // { prior = r; }) [ ]);
    in
    builtins.deepSeq
      (end (
        genProgram.instanceDeclarations names [
          (waiting.app { } "giver" ({ desk, ... }: [ (views.give { size = 3; }) ]))
        ]
      )).declarations
      true;
  listed = {
    inherit (waiting.pending waiting.anything [ ]) fact;
    bodies = [
      {
        policy = "late";
        at = "p";
        when = views.t.always;
      }
    ];
  };
  viewed =
    bodies: genProgram.instanceDeclarations (views.names // { prior = null; }) (views.apps { } bodies);
  bridgedLate =
    names: apps: builtins.deepSeq (genProgram.instanceDeclarations names apps).declarations true;
  lateNamed = suppliedFact: late.named // { inherit suppliedFact; };
  constantly = head: _: {
    inherit head;
    relata = [ ];
  };
in
{
  # An unknown root argument is refused by name before `forced` resolves anything, so the throwing
  # `src` is never reached.
  flake.testsError.root-entry.test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
    expr = builtins.deepSeq (import ../default.nix {
      inherit prelude;
      src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
      bogus = 1;
    }) true;
    expectedError.msg =
      "^"
      + prelude.escapeRegex (
        prelude.refusals.unknownOption "gen-program" (builtins.attrNames (
          builtins.functionArgs (import ../default.nix)
        )) "bogus"
      )
      + "$";
  };

  flake.testsError = {
    # ── THE BRIDGE'S REFUSALS (`instanceDeclarations`), each by name and with its provenance ──
    test-a-misspelt-option-of-the-bridge-is-refused = {
      expr = bridged (views.names // { pendng = listed; }) [ ];
      expectedError.msg = "'pendng' is not an option of this door; the options are closed \\(accepted: .*'pending'\\)";
    };
    test-a-misspelt-field-of-pending-is-refused = {
      expr = heldBy (listed // { bodis = [ ]; });
      expectedError.msg = "`pending`: 'bodis' is not an option of this door";
    };
    test-pending-without-its-bodies-is-refused = {
      expr = heldBy (removeAttrs listed [ "bodies" ]);
      expectedError.msg = "`pending`: required field 'bodies' is missing";
    };
    test-a-held-body-without-a-condition-is-refused = {
      expr = heldBy (
        listed
        // {
          bodies = [
            {
              policy = "late";
              at = "p";
            }
          ];
        }
      );
      expectedError.msg = "`pending`: one of `bodies`: required field 'when' is missing";
    };
    test-a-misspelt-effect-is-refused = {
      expr = heldBy (listed // { effects = _: { bnds = [ ]; }; });
      expectedError.msg = "`pending.effects` of '(late|giver)' at 'p': 'bnds' is not an option of this door";
    };
    test-a-body-held-and-applied-is-refused = {
      expr = heldBy (
        listed
        // {
          bodies = [ ((builtins.head listed.bodies) // { policy = "giver"; }) ];
        }
      );
      expectedError.msg = exactly "${bridgeWho}: 'giver' at 'p' is applied and held; `pending.bodies` lists each body that was not applied, once";
    };
    test-a-body-held-twice-is-refused = {
      expr = heldBy (listed // { bodies = listed.bodies ++ listed.bodies; });
      expectedError.msg = exactly "${bridgeWho}: 'late' at 'p' is held twice; `pending.bodies` lists each body that was not applied, once";
    };
    test-an-effect-on-a-body-that-is-not-there-is-refused = {
      expr = heldBy (listed // { effects = _: { suppresses = [ "givr" ]; }; });
      expectedError.msg = exactly "${bridgeWho}: `pending.effects` of 'late' at 'p' says that it may suppress 'givr', and no body of that name is applied or held there";
    };
    test-a-body-that-gives-what-its-effects-exclude-is-refused = {
      expr = heldBy (listed // { effects = _: { binds.except = [ "size" ]; }; });
      expectedError.msg = exactly "${bridgeWho}: 'giver' at 'p' gives 'size', and `pending.effects` (held) says that it never does";
    };
    test-pending-without-supplies-is-refused = {
      expr = bridged (removeAttrs views.names [ "supplies" ] // { pending = listed; }) [ ];
      expectedError.msg = exactly "${bridgeWho}: `pending` is read only with `supplies`, the member kinds whose payloads give names (`[ ]` where none does)";
    };
    test-demand-of-what-is-no-model-is-refused = {
      expr = genProgram.demand { } [ "q" ];
      expectedError.msg = "gen-program.demand: the `model` operand \\(a gen-program result record\\)";
    };
    test-demand-for-what-is-no-list-of-atoms-is-refused = {
      expr =
        (genProgram.demand (waiting.model [ ] (waiting.call waiting.anything [ ] null [ ])) "q").because;
      expectedError.msg = "gen-program.demand: the `asked` operand must be";
    };
    test-a-no-beside-a-held-body-names-him =
      let
        m = waiting.model [ ] (waiting.call waiting.anything listed.bodies null [ ]);
      in
      {
        expr = (m.resolve "q").included;
        expectedError.msg = exactly "gen-program: the membership 'q' is not derived, and 'late' at 'p' (held) may still conclude it, so a NEGATIVE answer is not yet sound. Ask `demand` whom to apply, or read `flag` and handle 'P'";
      };
    test-instance-declarations-refuses-a-repeated-application = {
      expr = bridged idx.local [
        (idx.at "bolt:a" idx.pleat)
        (idx.at "bolt:a" idx.pleat)
      ];
      expectedError.msg = exactly "${bridgeWho}: 'pleat' is applied twice at 'bolt:a'; an application is identified by its policy and its context identifier, and two presentations of one are refused because nothing shows them to be one without comparing context values";
    };
    test-instance-declarations-refuses-two-bodies-under-one-name = {
      expr = bridged idx.local [
        (idx.at "bolt:a" idx.pleat)
        (idx.at "bolt:b" idx.otherPleat)
      ];
      expectedError.msg = shaped "instance-body" [
        "${bridgeWho}: two different bodies are named 'pleat' ("
        " and "
        "); a suppress target names a policy, so the name must identify one body"
      ];
    };
    test-instance-declarations-refuses-a-fact-named-as-an-abnormality = {
      expr = bridged idx.factAsAb [
        (idx.at "bolt:a" idx.pleat)
        (idx.at "bolt:a" idx.hem)
      ];
      expectedError.msg = shaped "instance-firing" [
        "${bridgeWho}: 'ab:hem@bolt:a' is named both as the fact of the 'member' firing "
        " of 'pleat' at 'bolt:a' and as an abnormality; one atom is one fact"
      ];
    };
    test-instance-declarations-refuses-one-head-naming-two-facts = {
      expr = bridged idx.ctorBlind [ (idx.at "bolt:a" idx.memberAndDeliver) ];
      expectedError.msg = shaped "instance-firing" [
        ''${bridgeWho}: 'f:{"thread":"silk"}@bolt:a' names two different facts: {"ctor":"deliver","kind":null,"label":null,"promote":null,"relata":[]} and {"ctor":"member","kind":"trim","label":null,"promote":null,"relata":[]}, from the firings ''
        ", "
        ""
      ];
    };
    test-instance-declarations-refuses-a-closure-that-takes-an-unsourced-name = {
      expr = bridged closures.late.named [
        (closures.app closures.desk "pin" ({ desk, ... }: [ (closures.say "f") ]) // { sources = { }; })
      ];
      expectedError.msg = exactly "${bridgeWho}: a 'deliver' firing of 'pin' at 'p' has no identity (a coordinate this closure takes has no source identity, or its clause has none); give every read coordinate a source";
    };
    test-instance-declarations-refuses-an-unmintable-firing = {
      expr = bridged idx.local [ idx.unsourced ];
      expectedError.msg = exactly "${bridgeWho}: a 'member' firing of 'pleat' at 'bolt:a' has no identity (a read of this firing has no source identity, or the rule has none); give every read coordinate a source";
    };
    test-instance-declarations-refuses-a-sixth-constructor = {
      expr = bridged idx.local [
        (idx.doorApp [
          {
            ctor = "weld";
            target = "x";
          }
        ])
      ];
      expectedError.msg = exactly "${bridgeWho}: a firing of 'weld' at 'bolt:a' carries the constructor 'weld', which is not one of member deliver edge suppress realize; it is refused, never dropped";
    };
    test-instance-declarations-refuses-a-non-string-head = {
      expr = bridged idx.setHead [ (idx.at "bolt:a" idx.pleat) ];
      expectedError.msg = shaped "instance-firing" [
        "${bridgeWho}: a namer returned a set head for the 'member' firing "
        "; an atom is a string the caller names"
      ];
    };
    test-instance-declarations-refuses-an-application-missing-its-guard = {
      expr = bridged idx.local [ (removeAttrs (idx.at "bolt:a" idx.pleat) [ "when" ]) ];
      expectedError.msg = exactly (
        refusals.missingField bridgeWho [ "body" "context" "at" "when" ] "when"
      );
    };
    test-instance-declarations-refuses-a-missing-namer = {
      expr = bridged { fact = idx.factByContent; } [ (idx.at "bolt:a" idx.pleat) ];
      expectedError.msg = exactly (refusals.missingField bridgeWho [ "fact" "abnormal" ] "abnormal");
    };
    # The namers' results are closed: a `when` the fact namer returns would be overwritten by the
    # bridge's guard, and a `label` the abnormal namer returns would be dropped.
    test-instance-declarations-refuses-a-guard-from-the-fact-namer = {
      expr = bridged idx.factWithWhen [ (idx.at "bolt:a" idx.pleat) ];
      expectedError.msg = exactly (
        refusals.unknownOption "${bridgeWho}: the `fact` namer's result" [
          "head"
          "relata"
          "label"
          "promote"
        ] "when"
      );
    };
    test-instance-declarations-refuses-a-label-from-the-abnormal-namer = {
      expr = bridged idx.abWithLabel [
        (idx.at "bolt:a" idx.pleat)
        (idx.at "bolt:a" idx.hem)
      ];
      expectedError.msg = exactly (
        refusals.unknownOption "${bridgeWho}: the `abnormal` namer's result" [
          "head"
          "relata"
        ] "label"
      );
    };

    # The coordinates a firing read and did not find (`tests/late-coordinates.nix`).
    test-model-refuses-an-unnamed-absence-at-a-further-pass = {
      expr = (late.staged late.names [ late.c1 late.c2 ] [ late.pin ]).trueAtoms;
      expectedError.msg = exactly "gen-program.model: 'f@p' came from an earlier pass, where a firing of 'pin' at 'p' rested on the absence of 'y', and no `suppliedFact` namer named that fact, so this pass cannot tell whether it still holds; pass `suppliedFact = { name, at }: { head; relata; }` to `instanceDeclarations` at every pass, or solve this pass's own firings with `prior = null`";
    };
    # ── views: a refusal names the bodies, and never says that a program does not converge ──
    test-views-that-are-not-settled-give-no-declarations = {
      expr =
        (views.settle 3 views.names null (
          views.apps { } {
            s = { desk, ... }: [ (views.give { x = 0; }) ];
            p = { x, ... }: [ (views.give { y = x + 1; }) ];
            q = { y, ... }: [ (views.give { x = y + 1; }) ];
          }
        )).declarations;
      expectedError.msg = exactly "${bridgeWho}: not settled: this call fired new views of 'p' at 'p'. Call again with this result as `prior` until `settled`; until then `firings` and `supplied` say what may hold, and nothing says what does";
    };
    test-views-refuse-a-function-inside-that-takes-its-whole-context = {
      expr = (viewed { pin = { desk, ... }: [ (args: [ (views.say "s") ]) ]; }).settled;
      expectedError.msg = exactly "${bridgeWho}: 'pin' at 'p' returns a function that takes its whole context (`args:`); under `supplies` nobody can say which names it rests on, so name them in its header";
    };
    test-views-refuse-a-whole-context-whose-entry-nothing-shows = {
      expr =
        let
          before = views.settle 9 views.names null (
            views.apps { } { pin = { desk, ... }: [ (views.give { x = v: v; }) ]; }
          );
          last = views.app {
            context = {
              desk = "d";
              x = (builtins.head before.supplied.p.x).value;
            };
          } "hem" (args: [ (views.say "s") ]);
        in
        map (d: builtins.deepSeq d.when d) (views.settle 9 views.names before [ last ]).declarations;
      expectedError.msg = exactly "${bridgeWho}: 'hem' at 'p' takes its whole context, and nothing shows which of the values given for 'x' it was handed; state the `id` of that entry of `supplied` as the source of 'x'";
    };
    test-views-refuse-an-application-that-prior-holds = {
      expr =
        let
          apps = views.apps { } { pin = { desk, ... }: [ (views.say "s") ]; };
          r = genProgram.instanceDeclarations (views.names // { prior = null; }) apps;
        in
        (genProgram.instanceDeclarations (views.names // { prior = r; }) apps).settled;
      expectedError.msg = exactly "${bridgeWho}: 'pin' is applied twice at 'p'; an application is identified by its policy and its context identifier, and two presentations of one are refused because nothing shows them to be one without comparing context values";
    };
    test-views-refuse-a-head-that-begins-as-the-bridges-own = {
      expr =
        (views.settle 9 (
          views.names
          // {
            fact = _: {
              head = "gen-program:mine";
              relata = [ ];
            };
          }
        ) null (views.apps { } { pin = { desk, ... }: [ (views.say "s") ]; })).declarations;
      expectedError.msg = exactly "${bridgeWho}: a namer gave a head that begins with 'gen-program:', which is how the bridge names atoms of its own; begin it otherwise";
    };
    test-views-refuse-a-prior-of-other-kinds = {
      expr =
        (genProgram.instanceDeclarations (
          views.names
          // {
            supplies = [ "other" ];
            prior = viewed { };
          }
        ) [ ]).settled;
      expectedError.msg = exactly "${bridgeWho}: `prior` is null or the result of an earlier call with the same `supplies`";
    };
    test-prior-without-supplies-is-refused = {
      expr = genProgram.instanceDeclarations (
        removeAttrs views.names [ "supplies" ] // { prior = viewed { }; }
      ) [ ];
      expectedError.msg = exactly "${bridgeWho}: `prior` is read only with `supplies`, the member kinds whose payloads supply names; a pass without it is told of an earlier one through `suppliedFact` and `model`'s `prior`";
    };

    test-model-refuses-a-whole-context-closure-at-a-further-pass = {
      expr = (closures.staged closures.late.named { pin = args: [ (closures.say "f") ]; }).trueAtoms;
      expectedError.msg = exactly "gen-program.model: 'f@p' came from an earlier pass, where a closure of 'pin' at 'p' was handed its whole context: it rested on every name that context lacked, and nothing can name those, so this pass cannot tell whether it still holds; apply it once, in the last pass, name what it reads in its header, or solve this pass's own firings with `prior = null`";
    };
    test-instance-declarations-refuses-a-torn-context = {
      expr = bridgedLate late.named [
        (late.app late.c1 late.pin)
        (late.app late.c2 late.other)
      ];
      expectedError.msg = exactly "${bridgeWho}: 'y' is supplied by one application's context and absent from another's, both at 'p'; a context identifier names one context";
    };
    test-instance-declarations-refuses-one-head-for-two-coordinates = {
      expr = bridgedLate (lateNamed ({ name, ... }: constantly "ctx:${name}" null)) [
        (late.appAt "p" late.c1 late.pin)
        (late.appAt "q" late.c1 late.pin)
      ];
      expectedError.msg = exactly "${bridgeWho}: the `suppliedFact` namer names 'ctx:x' for both 'x' at 'p' and 'x' at 'q'; one atom is one fact, so the head must tell the name and the context identifier apart";
    };
    test-instance-declarations-refuses-a-coordinate-named-as-a-conclusion = {
      expr = bridgedLate (lateNamed (constantly "f@p")) [ (late.app { } late.pin) ];
      expectedError.msg = shaped "instance-firing" [
        "${bridgeWho}: 'f@p' is named both as a coordinate and as the conclusion of the firing "
        "; one atom is one fact"
      ];
    };
    test-instance-declarations-refuses-a-coordinate-named-as-an-abnormality = {
      expr = bridgedLate (lateNamed (constantly "ab:pin@p")) [ (late.app { } late.pin) ];
      expectedError.msg = exactly "${bridgeWho}: 'ab:pin@p' is named both as a coordinate and as an abnormality; one atom is one fact";
    };
    test-instance-declarations-refuses-a-non-string-coordinate = {
      expr = bridgedLate (lateNamed (constantly 7)) [ (late.app late.c1 late.pin) ];
      expectedError.msg = exactly "${bridgeWho}: the `suppliedFact` namer returned a int head for 'x' at 'p'; an atom is a string the caller names";
    };
    test-instance-declarations-refuses-a-label-from-the-coordinate-namer = {
      expr = bridgedLate (lateNamed (v: late.suppliedFact v // { label = "l"; })) [
        (late.app late.c1 late.pin)
      ];
      expectedError.msg = exactly (
        refusals.unknownOption "${bridgeWho}: the `suppliedFact` namer's result" [
          "head"
          "relata"
        ] "label"
      );
    };

    # ── THE IDENTIFIER DOORS ──
    # A record where a name goes — the node VALUE in place of its identifier — used to be admitted by
    # `declaration` and abort past `tryEval` in `program`/`unresolvedRelata`. It is now refused at the
    # one door all three normalise through, by that door's name, and the frozen set's own entries at
    # `unresolvedRelata`. A declaration is read through `.head` so the refusal must reach a caller
    # forcing one field.
    test-declaration-refuses-a-record-head = {
      expr =
        (genProgram.declaration { } [ ] {
          name = "a";
        }).head;
      expectedError.msg = exactly "gen-program.declaration: the head is a set, expected a node identifier (a string)";
    };
    test-declaration-refuses-a-record-relatum = {
      expr = (genProgram.declaration { } [ { name = "a"; } ] "h").head;
      expectedError.msg = exactly "gen-program.declaration: an entry of relata is a set, expected a node identifier (a string)";
    };
    test-declaration-refuses-a-record-body-atom = {
      expr = (genProgram.declaration { neg = [ { name = "a"; } ]; } [ ] "h").head;
      expectedError.msg = exactly "gen-program.declaration: an entry of neg is a set, expected a node identifier (a string)";
    };
    test-declaration-refuses-relata-that-are-not-a-list = {
      expr = (genProgram.declaration { } "x" "h").head;
      expectedError.msg = exactly "gen-program.declaration: relata is a string, expected a list of node identifiers (strings)";
    };
    test-program-refuses-a-record-relatum-at-the-declaration = {
      expr =
        genProgram.program
          [ "x" ]
          [
            {
              head = "h";
              relata = [ { name = "a"; } ];
            }
          ];
      expectedError.msg = exactly "gen-program.declaration: an entry of relata is a set, expected a node identifier (a string)";
    };
    test-unresolvedRelata-refuses-a-record-in-the-frozen-set = {
      expr =
        genProgram.unresolvedRelata
          [ { name = "a"; } ]
          [
            {
              head = "h";
              relata = [ "x" ];
            }
          ];
      expectedError.msg = exactly "gen-program.unresolvedRelata: an entry of the frozen set is a set, expected a node identifier (a string)";
    };

    # ── O4: THE REFUSAL NAMES THE IDENTIFIER, AND NOT A CYCLE ──
    test-a-same-pass-relatum-refuses-by-naming-the-identifier = {
      expr = build {
        declarations = declaring [ "same-pass:node" ];
        frozen = [ "earlier:node" ];
      };
      expectedError.msg = exactly (unresolvedRefusal "'same-pass:node'");
    };

    # The ROOT reaches the identical sentence, which is what shows the two are ONE mechanism. If
    # the same-pass case had a message of its own it would be a detector after all.
    test-a-root-relatum-refuses-with-the-identical-sentence = {
      expr = build {
        declarations = declaring [ "root" ];
        frozen = [ "earlier:node" ];
      };
      expectedError.msg = exactly (unresolvedRefusal "'root'");
    };

    # Several unresolved relata are named together, in first-occurrence order, so a caller learns
    # every one rather than the first and then the next on a re-run.
    test-several-unresolved-relata-are-all-named = {
      expr = build {
        declarations = declaring [
          "same-pass:node"
          "root"
        ];
        frozen = [ "earlier:node" ];
      };
      expectedError.msg = exactly (unresolvedRefusal "'same-pass:node', 'root'");
    };

    # ── THE THIRD VALUE'S TWO WITHHELD ANSWERS ──
    test-an-undefined-membership-refuses-to-answer-included = {
      expr = ((resolved true).resolve "x").included;
      expectedError.msg = exactly "gen-program: the membership 'x' is UNDEFINED — the well-founded model's third truth value, neither true nor false, which this relation carries rather than collapsing. Read `flag` and handle 'U'; `included` has no answer to give here";
    };

    test-a-negative-answer-on-a-growing-relation-is-delayed-by-name = {
      expr = ((resolved false).resolve "not-derived-here").included;
      expectedError.msg = exactly "gen-program: the membership 'not-derived-here' is not derived at this pass, but the relation is still growing (complete = false), so a NEGATIVE answer is not yet sound — a later pass may derive it. van Antwerpen et al. 2018 §4.3 delays such a query rather than answering it; read `flag` and handle 'P'";
    };

    # `verdict` refuses an atom not derived at a growing pass with `resolve`'s own message, both for
    # an atom a rule names (`b`, read by `a :- root, not b`) and for one no rule names.
    test-verdict-refuses-an-underived-atom-with-resolves-message = {
      expr = (growingNegative.verdict "b");
      expectedError.msg = exactly (notDerivedRefusal "b");
    };
    test-control-resolve-refuses-the-same-underived-atom-with-the-same-message = {
      expr = (growingNegative.resolve "b").included;
      expectedError.msg = exactly (notDerivedRefusal "b");
    };
    test-verdict-refuses-an-atom-no-rule-names-with-resolves-message = {
      expr = (growingNegative.verdict "never-named");
      expectedError.msg = exactly (notDerivedRefusal "never-named");
    };

    # ── THE DOOR-CHECK BYTES — R6's naming, pinned per door. `ci/tests/door-
    # checks.nix` pins that each door's violations are CATCHABLE at the application; a boolean
    # cannot see WHICH refusal fired, so WHICH is pinned here, one golden per door and failure mode.
    # `program`, `unresolvedRelata` and `ruleEdges` are positional (rule 4): their arity is
    # structural and they carry no field check, so no golden.
    test-body-missing-required-field-message = {
      expr = genProgram.body { name = "x"; };
      expectedError.msg = exactly (
        refusals.missingField "gen-program.body" [ "name" "clauses" "declared" ] "clauses"
      );
    };
    test-adjudicate-missing-required-field-message = {
      expr = genProgram.adjudicate {
        program = genProgram.program [ ] [ ];
        model = null;
      };
      expectedError.msg = exactly (
        refusals.missingField "gen-program.adjudicate" [
          "program"
          "model"
          "interpretation"
        ] "interpretation"
      );
    };
    # `prior` is REQUIRED (arm (ii)) and was a native formal, so a
    # call without it aborted uncatchably. The door names it.
    test-model-missing-prior-message = {
      expr = genProgram.model {
        program = genProgram.program [ ] [ ];
        interpretation = [ ];
        complete = true;
      };
      expectedError.msg = exactly (
        refusals.missingField "gen-program.model" [ "program" "interpretation" "complete" "prior" ] "prior"
      );
    };
    # The same gate's second abort: `mkModel` without `program`.
    test-mkModel-missing-program-message = {
      expr = genProgram.mkModel {
        solved = null;
        adjudication = null;
        complete = true;
      };
      expectedError.msg = exactly (
        refusals.missingField "gen-program.mkModel" [
          "solved"
          "program"
          "adjudication"
          "complete"
        ] "program"
      );
    };
    test-mkModel-missing-adjudication-message = {
      expr = genProgram.mkModel {
        solved = null;
        program = null;
        complete = true;
      };
      expectedError.msg = exactly (
        refusals.missingField "gen-program.mkModel" [
          "solved"
          "program"
          "adjudication"
          "complete"
        ] "adjudication"
      );
    };
    # A `when` shaped like an Either-left is recognised as the algebra's refusal only by gen-algebra's
    # `isRefusal`: a `left` that is not a set, or whose code is not a string, is not a
    # literal and refuses by the door's name, where the interpolation aborted past `tryEval`; a real
    # refusal's code is still named.
    test-declaration-when-left-not-a-set = {
      expr = (genProgram.declaration { when.left = 1; } [ ] "h").pos;
      expectedError.msg = exactly "gen-program.declaration: `when` is not in the literal tier: set is not a literal, a conjunction or `always`";
    };
    test-declaration-when-left-int-code = {
      expr = (genProgram.declaration { when.left.code = 105; } [ ] "h").pos;
      expectedError.msg = exactly "gen-program.declaration: `when` is not in the literal tier: set is not a literal, a conjunction or `always`";
    };
    test-declaration-when-refusal-names-its-code = {
      expr = (genProgram.declaration { when.left.code = "x"; } [ ] "h").pos;
      expectedError.msg = exactly "gen-program.declaration: `when` is not in the literal tier: the term algebra refused it (x)";
    };
    test-declaration-unknown-option-message = {
      expr = genProgram.declaration { zzqran7f = 1; };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-program.declaration" [ "pos" "neg" "label" "promote" "when" ] "zzqran7f"
      );
    };
    # A declaration AS DATA — an entry of `program`'s list — is normalised by the same door's
    # record core: an unknown field and a missing `head` are refused by the door's name.
    test-declaration-record-unknown-field-message = {
      expr =
        genProgram.program
          [ ]
          [
            {
              head = "h";
              relata = [ ];
              zzqran7f = 1;
            }
          ];
      expectedError.msg = exactly (
        refusals.unknownOption "gen-program.declaration" [
          "head"
          "relata"
          "pos"
          "neg"
          "label"
          "promote"
          "when"
        ] "zzqran7f"
      );
    };
    test-declaration-record-missing-head-message = {
      expr = genProgram.program [ ] [ { relata = [ ]; } ];
      expectedError.msg = exactly (
        refusals.missingField "gen-program.declaration" [ "head" "relata" ] "head"
      );
    };
    test-groundInstances-unknown-option-message = {
      expr = genProgram.groundInstances { zzqran7f = 1; };
      expectedError.msg = exactly (
        refusals.unknownOption "gen-program.groundInstances" [ "door" "sources" ] "zzqran7f"
      );
    };

    # The three refusals the multi-pass protocol names.
    test-withheld-negative-support-message = {
      expr =
        (
          (genProgram.model {
            prior = null;
            program =
              genProgram.program
                [ ]
                [
                  {
                    head = "r";
                    relata = [ ];
                  }
                  {
                    head = "a";
                    pos = [ "r" ];
                    neg = [ "b" ];
                    relata = [ ];
                  }
                ];
            interpretation = [ ];
            complete = false;
          }).resolve
            "a"
        ).included;
      expectedError.msg = exactly "gen-program: the membership 'a' is derived at this pass, but its support rests on negation and the relation is still growing (complete = false), so a later pass may still falsify it. van Antwerpen et al. 2018 §4.3 delays such a query rather than answering it; read `flag` and handle 'P'";
    };
    test-omitted-prior-declaration-message = {
      expr = genProgram.model {
        program =
          genProgram.program
            [ ]
            [
              {
                head = "z";
                relata = [ ];
              }
            ];
        interpretation = [ ];
        complete = true;
        prior = genProgram.model {
          prior = null;
          program =
            genProgram.program
              [ ]
              [
                {
                  head = "r";
                  relata = [ ];
                }
              ];
          interpretation = [ ];
          complete = false;
        };
      };
      expectedError.msg = exactly "gen-program.model: this pass's program drops 1 rule(s) of the prior pass, headed 'r' — a prior pass's verdicts are not rules, so a dropped rule re-derives nothing it settled. If the declaration still holds, resubmit it. If it came from `instanceDeclarations` with a `suppliedFact` namer and the context only gained coordinates, resubmit it too: what it read as absent is in the rule. If it came from any other firing that this pass's context no longer produces, resubmitting it would keep a conclusion whose premise is gone: leave it out and solve with `prior = null`; that starts a new first pass, so answers read from the earlier records no longer hold";
    };
    test-prior-not-a-record-message = {
      expr = genProgram.model {
        program = genProgram.program [ ] [ ];
        interpretation = [ ];
        complete = true;
        prior = 1;
      };
      expectedError.msg = exactly "gen-program.model: `prior` is not a gen-program result record — pass the previous pass's `model` result, or `prior = null` on the first pass";
    };

    # ── THE SOLVED MODEL'S EDGES ──
    # An edge has no third value. A negative cycle leaves `r:a:b` UNDEFINED, and reading only the
    # included atoms would drop its edge with no error: the refusal is what this cell holds.
    test-rule-edges-refuses-an-undefined-labelled-membership = {
      expr =
        (edgesAt true [
          {
            head = "r:a:b";
            neg = [ "h:a:b" ];
            relata = ab;
            label = "r";
          }
          {
            head = "h:a:b";
            neg = [ "r:a:b" ];
            relata = ab;
          }
        ]).reached;
      expectedError.msg = exactly "gen-program.ruleEdges: 'r:a:b' is UNDEFINED (U); an edge has no third value, so the membership can be carried into the graph neither as an edge nor as its absence, and is refused rather than collapsed. Read its answer through the model's `resolve` and handle 'U'";
    };
    # ADR-0019: a condition the evaluator refused is not off, so the FALSE set refuses a U head with
    # the same message `reached` does; the cell above is its control.
    test-rule-edges-declined-refuses-an-undefined-labelled-membership = {
      expr =
        (edgesAt true [
          {
            head = "r:a:b";
            neg = [ "h:a:b" ];
            relata = ab;
            label = "r";
          }
          {
            head = "h:a:b";
            neg = [ "r:a:b" ];
            relata = ab;
          }
        ]).declined;
      expectedError.msg = exactly "gen-program.ruleEdges: 'r:a:b' is UNDEFINED (U); an edge has no third value, so the membership can be carried into the graph neither as an edge nor as its absence, and is refused rather than collapsed. Read its answer through the model's `resolve` and handle 'U'";
    };
    # A negation-free head is served `included = true` under P; the SET still refuses, because its
    # absences are the negatives a growing relation withholds.
    test-rule-edges-refuses-a-growing-relation = {
      expr =
        (edgesAt false [
          {
            head = "r:a:b";
            relata = ab;
            label = "r";
          }
        ]).reached;
      expectedError.msg = exactly "gen-program.ruleEdges: the relation is still growing (complete = false), so an edge set read from it would assert a negative for every absent candidate that a later pass may still falsify; read `reached` and `declined` from the pass that closes the relation, or one membership's answer through the model's `resolve`";
    };
    test-rule-edges-refuses-a-model-of-other-declarations = {
      expr =
        (genProgram.ruleEdges
          (modelOf true [
            {
              head = "s:a:b";
              relata = ab;
            }
          ])
          [
            {
              head = "r:a:b";
              relata = ab;
              label = "r";
            }
          ]
        ).reached;
      expectedError.msg = exactly "gen-program.ruleEdges: 'r:a:b' is labelled by a declaration that is not a rule of this model; the model was solved from other declarations, so it cannot answer for these";
    };
    # Keyed by head: a conflict is decidable from the declarations, so it refuses in `candidates`
    # with no model at all.
    test-rule-edges-refuses-conflicting-edges-for-one-head = {
      expr =
        (genProgram.ruleEdges (throw "no model was asked for") [
          {
            head = "r:x";
            relata = ab;
            label = "r";
          }
          {
            head = "r:x";
            pos = [ "f" ];
            relata = [
              "a"
              "c"
            ];
            label = "r";
          }
        ]).candidates;
      expectedError.msg = exactly "gen-program.ruleEdges: 'r:x' is labelled by declarations naming different edges; an edge is a property of the membership, so its declarations must agree on from, to and label";
    };
    test-rule-edges-refuses-a-labelled-declaration-not-relating-two = {
      expr =
        (genProgram.ruleEdges (throw "no model was asked for") [
          {
            head = "r:x";
            relata = [
              "a"
              "b"
              "c"
            ];
            label = "r";
          }
        ]).candidates;
      expectedError.msg = exactly "gen-program.ruleEdges: 'r:x' (3 relata) carries a label, but an edge relates exactly two relata, from and to";
    };
    test-declaration-refuses-a-label-that-is-not-a-string = {
      expr = (genProgram.declaration { label = 42; } ab "h").head;
      expectedError.msg = exactly "gen-program.declaration: the label is a int, expected an edge label (a string) or null";
    };
    # ── OPERAND DOORS: a wrong-shaped configuration operand is refused by name ──
    # ── PROMOTION: every refusal names its head and its ground ──
    test-declaration-refuses-a-promote-that-is-not-a-string = {
      expr = (genProgram.declaration { promote = 42; } { left = "a"; } "h").head;
      expectedError.msg = exactly "gen-program.declaration: promote is a int, expected a relation kind (a string) or null";
    };
    test-declaration-refuses-a-label-and-promote-on-one-declaration = {
      expr =
        (genProgram.declaration {
          label = "r";
          promote = "s";
        } { left = "a"; } "h").head;
      expectedError.msg = exactly "gen-program.declaration: 'h' carries both a label and promote; an included head is an edge or a node, not both";
    };
    test-declaration-refuses-promoted-relata-that-are-a-list = {
      expr = (genProgram.declaration { promote = "s"; } ab "h").head;
      expectedError.msg = exactly "gen-program.declaration: 'h' is promoted, so its relata are a labelled tuple (an attrset label -> identifier), not a list";
    };
    test-declaration-refuses-a-promotion-with-no-relata = {
      expr = (genProgram.declaration { promote = "s"; } { } "h").head;
      expectedError.msg = exactly "gen-program.declaration: 'h' is promoted with no relata; a relation with no relata is not a relation (ADR-0016)";
    };
    # The mint reserves `identifier` for the node's own identifier; refused there, the message
    # would name neither the head nor this door.
    test-declaration-refuses-the-reserved-identifier-relatum-label = {
      expr =
        (genProgram.declaration { promote = "s"; } {
          identifier = "a";
          right = "b";
        } "h").head;
      expectedError.msg = exactly "gen-program.declaration: 'h' is promoted with a relatum labelled 'identifier', the label the mint reserves for the node's own identifier; label the relatum otherwise";
    };
    test-declaration-refuses-a-record-relatum-of-a-promoted-head = {
      expr =
        (genProgram.declaration { promote = "s"; } {
          left = {
            name = "a";
          };
        } "h").head;
      expectedError.msg = exactly "gen-program.declaration: a relatum of a promoted head is a set, expected a node identifier (a string)";
    };
    # A promoted relatum outside the frozen set reaches the one unresolved-relatum refusal.
    test-a-promoted-relatum-outside-the-frozen-set-is-unresolved = {
      expr = build {
        declarations = [ (promoting { left = "zz"; }) ];
        frozen = [ ];
      };
      expectedError.msg = exactly (unresolvedRefusal "'zz'");
    };
    # Keyed by head and decidable from the declarations, so both refuse model-free.
    test-rule-edges-refuses-a-head-labelled-and-promoted = {
      expr =
        (genProgram.ruleEdges (throw "no model was asked for") [
          {
            head = "s:a:b";
            relata = ab;
            label = "r";
          }
          (promoting { left = "a"; })
        ]).candidates;
      expectedError.msg = exactly "gen-program.ruleEdges: 's:a:b' is labelled by one declaration and promoted by another; an included head is an edge or a node, not both";
    };
    test-rule-edges-refuses-disagreeing-promotions-of-one-head = {
      expr =
        (genProgram.ruleEdges (throw "no model was asked for") [
          (promoting { left = "a"; })
          (promoting { left = "b"; })
        ]).promotions;
      expectedError.msg = exactly "gen-program.ruleEdges: 's:a:b' is promoted by declarations naming different nodes; a promotion is a property of the membership, so its declarations must agree on kind and relata";
    };
    # The U refusal names a promoted head as a NODE, and `promoted` and `reached` refuse TOGETHER:
    # an undefined promoted head refuses `reached` beside a T edge, and an undefined edge head
    # refuses `promoted` beside a T promotion.
    test-rule-edges-refuses-an-undefined-promoted-membership = {
      expr = (edgesAt true undefinedNode).promoted;
      expectedError.msg = exactly nodeUndefinedMsg;
    };
    test-reached-refuses-on-an-undefined-promoted-membership = {
      expr = (edgesAt true undefinedNode).reached;
      expectedError.msg = exactly nodeUndefinedMsg;
    };
    test-promoted-refuses-on-an-undefined-labelled-membership = {
      expr = (edgesAt true undefinedEdge).promoted;
      expectedError.msg = exactly edgeUndefinedMsg;
    };
    test-rule-edges-refuses-promoted-at-a-growing-relation = {
      expr = (edgesAt false [ (promoting { left = "a"; }) ]).promoted;
      expectedError.msg = exactly "gen-program.ruleEdges: the relation is still growing (complete = false), so a node set read from it would assert a negative for every absent candidate that a later pass may still falsify; read `promoted` from the pass that closes the relation, or one membership's answer through the model's `resolve`";
    };
    test-rule-edges-refuses-reached-and-promoted-at-a-growing-relation = {
      expr =
        (edgesAt false [
          (promoting { left = "a"; })
          {
            head = "r:a:b";
            relata = ab;
            label = "r";
          }
        ]).reached;
      expectedError.msg = exactly "gen-program.ruleEdges: the relation is still growing (complete = false), so an edge or node set read from it would assert a negative for every absent candidate that a later pass may still falsify; read `reached`, `declined` and `promoted` from the pass that closes the relation, or one membership's answer through the model's `resolve`";
    };
    test-rule-edges-refuses-a-promotion-of-other-declarations = {
      expr =
        (genProgram.ruleEdges (modelOf true [
          {
            head = "t:a:b";
            relata = ab;
          }
        ]) [ (promoting { left = "a"; }) ]).promoted;
      expectedError.msg = exactly "gen-program.ruleEdges: 's:a:b' is promoted by a declaration that is not a rule of this model; the model was solved from other declarations, so it cannot answer for these";
    };

    test-rule-edges-refuses-an-empty-model-operand = {
      expr = (genProgram.ruleEdges { } opLabelled).reached;
      expectedError.msg = exactly (
        refusals.missingField "gen-program.ruleEdges: the `model` operand (a gen-program result record)" [
          "complete"
          "resolve"
          "rules"
        ] "complete"
      );
    };
    test-rule-edges-refuses-a-non-attrset-model-operand = {
      expr = (genProgram.ruleEdges 5 opLabelled).reached;
      expectedError.msg = exactly (
        refusals.recordNotASet "gen-program.ruleEdges: the `model` operand (a gen-program result record)" [
          "complete"
          "resolve"
          "rules"
        ] 1
      );
    };
    test-rule-edges-refuses-a-model-whose-rules-is-not-a-set = {
      expr = (genProgram.ruleEdges (opModel // { rules = [ ]; }) opLabelled).reached;
      expectedError.msg = exactly "gen-program.ruleEdges: the `model` operand (a gen-program result record): field 'rules' must be an attrset, not a list";
    };
    test-adjudicate-refuses-an-empty-model-operand = {
      expr = (genProgram.adjudicate (opAdj // { model = { }; })).outcome;
      expectedError.msg = exactly (
        refusals.missingField "gen-program.adjudicate: the `model` operand (a gen-scope solved record)" [
          "trueAtoms"
          "undefinedAtoms"
        ] "trueAtoms"
      );
    };
    test-adjudicate-refuses-a-model-whose-undefined-atoms-is-not-a-list = {
      expr =
        (genProgram.adjudicate (
          opAdj
          // {
            model = opSolved // {
              undefinedAtoms = "s";
            };
          }
        )).outcome;
      expectedError.msg = exactly "gen-program.adjudicate: the `model` operand (a gen-scope solved record): field 'undefinedAtoms' must be a list of strings, not a string";
    };
    test-adjudicate-refuses-an-empty-program-operand = {
      expr = (genProgram.adjudicate (opAdj // { program = { }; })).outcome;
      expectedError.msg = exactly (
        refusals.missingField
          "gen-program.adjudicate: the `program` operand (a gen-scope program value, as `program` returns)"
          [ "atoms" "bodyArity" "dependency" "rules" "signs" "unaryBodies" ]
          "atoms"
      );
    };
    test-adjudicate-refuses-a-non-list-interpretation-operand = {
      expr = (genProgram.adjudicate (opAdj // { interpretation = null; })).outcome;
      expectedError.msg = exactly "gen-program.adjudicate: the `interpretation` operand must be a list, not a null";
    };
    test-mk-model-refuses-an-empty-solved-operand = {
      expr = (genProgram.mkModel (opMk // { solved = { }; })).condensationDepth;
      expectedError.msg = exactly (
        refusals.missingField "gen-program.mkModel: the `solved` operand (a gen-scope solved record)" [
          "condensationDepth"
          "converged"
          "falseAtoms"
          "provenance"
          "trueAtoms"
          "undefinedAtoms"
          "verdict"
        ] "condensationDepth"
      );
    };
    test-mk-model-refuses-a-solved-without-a-verdict = {
      expr =
        (genProgram.mkModel (opMk // { solved = removeAttrs opSolved [ "verdict" ]; })).condensationDepth;
      expectedError.msg = exactly (
        refusals.missingField "gen-program.mkModel: the `solved` operand (a gen-scope solved record)" [
          "condensationDepth"
          "converged"
          "falseAtoms"
          "provenance"
          "trueAtoms"
          "undefinedAtoms"
          "verdict"
        ] "verdict"
      );
    };
    test-mk-model-refuses-an-empty-program-operand = {
      expr = (genProgram.mkModel (opMk // { program = { }; })).condensationDepth;
      expectedError.msg = exactly (
        refusals.missingField
          "gen-program.mkModel: the `program` operand (a gen-scope program value, as `program` returns)"
          [ "atoms" "bodyArity" "dependency" "rules" "signs" "unaryBodies" ]
          "atoms"
      );
    };
    test-mk-model-refuses-a-non-set-adjudication-operand = {
      expr = (genProgram.mkModel (opMk // { adjudication = null; })).condensationDepth;
      expectedError.msg = exactly "gen-program.mkModel: the `adjudication` operand must be an attrset, not a null";
    };
    test-mk-model-refuses-a-non-boolean-complete-operand = {
      expr = (genProgram.mkModel (opMk // { complete = "s"; })).condensationDepth;
      expectedError.msg = exactly "gen-program.mkModel: the `complete` operand must be a boolean, not a string";
    };
    test-model-refuses-an-empty-program-operand = {
      expr = (genProgram.model (opModelArgs // { program = { }; })).complete;
      expectedError.msg = exactly (
        refusals.missingField
          "gen-program.model: the `program` operand (a gen-scope program value, as `program` returns)"
          [ "atoms" "bodyArity" "dependency" "rules" "signs" "unaryBodies" ]
          "atoms"
      );
    };
    test-model-refuses-a-non-list-interpretation-operand = {
      expr = (genProgram.model (opModelArgs // { interpretation = "s"; })).complete;
      expectedError.msg = exactly "gen-program.model: the `interpretation` operand must be a list, not a string";
    };
    test-model-refuses-a-non-boolean-complete-operand = {
      expr = (genProgram.model (opModelArgs // { complete = null; })).complete;
      expectedError.msg = exactly "gen-program.model: the `complete` operand must be a boolean, not a null";
    };
    test-codomain-breaches-refuses-an-empty-contract-operand = {
      expr = genProgram.codomainBreaches { } [ ];
      expectedError.msg = exactly (
        refusals.missingField
          "gen-program.codomainBreaches: the `contract` operand (a codomain `{ emits; binds; suppresses; }`)"
          [ "binds" "emits" "suppresses" ]
          "binds"
      );
    };
    test-codomain-breaches-refuses-a-binds-that-is-not-a-list-or-null = {
      expr = genProgram.codomainBreaches {
        emits = [ ];
        binds = "s";
        suppresses = [ ];
      } [ ];
      expectedError.msg = exactly "gen-program.codomainBreaches: the `contract` operand (a codomain `{ emits; binds; suppresses; }`): field 'binds' must be a list or null, not a string";
    };
    # ── the element form of an atom list (C-C): a non-string atom aborts the evaluator uncatchably, so it is refused here ──
    test-adjudicate-refuses-a-true-atom-that-is-not-a-string = {
      expr =
        (genProgram.adjudicate (
          opAdj
          // {
            model = opSolved // {
              trueAtoms = [ 5 ];
            };
          }
        )).outcome;
      expectedError.msg = exactly "gen-program.adjudicate: the `model` operand (a gen-scope solved record): field 'trueAtoms' must be a list of strings, not a list holding a int";
    };
    test-adjudicate-refuses-an-undefined-atom-that-is-not-a-string = {
      expr =
        (genProgram.adjudicate (
          opAdj
          // {
            model = opSolved // {
              undefinedAtoms = [ 5 ];
            };
          }
        )).outcome;
      expectedError.msg = exactly "gen-program.adjudicate: the `model` operand (a gen-scope solved record): field 'undefinedAtoms' must be a list of strings, not a list holding a int";
    };
    test-mk-model-refuses-a-true-atom-that-is-not-a-string-while-growing = {
      expr =
        (genProgram.mkModel (
          opMk
          // {
            complete = false;
            solved = opSolved // {
              trueAtoms = [ 5 ];
            };
          }
        )).condensationDepth;
      expectedError.msg = exactly "gen-program.mkModel: the `solved` operand (a gen-scope solved record): field 'trueAtoms' must be a list of strings, not a list holding a int";
    };
    test-mk-model-refuses-a-false-atom-that-is-not-a-string-when-complete = {
      expr =
        (genProgram.mkModel (
          opMk
          // {
            solved = opSolved // {
              falseAtoms = [ 5 ];
            };
          }
        )).condensationDepth;
      expectedError.msg = exactly "gen-program.mkModel: the `solved` operand (a gen-scope solved record): field 'falseAtoms' must be a list of strings, not a list holding a int";
    };

    # ── A THROW RAISED WHILE FORCING A SLOT PROPAGATES WITH ITS OWN MESSAGE (algebra spec §2.4,
    # umq1w amendment). `ci/tests/forcing-throws.nix` pins THAT the walk throws at each of the five
    # slots and that the wrong shape still refuses; WHICH message propagated is pinned here, to the
    # byte. Caught by `tryEval`, the author's text was lost and the refusal blamed a skeleton that
    # had no fault. nix-unit compares the error's message without its trace frames, so the slot's
    # context frame does not enter the anchored text.
    test-forcing-throw-clauses-through-body-propagates-the-authors-message = {
      expr =
        (genProgram.body {
          name = "umq1w";
          declared = null;
          clauses = builtins.concatMap (e: e.clauses) (
            builtins.attrValues {
              a.clauses = [ ];
              b = throw "umq1w registry entry b: the aspect web is broken, its port is missing";
            }
          );
        }).refused;
      expectedError.msg = exactly "umq1w registry entry b: the aspect web is broken, its port is missing";
    };
    test-forcing-throw-clauses-through-admit-propagates-the-authors-message = {
      expr =
        (genProgram.admit {
          name = "umq1w";
          declared = null;
          clauses = throw "umq1w admit: the clause list's source is broken";
        }).refused;
      expectedError.msg = exactly "umq1w admit: the clause list's source is broken";
    };
    test-forcing-throw-ctor-propagates-the-authors-message = {
      expr =
        (genProgram.emit {
          ctor = throw "umq1w ctor: the constructor's source is broken";
          kind = "k";
          payload = { };
        }).refused;
      expectedError.msg = exactly "umq1w ctor: the constructor's source is broken";
    };
    test-forcing-throw-suppress-target-propagates-the-authors-message = {
      expr =
        (genProgram.emit {
          ctor = "suppress";
          target = throw "umq1w target: the excluded policy's source is broken";
        }).refused;
      expectedError.msg = exactly "umq1w target: the excluded policy's source is broken";
    };
    test-forcing-throw-member-kind-propagates-the-authors-message = {
      expr =
        (genProgram.emit {
          ctor = "member";
          kind = throw "umq1w kind: the kind's source is broken";
          payload = { };
        }).refused;
      expectedError.msg = exactly "umq1w kind: the kind's source is broken";
    };
    test-forcing-throw-foreach-emit-propagates-the-authors-message = {
      expr =
        (genProgram.forEach {
          over = T.term.lit [ ];
          emit = throw "umq1w emit: the emitted skeletons' source is broken";
        }).refused;
      expectedError.msg = exactly "umq1w emit: the emitted skeletons' source is broken";
    };

    # A consumer that renders a refusal record's `message` into its own throw, as "every refusal
    # names the remedy" invites, on a literal whose value throws. The record's message is a string,
    # so the throw is CATCHABLE: `tryEval` catches it and the cell rethrows under a prefix of its
    # own. An uncatchable abort (interpolating a null message is one) dies with its own text, which
    # the anchored pattern rejects on every evaluator; `type` additionally pins the class where
    # nix-unit reads it (the evaluator-neutral runner does not print the class).
    test-lit-payload-throws-message-renders-catchably = {
      expr =
        let
          r = genProgram.body {
            name = "cell";
            declared = [ "thimble" ];
            clauses = [
              {
                ctor = "member";
                kind = "tuck";
                when = T.term.has "thimble";
                payload.description = T.term.lit (throw "lit-throws: the literal's source is broken");
              }
            ];
          };
          rendered = builtins.tryEval (throw "refused: ${r.message}");
        in
        if rendered.success then "unreachable" else throw "caught, then rethrown: refused: ${r.message}";
      expectedError = {
        type = "ThrownError";
        msg = exactly "caught, then rethrown: refused: a value in this clause's term fails when it is read (at its literal path []); Nix keeps only that it failed, not its message, so the value itself must be corrected";
      };
    };

    test-breach-refuses-undeclared-concludes = {
      expr =
        let
          end = r: if r.settled then r else end (pendingFix.call (_: pendingFix.nothing) [ ] r [ ]);
        in
        (end (
          pendingFix.call (_: pendingFix.nothing) [ ] null [
            (pendingFix.app { } "clock" ({ desk, ... }: [ (pendingFix.v.say "calm") ]))
          ]
        )).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: 'clock' at 'p' concludes 'says:calm@p', and `pending.effects` (held) says that it never does";
    };

    test-pending-fact-collision-with-rule-is-refused = {
      expr =
        let
          r = pendingFix.call (_: pendingFix.nothing) [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ] null [ ];
        in
        pendingFix.model [
          {
            head = "may:late@p";
            when = pendingFix.t.always;
            relata = [ ];
          }
        ] r;
      expectedError.msg = exactly "gen-program: `pending.fact` head 'may:late@p' is already the head of another rule; one atom is one fact";
    };

    test-pending-fact-collision-with-abnormality-is-refused = {
      expr =
        let
          names = pendingFix.v.names // {
            inherit (pendingFix.v) suppliedFact;
            pending = {
              fact =
                { policy, at }:
                {
                  head = "ab:clock@p";
                  relata = [ ];
                };
              effects = pendingFix.anything;
              bodies = [
                {
                  policy = "late";
                  at = "p";
                  when = pendingFix.t.always;
                }
              ];
            };
          };
          end =
            r: if r.settled then r else end (genProgram.instanceDeclarations (names // { prior = r; }) [ ]);
        in
        (end (
          genProgram.instanceDeclarations names [
            (pendingFix.app { } "clock" ({ desk, ... }: [ (pendingFix.v.say "calm") ]))
          ]
        )).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: 'ab:clock@p' is named both as `pending.fact` for 'late' at 'p' and as an abnormality; one atom is one fact";
    };

    test-mkModel-refuses-solution-without-pending-undefined = {
      expr =
        let
          r = pendingFix.call (_: pendingFix.nothing) [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ] null [ ];
          p = genProgram.program [ ] r.declarations;
          plain = genProgram.program [ ] [ ];
          solved = scope.solve [ ] plain;
        in
        genProgram.mkModel {
          program = p;
          inherit solved;
          adjudication = genProgram.adjudicate {
            program = plain;
            model = solved;
            interpretation = [ ];
          };
          complete = true;
        };
      expectedError.msg = exactly "gen-program.mkModel: `solved` was solved without the program's pending facts ('gen-program:open' has verdict 'false', expected 'undefined'); pass `program.pending.undefined` as undefined in `interpretation` before solving, or call `model`";
    };

    test-prior-with-held-bodies-refuses-omitting-pending = {
      expr =
        let
          r = pendingFix.call (_: pendingFix.nothing) [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ] null [ ];
        in
        (genProgram.instanceDeclarations (
          pendingFix.v.names
          // {
            inherit (pendingFix.v) suppliedFact;
            prior = r;
          }
        ) [ ]).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: `prior` held pending bodies, so this call cannot omit `pending`";
    };

    test-prior-with-held-bodies-refuses-omitting-held-body = {
      expr =
        let
          r = pendingFix.call (_: pendingFix.nothing) [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ] null [ ];
        in
        (pendingFix.call (_: pendingFix.nothing) [ ] r [ ]).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: 'late' at 'p' was held in `prior` and is neither held nor applied here";
    };

    test-prior-with-held-body-lost-at-round-two-of-four = {
      expr =
        let
          b0 = { desk, ... }: [ (pendingFix.v.give { n0 = 1; }) ];
          b1 =
            {
              desk,
              n0 ? null,
              ...
            }:
            if n0 != null then [ (pendingFix.v.give { n1 = 1; }) ] else [ ];
          b2 =
            {
              desk,
              n1 ? null,
              ...
            }:
            if n1 != null then [ (pendingFix.v.say "done") ] else [ ];
          fx = pendingFix.anything;
          h = [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ];
          r1 = pendingFix.call fx h null [
            (pendingFix.app { } "b0" b0)
            (pendingFix.app { } "b1" b1)
            (pendingFix.app { } "b2" b2)
          ];
          # Drop `late` at round 2 of 4 while views are still firing (still not settled).
          r2 = pendingFix.call fx [ ] r1 [ ];
        in
        r2.settled;
      expectedError.msg = exactly "gen-program.instanceDeclarations: 'late' at 'p' was held in `prior` and is neither held nor applied here";
    };

    test-effects-rejects-bad-binds = {
      expr =
        (pendingFix.call
          (_: {
            binds = 42;
            suppresses = [ ];
            concludes = [ ];
          })
          [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ]
          null
          [ ]
        ).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: `pending.effects` `binds` must be null, a list of strings, or `{ except = <list>; }`, got int";
    };

    # `late` listed the name and not the head; nobody gave under it before. So what rested on its absence is not taken
    # back without a word.
    test-a-giver-under-a-head-that-he-did-not-name-is-refused-when-he-is-applied = {
      expr =
        let
          names = views.names // {
            inherit (views) suppliedFact;
            fact = x: {
              head = if x.ctor == "member" then "gives:${builtins.toJSON x.payload}@${x.at}" else "says@${x.at}";
              relata = [ ];
            };
          };
          call =
            bodies: prior:
            genProgram.instanceDeclarations (
              names
              // {
                inherit prior;
                pending = pendingFix.pending (_: {
                  binds = [ "colour" ];
                  suppresses = [ ];
                  concludes = [ ];
                }) bodies;
              }
            );
          end = bodies: r: if r.settled then r else end bodies (call bodies r [ ]);
          held = [
            {
              policy = "late";
              at = "p";
              when = pendingFix.t.always;
            }
          ];
        in
        (end [ ] (
          call [ ] (end held (call held null [ ])) [
            (pendingFix.app { } "late" ({ desk, ... }: [ (views.give { colour = "dark"; }) ]))
          ]
        )).declarations;
      expectedError.msg = exactly "gen-program.instanceDeclarations: 'late' at 'p' gives under the head 'gives:{\"colour\":\"dark\"}@p', which nobody gave under before, and `pending.effects` (held) does not name it in `concludes`";
    };
  };
}
