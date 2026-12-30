# ORACLE O4 — a relatum missing from the frozen set FAILS TO RESOLVE, and the refusal that fires is
# the UNRESOLVED-RELATUM one.
#
# ★★ THE REFUSAL IS NOT A CYCLE DETECTOR. ADR-0033: "a same-pass reference CANNOT BE NAMED … there
# is no cycle check to run, because a stratum's in-flight output is not nameable from inside it."
# This door checks membership in the set it is given (ADR-0016 ruling 7: identifier→identity against
# the frozen set), and that the set is finished is the caller's duty. The last cells here hold both
# the staged use and what a set holding this pass's own node does.
#
# ★★ THE SECOND WITNESS IS WHAT SHOWS IT IS ONE MECHANISM AND NOT A SPECIAL CASE. A ROOT relatum
# refuses through the identical path, because nothing earlier minted it either. If the two
# refused by different paths they would be two mechanisms, and the same-pass one would be a
# detector after all.
#
# ★ THE OVER-BROAD CONTROL IS THE OTHER HALF. A construction that refused every relatum would pass
# every refusal cell here and would be useless — and worse, it would read as a false red. The
# cross-pass form must construct and resolve in the same run.
{
  genProgram,
  ...
}:
let
  # What strictly earlier passes settled. `earlier:node` is in it; nothing else is.
  frozen = [ "earlier:node" ];

  build =
    relata:
    genProgram.program frozen [
      {
        head = "promotes:${builtins.head (relata ++ [ "nothing" ])}";
        inherit relata;
      }
    ];

  refused = expr: !(builtins.tryEval (builtins.deepSeq expr expr)).success;

  # The three relata under test, all through the ONE published function whose result the refusal
  # renders. Asserting this rather than the message is what makes the CONTENT of each refusal
  # assertable at all: `tryEval` discards message text, so a suite of booleans alone would be
  # equally satisfied by a construction with one refusal in it.
  unresolvedFor =
    relata:
    genProgram.unresolvedRelata frozen [
      {
        head = "h";
        inherit relata;
      }
    ];

  hosts = [
    "host:a"
    "host:b"
  ];
  mint = {
    head = "user:x";
    relata = {
      on = "host:a";
    };
    pos = [ "hired:x" ];
    promote = "user";
  };
  hired = {
    head = "hired:x";
    relata = [ ];
  };
  audit = {
    head = "edge:x-b";
    relata = [
      "user:x"
      "host:b"
    ];
    label = "logs";
  };
  auditEdge = {
    from = "user:x";
    to = "host:b";
    label = "logs";
  };
  pass1 = genProgram.model {
    program = genProgram.program hosts [
      mint
      hired
    ];
    interpretation = [ ];
    complete = false;
    prior = null;
  };
  settled = hosts ++ builtins.filter (n: (pass1.resolve n).included) [ "user:x" ];
  decls = [
    mint
    hired
    audit
  ];
  pass2 = genProgram.model {
    program = genProgram.program settled decls;
    interpretation = [ ];
    complete = true;
    prior = pass1;
  };
in
{
  flake.tests.staging = {
    # ── THE SUBJECT: a relatum this pass would mint ──
    test-a-same-pass-relatum-does-not-resolve = {
      expr = refused (build [ "same-pass:node" ]);
      expected = true;
    };

    # THE REFUSAL'S CONTENT, as data: the IDENTIFIER, named. Not a cycle, not a pass.
    test-the-refusal-names-the-identifier-that-did-not-resolve = {
      expr = unresolvedFor [ "same-pass:node" ];
      expected = [ "same-pass:node" ];
    };

    # ── THE SECOND WITNESS: the root, through the identical path ──
    test-a-root-relatum-refuses-by-the-same-path = {
      expr = refused (build [ "root" ]);
      expected = true;
    };

    test-the-root-is-named-by-the-same-function-that-names-a-same-pass-reference = {
      expr = unresolvedFor [ "root" ];
      expected = [ "root" ];
    };

    # Both reach the refusal through ONE function over ONE frozen set — which is what makes them
    # one mechanism rather than a general rule and a special case. Asserted by running the two
    # together and getting both back from the same call.
    test-both-witnesses-are-named-by-one-call-over-one-frozen-set = {
      expr = unresolvedFor [
        "same-pass:node"
        "root"
      ];
      expected = [
        "same-pass:node"
        "root"
      ];
    };

    # ── THE OVER-BROAD CONTROL ──
    # The identical relation ACROSS passes constructs and resolves. Without this arm every cell
    # above passes against a construction that refuses everything.
    test-control-a-relatum-a-strictly-earlier-pass-settled-does-resolve = {
      expr = refused (build [ "earlier:node" ]);
      expected = false;
    };

    test-control-nothing-is-unresolved-in-the-cross-pass-form = {
      expr = unresolvedFor [ "earlier:node" ];
      expected = [ ];
    };

    # And the resolved form really produces a program, rather than merely failing to throw.
    test-control-the-cross-pass-form-yields-a-program-with-its-rule = {
      expr = (build [ "earlier:node" ]).rules;
      expected = [
        {
          head = "promotes:earlier:node";
          pos = [ ];
          neg = [ ];
        }
      ];
    };

    # ── THE TWO UNIVERSES STAY APART ──
    # Relata are IDENTIFIERS resolved against the frozen set; a rule's atoms are MEMBERSHIP FACTS.
    # A relatum must not become derivable just by being mentioned, or an identifier would acquire
    # a truth value.
    test-a-relatum-does-not-enter-the-herbrand-base = {
      expr = (build [ "earlier:node" ]).atoms;
      expected = [ "promotes:earlier:node" ];
    };

    # ── ONE PASS AFTER THE OTHER: the next pass's set is read off the settled one ──
    test-two-passes-the-second-relates-the-node-the-first-settled = {
      expr = {
        inherit settled;
        inherit ((genProgram.ruleEdges pass2 decls)) reached;
      };
      expected = {
        settled = [
          "host:a"
          "host:b"
          "user:x"
        ];
        reached = [ auditEdge ];
      };
    };

    test-control-over-the-earlier-set-alone-the-pass-is-refused = {
      expr = genProgram.unresolvedRelata hosts decls;
      expected = [ "user:x" ];
    };

    # ── A DOCUMENTED LIMIT: a set holding this pass's own node is answered ──
    # `user:x` is added by hand and nothing derives it, so the edge is reached from a node the same
    # pass does not promote. An honest later pass hands `program` arguments of the same shape, so
    # the door has nothing to refuse on.
    test-limit-a-set-holding-this-passes-own-node-is-answered = {
      expr =
        let
          inFlight = [
            mint
            audit
          ];
          model = genProgram.model {
            program = genProgram.program (hosts ++ [ "user:x" ]) inFlight;
            interpretation = [ ];
            complete = true;
            prior = null;
          };
        in
        {
          inherit ((genProgram.ruleEdges model inFlight)) reached promoted;
        };
      expected = {
        reached = [ auditEdge ];
        promoted = [ ];
      };
    };

    # A declaration relating nothing must SAY so: `relata` carries no default. At the door it is a
    # positional operand, so it is not among the published options, and
    # as data a record without it is refused by name (`ci/tests-error.nix`).
    test-relata-is-a-required-field-of-a-declaration = {
      expr = builtins.elem "relata" genProgram.declaration.__contract.optional;
      expected = false;
    };

    test-control-the-body-fields-are-optional-in-the-same-reading = {
      expr = builtins.filter (f: builtins.elem f genProgram.declaration.__contract.optional) [
        "pos"
        "neg"
        "head"
      ];
      expected = [
        "pos"
        "neg"
      ];
    };
  };
}
