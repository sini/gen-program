# A THROW RAISED WHILE FORCING A SLOT IS THE AUTHOR'S ERROR, NOT THIS GRAMMAR'S REFUSAL.
#
# The walk forces five slots to weak head normal form to ask a shape question: `clauses` (a list),
# `ctor` (a member of the closed enum), a `suppress` target (a string), a `member` kind (a string)
# and a `forEach` emit (a list). A value of the wrong shape is refused by name; a catchable throw
# raised while forcing the slot is an error in what the declaration depends on, and it propagates
# with its own message under a context frame naming the slot (algebra spec §2.4, umq1w amendment).
# R3's payload spine is the one exception, by ruling: there does-not-force is itself the
# violation, pinned by `bodyRefusals.test-v3-…`.
#
# Two halves per slot, in one run:
#   - the WRONG SHAPE still refuses under the slot's code (the structural arm was not dropped);
#   - a THROW at the slot leaves the walk as a throw, never as a tagged value. `tryEval` still
#     catches it as a throw, so the boolean is `success = false`. WHICH message propagated is a
#     claim about the text, held in `ci/tests-error.nix` (`test-forcing-throw-…`).
# And four laziness cells: `declared` is tested before `clauses` is forced, so an invalid `declared`
# refuses without touching a throwing clause list; and at `kind`, a `suppress` target and a
# `forEach` emit the out-of-row test runs first, so an extra field refuses without forcing the slot.
{
  genProgram,
  T,
  ...
}:
let
  t = T.term;
  gp = genProgram;
  code = r: if builtins.isAttrs r && (r.refused or false) then r.code else "admitted";
  refusalOf = r: {
    inherit (r) refused code witness;
  };
  refusalOf' = r: {
    inherit (r) code witness;
  };
  outOfRow = {
    code = "policy-body/skeleton-malformed";
    witness = [ "extra1" ];
  };
  bodyOf =
    declared: clauses:
    gp.body {
      name = "cell";
      inherit declared clauses;
    };
  # The slot's error, in the shape stage 2 met it: a registry walk whose entry throws, so the throw
  # fires at the weak head normal form of `clauses` and nowhere earlier.
  thrown = throw "forcing-throws: an author's own error, raised while the slot was forced";
  registryClauses = builtins.concatMap (e: e.clauses) (
    builtins.attrValues {
      a.clauses = [ ];
      b = thrown;
    }
  );
  # A throw leaves the walk as a throw: `tryEval` sees no value. Reading `.refused` forces the
  # walk's answer to weak head normal form, which is where a tagged refusal would appear.
  propagates = r: !(builtins.tryEval r.refused).success;
in
{
  flake.tests.forcingThrows = {
    # ── `clauses` (bodyCore) ──
    test-a-clause-list-that-is-not-a-list-is-skeleton-malformed = {
      expr = code (bodyOf null "not a list");
      expected = "policy-body/skeleton-malformed";
    };
    test-admit-refuses-a-clause-list-that-is-not-a-list-as-skeleton-malformed = {
      expr = code (
        gp.admit {
          name = "cell";
          declared = null;
          clauses = "not a list";
        }
      );
      expected = "policy-body/skeleton-malformed";
    };
    test-a-throw-forcing-clauses-through-body-propagates = {
      expr = propagates (bodyOf null registryClauses);
      expected = true;
    };
    test-a-throw-forcing-clauses-through-admit-propagates = {
      expr = propagates (
        gp.admit {
          name = "cell";
          declared = null;
          clauses = registryClauses;
        }
      );
      expected = true;
    };
    test-an-invalid-declared-refuses-before-a-throwing-clause-list-is-forced = {
      expr = refusalOf (bodyOf 42 thrown);
      expected = {
        refused = true;
        code = "policy-body/skeleton-malformed";
        witness = "declared";
      };
    };

    # ── laziness at the sibling slots: the out-of-row test precedes each slot's own test, so a
    # skeleton or iteration carrying an extra field refuses by it without forcing a throwing slot ──
    test-an-out-of-row-field-refuses-before-a-throwing-member-kind-is-forced = {
      expr = refusalOf' (
        gp.emit {
          ctor = "member";
          kind = thrown;
          payload = { };
          extra1 = 1;
        }
      );
      expected = outOfRow;
    };
    test-an-out-of-row-field-refuses-before-a-throwing-suppress-target-is-forced = {
      expr = refusalOf' (
        gp.emit {
          ctor = "suppress";
          target = thrown;
          extra1 = 1;
        }
      );
      expected = outOfRow;
    };
    test-an-out-of-row-field-refuses-before-a-throwing-foreach-emit-is-forced = {
      expr = refusalOf' (
        gp.forEach {
          over = t.lit [ ];
          emit = thrown;
          extra1 = 1;
        }
      );
      expected = outOfRow;
    };

    # ── `ctor` (walkSkeleton) ──
    test-a-ctor-that-is-not-a-string-is-constructor-not-manifest = {
      expr = code (
        gp.emit {
          ctor = 1;
          kind = "k";
          payload = { };
        }
      );
      expected = "policy-body/constructor-not-manifest";
    };
    test-a-throw-forcing-ctor-propagates = {
      expr = propagates (
        gp.emit {
          ctor = thrown;
          kind = "k";
          payload = { };
        }
      );
      expected = true;
    };

    # ── a `suppress` target ──
    test-a-suppress-target-that-is-not-a-string-is-exclude-target-unfixed = {
      expr = code (
        gp.emit {
          ctor = "suppress";
          target = 1;
        }
      );
      expected = "policy-body/exclude-target-unfixed";
    };
    test-a-throw-forcing-a-suppress-target-propagates = {
      expr = propagates (
        gp.emit {
          ctor = "suppress";
          target = thrown;
        }
      );
      expected = true;
    };

    # ── a `member` kind ──
    test-a-member-kind-that-is-not-a-string-is-skeleton-malformed = {
      expr = refusalOf (
        gp.emit {
          ctor = "member";
          kind = 1;
          payload = { };
        }
      );
      expected = {
        refused = true;
        code = "policy-body/skeleton-malformed";
        witness = "kind";
      };
    };
    test-a-throw-forcing-a-member-kind-propagates = {
      expr = propagates (
        gp.emit {
          ctor = "member";
          kind = thrown;
          payload = { };
        }
      );
      expected = true;
    };

    # ── a `forEach` emit ──
    test-a-foreach-emit-that-is-not-a-list-is-skeleton-malformed = {
      expr = code (
        gp.forEach {
          over = t.lit [ ];
          emit = 1;
        }
      );
      expected = "policy-body/skeleton-malformed";
    };
    test-a-throw-forcing-a-foreach-emit-propagates = {
      expr = propagates (
        gp.forEach {
          over = t.lit [ ];
          emit = thrown;
        }
      );
      expected = true;
    };
  };
}
