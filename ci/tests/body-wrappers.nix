# A MODULE-SYSTEM WRAPPER AT A RECORD POSITION IS REFUSED BY NAME.
#
# A policy body is registration data the walk reads, never a module value a type merges, so no
# position of it discharges `mkIf`, `mkMerge`, `mkOverride` (`mkForce`, `mkDefault`) or `mkOrder`
# (`mkBefore`, `mkAfter`). Read as a record, a wrapper is refused for the keys it happens to carry: a
# skeleton "carries no `ctor` slot", a clause "carries none of" the discriminators, a body "is not
# the normal form". Each of those is true and names the wrong cause. Each record position tests the
# wrapper's `_type` first, before its constructor or discriminator test, and the walk refuses it
# `policy-body/wrapped`, naming the former the author wrote.
#
# One cell per former, each at a different record position the walk reads: `emit`'s skeleton, a
# `body` clause, `admit`'s whole body, a `forEach` emitted skeleton and the `forEach` clause itself.
# Each asserts the code, the witness (`_type`) and the former's NAME in the message. Beside them, the
# same records unwrapped are admitted, so a refusal here is the wrapper's and not the record's.
{
  genProgram,
  T,
  lib,
  prelude,
  ...
}:
let
  t = T.term;
  gp = genProgram;

  edge = {
    ctor = "edge";
    when = t.has "host";
    target = t.readCtx "host" [ ];
  };
  member = {
    ctor = "member";
    kind = "environment";
    payload = {
      environment = t.readCtx "item" [ ];
    };
  };
  eachEnvironment = emitted: {
    over = t.readCtx "environments" [ ];
    emit = [ emitted ];
  };
  bodyOf = clauses: {
    name = "wrapper-probe";
    declared = [
      "host"
      "environments"
    ];
    inherit clauses;
  };

  # The reading every cell asserts: the code, the witness, and whether the message names the former
  # and its `_type`.
  reading = former: type: r: {
    code = r.code or "admitted";
    witness = r.witness or null;
    names = prelude.hasInfix "`${former}` wrapper (`_type = \"${type}\"`)" (r.message or "");
  };
  wrappedAs = type: {
    code = "policy-body/wrapped";
    witness = type;
    names = true;
  };
  refusedOr = r: if builtins.isAttrs r && (r.refused or false) then r.code else "admitted";
in
{
  flake.tests.bodyWrappers = {
    # ── ONE CELL PER FORMER ──
    test-mkIf-around-an-emitted-skeleton-is-refused-naming-mkIf = {
      expr = reading "mkIf" "if" (gp.emit (lib.mkIf true edge));
      expected = wrappedAs "if";
    };
    test-mkForce-around-a-body-clause-is-refused-naming-mkForce = {
      expr = reading "mkForce" "override" (gp.body (bodyOf [ (lib.mkForce edge) ]));
      expected = wrappedAs "override";
    };
    test-mkMerge-around-a-whole-body-is-refused-at-admit-naming-mkMerge = {
      expr = reading "mkMerge" "merge" (
        gp.admit (
          lib.mkMerge [
            (bodyOf [ edge ])
          ]
        )
      );
      expected = wrappedAs "merge";
    };
    test-mkDefault-around-a-forEach-emitted-skeleton-is-refused-naming-mkDefault = {
      expr = reading "mkDefault" "override" (
        gp.body (bodyOf [ (eachEnvironment (lib.mkDefault member)) ])
      );
      expected = wrappedAs "override";
    };
    test-mkOverride-around-an-emitted-skeleton-is-refused-naming-mkOverride = {
      expr = reading "mkOverride" "override" (gp.emit (lib.mkOverride 900 edge));
      expected = wrappedAs "override";
    };
    test-mkOrder-around-a-forEach-clause-is-refused-naming-mkOrder = {
      expr = reading "mkOrder" "order" (gp.forEach (lib.mkOrder 700 (eachEnvironment member)));
      expected = wrappedAs "order";
    };
    test-mkBefore-around-a-body-clause-is-refused-naming-mkBefore = {
      expr = reading "mkBefore" "order" (gp.body (bodyOf [ (lib.mkBefore edge) ]));
      expected = wrappedAs "order";
    };

    # ── THE CONTROLS: THE SAME RECORDS, UNWRAPPED, ARE ADMITTED ──
    test-control-the-unwrapped-records-are-admitted-at-every-position = {
      expr = map refusedOr [
        (gp.emit edge)
        (gp.body (bodyOf [ edge ]))
        (gp.admit (bodyOf [ edge ]))
        (gp.body (bodyOf [ (eachEnvironment member) ]))
        (gp.forEach (eachEnvironment member))
      ];
      expected = [
        "admitted"
        "admitted"
        "admitted"
        "admitted"
        "admitted"
      ];
    };
    # The wrapper test reads `_type` and nothing else: a wrapper whose content throws is refused
    # without forcing it.
    test-the-wrapper-test-forces-nothing-but-its-type = {
      expr = (gp.emit (lib.mkIf true (throw "the wrapped content must not be forced"))).code;
      expected = "policy-body/wrapped";
    };
    # A record carrying a `_type` that is no module-system wrapper is read as a record: its key
    # is out of row, refused by name as before.
    test-control-a-non-wrapper-type-key-is-an-out-of-row-field = {
      expr = {
        inherit (gp.emit (edge // { _type = "option"; })) code witness;
      };
      expected = {
        code = "policy-body/skeleton-malformed";
        witness = [ "_type" ];
      };
    };
  };
}
