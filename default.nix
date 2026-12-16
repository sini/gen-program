# Standalone (non-flake) entry. Flake consumers should use the `.lib` output.
#
# THREE CHANNELS, ONE PRECEDENCE, AND NONE OF THEM IS A PROBE. A named formal per dependency wins;
# the `inputs` bag is next, tested by attrset membership so a supplied-but-throwing value throws as
# ITSELF rather than falling back; the default is resolved from `./flake.lock`, read as local
# data.
# An argument this root does not declare is refused by name through the shared check
# (`prelude.checkOptions`), catchably and before any other dependency is forced: loud, never a
# silent drop. The accepted set is the root's own formals (`functionArgs entry`), so it cannot
# drift from them. The check reaches top-level names only: the `inputs` bag is open, so a bag key
# naming no dependency is not refused and that dependency keeps its default.
#
# THE PIN SOURCE IS THE ROOT `flake.lock`, NOT `ci/flake.lock` (owner-ruled Arm A, 2026-09-16).
# gen-program now declares both dependencies as flake inputs, so a root lock
# exists and is what `import ./. { }` resolves through — the ci lock is the test graph's own pin
# source and is no longer read by this file.
#
# AND THE DEFAULT BELOW STILL WALKS PATHS, NOT NAMES. `gen-scope` is a direct root input; `prelude`
# is ALSO now a direct root input (declared above), but its default segment is left as the
# multi-hop path THROUGH gen-scope (`gen-scope>gen-prelude`) rather than repointed at the new
# direct edge — repointing would pin the same dependency twice under two different resolution rules
# for no discharge. The directly-declared `gen-prelude` root input exists for a flake consumer
# applying this output by name (or an O4-shaped probe simulating one); this file's own standalone
# resolution never reads it.
#
# `src` AND `dep` ARE FORMALS, NOT `let` BINDINGS, AND THAT IS THE INJECTABLE RESOLVER SEAM. `src`
# is the only expression here that fetches; everything else reads the lock as data. A caller
# supplying `src = segs: throw "…"` therefore makes fetching IMPOSSIBLE for that application rather
# than merely absent. A `dep` bound in the `let` below would close over the `let`'s `src`, so the
# override would silently do nothing and the shim would fetch anyway, at rc 0.
#
# The `let` is OUTSIDE the lambda because a formal's default is evaluated in the FORMAL scope, which
# does not see a `let` in the body.
let
  lock = builtins.fromJSON (builtins.readFile ./flake.lock);
  # A direct edge IS the node key; a `follows` value is a PATH resolved segment by segment from this
  # lock's own root. Never by indexing `lock.nodes.<label>` — a last-segment shortcut reads a
  # different node. IT TAKES ITS LOCK AS AN ARGUMENT SO THAT THE ENTRY CELL CAN DRIVE THIS EXACT
  # BINDING ON A FIXTURE WHERE THE TWO RULES DISAGREE BY CONSTRUCTION; a resolver closed over this
  # library's own lock could only ever be compared against a second copy of itself. This is the ONE
  # declaration of the rule in this library — `ci/tests/entry.nix` reads this binding through the
  # record the body hands `wire`, instead of transcribing the fold a second time.
  resolve =
    lock:
    let
      following =
        node: inp:
        let
          v = (lock.nodes.${node}.inputs or { }).${inp};
        in
        if builtins.isString v then v else builtins.foldl' following lock.root v;
    in
    segs: builtins.foldl' following lock.root segs;
  # `fetch` IS THE SHIM'S WHOLE PATH-TO-STORE-PATH CONCERN, AND IT LEAVES THROUGH `wire`'s RECORD:
  # the resolver above, `node` (that resolver on this lock) and `locked` (a node's store path), so the
  # entry cells drive these exact bindings rather than a transcription of them.
  fetch = {
    inherit resolve;
    node = resolve lock;
    # A locked node's store path through the FIXED-OUTPUT form: once that path is valid, Nix returns it
    # without consulting its tarball cache. In a READ-WRITE evaluation `builtins.path` makes it valid:
    # upstream Nix, and Determinate with lazy trees on, leave a bare `fetchTarball` result unregistered,
    # so after `tarball-ttl` they re-check the URL on every eval (den #808). The fetch's own result is
    # what is returned: a read-only evaluation (`nix-instantiate --eval`) registers nothing, and
    # Determinate refuses to read the unregistered path `builtins.path` names there. `github` only, over
    # its exact key set; anything else refuses by name rather than falling back to `fetchTree`.
    locked =
      locked:
      if
        builtins.attrNames locked == [
          "lastModified"
          "narHash"
          "owner"
          "repo"
          "rev"
          "type"
        ]
        && locked.type == "github"
      then
        let
          tarball = builtins.fetchTarball {
            url = "https://github.com/${locked.owner}/${locked.repo}/archive/${locked.rev}.tar.gz";
            sha256 = locked.narHash;
          };
        in
        builtins.seq (builtins.path {
          name = "source";
          sha256 = locked.narHash;
          path = tarball;
        }) tarball
      else
        throw "gen-program: a locked node of type `${toString (locked.type or null)}` with attributes ${toString (builtins.attrNames locked)} has no fixed-output form here; refusing rather than falling back to fetchTree";
  };
  accepted = builtins.attrNames (builtins.functionArgs entry);
  entry =
    {
      inputs ? { },
      src ? segs: fetch.locked lock.nodes.${fetch.node segs}.locked,
      # Arity dispatch, because a dependency's root is a function at a shim'd library and a bare value
      # at a leaf, and neither `import p` nor `import p { }` is total over both.
      dep ?
        segs:
        let
          v = import (src segs);
        in
        if builtins.isFunction v then v { } else v,
      # `wire` IS THE THIRD SEAM, AND IT IS THE ONLY CHANNEL THIS FILE HAS FOR PUBLISHING ANYTHING
      # OUTWARD. Nix publishes WHETHER a formal has a default and never WHAT it is — a formal is an
      # INPUT channel and cannot carry a value out — so the one place a formal NAME and its resolved
      # PATH are both in scope is this file's argument TO `wire`, and the same argument is what carries
      # `fetch` out. `wire` RECEIVES `{ deps, fetch, lock }`; what reaches `./lib` is whatever `wire` then
      # does with it, and the default below — `{ deps, fetch, lock }: import ./lib deps` — is the only thing
      # that makes `deps` and `./lib`'s argument coincide. A cell injecting `dep = segs: segs` alongside
      # `wire = args: args` reads this shim's own formal-to-path map AND its own resolver, with nothing
      # fetched and no path and no fold restated by hand. The record destructures with no `...`, so a
      # drifted body shape is a loud error at the default rather than a silent drop.
      # Adding `wire` was a widening and broke no caller: the root's check accepts every formal
      # the root declares, and no caller passes one it does not.
      wire ?
        {
          deps,
          fetch,
          lock,
        }:
        import ./lib deps,
      prelude ?
        inputs.gen-prelude or (dep [
          "gen-scope"
          "gen-prelude"
        ]),
      scope ? inputs.gen-scope or (dep [ "gen-scope" ]),
      # The term algebra and ADR-0034's one minting authority, both dependency-free leaves taken
      # directly, as gen-scope takes `identity`.
      algebra ? inputs.gen-algebra or (dep [ "gen-algebra" ]),
      identity ? inputs.gen-identity or (dep [ "gen-identity" ]),
      ...
    }@args:
    # THE CHECK RUNS FIRST, with this root's own resolved `prelude`, so an unknown argument is refused
    # before `forced` resolves or fetches any other dependency.
    builtins.seq (prelude.checkOptions "gen-program" accepted args) (
      # THE BODY IS EAGER, AND THAT IS WHAT MAKES THE ENTRY CELL TOTAL RATHER THAN PARTIAL. `forced` forces
      # every wired dependency to WHNF before `./lib` sees it, so a default that cannot resolve is loud AT
      # THE BOUNDARY rather than wherever a consumer first reaches an attribute. Without it a force of this
      # root reaches only the dependencies the published surface happens to be derived from — and
      # `builtins.deepSeq` cannot make up the difference, because it does not enter a lambda. Measured at
      # this library, whose surface is lambdas end to end: a pure force of the landed body reached 0 of its
      # 2 dependency paths, and the cell that stood here had to CALL the library over a bespoke workload to
      # reach the resolver at all. With the eager body a WHNF force of the root reaches both, whatever the
      # published surface's shape.
      #
      # THE FORCE STOPS AT WHNF DELIBERATELY: `builtins.seq` of an attrset does not force its members, so
      # this reaches each dependency's root VALUE and never a member of it. A library that deliberately
      # refuses to build some member is therefore not an exception to it.
      let
        deps = {
          inherit
            prelude
            scope
            algebra
            identity
            ;
        };
        forced = builtins.deepSeq (builtins.mapAttrs (_: builtins.typeOf) deps) null;
      in
      builtins.seq forced (wire {
        inherit deps fetch lock;
      })
    );
in
entry
