# PROGRAMS WHOSE FIRINGS GIVE NAMES, asked with `supplies`. A program is a set of bodies: a closure, or a
# list of clauses (terms). It is asked at two places at once: `p` has every body, `q` all but the one named
# `no`, so each cell shows two askers and an answer that crossed over would show.
{
  genProgram,
  prelude,
  scope,
  algebra,
  identity,
  T,
}:
let
  cl = import ./closures.nix { inherit genProgram prelude T; };
  t = T.term;
  inherit (builtins) attrNames isList;

  give = payload: {
    ctor = "member";
    kind = "k";
    inherit payload;
  };
  say = said: {
    ctor = "deliver";
    payload = { inherit said; };
  };
  strike = target: {
    ctor = "suppress";
    inherit target;
  };
  # The same as clauses of terms, each under its own condition.
  gives = when: payload: give payload // { inherit when; };
  says = when: said: say said // { inherit when; };
  strikes = when: target: strike target // { inherit when; };

  names = {
    fact = v: {
      head = if v.ctor == "member" then "gives:${v.firing}" else "says:${v.payload.said}@${v.at}";
      relata = [ ];
    };
    abnormal =
      { policy, at }:
      {
        head = "ab:${policy}@${at}";
        relata = [ ];
      };
    supplies = [ "k" ];
  };
  suppliedFact =
    { name, at }:
    {
      head = "given:${name}@${at}";
      relata = [ ];
    };

  app =
    {
      at ? "p",
      context ? {
        desk = "d";
      },
      declared ? null,
      sources ? { },
    }:
    name: f:
    {
      body = genProgram.body {
        inherit name declared;
        clauses = if isList f then f else [ (cl.clause (cl.required f) (cl.idOf name f)) ];
      };
      inherit at context;
      when = t.always;
      sources = builtins.mapAttrs (n: _: cl.sourceOf n) context // sources;
    }
    // (if isList f then { } else { door = cl.doorOf { ${name} = f; }; });
  apps = o: bodies: map (n: app o n bodies.${n}) (attrNames bodies);

  settle =
    calls: names: prior: applications:
    (scope.ascend {
      members = [ "r" ];
      bottomOf = _: genProgram.instanceDeclarations (names // { inherit prior; }) applications;
      advance = v: { r = genProgram.instanceDeclarations (names // { prior = v.r; }) [ ]; };
      settledBy =
        _: _: r:
        r.settled;
      bound = builtins.genList (i: i) calls;
    }).values.r;
  solve = r: cl.late.solve null true r.declarations;
  # Every row that the calls up to `r` fired.
  rowsOf =
    r:
    let
      go = link: if link == null then [ ] else go link.earlier ++ link.fired;
    in
    go r.__views.rows;
  # What is said at `at`: "true ones | open ones".
  heard =
    m: at:
    let
      of =
        as:
        builtins.concatStringsSep " " (
          builtins.sort builtins.lessThan (
            builtins.concatMap (
              a:
              let
                r = builtins.match "says:(.*)@${at}" a;
              in
              if r == null then [ ] else r
            ) as
          )
        );
    in
    of m.trueAtoms + (if of m.undefinedAtoms == "" then "" else " | ${of m.undefinedAtoms}");
  caught =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  both =
    m:
    map (heard m) [
      "p"
      "q"
    ];
  # `o`: options of `app` for both places, and `calls`.
  placesOf =
    o: bodies:
    apps (o // { at = "p"; }) bodies ++ apps (o // { at = "q"; }) (removeAttrs bodies [ "no" ]);
  askWith =
    o: bodies:
    caught (
      both (solve (settle (o.calls or 24) names null (placesOf (removeAttrs o [ "calls" ]) bodies)))
    );
  ask = askWith { };

  # ── values ──
  registry = {
    revision = "1";
    members = {
      plus = a: (v: v + a.n);
      show = a: (_: a.s);
    };
  };
  built = algebra.mkIntensional identity.hashIdentity registry;
  drv = prio: {
    type = "derivation";
    outPath = "/x";
    inherit prio;
  };
  withContext = builtins.toFile "text" "text";
  bare = builtins.unsafeDiscardStringContext withContext;
  textOf = s: if builtins.hasContext s then "with" else "without";
in
{
  inherit
    app
    apps
    ask
    askWith
    bare
    both
    built
    caught
    cl
    drv
    give
    gives
    names
    placesOf
    rowsOf
    say
    says
    settle
    solve
    strike
    strikes
    suppliedFact
    t
    textOf
    withContext
    ;
}
