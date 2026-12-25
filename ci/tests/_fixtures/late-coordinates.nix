# COORDINATES THAT ARRIVE AT A LATER PASS — bodies that fire because a coordinate is absent, each
# solved twice: pass by pass over a growing context, every pass resubmitting every earlier pass's
# declarations as `prior` requires, and in one pass over the final context. `both` returns the two
# answers without the atoms the `suppliedFact` namer names, so a cell states their agreement and the
# answer itself.
{ genProgram, T }:
let
  t = T.term;
  gp = genProgram;
  inherit (builtins)
    concatLists
    elemAt
    filter
    genList
    length
    listToAttrs
    sort
    ;

  names = {
    fact = v: {
      head = "${v.payload.f or v.policy}@${v.at}";
      relata = [ ];
    };
    abnormal =
      { policy, at }:
      {
        head = "ab:${policy}@${at}";
        relata = [ ];
      };
  };
  suppliedFact =
    { name, at }:
    {
      head = "ctx:${name}@${at}";
      relata = [ ];
    };
  named = names // {
    inherit suppliedFact;
  };

  declared = [
    "x"
    "y"
    "z"
  ];
  sources = listToAttrs (
    map (name: {
      inherit name;
      value = "s:${name}";
    }) declared
  );
  body =
    name: clauses:
    gp.body {
      inherit name clauses declared;
    };
  mem = f: when: {
    ctor = "member";
    kind = "k";
    inherit when;
    payload.f = t.lit f;
  };
  sup = target: when: {
    ctor = "suppress";
    inherit target when;
  };
  no = n: t.not (t.has n);

  c1.x = 1;
  c2 = c1 // {
    y = 1;
  };
  pin = body "pin" [ (mem "f" (no "y")) ];
  other = body "other" [ (mem "g" (t.has "x")) ];

  appAt = at: context: body: {
    inherit
      at
      body
      context
      sources
      ;
    when = t.always;
  };
  app = appAt "p";
  fire =
    names: context: bodies:
    (gp.instanceDeclarations names (map (app context) bodies)).declarations;
  solve =
    prior: complete: declarations:
    gp.model {
      program = gp.program [ ] declarations;
      interpretation = [ ];
      inherit complete prior;
    };
  staged =
    names: ctxs: bodies:
    let
      n = length ctxs;
      go =
        i: earlier: prior:
        let
          declarations = earlier ++ fire names (elemAt ctxs i) bodies;
          m = solve prior (i == n - 1) declarations;
        in
        if i == n - 1 then m else go (i + 1) declarations m;
    in
    go 0 [ ] null;
  single =
    names: ctxs: bodies:
    solve null true (fire names (elemAt ctxs (length ctxs - 1)) bodies);
  own =
    m:
    let
      keep = as: sort (a: b: a < b) (filter (a: builtins.substring 0 4 a != "ctx:") as);
    in
    {
      t = keep m.trueAtoms;
      u = keep m.undefinedAtoms;
    };
  both = ctxs: bodies: {
    staged = own (staged named ctxs bodies);
    single = own (single named ctxs bodies);
  };

  # Three bodies, each needing or forbidding coordinates and possibly suppressing the next, at a
  # context that grows twice. Deterministic in `seed`.
  hex = listToAttrs (
    genList (i: {
      name = builtins.substring i 1 "0123456789abcdef";
      value = i;
    }) 16
  );
  randomProgram =
    seed:
    let
      h = builtins.hashString "sha256" "passes-${toString seed}";
      r = i: hex.${builtins.substring i 1 h};
      literals =
        o:
        concatLists (
          genList (
            i:
            let
              v = r (o + i);
              n = elemAt declared i;
            in
            if v < 4 then
              [ (t.has n) ]
            else if v < 9 then
              [ (no n) ]
            else
              [ ]
          ) 3
        );
      bodyAt =
        i:
        let
          o = 2 + i * 8;
        in
        body "q${toString i}" (
          [ (mem (if r o < 8 then "f" else "g") (t.all (literals (o + 1)))) ]
          ++ (
            if r (o + 4) < 6 then
              [ (sup "q${toString (if i == 2 then 0 else i + 1)}" (t.all (literals (o + 5)))) ]
            else
              [ ]
          )
        );
      upTo =
        k:
        listToAttrs (
          concatLists (
            genList (
              i:
              if r (30 + i) < k then
                [
                  {
                    name = elemAt declared i;
                    value = 1;
                  }
                ]
              else
                [ ]
            ) 3
          )
        );
    in
    {
      ctxs = [
        (upTo 4)
        (upTo 8)
        (upTo 13)
      ];
      bodies = genList bodyAt 3;
    };
in
{
  inherit
    app
    appAt
    body
    both
    c1
    c2
    suppliedFact
    declared
    fire
    mem
    named
    names
    no
    other
    own
    pin
    randomProgram
    single
    solve
    sources
    staged
    sup
    t
    ;
}
