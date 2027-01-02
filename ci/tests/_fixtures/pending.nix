# BODIES THAT ARE LISTED AND NOT APPLIED, asked in turns: a caller that holds every body, applies those that
# `demand` names and asks again. A body is a closure; one that throws is caught by the caller's own door, which
# marks the firing (`lost`), and only the mark reaches the library.
{
  genProgram,
  prelude,
  scope,
  algebra,
  identity,
  T,
}:
let
  v = import ./views.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  inherit (v) t;
  inherit (builtins)
    attrNames
    elem
    filter
    genList
    length
    ;
  said = word: "says:${word}@p";
  # What no body of these programs gives: the place's own name.
  anything = _: { binds.except = [ "desk" ]; };
  nothing = {
    binds = [ ];
    suppresses = [ ];
    concludes = [ ];
  };
  pending = effects: bodies: {
    inherit bodies effects;
    fact =
      { policy, at }:
      {
        head = "may:${policy}@${at}";
        relata = [ ];
      };
    unknown = view: view ? payload.lost;
  };
  app =
    when: name: f:
    let
      a = v.app { } name f;
    in
    a
    // {
      when = when.${name} or t.always;
      door =
        args:
        let
          r = a.door args;
          tried = builtins.tryEval (builtins.deepSeq r.right.output r);
        in
        if tried.success then
          tried.value
        else
          {
            right = {
              output = [
                {
                  ctor = "deliver";
                  payload.lost = true;
                }
              ];
              scope = { };
            };
          };
    };
  call =
    effects: held: prior:
    genProgram.instanceDeclarations (
      v.names
      // {
        inherit prior;
        inherit (v) suppliedFact;
        pending = pending effects held;
      }
    );
  model =
    extra: r:
    genProgram.model {
      program = genProgram.program [ ] (r.declarations ++ extra);
      interpretation = [ ];
      complete = true;
      prior = null;
    };
  # `bodies`; `when` and `effects` by body; `extra`, declarations of the caller's own; `asked`, words or atoms.
  turns =
    {
      bodies,
      when ? { },
      effects ? anything,
      extra ? [ ],
      asked,
    }:
    let
      heldOf =
        on:
        map (policy: {
          inherit policy;
          at = "p";
          when = when.${policy} or t.always;
        }) (filter (n: !(elem n on)) (attrNames bodies));
      step =
        s:
        if s.done then
          s
        else if !s.r.settled then
          s // { r = call effects (heldOf s.on) s.r [ ]; }
        else
          let
            m = model extra s.r;
            whom = genProgram.demand m asked;
            next = map (b: b.policy) whom.apply;
            on = s.on ++ next;
          in
          s
          // {
            inherit m on;
            inherit (whom) because;
            models = s.models ++ [ m ];
            done = next == [ ];
            r =
              if next == [ ] then s.r else call effects (heldOf on) s.r (map (n: app when n bodies.${n}) next);
          };
    in
    (scope.ascend {
      members = [ "r" ];
      bottomOf = _: {
        on = [ ];
        models = [ ];
        done = false;
        r = call effects (heldOf [ ]) null [ ];
      };
      advance = s: { r = step s.r; };
      settledBy =
        _: _: s:
        s.done;
      bound = genList (i: i) (30 + 4 * length (attrNames bodies));
    }).values.r;
  # The same place with every body applied in the first call.
  whole =
    {
      bodies,
      when ? { },
      effects ? anything,
      extra ? [ ],
      ...
    }:
    model extra
      (scope.ascend {
        members = [ "r" ];
        bottomOf = _: call effects [ ] null (map (n: app when n bodies.${n}) (attrNames bodies));
        advance = s: { r = call effects [ ] s.r [ ]; };
        settledBy =
          _: _: r:
          r.settled;
        bound = genList (i: i) 30;
      }).values.r;
  flag =
    m: atom:
    let
      r = m.resolve atom;
    in
    if r.flag == "T" then (if r.included then "yes" else "no") else r.flag;
  # An answer, with who was applied and who may still speak.
  ask =
    o:
    let
      s = turns (o // { asked = map said o.asked; });
    in
    {
      answers = map (w: flag s.m (said w)) o.asked;
      applied = builtins.sort builtins.lessThan s.on;
      pending = map (p: p.policy) s.m.pending;
    };
in
{
  inherit
    anything
    app
    ask
    call
    flag
    model
    nothing
    pending
    said
    t
    turns
    v
    whole
    ;
}
