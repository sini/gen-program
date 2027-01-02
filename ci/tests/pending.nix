# WHO MAY STILL SPEAK (`pending` of `instanceDeclarations`, `demand`). A body that is listed and was not applied
# is a giver that may stand. The programs are of an editor: extensions that offer settings, switch one another
# off, or cannot be loaded. `ghost` aborts when it is applied, so a row that answers says that it was not.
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
  p = import ./_fixtures/pending.nix {
    inherit
      genProgram
      prelude
      scope
      algebra
      identity
      T
      ;
  };
  inherit (p)
    ask
    flag
    nothing
    said
    t
    v
    ;
  inherit (v) give say strike;
  cell = expected: expr: { inherit expr expected; };
  effects = rows: { policy, ... }: nothing // rows.${policy} or { };

  reader =
    {
      desk,
      size ? null,
      ...
    }:
    [ (say (if size == null then "small" else "size-${toString size}")) ];
  clock = { desk, ... }: [ (say "calm") ];
  giver = { desk, ... }: [ (give { size = 3; }) ];
  lost = { desk, ... }: throw "no licence";
  ghost = { desk, ... }: { }.cannotBeLoaded;
  # Nobody can say whether `x` is said: two strike one another.
  contest = {
    a = { desk, ... }: [ (strike "b") ];
    b =
      { desk, ... }:
      [
        (strike "a")
        (say "x")
      ];
  };
  contested = {
    a.suppresses = [ "b" ];
    b = {
      suppresses = [ "a" ];
      concludes = [ (said "x") ];
    };
  };

  extensions = {
    theme = { desk, ... }: [ (give { colour = "dark"; }) ];
    strict = { desk, ... }: [ (strike "ghost") ];
    status =
      {
        desk,
        colour ? "plain",
        ...
      }:
      [ (say "status-${colour}") ];
    inherit ghost lost;
  };
  extensionEffects = effects {
    theme.binds = [ "colour" ];
    strict.suppresses = [ "ghost" ];
    status.concludes = map said [
      "status-dark"
      "status-plain"
    ];
    ghost = {
      binds.except = [ "desk" ];
      concludes = null;
    };
    lost.binds = [ "font" ];
  };

  # Every yes of every turn must be one where everybody is heard. Sixteen places: what a contested body would do,
  # the sign of a condition, and a rule of the caller's own in between.
  places =
    builtins.concatMap
      (
        does:
        builtins.concatMap
          (
            sign:
            map
              (between: {
                bodies = contest // {
                  late = { desk, ... }: [ does.act ];
                  r = reader;
                  s = { desk, ... }: [ (strike "r") ];
                  q = clock;
                };
                when = {
                  late = t.has (said "x");
                  s = sign (t.has "own");
                  q = sign (t.has (said "loud"));
                };
                extra = [
                  {
                    head = "own";
                    relata = [ ];
                    when = between (t.has (said "loud"));
                  }
                ];
                effects = effects (
                  contested
                  // {
                    late = does.effects;
                    r.concludes = map said [
                      "small"
                      "size-3"
                    ];
                    s.suppresses = [ "r" ];
                    q.concludes = [ (said "calm") ];
                  }
                );
              })
              [
                t.not
                (x: x)
              ]
          )
          [
            t.not
            (x: x)
          ]
      )
      [
        {
          act = say "loud";
          effects.concludes = [ (said "loud") ];
        }
        {
          act = give { size = 3; };
          effects.binds = [ "size" ];
        }
        {
          act = strike "r";
          effects.suppresses = [ "r" ];
        }
        {
          act = strike "s";
          effects.suppresses = [ "s" ];
        }
      ];
  atoms =
    map said [
      "small"
      "size-3"
      "calm"
      "loud"
      "x"
    ]
    ++ [ "own" ];
  takenBack =
    place:
    let
      whole = p.whole place;
    in
    builtins.concatMap (
      asked:
      builtins.concatMap (m: builtins.filter (a: flag m a == "yes" && flag whole a != "yes") atoms)
        (p.turns (place // { asked = [ asked ]; })).models
    ) atoms;

  deep =
    concludes:
    (ask {
      bodies = contest // {
        c = clock;
        s = { desk, ... }: [ (strike "c") ];
        u = { desk, ... }: [ (strike "s") ];
        t = { desk, ... }: [ (strike "u") ];
      };
      when.t = t.has (said "x");
      asked = [ "calm" ];
      effects =
        o:
        let
          e = effects (
            contested
            // {
              c.concludes = [ (said "calm") ];
              s.suppresses = [ "c" ];
              u.suppresses = [ "s" ];
              t.suppresses = [ "u" ];
            }
          ) o;
        in
        e // { concludes = concludes e.concludes; };
    }).answers;

  # Two strings that `==` holds equal and that are two values here. The first one's giver is struck; `late`,
  # who is contested, would give it again.
  equalValues =
    let
      bodies = contest // {
        g0 = { desk, ... }: [ (give { text = v.bare; }) ];
        g1 = { desk, ... }: [ (give { text = v.withContext; }) ];
        s = { desk, ... }: [ (strike "g0") ];
        r =
          {
            desk,
            text ? null,
            ...
          }:
          [ (say (if text == null then "none" else v.textOf text)) ];
        late = { desk, ... }: [ (give { text = v.bare; }) ];
      };
      when.late = t.has (said "x");
      fx = effects (
        contested
        // {
          g0.binds = [ "text" ];
          g1.binds = [ "text" ];
          late.binds = [ "text" ];
          s.suppresses = [ "g0" ];
          r.concludes = map said [
            "with"
            "without"
            "none"
          ];
        }
      );
      end = r: if r.settled then r else end (p.call fx held r [ ]);
      held = [
        {
          policy = "late";
          at = "p";
          when = when.late;
        }
      ];
    in
    p.model [ ] (
      end (
        p.call fx held null (
          map (n: p.app when n bodies.${n}) (builtins.attrNames (removeAttrs bodies [ "late" ]))
        )
      )
    );
in
{
  flake.tests.pending = {
    # ── an absence rests on who was not heard ──
    test-a-reader-waits-for-who-may-give-the-name =
      cell
        {
          answers = [
            "no"
            "yes"
            "yes"
          ];
          applied = [
            "clock"
            "giver"
            "reader"
          ];
          pending = [ ];
        }
        (ask {
          bodies = { inherit reader clock giver; };
          asked = [
            "small"
            "size-3"
            "calm"
          ];
        });
    test-a-body-that-gives-a-name-because-it-is-absent-waits-too =
      cell [ "no" ]
        (ask {
          bodies = {
            inherit giver;
            own =
              {
                desk,
                size ? null,
                ...
              }:
              if size == null then
                [
                  (give { size = 1; })
                  (say "own")
                ]
              else
                [ ];
          };
          asked = [ "own" ];
        }).answers;
    test-a-contested-giver-is-no-answer-either-way =
      cell
        [
          "U"
          "U"
          "yes"
        ]
        (ask {
          bodies = contest // {
            inherit reader clock giver;
          };
          when.giver = t.has (said "x");
          asked = [
            "small"
            "size-3"
            "calm"
          ];
          effects = effects (
            contested
            // {
              giver.binds = [ "size" ];
              reader.concludes = null;
              clock.concludes = [ (said "calm") ];
            }
          );
        }).answers;
    test-equal-values-wait-for-a-giver-of-the-earlier-one = cell "U" (flag equalValues (said "with"));
    # The name is read by a function that the body returned, and not by its header.
    test-a-returned-function-that-reads-a-name-waits =
      cell [ "U" ]
        (ask {
          bodies = contest // {
            inherit giver clock;
            inner =
              { desk, ... }:
              [
                (
                  {
                    size ? null,
                    ...
                  }:
                  if size == null then [ ] else [ (say "loud") ]
                )
              ];
          };
          when = {
            giver = t.has (said "x");
            clock = t.not (t.has (said "loud"));
          };
          asked = [ "calm" ];
          effects = effects (
            contested
            // {
              giver.binds = [ "size" ];
              clock.concludes = [ (said "calm") ];
              inner.concludes = [ (said "loud") ];
            }
          );
        }).answers;

    # ── an answer that cannot be known ──
    test-beside-one-who-throws-only-what-he-may-move-is-withheld =
      cell
        {
          answers = [
            "U"
            "yes"
            "P"
          ];
          applied = [
            "clock"
            "lost"
            "reader"
          ];
          pending = [
            "lost"
            "reader"
          ];
        }
        (ask {
          bodies = { inherit reader clock lost; };
          asked = [
            "small"
            "calm"
            "never-said"
          ];
          effects =
            { policy, ... }:
            {
              binds.except = [ "desk" ];
              suppresses = [ ];
              concludes =
                if policy == "lost" then
                  null
                else if policy == "clock" then
                  [ (said "calm") ]
                else
                  map said [
                    "small"
                    "size-3"
                  ];
            };
        });
    test-one-who-throws-and-gives-another-name-moves-nobody =
      cell [ "yes" ]
        (ask {
          bodies = { inherit reader lost; };
          asked = [ "small" ];
          effects = effects {
            lost.binds = [ "font" ];
            reader.concludes = map said [
              "small"
              "size-3"
            ];
          };
        }).answers;
    # By default he might have struck anybody.
    test-by-default-one-who-throws-may-have-suppressed =
      cell [ "U" ]
        (ask {
          bodies = { inherit clock lost; };
          asked = [ "calm" ];
        }).answers;

    # ── who is not applied ──
    test-an-editor-loads-nothing-that-is-switched-off =
      cell
        {
          answers = [ "yes" ];
          applied = [
            "lost"
            "status"
            "strict"
            "theme"
          ];
          pending = [ "lost" ];
        }
        (ask {
          bodies = extensions;
          effects = extensionEffects;
          asked = [ "status-dark" ];
        });
    test-a-condition-that-nobody-meets-asks-nobody =
      cell [ "clock" ]
        (ask {
          bodies = { inherit clock ghost; };
          when.ghost = t.has "gate";
          asked = [ "calm" ];
        }).applied;
    # `loud` closes the condition of `ghost`, so he goes first and `ghost` is never applied.
    test-who-stands-goes-before-one-whose-condition-is-open =
      cell [ "loud" ]
        (ask {
          bodies = {
            inherit ghost;
            loud = { desk, ... }: [ (say "loud") ];
          };
          when.ghost = t.not (t.has (said "loud"));
          effects = effects { loud.concludes = [ (said "loud") ]; };
          asked = [ "loud" ];
        }).applied;

    # ── a yes stays ──
    test-no-yes-is-taken-back = cell (map (_: [ ]) places) (map takenBack places);
    # `t` waits for a word that a contested body would say; `t` would strike `u`, `u` strikes `s`, `s` strikes `c`.
    # No condition here is a `not`.
    test-what-a-positive-condition-reads-is-open-too = cell [ "U" ] (deep (concludes: concludes));
    # The same where nobody says what a body may conclude.
    test-what-a-condition-reads-is-open-by-default = cell [ "U" ] (deep (_: null));

    # ── every reader of the model ──
    test-no-reader-of-the-model-says-no =
      let
        m =
          (p.turns {
            bodies = { inherit clock lost; };
            effects = effects {
              lost.concludes = null;
              clock.concludes = [ (said "calm") ];
            };
            asked = [ (said "never-said") ];
          }).m;
        answers = e: (builtins.tryEval (builtins.deepSeq e null)).success;
      in
      cell
        {
          flag = "P";
          included = false;
          verdict = false;
          falseAtoms = [ ];
          withheld = true;
          stillYes = "yes";
        }
        {
          inherit (m.resolve (said "never-said")) flag;
          included = answers (m.resolve (said "never-said")).included;
          verdict = answers (m.verdict (said "never-said"));
          inherit (m) falseAtoms;
          withheld = m.withheldAtoms != [ ];
          stillYes = flag m (said "calm");
        };
    test-demand-says-why =
      let
        s = p.turns {
          bodies = { inherit reader lost; };
          effects = effects {
            lost.binds = [ "size" ];
            reader.concludes = map said [
              "small"
              "size-3"
            ];
          };
          asked = [ (said "small") ];
        };
      in
      cell true (builtins.elem "may:lost@p" s.because);
    # Everybody was heard, and two still strike one another: nobody to apply, and the whole chain is told.
    test-demand-says-why-where-nobody-is-pending =
      let
        m = p.whole {
          bodies = contest // {
            inherit clock;
          };
          when.clock = t.has (said "x");
        };
        d = genProgram.demand m [ (said "calm") ];
      in
      cell
        {
          apply = [ ];
          because = [
            "ab:a@p"
            "ab:b@p"
            "says:calm@p"
            "says:x@p"
          ];
        }
        {
          inherit (d) apply;
          because = builtins.sort builtins.lessThan d.because;
        };
    test-demand-of-a-model-that-holds-nobody = cell {
      apply = [ ];
      because = [ ];
    } (genProgram.demand (p.model [ ] (p.call p.anything [ ] null [ ])) [ "a" ]);

    # ── the record ──
    test-a-place-where-nobody-waits-is-as-without-the-option =
      let
        apps = map (n: p.app { } n { inherit reader clock giver; }.${n}) [
          "clock"
          "giver"
          "reader"
        ];
        names = v.names // {
          inherit (v) suppliedFact;
        };
        end =
          names: r:
          if r.settled then r else end names (genProgram.instanceDeclarations (names // { prior = r; }) [ ]);
        run = names: (end names (genProgram.instanceDeclarations names apps)).declarations;
      in
      cell (run names) (run (names // { pending = p.pending p.anything [ ]; }));

    # ── findings and repairs ──
    test-supplied-fact-of-an-unread-name-is-covered =
      let
        check =
          binds: concludes:
          let
            r =
              p.call
                (effects {
                  late = {
                    inherit binds concludes;
                  };
                })
                [
                  {
                    policy = "late";
                    at = "p";
                    when = t.always;
                  }
                ]
                null
                [ ];
            m = p.model [
              {
                head = "noSize";
                when = t.not (t.has "given:size@p");
                relata = [ ];
              }
            ] r;
          in
          map (flag m) [
            "noSize"
            "given:size@p"
          ];
      in
      cell
        [
          [
            "U"
            "U"
          ]
          [
            "U"
            "U"
          ]
          [
            "U"
            "U"
          ]
        ]
        [
          (check [ "size" ] [ ])
          (check null null)
          (check { except = [ "desk" ]; } null)
        ];

    test-concludes-is-opened-even-for-governed-heads =
      let
        m =
          (p.turns {
            bodies = {
              inherit clock lost;
            };
            effects = effects {
              clock.concludes = [ (said "calm") ];
              lost.concludes = [ "ab:clock@p" ];
            };
            asked = [ (said "calm") ];
          }).m;
      in
      cell
        [
          "U"
          "U"
        ]
        [
          (flag m "ab:clock@p")
          (flag m (said "calm"))
        ];

    test-declaration-preserves-pending-mark-and-aggregate-is-undefined-on-touched-group =
      let
        fx = effects {
          late.binds = [ "size" ];
          reader.concludes = map said [
            "small"
            "size-3"
          ];
        };
        held = [
          {
            policy = "late";
            at = "p";
            when = t.always;
          }
        ];
        end = r: if r.settled then r else end (p.call fx held r [ ]);
        r = end (p.call fx held null [ (p.app { } "reader" reader) ]);
        rel = genProgram.relationalProgram {
          domains.s = [ "s0" ];
          facts = { };
          relations.q = [ "s" ];
          rules = [ ];
          extraDeclarations = r.declarations ++ [
            {
              head = "always";
              relata = [ ];
              when = t.always;
            }
          ];
          complete = true;
          prior = null;
        };
        agg =
          (genProgram.aggregate {
            source = rel;
            groups = [
              "g1"
              "g2"
            ];
            tuples = [
              {
                group = "g1";
                member = "m1";
                atom = said "small";
                value = 1;
              }
              {
                group = "g2";
                member = "m2";
                atom = "always";
                value = 1;
              }
            ];
          }).groups;
      in
      cell
        [
          "undefined"
          "exact"
        ]
        [
          agg.g1.status
          agg.g2.status
        ];

    test-whole-context-body-waits-on-mayComeAny =
      let
        bodies = {
          w = args: [ (say (if args ? size then "seen" else "unseen")) ];
          late = { desk, ... }: [ (give { size = 3; }) ];
        };
        fx = effects {
          late.binds = [ "size" ];
          w.concludes = null;
        };
        held = [
          {
            policy = "late";
            at = "p";
            when = t.always;
          }
        ];
        end = r: if r.settled then r else end (p.call fx held r [ ]);
        r = end (p.call fx held null [ (p.app { } "w" bodies.w) ]);
        m = p.model [ ] r;
        d = genProgram.demand m [ (said "unseen") ];
      in
      cell
        {
          answers = [
            "U"
            "P"
          ];
          apply = [
            {
              policy = "late";
              at = "p";
            }
          ];
        }
        {
          answers = map (w: flag m (said w)) [
            "unseen"
            "seen"
          ];
          inherit (d) apply;
        };

    test-demand-returns-empty-apply-when-all-asked-are-yes =
      let
        r = p.call (effects { late.binds = [ "size" ]; }) [
          {
            policy = "late";
            at = "p";
            when = t.always;
          }
        ] null [ ];
        m = p.model [
          {
            head = "known";
            when = t.always;
            relata = [ ];
          }
        ] r;
      in
      cell [ ] (genProgram.demand m [ "known" ]).apply;

    test-first-heard-giver-order =
      let
        bodies = {
          g0 = { desk, ... }: [ (give { text = v.bare; }) ];
          g1 = { desk, ... }: [ (give { text = v.withContext; }) ];
          r =
            {
              desk,
              text ? null,
              ...
            }:
            [ (say (if text == null then "none" else v.textOf text)) ];
        };
        fx = effects {
          g0.binds = [ "text" ];
          g1.binds = [ "text" ];
          r.concludes = map said [
            "none"
            "with"
            "without"
          ];
        };
        end = held: r: if r.settled then r else end held (p.call fx held r [ ]);
        go =
          first: second:
          let
            h = map (n: {
              policy = n;
              at = "p";
              when = t.always;
            }) second;
            ap = ns: map (n: p.app { } n bodies.${n}) ns;
            r1 = end h (p.call fx h null (ap first));
            r2 = end [ ] (p.call fx [ ] r1 (ap second));
            q =
              r:
              map (w: flag (p.model [ ] r) (said w)) [
                "with"
                "without"
              ];
          in
          {
            one = q r1;
            two = q r2;
          };
      in
      cell
        {
          bareFirst = {
            one = [
              "P"
              "yes"
            ];
            two = [
              "no"
              "yes"
            ];
          };
          contextFirst = {
            one = [
              "yes"
              "P"
            ];
            two = [
              "yes"
              "no"
            ];
          };
          together = {
            one = [
              "no"
              "yes"
            ];
            two = [
              "no"
              "yes"
            ];
          };
        }
        {
          bareFirst = go [ "g0" "r" ] [ "g1" ];
          contextFirst = go [ "g1" "r" ] [ "g0" ];
          together = go [ "g0" "g1" "r" ] [ ];
        };

    test-rule-edges-and-unresolved-accept-pending-declarations =
      let
        r = p.call (effects { clock.concludes = [ (said "calm") ]; }) [
          {
            policy = "clock";
            at = "p";
            when = t.always;
          }
        ] null [ ];
        ds = r.declarations ++ [
          {
            head = "e";
            relata = [
              "a"
              "b"
            ];
            label = "l";
            when = t.has (said "calm");
          }
        ];
        m = genProgram.model {
          program = genProgram.program [
            "a"
            "b"
          ] ds;
          interpretation = [ ];
          complete = true;
          prior = null;
        };
      in
      cell
        {
          edges = [
            {
              from = "a";
              label = "l";
              to = "b";
            }
          ];
          unresolved = [ ];
          rules = builtins.length ds;
        }
        {
          edges = (genProgram.ruleEdges m ds).candidates;
          unresolved = genProgram.unresolvedRelata [
            "a"
            "b"
          ] ds;
          rules = builtins.length (map genProgram.rule ds);
        };

    test-inert-held-body-does-not-hold-may-open =
      let
        r = p.call (effects { }) [
          {
            policy = "bundle";
            at = "p";
            when = t.always;
          }
        ] null [ ];
        m = p.model [
          {
            head = "alone";
            when = t.not (t.has "may:bundle@p");
            relata = [ ];
          }
        ] r;
      in
      cell "yes" (flag m "alone");

    test-waiting-effects-accept-facts-concluded-before-waiting =
      let
        reader =
          {
            desk,
            size ? null,
            ...
          }:
          [ (v.say (if size == null then "small" else "big")) ];
        fx =
          o:
          nothing
          // (
            if o.policy == "reader" && o.state == "held" then
              {
                concludes = [
                  (said "small")
                  (said "big")
                ];
              }
            else if o.policy == "reader" && o.state == "waiting" then
              { concludes = [ (said "big") ]; }
            else
              { }
          );
        r1 = p.call fx [ ] null [ (p.app { } "reader" reader) ];
        r = p.call fx [ ] r1 [ ];
      in
      cell "yes" (flag (p.model [ ] r) (said "small"));

    test-shared-fact-head-of-applied-giver-is-opened-for-held-giver =
      let
        shared = v.names // {
          inherit (v) suppliedFact;
          fact = x: {
            head =
              if x.ctor == "member" then
                "gives:${builtins.toJSON x.payload}@${x.at}"
              else
                "says:${x.payload.said}@${x.at}";
            relata = [ ];
          };
        };
        g = { desk, ... }: [ (v.give { colour = "dark"; }) ];
        s = { desk, ... }: [ (v.strike "g") ];
        headA = ''gives:{"colour":"dark"}@p'';
        fx = effects {
          g.binds = [ "colour" ];
          s.suppresses = [ "g" ];
          late.binds = [ "colour" ];
        };
        call =
          prior: a:
          genProgram.instanceDeclarations (
            shared
            // {
              inherit prior;
              pending = p.pending fx [
                {
                  policy = "late";
                  at = "p";
                  when = t.always;
                }
              ];
            }
          ) a;
        end = r: if r.settled then r else end (call r [ ]);
        r = end (
          call null [
            (p.app { } "g" g)
            (p.app { } "s" s)
          ]
        );
        m = p.model [
          {
            head = "noDark";
            when = t.not (t.has headA);
            relata = [ ];
          }
        ] r;
      in
      cell "U" (flag m "noDark");

    test-suppresses-except-excludes-named-bodies =
      let
        r =
          p.call
            (effects {
              clock.suppresses = {
                except = [ "lost" ];
              };
            })
            [
              {
                policy = "clock";
                at = "p";
                when = t.always;
              }
              {
                policy = "lost";
                at = "p";
                when = t.always;
              }
            ]
            null
            [ ];
        m = p.model [
          {
            head = "safe";
            when = t.not (t.has "ab:lost@p");
            relata = [ ];
          }
        ] r;
      in
      cell "yes" (flag m "safe");

    # `c` rests on a word that `b` says; `w` names no names. That word is stated by `b` while he is held.
    test-what-a-held-body-says-it-concludes-is-stated =
      cell [ "yes" ]
        (ask {
          bodies = {
            b = { desk, ... }: [ (say "x") ];
            c = clock;
            w = { desk, ... }: [ (give { hue = 1; }) ];
          };
          when.c = t.has (said "x");
          effects = effects {
            b.concludes = [ (said "x") ];
            c.concludes = [ (said "calm") ];
            w.binds.except = [ "desk" ];
          };
          asked = [ "calm" ];
        }).answers;
    # `c` rests on the absence of a fact that `b` names and never says. `w` names no names, comes two turns later, and
    # gives the name of that fact: no yes before he is heard.
    test-a-stated-atom-may-still-be-a-name-that-somebody-gives =
      let
        hue =
          (v.suppliedFact {
            name = "hue";
            at = "p";
          }).head;
        place = {
          bodies = {
            b = { desk, ... }: [ ];
            c = clock;
            d = { desk, ... }: [ (say "late") ];
            e = { desk, ... }: [ (say "early") ];
            w = { desk, ... }: [ (give { hue = 1; }) ];
          };
          when = {
            c = t.not (t.has hue);
            d = t.has (said "early");
            w = t.has (said "late");
          };
          effects = effects {
            b.concludes = [ hue ];
            c.concludes = [ (said "calm") ];
            d.concludes = [ (said "late") ];
            e.concludes = [ (said "early") ];
            w.binds.except = [ "desk" ];
          };
          asked = [ "calm" ];
        };
      in
      cell
        {
          turns = [ "no" ];
          everybodyHeard = "no";
        }
        {
          turns = (ask place).answers;
          everybodyHeard = flag (p.whole place) (said "calm");
        };
    # A head under which somebody gives, made by `fact`. `late` is held, lists the name and not the head; `first` may
    # give before him and be struck. Answers: whether anybody gave under it.
    test-who-is-refused-for-a-head-that-he-did-not-name =
      let
        named = fact: payload: first: {
          names = v.names // {
            inherit (v) suppliedFact;
            fact = x: {
              head = if x.ctor == "member" then fact x else "says@${x.at}";
              relata = [ ];
            };
          };
          bodies = {
            first = { desk, ... }: [ (give payload) ];
            late = { desk, ... }: [ (give payload) ];
            strict = { desk, ... }: [ (strike "first") ];
          };
          steps =
            if first then
              [
                {
                  held = [
                    "late"
                    "strict"
                  ];
                  apply = [ "first" ];
                }
                {
                  held = [ "late" ];
                  apply = [ "strict" ];
                }
              ]
            else
              [
                {
                  held = [ "late" ];
                  apply = [ ];
                }
              ];
        };
        answer =
          o:
          let
            call =
              held: prior:
              genProgram.instanceDeclarations (
                o.names
                // {
                  inherit prior;
                  pending =
                    p.pending
                      (effects {
                        first = {
                          binds = null;
                          concludes = null;
                        };
                        late.binds = [ "colour" ];
                        strict.suppresses = [ "first" ];
                      })
                      (
                        map (policy: {
                          inherit policy;
                          at = "p";
                          when = t.always;
                        }) held
                      );
                }
              );
            end = held: r: if r.settled then r else end held (call held r [ ]);
            last = builtins.foldl' (
              r: s: end s.held (call s.held (end s.held r) (map (n: p.app { } n o.bodies.${n}) s.apply))
            ) (end [ "late" ] (call [ "late" ] null [ ]));
            r = last (
              if builtins.length o.steps == 1 then
                [
                  {
                    held = [ ];
                    apply = [ "late" ];
                  }
                ]
              else
                o.steps
                ++ [
                  {
                    held = [ ];
                    apply = [ "late" ];
                  }
                ]
            );
            tried = builtins.tryEval (builtins.length r.declarations > 0);
          in
          if tried.success then "heard" else "refused";
        dark.colour = "dark";
      in
      cell
        {
          aPartOfTheFiring = "heard";
          theWholeFiring = "heard";
          nobodyBefore = "refused";
          somebodyBefore = "heard";
          noNamesSomebodyBefore = "refused";
        }
        {
          aPartOfTheFiring = answer (named (x: "g:${builtins.substring 0 24 x.firing}") dark false);
          theWholeFiring = answer (named (x: "g:${x.firing}") dark false);
          nobodyBefore = answer (named (_: "bag") dark false);
          somebodyBefore = answer (named (_: "bag") dark true);
          noNamesSomebodyBefore = answer (named (_: "bag") { } true);
        };
    # `first` threw, and his door marks that by a member under the same head. So nobody gave under it before `late`.
    test-one-who-threw-gave-under-no-head =
      let
        call =
          held: prior:
          genProgram.instanceDeclarations (
            v.names
            // {
              inherit (v) suppliedFact;
              inherit prior;
              fact = _: {
                head = "bag";
                relata = [ ];
              };
              pending = p.pending (effects {
                first.binds = [
                  "font"
                  "lost"
                ];
                late.binds = [ "colour" ];
              }) held;
            }
          );
        end = held: r: if r.settled then r else end held (call held r [ ]);
        held = [
          {
            policy = "late";
            at = "p";
            when = t.always;
          }
        ];
        before = end held (
          call held null [ (p.app { } "first" ({ desk, ... }: [ (give { lost = true; }) ])) ]
        );
        after = end [ ] (
          call [ ] before [ (p.app { } "late" ({ desk, ... }: [ (give { colour = "dark"; }) ])) ]
        );
        answers = r: (builtins.tryEval (builtins.length r.declarations > 0)).success;
      in
      cell
        {
          before = true;
          after = false;
        }
        {
          before = answers before;
          after = answers after;
        };
    # Nobody states `gate`. It may be the fact of a name that `w` gives, and `w` names none: open, and not refused.
    test-an-atom-that-nobody-states-rests-on-who-names-no-names = cell [ "U" "no" ] (
      map
        (
          on:
          flag (p.model
            [
              {
                head = "noGate";
                relata = [ ];
                when = t.not (t.has "gate");
              }
              {
                head = "gateless";
                relata = [ ];
                when = t.not (t.has "noGate");
              }
            ]
            (
              p.call (effects { w.binds.except = [ "desk" ]; }) (map (policy: {
                inherit policy;
                at = "p";
                when = t.always;
              }) on) null [ ]
            )
          ) "gateless"
        )
        [
          [ "w" ]
          [ ]
        ]
    );
    # Twice the bodies, twice the further declarations: no rule for each pair.
    test-who-suppresses-all-but-some-writes-no-rule-for-each-pair =
      let
        count =
          n:
          builtins.length
            (p.call (_: nothing // { suppresses.except = [ "g" ]; }) (builtins.genList (i: {
              policy = "h${toString i}";
              at = "p";
              when = t.always;
            }) n) null [ ]).declarations;
      in
      cell (2 * (count 8 - count 4)) (count 16 - count 8);

    test-unread-concludes-is-not-opened =
      let
        r = p.call (effects { clock.concludes = [ (said "calm") ]; }) [
          {
            policy = "clock";
            at = "p";
            when = t.always;
          }
        ] null [ ];
        m = p.model [ ] r;
      in
      cell "P" (flag m (said "calm"));
  };
}
