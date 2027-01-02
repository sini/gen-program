# WORK THAT IS PENDING: bodies that are listed and have not been heard. Until one is heard, what it may say is
# neither said nor ruled out. So it is a giver that MAY stand: a condition, no value, and a fact that is
# undefined, the third value. `views.nix` lets every absence rest on these facts, and `rules.nix` every
# atom that a condition reads; then to hear a body only decides what was open, and a yes stays.
#
# A body is in one of three states. `held`: listed and not applied. `unknown`: applied, and its answer cannot be
# known (the caller's door marks it; nothing here catches a throw). `waiting`: applied, and a name that it read
# may still come from one of the others.
#
# WHY A YES STAYS. Hearing a body adds rules. Each new rule whose head is an atom the program reads had, before,
# a rule `head if pending <body>`, and holds only where that fact may hold. So what was false stays unfounded,
# and with it every `not` that a yes rests on. This leans on `effects` being true: one that says too little is
# believed until its body is applied, and then refused by name.
{ prelude, tm }:
let
  inherit (builtins)
    any
    attrNames
    attrValues
    concatLists
    concatMap
    elem
    filter
    genericClosure
    groupBy
    head
    isList
    length
    listToAttrs
    mapAttrs
    partition
    toJSON
    ;
  who = "gen-program.instanceDeclarations";
  door = "${who}: `pending`";
  # The atoms of the library's own, as `views.nix` names them.
  prefix = "gen-program:";
  openAtom = "${prefix}open";
  isOpen = tm.has openAtom;
  set = names: prelude.genAttrs names (_: null);
  keyOf =
    policy: at:
    toJSON [
      policy
      at
    ];
  rule = head: when: {
    inherit head when;
    relata = [ ];
  };
  forbids =
    allowed: n:
    if allowed == null then
      false
    else if isList allowed then
      !(elem n allowed)
    else
      elem n allowed.except;

  # The record is closed: a misspelt field would turn "not known yet" into a final no.
  check =
    given:
    let
      fields = [
        "policy"
        "at"
        "when"
      ];
      p = prelude.checkOptions door [
        "fact"
        "bodies"
        "unknown"
        "effects"
      ] (prelude.checkRequired door [ "fact" "bodies" ] given);
    in
    builtins.seq p (
      p
      // {
        bodies = map (
          b:
          prelude.checkOptions "${door}: one of `bodies`" fields (
            prelude.checkRequired "${door}: one of `bodies`" fields b
          )
        ) p.bodies;
      }
    );

  # `views`: what one call of `views.nix` knows. `namers`: the caller's names for atoms, checked.
  workOf =
    views: namers: names:
    let
      work = check names.pending;
      inherit (views)
        apps
        appsAt
        allRows
        ;
      isUnknown = work.unknown or (_: false);
      abnormal = policy: at: (namers.abnormal names policy at).head;
      pendingHead = policy: at: (namers.pending names { inherit policy at; }).head;
      # What a body may still do; `null` is anything.
      checkList =
        whoField: v:
        if v == null || (isList v && builtins.all builtins.isString v) then
          v
        else
          throw "${who}: `pending.effects` `${whoField}` must be null or a list of strings, got ${builtins.typeOf v}";
      checkBindsOrSuppresses =
        whoField: v:
        if v == null || (isList v && builtins.all builtins.isString v) then
          v
        else if builtins.isAttrs v then
          let
            c = prelude.checkOptions "${who}: `pending.effects` `${whoField}`" [ "except" ] (
              prelude.checkRequired "${who}: `pending.effects` `${whoField}`" [ "except" ] v
            );
          in
          if isList c.except && builtins.all builtins.isString c.except then
            c
          else
            throw "${who}: `pending.effects` `${whoField}.except` must be a list of strings, got ${builtins.typeOf c.except}"
        else
          throw "${who}: `pending.effects` `${whoField}` must be null, a list of strings, or `{ except = <list>; }`, got ${builtins.typeOf v}";
      effectsOf =
        state: policy: at:
        let
          e =
            prelude.checkOptions "${who}: `pending.effects` of '${policy}' at '${at}'"
              [
                "binds"
                "suppresses"
                "concludes"
              ]
              (
                (work.effects or (_: { })) {
                  inherit policy at state;
                }
              );
        in
        {
          binds = checkBindsOrSuppresses "binds" (e.binds or null);
          suppresses = checkBindsOrSuppresses "suppresses" (e.suppresses or null);
          concludes = checkList "concludes" (e.concludes or null);
        };

      # ── who has not been heard ──
      held = groupBy (b: keyOf b.policy b.at) work.bodies;
      twice = filter (k: length held.${k} > 1 || apps ? ${k}) (attrNames held);
      heldAt =
        if twice == [ ] then
          groupBy (b: b.at) work.bodies
        else
          let
            k = head twice;
            b = head held.${k};
          in
          throw "${who}: '${b.policy}' at '${b.at}' is ${
            if apps ? ${k} then "applied and held" else "held twice"
          }; `pending.bodies` lists each body that was not applied, once";
      unknownRows = filter ({ view, ... }: isUnknown view) allRows;
      spoke = groupBy (r: r.x.key) unknownRows;
      # By place and body, the names that it reads, in its header or in a function that it returned.
      readBy = mapAttrs (
        at: _:
        mapAttrs (_: xs: attrNames (groupBy (x: x.n) xs)) (
          groupBy (x: x.key) (
            concatLists (
              attrValues (
                mapAttrs (
                  n:
                  map (node: {
                    inherit n;
                    inherit (node.x) key;
                  })
                ) (views.readAt at)
              )
            )
          )
        )
      ) appsAt;
      speakersAt = mapAttrs (
        at: _:
        map (b: {
          inherit (b) policy;
          inherit at;
          state = "held";
          head = pendingHead b.policy at;
          effects = effectsOf "held" b.policy at;
        }) (heldAt.${at} or [ ])
        ++ map (
          x:
          let
            policy = x.app.body.name;
            state = if spoke ? ${x.key} then "unknown" else "waiting";
          in
          {
            inherit
              policy
              at
              state
              x
              ;
            head = pendingHead policy at;
            effects = effectsOf state policy at;
          }
        ) (filter (x: x.whole || readBy.${at} ? ${x.key} || spoke ? ${x.key}) (appsAt.${at} or [ ]))
      ) (appsAt // heldAt);
      everyone = concatLists (attrValues speakersAt);

      # ── who may still give a name ──
      # Those who say which, by the name; those who do not, by the names that they say they never give. A body is
      # among them for its own names too: it waits only if somebody else founds that, so this adds no ground, and
      # all bodies share one atom for a name.
      coming = mapAttrs (
        at: speakers:
        let
          givers = partition (s: isList s.effects.binds) (filter (s: s.effects.binds != [ ]) speakers);
          atomOf = of: heads: rec {
            atom =
              prefix
              + toJSON (
                [
                  "coming"
                  at
                ]
                ++ of
              );
            rules = map (h: rule atom (tm.has h)) heads;
          };
        in
        {
          others = attrValues (
            mapAttrs (
              key: ss:
              atomOf [ "any" key ] (map (s: s.head) ss)
              // {
                except = set ((head ss).effects.binds.except or [ ]);
              }
            ) (groupBy (s: toJSON s.effects.binds) givers.wrong)
          );
          named = mapAttrs (n: ss: atomOf [ "name" n ] (map (s: s.head) ss)) (
            groupBy (s: s.n) (
              concatMap (
                s:
                map (n: {
                  inherit n;
                  inherit (s) head;
                }) s.effects.binds
              ) givers.right
            )
          );
        }
      ) speakersAt;
      comingTo =
        at: n:
        let
          c = coming.${at};
        in
        concatMap (o: if o.except ? ${n} then [ ] else [ o.atom ]) c.others
        ++ (if c.named ? ${n} then [ c.named.${n}.atom ] else [ ]);

      # ── the rules ──
      strikesAt =
        at:
        prefix
        + toJSON [
          "strikes"
          at
        ];
      appliesAt =
        policy: at:
        prefix
        + toJSON [
          "applies"
          policy
          at
        ];
      isInert = e: e.binds == [ ] && e.suppresses == [ ] && e.concludes == [ ];
      # A held body that is surely suppressed is not pending: what it says would not hold.
      ofHeld =
        b:
        if isInert (effectsOf "held" b.policy b.at) then
          [ ]
        else
          let
            applies = appliesAt b.policy b.at;
          in
          [
            (rule applies (
              tm.all [
                b.when
                (tm.not (tm.has (abnormal b.policy b.at)))
              ]
            ))
            (rule (pendingHead b.policy b.at) (
              tm.all [
                (tm.has applies)
                isOpen
              ]
            ))
          ];
      ofWaiting =
        s:
        if s.state == "held" || isInert s.effects then
          [ ]
        else
          map
            (
              a:
              rule s.head (
                tm.all [
                  s.x.guard
                  (tm.has a)
                ]
              )
            )
            (
              if s.x.whole then
                map (o: o.atom) (coming.${s.at}.others ++ attrValues coming.${s.at}.named)
              else
                attrNames (groupBy (a: a) (concatMap (comingTo s.at) (readBy.${s.at}.${s.x.key} or [ ])))
            );
      # Whom it may suppress: everybody at its place, or those it names.
      ofStriking =
        s:
        if s.effects.suppresses == null then
          [ (rule (strikesAt s.at) (tm.has s.head)) ]
        else if isList s.effects.suppresses then
          map (
            q:
            if apps ? ${keyOf q s.at} || held ? ${keyOf q s.at} then
              rule (abnormal q s.at) (tm.has s.head)
            else
              throw "${who}: `pending.effects` of '${s.policy}' at '${s.at}' says that it may suppress '${q}', and no body of that name is applied or held there"
          ) s.effects.suppresses
        else
          [ ];
      # Those who suppress all but some share one atom for each set of exceptions, so the rules do not number the pairs.
      strikingBut = concatMap (
        at:
        concatLists (
          attrValues (
            mapAttrs
              (
                key: ss:
                let
                  but = set (head ss).effects.suppresses.except;
                  atom =
                    prefix
                    + toJSON [
                      "strikes"
                      at
                      key
                    ];
                in
                map (s: rule atom (tm.has s.head)) ss
                ++ map (q: rule (abnormal q at) (tm.has atom)) (
                  filter (q: !(but ? ${q})) (
                    map (x: x.app.body.name) (appsAt.${at} or [ ]) ++ map (b: b.policy) (heldAt.${at} or [ ])
                  )
                )
              )
              (
                groupBy (s: toJSON s.effects.suppresses) (
                  filter (s: builtins.isAttrs s.effects.suppresses) speakersAt.${at}
                )
              )
          )
        )
      ) (attrNames speakersAt);
      thereAt =
        at:
        map (x: x.self.head) (appsAt.${at} or [ ]) ++ map (b: abnormal b.policy at) (heldAt.${at} or [ ]);
      places = attrNames speakersAt;
      struck = concatMap (
        at:
        if any (s: s.effects.suppresses == null) speakersAt.${at} then
          map (h: rule h (tm.has (strikesAt at))) (thereAt at)
        else
          [ ]
      ) places;
      given =
        if names ? suppliedFact then
          concatMap (
            at:
            map (n: {
              inherit at n;
              head = (namers.supplied names n at).head;
            }) (attrNames ((views.readable.${at} or { }) // (coming.${at} or { named = { }; }).named))
          ) (attrNames (views.readable // coming))
        else
          [ ];
      # A head under which somebody gave: another who may give one of its names may give under it too.
      givenUnder = concatMap (
        { view, ... }:
        if
          view.ctor == "member"
          && elem (view.kind or null) names.supplies
          && coming ? ${view.at}
          && !(isUnknown view)
        then
          map (a: rule (views.headOf view) (tm.has a)) (
            prelude.unique (concatMap (comingTo view.at) (attrNames view.payload))
          )
        else
          [ ]
      ) allRows;
    in
    {
      # The record is refused at the call, whoever reads what.
      checked = builtins.seq work true;
      inherit held;
      inherit (views) heardIn;
      # Nobody is held and every answer is known: then nobody waits for anything, and all is as without `pending`.
      waits = unknownRows != [ ] || work.bodies != [ ];
      # By identity, the firings that stand for an answer that cannot be known.
      unknown = if unknownRows == [ ] then null else groupBy (r: r.id) unknownRows;
      mayCome = at: n: map (a: tm.not (tm.has a)) (comingTo at n);
      mayComeAny =
        at: map (o: tm.not (tm.has o.atom)) (coming.${at}.others ++ attrValues coming.${at}.named);
      # What a body did, and was said never to do while it was held (or while waiting).
      breach =
        if !(work ? effects) then
          [ ]
        else
          concatMap (
            r:
            let
              inherit (r) view;
              strikes = view.ctor == "suppress";
              isSupply = view.ctor == "member" && elem (view.kind or null) names.supplies;
              said = effectsOf "held" view.policy view.at;
            in
            if strikes then
              map (
                n:
                "'${view.policy}' at '${view.at}' suppresses '${n}', and `pending.effects` (held) says that it never does"
              ) (filter (forbids said.suppresses) [ view.target ])
            else if isSupply then
              map (
                n:
                "'${view.policy}' at '${view.at}' gives '${n}', and `pending.effects` (held) says that it never does"
              ) (filter (forbids said.binds) (attrNames view.payload))
              ++ (
                let
                  h = views.headOf view;
                in
                if
                  said.concludes == null
                  || !(views.heardIn ? ${r.x.key})
                  || elem h said.concludes
                  # Who gave under it before left it open for the names that he gave; one who gave none left it closed.
                  || view.payload != { } && views.underSince.${h} < views.heardIn.${r.x.key}
                  # A head that names its firing, or a part of it, is known to nobody beforehand.
                  || views.headOf (view // { firing = "'${view.firing}'"; }) != h
                then
                  [ ]
                else
                  [
                    "'${view.policy}' at '${view.at}' gives under the head '${h}', which nobody gave under before, and `pending.effects` (held) does not name it in `concludes`"
                  ]
              )
            else if said.concludes != null && !(elem (views.headOf view) said.concludes) then
              [
                "'${view.policy}' at '${view.at}' concludes '${views.headOf view}', and `pending.effects` (held) says that it never does"
              ]
            else
              [ ]
          ) (filter ({ view, ... }: !(isUnknown view)) allRows);
      rules = [
        {
          head = openAtom;
          relata = [ ];
          undefined = true;
          __pending = {
            marks = map (s: {
              inherit (s)
                policy
                at
                state
                head
                ;
              inherit (s.effects) concludes;
              inert = s.effects.binds == [ ] && s.effects.suppresses == [ ] && s.effects.concludes == [ ];
              wildBinds = !(isList s.effects.binds);
              hasSupplied = names ? suppliedFact;
              applies = if s.state == "held" then appliesAt s.policy s.at else null;
              suppressed = abnormal s.policy s.at;
            }) everyone;
            # The atoms whose coming the rules below say: whom one may suppress, and which names one may give.
            governed = concatMap thereAt places ++ map (g: g.head) given;
          };
        }
      ]
      ++ concatMap ofHeld work.bodies
      ++ concatMap ofWaiting everyone
      ++ concatMap ofStriking everyone
      ++ strikingBut
      ++ givenUnder
      ++ struck
      ++ concatMap (g: map (a: rule g.head (tm.has a)) (comingTo g.at g.n)) given
      ++ concatMap (c: concatMap (o: o.rules) (c.others ++ attrValues c.named)) (attrValues coming);
      heads = map (s: {
        inherit (s) policy at head;
      }) everyone;
    };

  # WHOM AN ANSWER WAITS FOR. `demand model asked`: `apply`, the held bodies that have to be applied next before
  # the atoms `asked` can be answered, and `because`, the undefined atoms that the answer hangs on. With
  # `apply = [ ]` nobody held can add anything to it. Each turn names bodies that were not applied, so a caller
  # who applies them and asks again comes to an end.
  demand =
    model: asked:
    let
      flag = atom: (model.resolve atom).flag;
      rulesOf =
        model.__rulesByHead
          or (throw "gen-program.demand: the `model` operand is not a record that `model` or `mkModel` returned, so it does not say what an answer hangs on");
      open = xs: map (key: { inherit key; }) (filter (a: flag a == "U") xs);
      because = map (x: x.key) (genericClosure {
        startSet = open asked;
        operator = x: concatMap (r: open (r.pos ++ r.neg)) (rulesOf.${x.key} or [ ]);
      });
      need = set because;
      held = filter (p: p.state == "held" && !(p.inert or false)) (model.pending or [ ]);
      # who may give a name that the answer hangs on
      givers = set (
        concatMap (
          a:
          if prelude.hasPrefix "${prefix}[\"coming\"" a then
            concatMap (r: r.pos) (rulesOf.${a} or [ ])
          else
            [ ]
        ) because
      );
      # Who stands unless he is suppressed goes before one whose own condition is open: what the first say can
      # close it, and then he is not applied.
      ready = filter (
        p:
        builtins.all (
          r:
          builtins.all (a: flag a == "T") r.pos && builtins.all (a: a == p.suppressed || flag a != "U") r.neg
        ) (rulesOf.${p.applies} or [ ])
      ) held;
      # An answer that is not yes can become one by whoever may still conclude it.
      notYes = filter (a: flag a != "T") asked;
      mayConclude = p: notYes != [ ] && (p.concludes == null || any (a: elem a p.concludes) notYes);
      first = prelude.findFirst (x: x != [ ]) [ ];
      among =
        ps:
        first [
          (filter (p: givers ? ${p.head}) ps)
          (filter (p: need ? ${p.head}) ps)
          (filter mayConclude ps)
        ];
    in
    {
      inherit because;
      apply =
        if notYes == [ ] then
          [ ]
        else
          map (p: { inherit (p) policy at; }) (first [
            (filter (p: flag p.applies == "T") held)
            (among ready)
            (among held)
          ]);
    };
in
{
  inherit workOf demand;
}
