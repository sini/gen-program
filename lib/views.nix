# ONE FIRING FOR EACH VIEW. Under `supplies`, a fired `member` of a named kind supplies its payload's names to
# every body applied at the same `at`. Whether its giver holds is the model's question, so a body is fired
# once for each VIEW: one choice, for each name it reads, among the values given there and the BASE (what the
# context holds, else the name's absence). A view's rule has the condition that makes the choice right, and
# the model decides all of them at once: nothing here says what holds, and no provisional firing becomes a
# fact.
#
# One call reads the firings of `prior`, fires the views they opened, and says `settled` when there was none.
# The caller calls again (gen-scope's `ascend`); no number of calls is known here, and none is assumed.
#
# Words: an ENTRY is one value of one name at one `at`, with the firings that give it, its GIVERS; its TAG is
# the firing that was first and the name. A NODE is a point where a body's views part: the names it reads
# there and the choices made before. The first is the header's; a function inside what the body returned
# opens the next, over the names it takes.
{
  prelude,
  scope,
  tm,
  values,
  groundInstancesCore,
  readsOf,
}:
# `bridge`: what the bridge has for one call: `applied` (an application, checked, with its guard), `rowsOf` (the
# rows of what one fired), `apart` (the checks over applications), `headOf` and `assemble`.
bridge: names: applications:
let
  inherit (builtins)
    all
    any
    attrNames
    attrValues
    concatLists
    concatMap
    elem
    filter
    foldl'
    groupBy
    head
    listToAttrs
    mapAttrs
    toJSON
    ;
  who = "gen-program.instanceDeclarations";
  inherit (names) supplies;
  prior = names.prior or null;
  was =
    if prior == null then
      {
        inherit supplies;
        round = 0;
        apps = { };
        waiting = { };
        rows = [ ];
        ways = { };
        supply = { };
        leaning = [ ];
        news = { };
      }
    else if (prior.__views or { }).supplies or null != supplies then
      throw "${who}: `prior` is null or the result of an earlier call with the same `supplies`"
    else
      prior.__views;
  # `items` carry `at` and `n`; each group is joined to what `old` holds there.
  into =
    old: join: items:
    old
    // mapAttrs (
      at: here:
      let
        there = old.${at} or { };
      in
      there // mapAttrs (n: join (there.${n} or [ ])) (groupBy (i: i.n) here)
    ) (groupBy (i: i.at) items);
  byKey =
    key: xs:
    listToAttrs (
      map (value: {
        name = key value;
        inherit value;
      }) xs
    );
  taken = prelude.filterAttrs (_: e: e != null);

  added = map (
    a:
    let
      x = bridge.applied a;
      reads = readsOf x.app.body;
    in
    x
    // {
      key = toJSON [
        (x.app.body.name or null)
        x.app.at
      ];
      whole = reads == null;
      reads = if reads == null then [ ] else reads;
      open = (x.app.body.declared or [ ]) == null;
    }
  ) applications;
  apps = was.apps // byKey (x: x.key) added;

  # ── the views that are new ──
  # A body's own firings do not count for itself, so an entry stands before it only where somebody else gives
  # it, and is new to it where all of those came in the last call.
  foreign = x: filter (g: g.app != x.key);
  # The choices at `node` on top of those made before: `start.new` with everything, `start.old` with what is
  # new. Each is made once.
  choices =
    start: node:
    (foldl' (
      acc: n:
      let
        stands = filter (e: foreign node.x e.givers != [ ]);
        here = stands ((was.supply.${node.x.app.at} or { }).${n} or [ ]);
        new = filter (e: all (g: g.round == was.round) (foreign node.x e.givers)) (
          stands ((was.news.${node.x.app.at} or { }).${n} or [ ])
        );
        cross =
          picks: es:
          if picks == [ ] || es == [ ] then [ ] else concatMap (p: map (e: p // { ${n} = e; }) es) picks;
      in
      {
        old = cross acc.old ([ null ] ++ filter (e: !(any (o: o.tag == e.tag) new)) here);
        new = cross acc.new ([ null ] ++ here) ++ cross acc.old new;
      }
    ) start node.names).new;
  every =
    node:
    choices {
      old = [ ];
      new = [ node.picks ];
    } node;
  opened =
    node:
    choices {
      old = [ node.picks ];
      new = [ ];
    } node;

  fire =
    x: took:
    let
      r = groundInstancesCore (
        (if x.app ? door then { inherit (x.app) door; } else { })
        // {
          views = { inherit (x) open; };
          context = x.app.context // mapAttrs (_: e: e.value) took;
          sources = (x.app.sources or { }) // mapAttrs (_: e: e.id) took;
          # Who gives what is known here, so a name nobody gives is absent, never unknown.
          body =
            if x.open then
              x.app.body // { declared = prelude.unique (x.reads ++ attrNames x.app.context); }
            else
              x.app.body;
        }
      );
      refused = builtins.isAttrs r;
      inside = if refused then [ ] else builtins.catAttrs "__takes" r;
    in
    {
      refusal = if refused then r else null;
      rows = if inside == [ ] then r else filter (d: !(d ? __takes)) r;
      takes =
        if x.whole then
          [ ]
        else if elem null inside then
          throw "${who}: '${x.app.body.name}' at '${x.app.at}' returns a function that takes its whole context (`args:`); under `supplies` nobody can say which names it rests on, so name them in its header"
        else
          concatLists inside;
    };
  # A view, or a node and the views below it. A choice that takes nothing at a node is what the node fired.
  grow =
    node: picks:
    let
      inherit (node) x;
      fired =
        if node ? fired && all (n: picks.${n} == null) node.names then node.fired else fire x (taken picks);
      view = { inherit x picks fired; };
      next = view // {
        names = prelude.unique (filter (n: !(picks ? ${n})) fired.takes);
      };
    in
    if next.names == [ ] then [ view ] else [ next ] ++ concatMap (grow next) (every next);
  roots = map (x: {
    inherit x;
    picks = { };
    names = x.reads;
  }) added;
  touched = attrValues (
    byKey
      (
        node:
        toJSON [
          node.x.key
          (mapAttrs (_: e: e.tag or null) node.picks)
        ]
      )
      (
        concatMap (at: concatMap (n: (was.waiting.${at} or { }).${n} or [ ]) (attrNames was.news.${at})) (
          attrNames was.news
        )
      )
  );
  grown = builtins.partition (v: v ? names) (
    concatMap (node: concatMap (grow node) (every node)) roots
    ++ concatMap (node: concatMap (grow node) (opened node)) touched
  );
  views = grown.wrong;
  refused = filter (v: v.fired.refusal != null) views;
  waiting = into was.waiting (old: here: old ++ map (i: i.node) here) (
    concatMap (
      node:
      map (n: {
        inherit n node;
        inherit (node.x.app) at;
      }) node.names
    ) (roots ++ grown.right)
  );

  # ── what the new views fired ──
  fired = concatMap (
    v:
    bridge.rowsOf (
      v.x
      // {
        inherit (v) picks;
        r = v.fired.rows;
      }
    )
  ) views;
  rows = was.rows ++ fired;
  byFiring = groupBy (r: r.id) fired;
  again = filter (id: was.ways ? ${id}) (attrNames byFiring);
  # Each firing's ways to come about: the entries that were taken, one list for each view it fired in.
  ways =
    was.ways
    // mapAttrs (
      id: rs: (was.ways.${id} or [ ]) ++ map (r: map (e: e.tag) (attrValues (taken r.x.picks))) rs
    ) byFiring;
  givers = concatMap (
    r:
    let
      passed = r.mint.passed or { };
      # A value handed on unread is the one that was read: the same name, from the same source.
      originOf =
        n:
        let
          from = passed.${n} or null;
          entry = r.x.picks.${from} or null;
          source = (r.x.app.sources or { }).${from} or null;
        in
        if from != null && entry != null then
          entry.origin
        else if from != null && source != null then
          toJSON [
            from
            source
          ]
        else
          "${r.id}:${n}";
    in
    if r.view.ctor == "member" && elem (r.view.kind or null) supplies then
      map (n: rec {
        inherit n;
        inherit (r) id view;
        inherit (r.view) at;
        app = r.x.key;
        round = was.round + 1;
        tag = "${id}:${n}";
        value = view.payload.${n};
        evidence = values.evidenceOf value;
        origin = originOf n;
      }) (attrNames r.view.payload)
    else
      [ ]
  ) (map (id: head byFiring.${id}) (attrNames (removeAttrs byFiring again)));

  # ── one value or two: the entries of a name ──
  # Whether `g` can hold only if the entry `on` does: with `on` taken out, no way leads to it. The ways are
  # rules without a negation, so what can come about is their least model.
  rests =
    supply: g: on:
    let
      rules = concatMap (
        e:
        if e.tag == on.tag then
          [ ]
        else
          concatMap (h: map (pos: scope.mkRule { inherit pos; } e.tag) ways.${h.id}) e.givers
      ) (concatLists (attrValues (supply.${g.at} or { })));
      possible = (scope.leastModel { } (scope.mkProgram rules)).derived;
    in
    !(any (all (t: possible ? ${t})) ways.${g.id});
  # The entry that `g` joins, else one of its own. An entry stays once it is there, so a tag always names one.
  place =
    supply: entries: g:
    let
      same = filter (e: e.origin == g.origin || values.proved e g) entries;
      equal = filter (values.alike g) entries;
      lean = filter (rests supply g) equal;
      join =
        tag: g:
        map (
          e:
          if e.tag == tag then
            e
            // {
              inherit (g) round;
              givers = e.givers ++ [ g ];
            }
          else
            e
        ) entries;
    in
    if entries != [ ] && same != [ ] then
      join (head same).tag g
    else if entries != [ ] && lean != [ ] then
      join (head lean).tag (g // { on = head lean; })
    else
      entries
      ++ [
        (
          g
          // {
            givers = [ g ];
            # The entries before it that `==` holds equal: a reader is handed the first that holds.
            before = if entries == [ ] then [ ] else equal;
          }
        )
      ];
  # `gs` in their places. A giver that leant on an entry, and can hold without it after all, is placed again.
  # The one with the shortest such way needs none of the others for it, so each round settles one for good.
  settle =
    supply: leaning: gs:
    let
      placed = into supply (foldl' (place supply)) gs;
      leant =
        leaning
        ++ concatMap (
          g:
          concatMap (
            e: if e.round != g.round then [ ] else filter (o: o.tag == g.tag && o ? on) e.givers
          ) placed.${g.at}.${g.n}
        ) gs;
      parted = builtins.partition (g: rests placed g g.on) leant;
      isWrong = g: any (w: w.tag == g.tag) parted.wrong;
    in
    if parted.wrong == [ ] then
      {
        inherit placed leant;
        moved = [ ];
      }
    else
      let
        next =
          settle
            (into placed (
              entries: _: map (e: e // { givers = filter (g: !(isWrong g)) e.givers; }) entries
            ) parted.wrong)
            parted.right
            (
              map (
                g:
                removeAttrs g [ "on" ]
                // {
                  round = was.round + 1;
                }
              ) parted.wrong
            );
      in
      next // { moved = parted.wrong ++ next.moved; };
  settled = settle was.supply was.leaning givers;
  supply = settled.placed;

  # ── the conditions, over all that is given now ──
  headsOf = gs: prelude.unique (map (g: bridge.headOf g.view) gs);
  none = gs: map (h: tm.not (tm.has h)) (headsOf gs);
  tagged = mapAttrs (_: mapAttrs (_: byKey (e: e.tag))) supply;
  waysOf =
    x:
    let
      here = supply.${x.app.at} or { };
      # For a body that took its whole context its own firings count: nothing splits it.
      theirs = if x.whole then (gs: gs) else foreign x;
      entries = tagged.${x.app.at} or { };
      baseOf = n: [ (none (concatMap (e: theirs e.givers) here.${n})) ];
      valueOf =
        n: tag:
        let
          e = entries.${n}.${tag};
        in
        map (h: [ (tm.has h) ] ++ none (concatMap (b: theirs entries.${n}.${b.tag}.givers) e.before)) (
          headsOf (theirs e.givers)
        );
      # Built once for each name of the header; none for a name that the body does not read.
      read = prelude.genAttrs x.reads (n: {
        base = baseOf n;
        value = mapAttrs (tag: _: valueOf n tag) entries.${n};
      });
      base = n: read.${n}.base or (baseOf n);
      value = n: tag: read.${n}.value.${tag} or (valueOf n tag);
      # The whole context held `n`: which entry was it?
      held =
        n:
        let
          v = rec {
            value = x.app.context.${n};
            evidence = values.evidenceOf value;
          };
          source = (x.app.sources or { }).${n} or null;
          stated = filter (e: e.id == source) here.${n};
          shown = filter (values.proved v) here.${n};
          # Another application here holds the name from the same source, so it stands there anyway.
          brought =
            source != null
            && any (
              o:
              !o.whole
              && o.app.at == x.app.at
              && o.app.context ? ${n}
              && (o.app.sources or { }).${n} or null == source
            ) (attrValues apps);
        in
        if stated != [ ] then
          value n (head stated).tag
        else if shown != [ ] then
          value n (head shown).tag ++ (if brought then base n else [ ])
        else if brought || (v.evidence != null && all (e: e.evidence != null) here.${n}) then
          base n
        else
          throw "${who}: '${x.app.body.name}' at '${x.app.at}' takes its whole context, and nothing shows which of the values given for '${n}' it was handed; state the `id` of that entry of `supplied` as the source of '${n}'";
      wayFor =
        picks: n:
        if x.whole then
          if x.app.context ? ${n} then held n else base n
        else if picks.${n} == null then
          base n
        else
          value n picks.${n}.tag;
    in
    picks:
    map concatLists (
      foldl' (acc: ws: concatMap (way: map (w: way ++ [ w ]) ws) acc) [ [ ] ] (
        map (wayFor picks) (attrNames (if x.whole then here else builtins.intersectAttrs here picks))
      )
    );

  # What a context brings is a fact. What a firing gave is none, also where a body that takes its whole
  # context was handed it.
  broughtBy =
    x:
    if x.whole then
      removeAttrs x.app.context (attrNames (supply.${x.app.at} or { }))
    else
      x.app.context;
  given = mapAttrs (
    at: here:
    removeAttrs here (
      concatMap (x: if x.app.at == at then attrNames (broughtBy x) else [ ]) (attrValues apps)
    )
  ) supply;
  assembled = bridge.assemble rows {
    applications = attrValues apps;
    views = {
      ways =
        let
          of = mapAttrs (_: waysOf) apps;
        in
        x: of.${x.key} x.picks;
      # The names a body gives itself. It can lack one of them in a view, and no atom says that nobody else
      # gives it, so that absence counts as unnamed.
      own =
        r:
        let
          here = supply.${r.view.at} or { };
        in
        filter (n: any (e: any (g: g.app == r.x.key) e.givers) here.${n}) (attrNames here);
      # The entries each firing gives. Its head says that it gives them, so firings that share one must give
      # the same; else a reader of one would be answered by the other.
      gives = mapAttrs (_: map (g: g.entry)) (
        groupBy (g: g.id) (
          concatMap (e: map (g: g // { entry = e.tag; }) e.givers) (
            concatMap (here: concatLists (attrValues here)) (attrValues supply)
          )
        )
      );
      coordinates =
        named:
        concatMap (x: named true x.app.at (attrNames (broughtBy x))) (attrValues apps)
        ++ concatMap (at: named false at (attrNames given.${at})) (attrNames given);
      # A given name is there while a firing gives it.
      supplied =
        coordinate:
        concatMap (
          at:
          concatMap (
            n:
            map (h: coordinate n at // { when = tm.has h; }) (
              headsOf (concatMap (e: e.givers) given.${at}.${n})
            )
          ) (attrNames given.${at})
        ) (attrNames given);
    };
  };
in
# A refusal is handed back as it is, also to a caller who goes on calling.
if prior.refused or false then
  prior
else if refused != [ ] then
  (head refused).fired.refusal // { settled = false; }
else
  builtins.seq (added == [ ] || bridge.apart (attrValues was.apps ++ added)) {
    settled = views == [ ];
    inherit (assembled) firings;
    # Views that are only opened are no answer.
    declarations =
      if views == [ ] then
        assembled.declarations
      else
        throw "${who}: not settled: this call fired new views of ${
          builtins.concatStringsSep ", " (
            prelude.unique (map (v: "'${v.x.app.body.name}' at '${v.x.app.at}'") views)
          )
        }. Call again with this result as `prior` until `settled`; until then `firings` and `supplied` say what may hold, and nothing says what does";
    supplied = mapAttrs (
      _:
      mapAttrs (
        _:
        map (e: {
          inherit (e) id value;
          givers = map (g: {
            firing = g.id;
            head = bridge.headOf g.view;
          }) e.givers;
        })
      )
    ) supply;
    __views = {
      inherit
        supplies
        apps
        waiting
        rows
        ways
        supply
        ;
      round = was.round + 1;
      leaning = settled.leant;
      # The entries that got a giver, by name: whoever reads the name is looked at again.
      news = mapAttrs (
        at: here:
        mapAttrs (n: _: filter (e: e.round == was.round + 1) supply.${at}.${n}) (groupBy (g: g.n) here)
      ) (groupBy (g: g.at) (givers ++ settled.moved));
    };
  }
