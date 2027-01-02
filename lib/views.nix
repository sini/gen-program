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
  pendingWork,
}:
let
  taken = prelude.filterAttrs (_: e: e != null);
  inOrder' = builtins.sort (a: b: a.rank < b.rank);
  # A name that nobody gave yet.
  unknown = {
    entries = null;
    index = null;
    origins = { };
    round = 0;
    landed = { };
    joined = false;
    leant = [ ];
  };
in
# `bridge`: what the bridge has for one call: `applied` (an application, checked, with its guard), `rowsOf` (the
# rows of what one fired), `apart` (the checks over applications), `headOf`, `assemble`, and `namers`, the caller's
# names for atoms. `pendingWork` is `pending.nix`, opened only by a call that says who was not heard.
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
    length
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
        rows = null;
        ways = null;
        supply = { };
        count = 0;
        leaning = [ ];
        news = { };
      }
    else if (prior.__views or { }).supplies or null != supplies then
      throw "${who}: `prior` is null or the result of an earlier call with the same `supplies`"
    else
      prior.__views;
  # A map that gains a few names a call. `//` copies a whole set, on Lix each time, so the names stand in layers,
  # the newest first, and a layer takes in the next as long as that is no larger: a name is copied once for
  # each doubling.
  add =
    map: size: new:
    if map != null && map.size <= size then
      add map.rest (map.size + size) (map.names // new)
    else
      {
        inherit size;
        names = new;
        rest = map;
      };
  look =
    map: n:
    if map == null then
      null
    else if map.names ? ${n} then
      map.names.${n}
    else
      look map.rest n;
  whole = map: if map == null then { } else whole map.rest // map.names;
  find = maps: at: look (maps.${at} or null);
  # `items` carry `at` and `n`; each group is joined to what `old` holds there, or to null.
  into =
    old: join: items:
    old
    // mapAttrs (
      at: here:
      let
        there = old.${at} or null;
        names = groupBy (i: i.n) here;
      in
      add there (length (attrNames names)) (mapAttrs (n: join (look there n)) names)
    ) (groupBy (i: i.at) items);
  orNone = xs: if xs == null then [ ] else xs;
  byKey =
    key: xs:
    listToAttrs (
      map (value: {
        name = key value;
        inherit value;
      }) xs
    );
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
  stands = x: any (g: g.app != x.key);
  # The choices at `node` on top of those made before: `start.new` with everything, `start.old` with what is
  # new. Each is made once.
  choices =
    start: node:
    (foldl' (
      acc: n:
      let
        here = filter (e: stands node.x e.givers) (inOrder (nameOf was.supply node.x.app.at n).entries);
        new = filter (e: stands node.x e.givers && !(stands node.x e.older)) (
          (was.news.${node.x.app.at} or { }).${n} or [ ]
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
        concatMap (at: concatMap (n: orNone (find was.waiting at n)) (attrNames was.news.${at})) (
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
  waiting = into was.waiting (old: here: orNone old ++ map (i: i.node) here) (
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
  # The calls hang together by a link each, so none copies what the earlier ones fired.
  rows = {
    key = was.round;
    inherit fired;
    earlier = was.rows;
  };
  allRows = concatMap (r: r.fired) (
    prelude.reverseList (
      builtins.genericClosure {
        startSet = [ rows ];
        operator = r: if r.earlier == null then [ ] else [ r.earlier ];
      }
    )
  );
  byFiring = groupBy (r: r.id) fired;
  again = filter (id: look was.ways id != null) (attrNames byFiring);
  # Each firing's ways to come about: the entries that were taken, one list for each view it fired in.
  ways = add was.ways (length (attrNames byFiring)) (
    mapAttrs (
      id: rs:
      orNone (look was.ways id)
      ++ map (r: map (e: { inherit (e) n tag; }) (attrValues (taken r.x.picks))) rs
    ) byFiring
  );
  givers = prelude.imap0 (i: g: g // { rank = was.count + i; }) (
    concatMap (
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
    ) (map (id: head byFiring.${id}) (attrNames (removeAttrs byFiring again)))
  );

  # ── one value or two: the entries of a name ──
  # What a name holds. `entries` by tag; `index` from what a value shows of itself to the entry that shows no more
  # and no less, `exact`, and to the groups of those that `==` holds equal, each by its first and its last; it is
  # read only once a second giver comes. `origins` from an origin to the entry that has it from elsewhere. Of
  # the last call the entries that got a giver, `landed`, whether one of them was there, `joined`, and the
  # givers that leant.
  nameOf =
    supply: at: n:
    let
      name = find supply at n;
    in
    if name == null then unknown else name;
  inOrder = entries: inOrder' (attrValues (whole entries));
  # The entries that the ways to `g` lead through, `on` the end of a way.
  cone =
    supply: g: on:
    builtins.genericClosure {
      startSet = map (e: e // { key = e.tag; }) (concatLists (look ways g.id));
      operator =
        e:
        if e.tag == on then
          [ ]
        else
          concatMap (h: map (e: e // { key = e.tag; }) (concatLists (look ways h.id)))
            (entryOf supply g.at e).givers;
    };
  entryOf =
    supply: at: e:
    look (find supply at e.n).entries e.tag;
  # Whether `g` can hold only if the entry `on` does: with `on` taken out, no way leads to it. The ways are
  # rules without a negation, so what can come about is their least model.
  rests =
    supply: g: on:
    let
      rules = concatMap (
        e:
        if e.tag == on then
          [ ]
        else
          concatMap (h: map (way: scope.mkRule { pos = map (t: t.tag) way; } e.tag) (look ways h.id))
            (entryOf supply g.at e).givers
      ) (cone supply g on);
      possible = (scope.leastModel { } (scope.mkProgram rules)).derived;
    in
    !(any (all (t: possible ? ${t.tag})) (look ways g.id));
  # The entry that `g` joins, else one of its own. An entry stays once it is there, so a tag always names one.
  place =
    supply: name: g:
    let
      entry = look name.entries;
      inherit (g.evidence) key;
      origin = if entry g.origin != null then g.origin else name.origins.${g.origin} or null;
      seen = if name.entries == null || key == null then null else look name.index key;
      peers =
        if seen == null then
          {
            exact = null;
            groups = [ ];
          }
        else
          seen;
      equal = filter (p: values.alike g (entry p.first)) peers.groups;
      group = if equal == [ ] then null else head equal;
      lean =
        if group == null then
          [ ]
        else
          filter (rests supply g) (
            map (e: e.tag) (
              inOrder' (
                filter (e: e != null && e.group == group.first) (
                  map (e: if e.n == g.n then entry e.tag else null) (cone supply g null)
                )
              )
            )
          );
      join =
        tag: g:
        name
        // {
          entries = add name.entries 1 {
            ${tag} = entry tag // {
              givers = (entry tag).givers ++ [ g ];
            };
          };
          landed = name.landed // {
            ${tag} = null;
          };
          joined = true;
          leant = if g ? on then name.leant ++ [ g ] else name.leant;
        };
    in
    if origin != null then
      join origin g
    else if peers.exact != null && values.proved (entry peers.exact) g then
      join peers.exact g
    else if lean != [ ] then
      join (head lean) (g // { on = head lean; })
    else
      name
      // {
        entries = add name.entries 1 {
          ${g.tag} = g // {
            givers = [ g ];
            group = if group == null then g.tag else group.first;
          };
        };
        index =
          if key == null then
            name.index
          else
            add name.index 1 {
              ${key} = {
                exact = if peers.exact == null && g.evidence.exact then g.tag else peers.exact;
                groups = if group == null then peers.groups ++ [ { first = g.tag; } ] else peers.groups;
              };
            };
        origins = if g.origin == g.tag then name.origins else name.origins // { ${g.origin} = g.tag; };
        landed = name.landed // {
          ${g.tag} = null;
        };
      };
  # `gs` in their places. A giver that leant on an entry, and can hold without it after all, is placed again,
  # after all others. The one with the shortest such way needs none of the others for it, so each round settles
  # one for good.
  settle =
    supply: leaning: count: gs:
    let
      placed = into supply (
        old:
        let
          name = if old == null then unknown else old;
        in
        foldl' (place supply) (
          name
          // {
            round = was.round + 1;
            landed = if name.round == was.round + 1 then name.landed else { };
            joined = false;
            leant = [ ];
          }
        )
      ) gs;
      touched = concatMap (here: map (find placed (head here).at) (attrNames (groupBy (g: g.n) here))) (
        attrValues (groupBy (g: g.at) gs)
      );
      leant = leaning ++ concatMap (name: name.leant) touched;
      # A way to an entry that was there is new only where that entry, or a firing, came about once more.
      parted =
        if again == [ ] && !(any (name: name.joined) touched) then
          {
            right = leant;
            wrong = [ ];
          }
        else
          builtins.partition (g: rests placed g g.on) leant;
      without =
        name: wrong:
        name
        // {
          entries = foldl' (
            entries: w:
            let
              e = look entries w.on;
            in
            add entries 1 {
              ${w.on} = e // {
                givers = filter (g: g.tag != w.tag) e.givers;
              };
            }
          ) name.entries wrong;
        };
    in
    if parted.wrong == [ ] then
      {
        inherit placed leant count;
        moved = [ ];
      }
    else
      let
        next = settle (into placed without parted.wrong) parted.right (count + length parted.wrong) (
          prelude.imap0 (
            i: g:
            removeAttrs g [ "on" ]
            // {
              round = was.round + 1;
              rank = count + i;
            }
          ) parted.wrong
        );
      in
      next // { moved = parted.wrong ++ next.moved; };
  settled = settle was.supply was.leaning (was.count + length givers) givers;
  supply = settled.placed;
  known = mapAttrs (_: names: whole names) supply;
  listed = mapAttrs (_: mapAttrs (_: name: inOrder name.entries)) known;

  # ── the conditions, over all that is given now ──
  # The bridge's own atoms, where a condition would name several heads: `any` of a list holds. Each view then
  # has one rule, however many give a value.
  prefix = "gen-program:";
  ruleOf = head: h: {
    inherit head;
    relata = [ ];
    when = tm.has h;
  };
  atomOf =
    of: heads:
    if length heads < 2 then
      {
        atom = if heads == [ ] then null else head heads;
        rules = [ ];
      }
    else
      rec {
        atom = prefix + toJSON of;
        rules = map (ruleOf atom) heads;
      };
  heldBy = gs: attrNames (groupBy (g: bridge.headOf g.view) gs);
  # `atom`: one of `heads` holds, which says that some giver of `givers` does. `but`, by body, for those that ask and give: some giver that is not its
  # own does. That one is met before it in the list of bodies or after it, and both are built by one step from
  # the next, so the rules number the bodies and not their pairs.
  othersOf =
    of: asking: givers: heads:
    let
      byApp = groupBy (g: g.app) givers;
      names = attrNames byApp;
      last = length names - 1;
      own = map (
        name:
        atomOf (
          of
          ++ [
            "of"
            name
          ]
        ) (heldBy byApp.${name})
      ) names;
      ownAt = i: (builtins.elemAt own i).atom;
      before =
        i:
        if i == 0 then
          null
        else if i == 1 then
          ownAt 0
        else
          prefix
          + toJSON (
            of
            ++ [
              "before"
              i
            ]
          );
      after =
        i:
        if i == last then
          null
        else if i == last - 1 then
          ownAt last
        else
          prefix
          + toJSON (
            of
            ++ [
              "after"
              i
            ]
          );
      but = listToAttrs (
        prelude.imap0 (i: name: {
          inherit name;
          value =
            atomOf
              (
                of
                ++ [
                  "but"
                  name
                ]
              )
              (
                filter (h: h != null) [
                  (before i)
                  (after i)
                ]
              );
        }) names
      );
      all = atomOf of heads;
      asks = filter (name: byApp ? ${name}) asking;
    in
    {
      inherit but;
      inherit (all) atom;
      rules =
        all.rules
        ++ (
          if asks == [ ] then
            [ ]
          else
            concatMap (o: o.rules) (own ++ map (name: but.${name}) asks)
            ++ concatMap (
              i:
              map (ruleOf (before i)) [
                (before (i - 1))
                (ownAt (i - 1))
              ]
              ++ map (ruleOf (after (last - i))) [
                (after (last - i + 1))
                (ownAt (last - i + 1))
              ]
            ) (builtins.genList (i: i + 2) (if last < 2 then 0 else last - 1))
        );
    };
  # The conditions on one name, for each of `asking`: a body that gives the name itself, whose own firings do
  # not count for it, or "" for all others and for one that took its whole context, which nothing splits.
  conditionsOf =
    at: n: asking:
    let
      es = map (
        e: othersOf [ "holds" at e.tag ] asking e.givers (heldBy e.givers) // { inherit (e) tag group; }
      ) readable.${at}.${n};
      # One entry says of the name what it says of itself.
      given =
        if length es == 1 then
          head es // { rules = [ ]; }
        else if es == [ ] then
          {
            atom = null;
            but = { };
            rules = [ ];
          }
        else
          othersOf [ "given" at n ] asking (concatMap (e: e.givers) readable.${at}.${n}) (map (e: e.atom) es);
      # Of values that `==` holds equal a reader is handed the first that holds: `upTo` says that this one or one
      # before it does, by one step from the one before.
      chainsFor =
        for:
        concatMap
          (
            es:
            let
              upTo =
                i:
                if i == 0 then
                  (head es).atom
                else
                  prefix
                  + toJSON [
                    "upTo"
                    at
                    (builtins.elemAt es i).tag
                    for
                  ];
            in
            prelude.imap0 (i: e: {
              name = e.tag;
              # One who is heard later can give the value of an earlier entry, so its absence rests on him too.
              value = [
                (tm.has e.atom)
              ]
              ++ (if i == 0 then [ ] else [ (tm.not (tm.has (upTo (i - 1)))) ])
              ++ (if i != 0 && names ? pending && unheard.waits then unheard.mayCome at n else [ ]);
              rules =
                if i == 0 || i + 1 == length es then
                  [ ]
                else
                  map (ruleOf (upTo i)) [
                    e.atom
                    (upTo (i - 1))
                  ];
            }) es
          )
          (
            attrValues (
              groupBy (e: e.group) (
                filter (e: e.atom != null) (
                  map (e: {
                    inherit (e) tag group;
                    atom = if e.but ? ${for} then e.but.${for}.atom else e.atom;
                  }) es
                )
              )
            )
          );
      by = prelude.genAttrs asking (
        for:
        let
          chains = chainsFor for;
          any' = if given.but ? ${for} then given.but.${for}.atom else given.atom;
        in
        {
          base =
            if names ? pending && unheard.waits then
              (if any' == null then [ ] else [ (tm.not (tm.has any')) ]) ++ unheard.mayCome at n
            else if any' == null then
              [ ]
            else
              [ (tm.not (tm.has any')) ];
          value = listToAttrs chains;
          rules = concatMap (e: e.rules) chains;
        }
      );
    in
    {
      inherit by;
      rules = given.rules ++ concatMap (e: e.rules) (es ++ attrValues by);
    };
  appsAt = groupBy (x: x.app.at) (attrValues apps);
  # ── who has not been heard ──
  unheard = pendingWork.workOf {
    inherit
      apps
      appsAt
      allRows
      readable
      ;
    inherit (bridge) headOf;
    # The bodies that were held and then applied, each with the call that applied it.
    heardIn =
      was.heardIn or { }
      // mapAttrs (_: _: was.round) (builtins.intersectAttrs (was.held or { }) (byKey (x: x.key) added));
    # The heads under which somebody gave, each with the first call that had it: the earliest link comes last. A
    # firing that stands for an answer that cannot be known gave nothing.
    underSince =
      foldl'
        (
          acc: link:
          acc
          // listToAttrs (
            map
              (r: {
                name = bridge.headOf r.view;
                value = link.key;
              })
              (
                filter (
                  r:
                  r.view.ctor == "member"
                  && elem (r.view.kind or null) supplies
                  && !(unheard.unknown != null && unheard.unknown ? ${r.id})
                ) link.fired
              )
          )
        )
        { }
        (
          builtins.genericClosure {
            startSet = [ rows ];
            operator = r: if r.earlier == null then [ ] else [ r.earlier ];
          }
        );
    readAt = at: whole (waiting.${at} or null);
  } bridge.namers names;
  # Every name that is given; and every name that is read, where somebody who was not heard may give it.
  readable =
    if !(names ? pending) then
      listed
    else
      mapAttrs (at: here: mapAttrs (_: _: [ ]) (whole (waiting.${at} or null)) // here) (
        mapAttrs (_: _: { }) appsAt // listed
      );
  # By place and name, for each that asks: the bodies that read the name, and those that took all.
  asked = mapAttrs (
    at: here:
    let
      all' = if any (x: x.whole) appsAt.${at} then [ "" ] else [ ];
      read = whole (waiting.${at} or null);
    in
    mapAttrs (
      n: es:
      let
        gives = groupBy (g: g.app) (concatMap (e: e.givers) es);
        readers = map (node: if gives ? ${node.x.key} then node.x.key else "") (read.${n} or [ ]);
      in
      conditionsOf at n (attrNames (groupBy (for: for) (all' ++ readers)))
    ) (if all' == [ ] then builtins.intersectAttrs read here else here)
  ) readable;
  waysOf =
    x:
    let
      here = readable.${x.app.at} or { };
      conditions =
        n:
        let
          fors = asked.${x.app.at}.${n}.by;
        in
        if x.whole then fors."" else fors.${x.key} or fors."";
      base = n: [ (conditions n).base ];
      value =
        n: tag:
        let
          c = (conditions n).value;
        in
        if c ? ${tag} then [ c.${tag} ] else [ ];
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
              o: !o.whole && o.app.context ? ${n} && (o.app.sources or { }).${n} or null == source
            ) appsAt.${x.app.at};
        in
        if stated != [ ] then
          value n (head stated).tag
        else if shown != [ ] then
          value n (head shown).tag ++ (if brought then base n else [ ])
        else if brought || (v.evidence.exact && all (e: e.evidence.exact) here.${n}) then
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
    if x.whole then removeAttrs x.app.context (attrNames (known.${x.app.at} or { })) else x.app.context;
  given = mapAttrs (
    at: here: removeAttrs here (concatMap (x: attrNames (broughtBy x)) appsAt.${at})
  ) listed;
  assembled = bridge.assemble allRows {
    applications = attrValues apps;
    views =
      (
        if names ? pending then
          {
            inherit (unheard) unknown heads;
            mayComeAny = x: if unheard.waits && x.whole then unheard.mayComeAny x.app.at else [ ];
          }
        else
          { }
      )
      // {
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
            here = listed.${r.view.at} or { };
          in
          filter (n: here ? ${n} && any (e: any (g: g.app == r.x.key) e.givers) here.${n}) (
            attrNames (r.mint.absent or { })
          );
        # The entries each firing gives. Its head says that it gives them, so firings that share one must give
        # the same; else a reader of one would be answered by the other.
        gives = mapAttrs (_: map (g: g.entry)) (
          groupBy (g: g.id) (
            concatMap (
              e:
              map (
                g:
                g
                // {
                  # A body that reads the name must not find its own firing under another's head.
                  entry = if (asked.${g.at}.${g.n}.by or { }) ? ${g.app} then "${e.tag} by ${g.app}" else e.tag;
                }
              ) e.givers
            ) (concatMap (here: concatLists (attrValues here)) (attrValues listed))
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
              map (h: coordinate n at // { when = tm.has h; }) (heldBy (concatMap (e: e.givers) given.${at}.${n}))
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
else if was ? held && !(names ? pending) then
  throw "${who}: `prior` held pending bodies, so this call cannot omit `pending`"
else
  builtins.seq
    (
      (added == [ ] || bridge.apart (attrValues was.apps ++ added))
      && (
        !(names ? pending)
        || (
          (
            !(was ? held)
            || (
              let
                missing = builtins.filter (k: !(unheard.held ? ${k}) && !(apps ? ${k})) (attrNames was.held);
              in
              missing == [ ]
              || (
                let
                  b = builtins.head was.held.${builtins.head missing};
                in
                throw "${who}: '${b.policy}' at '${b.at}' was held in `prior` and is neither held nor applied here"
              )
            )
          )
          && unheard.checked
        )
      )
    )
    {
      settled = views == [ ];
      inherit (assembled) firings;
      # Views that are only opened are no answer.
      declarations =
        if views != [ ] then
          throw "${who}: not settled: this call fired new views of ${
            builtins.concatStringsSep ", " (
              prelude.unique (map (v: "'${v.x.app.body.name}' at '${v.x.app.at}'") views)
            )
          }. Call again with this result as `prior` until `settled`; until then `firings` and `supplied` say what may hold, and nothing says what does"
        else if names ? pending && unheard.breach != [ ] then
          throw "${who}: ${head unheard.breach}"
        else if any (d: prelude.hasPrefix prefix d.head) assembled.declarations then
          throw "${who}: a namer gave a head that begins with '${prefix}', which is how the bridge names atoms of its own; begin it otherwise"
        else
          assembled.declarations
          ++ (if names ? pending && unheard.waits then unheard.rules else [ ])
          ++ concatMap (here: concatMap (c: c.rules) (attrValues here)) (attrValues asked);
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
      ) listed;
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
        inherit (settled) count;
        # The entries that got a giver, by name: whoever reads the name is looked at again.
        news = mapAttrs (
          at: here:
          mapAttrs (
            n: _:
            let
              name = find supply at n;
            in
            map (
              t:
              let
                e = look name.entries t;
              in
              e // { older = filter (g: g.round != was.round + 1) e.givers; }
            ) (attrNames name.landed)
          ) (groupBy (g: g.n) here)
        ) (groupBy (g: g.at) (givers ++ settled.moved));
      }
      // (if names ? pending then { inherit (unheard) held heardIn; } else { });
    }
