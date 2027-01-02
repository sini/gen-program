# THE DECLARATIONS OF FIRED POLICY BODIES: `instanceDeclarations`, the bridge from the policy-body
# algebra (`body`, `groundInstances`) to the rule algebra (`declaration`, `program`).
#
# Spec of record: den-ag-design specs/2026-11-16-gen-program-rules-of-bridge-spec.md,
# under its spec gate's conditions.
#
# `instanceDeclarations { fact; abnormal; suppliedFact ?; } applications` fires each application through
# `groundInstances` and returns `{ declarations; firings; }`: the declarations `program` takes, and
# the firings they came from keyed by FIRING identity. Every atom is a string the caller wrote:
# `fact view -> { head; relata; label?; promote?; }` names a member/deliver/edge/realize firing's
# fact, and `abnormal { policy; at; } -> { head; relata; }` names the abnormality a suppress firing
# asserts and every firing of `policy` at `at` is defeated by (McCarthy's pair, as gen-rules'
# catalogue states it). The optional `suppliedFact { name; at; } -> { head; relata; }` names the fact
# that `name` is supplied at `at`. The bridge writes only the BODY: the application's `when`,
# `not ab`, and `not` each coordinate the firing read and did not find.
#
# Three identities stay apart: the FACT is the caller's head (two firings naming one head are two
# supports of it), the FIRING is minted here over the interpreter's firing mint plus the policy and
# the context identifier, and the OCCURRENCE (one delivered contribution at one receiver) is not
# constructed here. The order of applications and clauses is in no identity: the output is in
# firing-identity order. A declaration a closure returned is told apart by its place in that list. A
# `forEach` item is identified by the interpreter: under a keyed `over` by its name, a semantic
# identity; under a list `over` by its index, provenance only, so such a firing's identity moves with
# the order of `over`, and a delivering list iteration is refused by name before it reaches here.
#
# Only fired `suppress` records produce abnormality rules; a declared codomain is never read.
#
# With `supplies`, the kinds of member whose payloads give names to the bodies at the same `at`, a body is
# fired once for each view of those names, over several calls (`prior`, `settled`, `supplied`): `views.nix`.
# What it fired comes back here, so one place writes declarations and checks heads.
{
  prelude,
  T,
  hashIdentity,
  identityOf,
  isExact,
  groundInstances,
  ctorNames,
  viewsOf,
}:
let
  inherit (builtins)
    attrNames
    concatMap
    elem
    filter
    foldl'
    isAttrs
    isString
    sort
    toJSON
    ;
  tm = T.term;
  who = "gen-program.instanceDeclarations";
  isRefusal = v: isAttrs v && (v.refused or false) == true;

  digestOf =
    t:
    let
      i = identityOf t;
    in
    if isExact i then i.minted else null;

  # A body's identity: its clauses' rule identities, as a set (clause order is not identity).
  bodyDigest =
    b:
    let
      ds = map (c: (c.__mint or { }).minted or null) b.clauses;
    in
    if elem null ds then
      null
    else
      hashIdentity "instance-body" [ "clauses" ] (_: sort (x: y: x < y) ds);

  checkApplication =
    a:
    prelude.checkOptions who [ "body" "context" "at" "when" "sources" "door" ] (
      prelude.checkRequired who [ "body" "context" "at" "when" ] a
    );

  # FIRING identity: the firing's own mint (the rule identity, which carries the constructor and the
  # kind, plus the read sources), qualified by what the interpreter cannot see: the policy and the
  # application's context identifier.
  firingId =
    app: d:
    let
      m = d.__mint;
    in
    if !(elem d.ctor ctorNames) then
      throw "${who}: a firing of '${app.body.name}' at '${app.at}' carries the constructor '${toString d.ctor}', which is not one of ${toString ctorNames}; it is refused, never dropped"
    else if !(m ? minted) then
      throw "${who}: a '${d.ctor}' firing of '${app.body.name}' at '${app.at}' has no identity (${m.unmintable or "unmintable"}); give every read coordinate a source"
    else
      hashIdentity "instance-firing" [ "policy" "at" "firing" ] (
        l:
        {
          policy = app.body.name;
          inherit (app) at;
          firing = m.minted;
        }
        .${l}
      );

  # A namer's result is closed: a field the bridge would overwrite (`when`) or drop is refused.
  abOf =
    names: policy: at:
    prelude.checkOptions "${who}: the `abnormal` namer's result" [ "head" "relata" ] (
      names.abnormal { inherit policy at; }
    );
  factOf =
    names: view:
    prelude.checkOptions "${who}: the `fact` namer's result" [ "head" "relata" "label" "promote" ] (
      names.fact view
    );
  # A name's atom, and the fact that a body may still conclude something: closed, as the other namers' results are.
  suppliedOf =
    names: name: at:
    prelude.checkOptions "${who}: the `suppliedFact` namer's result" [ "head" "relata" ] (
      names.suppliedFact { inherit name at; }
    );
  pendingOf =
    names: a:
    prelude.checkOptions "${who}: the `pending.fact` namer's result" [ "head" "relata" ] (
      names.pending.fact a
    );
  namers = {
    abnormal = abOf;
    supplied = suppliedOf;
    pending = pendingOf;
  };
  atOf =
    a:
    if !(isString a.at) then
      throw "${who}: `at` is a ${builtins.typeOf a.at}, expected a context identifier (a string)"
    else
      a;
  # The abnormality defeating a firing is its application's (the policy at `at`), so it is named, and the
  # guard built, once per application rather than once per firing.
  guardOf =
    a: self:
    tm.all [
      a.when
      (tm.not (tm.has self.head))
    ];
  # The rows of what `x`, `{ app; r; … }`, fired.
  rowsOf =
    x:
    map (
      d:
      let
        id = firingId x.app d;
      in
      {
        inherit id x;
        mint = d.__mint;
        view = (removeAttrs d [ "__mint" ]) // {
          policy = x.app.body.name;
          inherit (x.app) at;
          firing = id;
        };
      }
    ) x.r;

  ruleBridge =
    names: applications:
    let
      apps = map checkApplication applications;
      # Each application fires once; a refusal from the interpreter is returned unchanged.
      fired = map (
        a:
        let
          a' = atOf a;
          r = groundInstances (
            { sources = a.sources or { }; } // (if a ? door then { inherit (a) door; } else { })
          ) a.context a.body;
          self = abOf names a'.body.name a'.at;
          guard = guardOf a' self;
        in
        {
          app = a';
          inherit r self guard;
        }
      ) apps;
      refusals = filter (x: isRefusal x.r) fired;
    in
    if refusals != [ ] then
      (builtins.head refusals).r
    else
      builtins.seq (applicationsApart fired) (
        assemble names (concatMap rowsOf fired) {
          applications = fired;
          views = null;
        }
      );

  # Whatever the applications fired, each `{ app; … }`.
  applicationsApart =
    fired:
    let
      # ── APPLICATION and BODY collisions ──
      appKey =
        x:
        toJSON [
          x.app.body.name
          x.app.at
        ];
      byApp = builtins.all (
        g:
        builtins.length g == 1
        || throw "${who}: '${(builtins.head g).app.body.name}' is applied twice at '${(builtins.head g).app.at}'; an application is identified by its policy and its context identifier, and two presentations of one are refused because nothing shows them to be one without comparing context values"
      ) (builtins.attrValues (builtins.groupBy appKey fired));
      byName = builtins.all (
        g:
        let
          n = (builtins.head g).app.body.name;
          ds = prelude.unique (map (x: bodyDigest x.app.body) g);
        in
        builtins.length g == 1
        || (
          if elem null ds then
            throw "${who}: two applications name the policy '${n}' and a clause of one has no identity, so they cannot be shown to be one body"
          else
            builtins.length ds == 1
            || throw "${who}: two different bodies are named '${n}' (${builtins.concatStringsSep " and " ds}); a suppress target names a policy, so the name must identify one body"
        )
      ) (builtins.attrValues (builtins.groupBy (x: x.app.body.name) fired));

    in
    builtins.seq byApp byName;

  # The declarations of what fired, `rows` of `rowsOf`. `views` is null where each application fired once, in
  # its own context; else it is what `views.nix` knows of the names that firings gave.
  assemble =
    names: rows:
    { applications, views }:
    let
      ab = abOf names;
      # ── FIRINGS, keyed by identity ──
      # An identity carries its policy and context identifier, and those are unique per application
      # (above), so a repeated identity comes from ONE application: one computation repeated (same
      # terms, same context), or one firing in several views. It collapses.
      byId = builtins.groupBy (f: f.id) rows;
      ids = attrNames byId;
      firings =
        if builtins.length rows == builtins.length ids then
          builtins.mapAttrs (_: builtins.head) byId
        else
          builtins.mapAttrs (
            _: group:
            let
              first = builtins.head group;
              v = first.view;
              field =
                if v.ctor == "member" then
                  "kind"
                else if v.ctor == "edge" || v.ctor == "suppress" || v.ctor == "realize" then
                  "target"
                else
                  null;
            in
            if builtins.length group == 1 || field == null || !(builtins.hasAttr field v) then
              first
            else
              first
              // {
                view = v // {
                  ${field} =
                    let
                      kept = v.${field};
                      equalString =
                        r:
                        let
                          value = r.view.${field} or null;
                        in
                        if isString value && value == kept then value else "";
                    in
                    if isString kept then
                      (import ./keep-string-context.nix) equalString kept (builtins.tail group)
                    else
                      kept;
                };
              }
          ) byId;

      # ── THE COORDINATES A FIRING READ AND DID NOT FIND ──
      # A firing decided by an absence holds only while the coordinate stays absent, and the solver can
      # withdraw it only if the absence is in the program. So an absent read is lowered to
      # `not (has <the coordinate's atom>)`, and an application states as a fact every coordinate its
      # context supplies, whether or not its own body reads it: the firing that found the coordinate
      # absent may be another application's, or an earlier pass's.
      hasCoordinate = names ? suppliedFact;
      coordinate =
        name: at:
        let
          c = prelude.checkOptions "${who}: the `suppliedFact` namer's result" [ "head" "relata" ] (
            names.suppliedFact { inherit name at; }
          );
        in
        if isString c.head then
          c
        else
          throw "${who}: the `suppliedFact` namer returned a ${builtins.typeOf c.head} head for '${name}' at '${at}'; an atom is a string the caller names";
      whenOf =
        f:
        if (f.mint.absent or { }) == { } || !hasCoordinate then
          f.x.guard
        else
          tm.all (
            [ f.x.guard ]
            ++ map (n: tm.not (tm.has (coordinate n f.view.at).head)) (
              attrNames (
                if views == null then f.mint.absent or { } else removeAttrs (f.mint.absent or { }) (views.own f)
              )
            )
          );
      # Every coordinate this pass names, grouped by its atom; within a group the supplied ones first.
      namedCoordinates =
        supplied: at:
        map (name: {
          inherit supplied name at;
          fact = coordinate name at;
        });
      coordinates = builtins.groupBy (c: c.fact.head) (
        if !hasCoordinate then
          [ ]
        else
          (
            if views == null then
              concatMap (x: namedCoordinates true x.app.at (attrNames x.app.context)) applications
            else
              views.coordinates namedCoordinates
          )
          ++ concatMap (f: namedCoordinates false f.view.at (attrNames (f.mint.absent or { }))) (
            builtins.attrValues firings
          )
      );
      supplied = concatMap (g: if (builtins.head g).supplied then [ (builtins.head g).fact ] else [ ]) (
        builtins.attrValues coordinates
      );
      # A coordinate's atom is one fact: no second coordinate, no conclusion and no abnormality shares it.
      coordinatesApart = builtins.all (
        h:
        let
          g = coordinates.${h};
          c = builtins.head g;
          others = filter (o: o.name != c.name || o.at != c.at) g;
          o = builtins.head others;
        in
        if others != [ ] then
          throw "${who}: the `suppliedFact` namer names '${h}' for both '${c.name}' at '${c.at}' and '${o.name}' at '${o.at}'; one atom is one fact, so the head must tell the name and the context identifier apart"
        else if c.supplied && builtins.any (o: !o.supplied) g then
          throw "${who}: '${c.name}' is supplied by one application's context and absent from another's, both at '${c.at}'; a context identifier names one context"
        else if abHeads ? ${h} then
          throw "${who}: '${h}' is named both as a coordinate and as an abnormality; one atom is one fact"
        else
          true
      ) (attrNames coordinates);
      conclusionsApart =
        !hasCoordinate
        || builtins.all (
          id:
          !(coordinates ? ${decls.${id}.head})
          || throw "${who}: '${decls.${id}.head}' is named both as a coordinate and as the conclusion of the firing ${id}; one atom is one fact"
        ) ids;
      # Without the namer the absence is not in the program: the answer is right for this pass, and
      # nothing could withdraw it at a later one. So the declaration carries what it rests on, and
      # `model` refuses it once it reaches a further pass. A closure that was handed its whole context
      # rests on every name that context lacked: no atom names those, so its declaration carries
      # `coordinate = null`, with the namer as well.
      unnamed =
        f:
        let
          resting =
            if hasCoordinate then
              if views == null then [ ] else filter (n: f.mint.absent.${n} or false) (views.own f)
            else
              filter (n: f.mint.absent.${n}) (attrNames (f.mint.absent or { }));
        in
        if f.mint.whole or false then
          {
            __unnamedAbsence = {
              inherit (f.view) policy at;
              coordinate = null;
            };
          }
        else if resting == [ ] then
          { }
        else
          {
            __unnamedAbsence = {
              inherit (f.view) policy at;
              coordinate = builtins.head resting;
            };
          };

      declOf =
        f:
        if views != null && views.unknown or null != null && views.unknown ? ${f.id} then
          # What it would say is not known: this firing says only that.
          pendingOf names { inherit (f.view) policy at; } // { when = whenOf f; } // unnamed f
        else if f.view.ctor == "suppress" then
          let
            a = ab f.view.target f.view.at;
          in
          {
            inherit (a) head relata;
            when = whenOf f;
          }
          // unnamed f
        else
          (factOf names f.view) // { when = whenOf f; } // unnamed f;
      # One declaration per firing identity, shared by the declarations, the fact checks and the
      # firings' heads.
      decls = builtins.mapAttrs (_: declOf) firings;

      # ── FACT collisions: one atom is one fact (ADR-0020) ──
      abHeads = builtins.listToAttrs (
        concatMap (
          id:
          let
            f = firings.${id};
            v = f.view;
          in
          map (h: {
            name = h;
            value = true;
          }) ([ f.x.self.head ] ++ (if v.ctor == "suppress" then [ (ab v.target v.at).head ] else [ ]))
        ) ids
      );
      shapeOf =
        id:
        let
          v = firings.${id}.view;
          d = decls.${id};
        in
        if v.ctor == "suppress" then
          toJSON {
            ctor = "abnormal";
            inherit (d) relata;
          }
        else
          toJSON {
            inherit (v) ctor;
            kind = v.kind or null;
            inherit (d) relata;
            label = d.label or null;
            promote = d.promote or null;
            ${if views == null then null else "gives"} = views.gives.${id} or [ ];
          };
      byDeclHead = builtins.groupBy (
        id:
        let
          h = decls.${id}.head;
        in
        if isString h then h else ""
      ) ids;
      byHead = builtins.all (
        g:
        let
          x = builtins.head g;
          h = decls.${x}.head;
          v = firings.${x}.view;
          shapes = prelude.unique (map shapeOf g);
          bad = filter (y: firings.${y}.view.ctor != "suppress") g;
        in
        (
          isString h
          || throw "${who}: a namer returned a ${builtins.typeOf h} head for the '${v.ctor}' firing ${x}; an atom is a string the caller names"
        )
        && (
          bad == [ ]
          || !(abHeads ? ${h})
          || throw "${who}: '${h}' is named both as the fact of the '${
            firings.${builtins.head bad}.view.ctor
          }' firing ${builtins.head bad} of '${firings.${builtins.head bad}.view.policy}' at '${
            firings.${builtins.head bad}.view.at
          }' and as an abnormality; one atom is one fact"
        )
        && (
          builtins.length shapes == 1
          || throw "${who}: '${h}' names two different facts: ${builtins.concatStringsSep " and " shapes}, from the firings ${builtins.concatStringsSep ", " g}"
        )
      ) (builtins.attrValues byDeclHead);
    in
    builtins.seq
      (
        byHead
        && coordinatesApart
        && conclusionsApart
        && (
          views == null
          || !(views ? heads)
          || builtins.all (
            p:
            (
              !(abHeads ? ${p.head})
              || throw "${who}: '${p.head}' is named both as `pending.fact` for '${p.policy}' at '${p.at}' and as an abnormality; one atom is one fact"
            )
            && (
              !(coordinates ? ${p.head})
              || throw "${who}: '${p.head}' is named both as `pending.fact` for '${p.policy}' at '${p.at}' and as a coordinate; one atom is one fact"
            )
            && (
              !(byDeclHead ? ${p.head})
              || builtins.all (id: views.unknown or null != null && views.unknown ? ${id}) byDeclHead.${p.head}
              || throw "${who}: '${p.head}' is named both as `pending.fact` for '${p.policy}' at '${p.at}' and as a conclusion; one atom is one fact"
            )
          ) views.heads
        )
      )
      {
        declarations =
          (
            if views == null then
              builtins.attrValues decls
            else
              # A declaration for each view a firing came from and each way that view can be right.
              let
                waysOf =
                  if views ? mayComeAny then
                    x:
                    let
                      extra = views.mayComeAny x;
                      ws = views.ways x;
                    in
                    if extra == [ ] then ws else map (w: extra ++ w) ws
                  else
                    views.ways;
              in
              concatMap (
                r:
                let
                  when = whenOf r;
                in
                if views.unknown or null != null && views.unknown ? ${r.id} then
                  map (
                    way:
                    decls.${r.id}
                    // {
                      when = tm.all (
                        [
                          when
                          (tm.has "gen-program:open")
                        ]
                        ++ way
                      );
                    }
                  ) (waysOf r.x)
                else
                  map (way: decls.${r.id} // { when = tm.all ([ when ] ++ way); }) (waysOf r.x)
              ) (builtins.concatLists (builtins.attrValues byId))
              ++ (if hasCoordinate then views.supplied coordinate else [ ])
          )
          ++ supplied;
        firings = builtins.mapAttrs (id: f: f.view // { head = decls.${id}.head; }) firings;
      };
in
{
  # A keyed record: two configuration operands with no natural order, `fact` and `abnormal` required. Closed: one
  # wrong letter in `pending` would turn every "not known yet" into a final no.
  instanceDeclarations =
    prelude.door
      {
        name = who;
        required = [
          "fact"
          "abnormal"
        ];
        optional = [
          "suppliedFact"
          "supplies"
          "prior"
          "pending"
        ];
      }
      (
        names:
        if names ? supplies then
          viewsOf {
            inherit rowsOf;
            apart = applicationsApart;
            headOf = view: (factOf names view).head;
            applied =
              a:
              let
                app = atOf (checkApplication a);
                self = abOf names app.body.name app.at;
              in
              {
                inherit app self;
                guard = guardOf app self;
              };
            assemble = assemble names;
            inherit namers;
          } names
        else if names ? pending then
          throw "${who}: `pending` is read only with `supplies`, the member kinds whose payloads give names (`[ ]` where none does)"
        else if names.prior or null != null then
          throw "${who}: `prior` is read only with `supplies`, the member kinds whose payloads supply names; a pass without it is told of an earlier one through `suppliedFact` and `model`'s `prior`"
        else
          ruleBridge names
      );
}
