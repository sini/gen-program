# THE POLICY-BODY ALGEBRA, ON TERMS: registration-time normal forms whose codomain is READ, never
# fired for, and the interpreter that resolves an admitted body at a context.
#
# Spec of record: den-ag-design specs/2026-08-26-gen-policy-body-algebra-spec.md (the
# governing ruling: terms as the normal form, closures as a
# declared escape carrying the codomain contract), made terms-only by
# specs/2026-10-02-gen-program-terms-only-spec.md over the approved
# design specs/2026-10-01-gen-first-order-rules-design.md Section 4.
#
# ── THE PROBLEM THIS RETIRES ──
# Three codomain facts about a body are consumed by standing law before the body ever fires:
# `emits` feeds ADR-0008 §3's gate (a declared edge set complete at registration, plus a codomain
# contract preventing bodies from introducing undeclared edges), `binds` and `suppresses` feed
# stratification (ADR-0020/0033 — rule heads known before evaluation begins). Recovery-by-firing
# gets them wrong: a value-conditional body fired at a sentinel context takes the false branch and
# recovers the empty head. Here **a term is read, not fired** — the derivation path contains no
# firing at all, so the recovered-empty-head failure class is unconstructible.
#
# ── EVERY FREE SLOT IS A TERM ──
# `when`, the payload values, `over`, and the edge/realize targets are terms of gen-algebra's one
# algebra (`T`, applied to the one minting authority). The walk runs `checkClause` at construction
# and again at registration under the one declared coordinate set `declared` the body carries, so
# a body reads a coordinate only where a positive atom of its condition covers it (Apt–Blair–Walker),
# and the interpreter resolves it under that same value — one `D` for checking and resolving, by
# construction. A closure is applied nowhere on the term path: a door clause's body is `ref r`, and
# `r` resolves through the door the framework supplies — gen-rules' `mkApply`, the only place in gen
# a closure is applied. The declared escape is retired (spec §2.10, U3r): every refusal of a closure
# names the door.
#
# ── THE MANIFESTNESS INVARIANT, AS CONSTRUCTED ──
# The four ★ slots — constructor, kind, the payload attrset's SPINE, the suppress target — are
# registration-time data, and the firing context is UNREACHABLE from them by construction: the
# context enters a body only through term slots, and the walk's signature takes no context. The
# operational predicate is REGISTRATION-FIXED-AND-CONTEXT-UNREACHABLE (the spec's Q3, ruled adopt).
#
# ── REFUSALS ARE TAGGED VALUES, NEVER THROWS ──
# Every refusal is `{ refused = true; code; blamed = "author"; witness; message; }` — the
# crossing's refusal discipline, with the blamed party the policy AUTHOR. A refusal the term algebra
# returns is carried under the code `policy-body/<core code>` with the core's witness, so
# `unsafe-read`, `undeclared-name` and `term-function` keep their names. The owned margin —
# convertible by no walk, and always LOUD — is divergence, the non-throw/assert evaluation errors,
# and a throw raised while forcing a slot. Such a throw propagates with its own message. At the
# five slots the walk forces to ask a shape question (`clauses`, `ctor`, `kind`, a `suppress`
# target, a `forEach` `emit`), it carries a context frame naming the slot. At a clause element,
# `when`, a payload value and an `edge`/`realize` target, it propagates as the walk meets it,
# without one. The one exception is the payload spine, where does-not-force is R3's refusal
# (spec §2.4, umq1w amendment). A throw INSIDE a `t.lit` literal is not this walk's to propagate:
# gen-algebra's inertness check forces the literal under `tryEval` before the walk meets it, so it
# arrives as the core refusal `lit-payload-throws`, its thrown text already lost, and `fromCore`
# names the literal path instead.
#
# ── THE NAMES ARE THE RULED MECHANISM COLUMN'S ──
# The five constructors take substrate names from the owner-approved two-column
# mapping: `member`, `deliver`, `edge`, `suppress`, `realize`. den's v1 verbs stay at the framework
# surface as den's vocabulary-map entries; no identifier here utters them.
{
  prelude,
  T,
  identityOf,
  isExact,
  hashIdentity,
  checkOperand,
}:
let
  inherit (builtins)
    all
    attrNames
    attrValues
    concatLists
    concatMap
    elem
    filter
    foldl'
    genList
    head
    isAttrs
    isFunction
    isList
    isString
    length
    mapAttrs
    seq
    sort
    tryEval
    addErrorContext
    ;
  inherit (T)
    term
    isTerm
    children
    readCtxHeads
    checkClause
    resolveTerm
    ;

  # Derived sets are canonical: sorted and deduplicated, so equality of codomains is byte
  # equality and order/multiplicity invariance (ADR-0022 alignment, oracle O5) is structural.
  sortUnique =
    xs:
    sort (a: b: a < b) (
      if
        builtins.length xs > 1
        && builtins.any (x: isString x && builtins.hasContext x) xs
        && builtins.all isString xs
      then
        attrValues (
          mapAttrs (_: group: (import ./keep-string-context.nix) (x: x) (head group) (builtins.tail group)) (
            builtins.groupBy builtins.unsafeDiscardStringContext xs
          )
        )
      else
        prelude.unique xs
    );

  # ── THE CLOSED CONSTRUCTOR ENUM ──
  # Closed; extended by owner ruling only (ADR-0012 r3).
  ctorNames = [
    "member"
    "deliver"
    "edge"
    "suppress"
    "realize"
  ];

  # ── THE CONSTRUCTOR ROW TABLE ──
  # Consumed by the walk's field-presence check, by BOTH folds and by the interpreter. `binds` is
  # the set of MEMBER-BINDING payload keys — true of `member` alone. `realize` emits "instantiate"
  # (v1's effect-type string, the spec's O3 table's word); `suppress` feeds `suppresses`.
  rows = {
    member = {
      fields = [
        "kind"
        "payload"
      ];
      emitted = s: [ s.kind ];
      bindsFrom = s: attrNames s.payload;
    };
    deliver = {
      fields = [ "payload" ];
      emitted = _: [ "delivery" ];
      bindsFrom = _: [ ];
    };
    edge = {
      fields = [ "target" ];
      emitted = _: [ "edge" ];
      bindsFrom = _: [ ];
    };
    suppress = {
      fields = [ "target" ];
      emitted = _: [ ];
      bindsFrom = _: [ ];
    };
    realize = {
      fields = [ "target" ];
      emitted = _: [ "instantiate" ];
      bindsFrom = _: [ ];
    };
  };

  # Every refusal names the remedy: a term, or — for a closure — the gen-rules door (spec §2.10,
  # U3r). The signpost is how the closure's one path is discovered rather than fought.
  doorPointer = "write the slot as a term of gen-algebra's `term` algebra, or, for a closure, cross the gen-rules door: its lowering (`defunctionalize`) registers the closure and hands gen-program a door clause whose body is `ref r`, which `groundInstances` resolves through the door (`mkApply`)";

  refuse = code: witness: message: {
    refused = true;
    blamed = "author";
    inherit code witness message;
  };
  isRefusal = v: isAttrs v && (v.refused or false) == true;

  # ── MODULE-SYSTEM WRAPPERS ──
  # A body is registration data the walk reads, never a module value a type merges, so nothing here
  # discharges `mkIf` ("if"), `mkMerge` ("merge"), `mkOverride`/`mkForce`/`mkDefault` ("override")
  # or `mkOrder`/`mkBefore`/`mkAfter` ("order"). Read as a record, a wrapper would be refused for the
  # keys it happens to carry rather than for what it is, so each record position asks this FIRST,
  # before its constructor or discriminator test. The set is gen-aspects' (`isWrappedElem`), and the
  # test reads `_type` alone.
  wrapperTypes = [
    "if"
    "merge"
    "override"
    "order"
  ];
  isWrapper = v: isAttrs v && elem (v._type or null) wrapperTypes;
  # The former the author wrote, named from the wrapper's own fields; the priority is read only to
  # render this name, after `isWrapper` has decided. Any other priority is named `mkOverride` or
  # `mkOrder`.
  wrapperFormer =
    v:
    let
      p = v.priority or null;
    in
    {
      "if" = "mkIf";
      merge = "mkMerge";
      override =
        if p == 50 then
          "mkForce"
        else if p == 1000 then
          "mkDefault"
        else
          "mkOverride";
      order =
        if p == 500 then
          "mkBefore"
        else if p == 1500 then
          "mkAfter"
        else
          "mkOrder";
    }
    .${v._type};
  wrapped =
    at: v:
    refuse "policy-body/wrapped" v._type
      "${at} is a module-system `${wrapperFormer v}` wrapper (`_type = \"${v._type}\"`), not a record: a policy body is registration data the walk reads, never a module value a type merges, so nothing here discharges the wrapper and what it carries (a condition, a priority, an order, a merge) would be lost. Write a condition as the skeleton's `when` term, write merged clauses as separate clauses, and drop a priority or order wrapper, which has no merge to steer here";
  isCoreRefusal = v: isAttrs v && attrNames v == [ "left" ];
  # A core refusal becomes this library's record here, and only here. The record's `message` is a
  # string on every code, because the witness's need not be: gen-algebra's refusal contract leaves
  # the witness open, `or` defaults a MISSING attribute only, and `lit-payload-throws` carries a
  # PRESENT `message = null` (under `tryEval` Nix keeps only that the value failed, not why). So the
  # witness's `message` is read only where it is a string, and the witness itself is carried as the
  # core wrote it. `lit-payload-throws` gets a sentence of its own: its remedy is correcting the
  # value, not the door, so it ends without `doorPointer`. Every other code keeps the core's string,
  # or the generic sentence.
  fromCore =
    r:
    let
      w = r.left.witness;
      m = if isAttrs w then w.message or null else null;
    in
    refuse "policy-body/${r.left.code}" w (
      if isString m then
        m
      else if r.left.code == "lit-payload-throws" then
        "a value in this clause's term fails when it is read (at its literal path ${
          builtins.toJSON (w.path or [ ])
        }); Nix keeps only that it failed, not its message, so the value itself must be corrected"
      else
        "the term algebra refused this clause (${r.left.code}); ${doorPointer}"
    );

  # ── THE INSTANCE ──
  # Every core former but `readFrom`, which reads a crossing target root a rule has none of
  # (unifying spec OQ3). No slots: a rule body holds no module payload.
  vocabulary = filter (f: f != "ReadFrom") T.knownFormers;
  instanceOf = declared: { inherit vocabulary declared; };
  # Under an iteration the item joins the scope: it is a coordinate the iteration supplies.
  # Its source's labels, per supply route (a keyed `over` supplies by name, a list by position).
  itemLabels = {
    key = [
      "iteration"
      "sources"
      "key"
    ];
    index = [
      "iteration"
      "sources"
      "index"
    ];
  };
  withItem = declared: if declared == null then null else declared ++ [ "item" ];

  # A door-registration identifier is `refId`'s encoding, a one-key JSON record `declared` or
  # `nested`. Tested by `match`, never `fromJSON`: a non-JSON identifier must not abort.
  isDoorId = id: isString id && builtins.match "[{]\"(declared|nested)\":.*" id != null;
  subterms = t: if isTerm t then [ t ] ++ concatMap subterms (children t) else [ ];
  doorRefsIn = t: filter (x: x.__bodyTerm == "Ref" && isDoorId x.id) (subterms t);
  refPosition =
    where: refs:
    refuse "policy-body/ref-position"
      {
        inherit where;
        ids = map (r: r.id) refs;
      }
      "a door-registration `ref` is admitted only as the whole body of a door clause; at ${where} it would hand the door's output, and the closures of its scope, into data (unifying spec §2.8, UC1)";

  # `over`'s cover is its SAFETY reads — the heads of the reads that can fail on absence (`readCtx`,
  # `default`), unifying §2.6. A `has`/`eq` inside `over` is a test, two-valued under `D`, not a read
  # to cover: deriving the cover from every context reader would turn
  # `ifThenElse (has b) (lit 1) (lit 2)` into a guard and drop an iteration the core resolves.
  overCondition =
    over:
    term.all (
      map term.has (
        prelude.unique (
          map (x: x.head) (
            filter (
              x:
              elem x.__bodyTerm [
                "ReadCtx"
                "Default"
              ]
            ) (subterms over)
          )
        )
      )
    );

  # ── WHAT A BODY READS ──
  # Nobody sees into a closure, so its registration identifier says what it read: the names of its
  # header, optional ones among them, or `null` for one that is handed its whole context. The JSON of
  # that field is decoded only where it matched, so no identifier a door answers can abort here; one
  # that is not `refId`'s encoding, or is longer than gen-rules' door decodes, says nothing and is
  # read as `null`. The quotes inside a string of the identifier are escaped and a source is a string,
  # so `"reads":` before a list or `null` stands there once.
  headerOf =
    id:
    let
      name = "\"([^\\\\\"[:cntrl:]]|\\\\([\"\\\\/bfnrt]|u00[01][0-9a-f]))*\"";
      found =
        if builtins.stringLength id > 8192 then
          null
        else
          builtins.match "[{]\"(declared|nested)\":[{](.*,)?\"reads\":(null|\\[(${name}(,${name})*)?]).*" id;
    in
    if found == null then null else builtins.fromJSON (builtins.elemAt found 2);
  # The names an admitted body reads, over all its clauses; `null` where a closure of it takes its whole
  # context. An iteration's `item` is the iteration's own.
  readsOf =
    b:
    let
      skeleton = s: readCtxHeads (s.when or term.always) ++ readCtxHeads (bodyTermOf s);
      clause =
        c:
        if c ? over then
          readCtxHeads c.over ++ filter (n: n != "item") (concatMap skeleton c.emit)
        else if c ? ctor then
          skeleton c
        else
          let
            header = headerOf c.body.id;
          in
          if header == null then null else readCtxHeads (c.when or term.always) ++ header;
      names = map clause (b.clauses or [ ]);
    in
    if elem null names then null else prelude.unique (concatLists names);

  # The payload names whose term is the plain read of a context name, each with that name: the value is
  # handed on as it was read.
  passedOf =
    payload:
    mapAttrs (_: x: x.head) (
      prelude.filterAttrs (
        _: x: (x.__bodyTerm or null) == "ReadCtx" && x.path == [ ] && x.head != "item"
      ) payload
    );

  # ── IDENTITY (ADR-0034) ──
  # A rule mints over its two terms' digests through the one authority, in the tagged sum
  # gen-algebra's `identityOf` reads; a term with no identity makes the rule unmintable by name.
  # The digest is read through `identityOf` and selected by `isExact`, never off `__mint` raw: a value
  # off the minted arm (unmintable, unmigrated, or a mark beside sealed components) has no digest here.
  digest =
    t:
    if isAttrs t then
      let
        i = identityOf t;
      in
      if isExact i then i.minted else null
    else
      null;
  # A skeleton's rule also mints its constructor and, for `member`, its kind (R9: "the rule
  # identity plus its firing atoms"). Both are registration data the body term does not carry —
  # `bodyTermOf` gives a `member` and a `deliver` the one `term.attrs payload` — so without them two
  # different records of one application share one mint. The constructor is a member of the closed
  # enum, so it names the relation (`rule-member`, `rule-deliver`, …) rather than costing a label;
  # the kind is the caller's string and is a label. A door clause has neither, and mints as `rule`.
  ruleMint =
    c:
    let
      d = {
        condition = digest c.condition;
        body = digest c.body;
        kind = c.kind or null;
      };
      fields = [
        "condition"
        "body"
      ]
      ++ (if c ? kind then [ "kind" ] else [ ]);
    in
    if d.condition == null || d.body == null then
      { unmintable = "a term of this rule carries no identity"; }
    else
      {
        minted = hashIdentity (if c ? ctor then "rule-${c.ctor}" else "rule") fields (l: d.${l});
      };
  # The iteration mints over `over` and the emitted rules' digests.
  iterationMint =
    c:
    let
      d = {
        over = digest c.over;
        emit = map digest c.emit;
      };
    in
    if d.over == null || elem null d.emit then
      { unmintable = "`over` or an emitted rule of this iteration carries no identity"; }
    else
      {
        minted = hashIdentity "rule-iteration" [ "over" "emit" ] (l: d.${l});
      };

  # ── THE STRUCTURAL WALK ──
  # Runs at construction (each former calls it) and again at registration (`admit`), so a record
  # hand-rolled around the formers fails the same walk. The walk's signature takes no context.
  bodyTermOf =
    s:
    if elem "payload" rows.${s.ctor}.fields then
      term.attrs s.payload
    else if s.ctor == "suppress" then
      term.lit s.target
    else
      s.target;

  walkSkeleton =
    itemScoped: declared: s:
    if !isAttrs s then
      refuse "policy-body/skeleton-malformed" s
        "a skeleton is an attrset carrying `ctor`, optionally `when`, and its constructor row's fields — this value is not an attrset; ${doorPointer}"
    else if isWrapper s then
      wrapped "this skeleton" s
    else if !(s ? ctor) then
      refuse "policy-body/skeleton-malformed" s
        "a skeleton carries a `ctor` slot and this one does not; ${doorPointer}"
    else
      let
        # Forced to weak head normal form under a frame, never caught: a throw raised while
        # forcing the slot is the author's own error and propagates with its message; only a
        # value of the wrong shape is this grammar's refusal (spec §2.4, umq1w amendment).
        forcedCtor = addErrorContext "while gen-program's walk forced a skeleton's `ctor` slot to weak head normal form" s.ctor;
      in
      # V1: constructor in a field value. The slot must force to a member of the closed enum at
      # construction — a function, a non-member string, or anything context-shaped refuses.
      if !isString forcedCtor || !elem forcedCtor ctorNames then
        refuse "policy-body/constructor-not-manifest" s.ctor
          "the `ctor` slot must force to a member of the closed enum ${toString ctorNames} at construction — it is registration data and the firing context is unreachable from it by construction (V1); a computed or context-dependent constructor cannot be admitted, and ${doorPointer}"
      else
        let
          ctor = forcedCtor;
          row = rows.${ctor};
          allowed = [
            "ctor"
            "when"
            "__mint"
          ]
          ++ row.fields;
          fields = attrNames s;
          extra = filter (f: !elem f allowed) fields;
          missing = filter (f: !elem f fields) row.fields;
          # R3's spine is the one slot where does-not-force is itself the violation (Q3), so it
          # alone is caught.
          spine = tryEval (seq s.payload true);
          targetIsString = addErrorContext "while gen-program's walk forced a `suppress` skeleton's `target` slot to weak head normal form" (
            isString s.target
          );
          kindIsString = addErrorContext "while gen-program's walk forced a `member` skeleton's `kind` slot to weak head normal form" (
            isString s.kind
          );
          fnSlot = filter (k: (s ? ${k}) && isFunction s.${k}) [
            "when"
            "target"
          ];
          cond = s.when or term.always;
          clause = {
            condition =
              if itemScoped then
                term.all [
                  (term.has "item")
                  cond
                ]
              else
                cond;
            body = bodyTermOf s;
          };
          checked = checkClause (instanceOf (if itemScoped then withItem declared else declared)) clause;
          refs = doorRefsIn clause.body;
        in
        # F1: field presence is total per the ctor row — out-of-row refused, in-row required.
        if extra != [ ] then
          refuse "policy-body/skeleton-malformed" extra
            "the `${ctor}` row admits exactly the fields ${toString allowed} and this skeleton also carries ${toString extra} — an out-of-row field is refused, never ignored; ${doorPointer}"
        else if missing != [ ] then
          refuse "policy-body/skeleton-malformed" missing
            "the `${ctor}` row requires the fields ${toString row.fields} and this skeleton is missing ${toString missing} — absence is a decision, and here it is a malformation; ${doorPointer}"
        else if ctor == "member" && !kindIsString then
          refuse "policy-body/skeleton-malformed" "kind"
            "the `kind` slot must force to a string at construction; ${doorPointer}"
        # V4: dynamic exclude target. The ruled dial D3: suppress targets are ★ LITERAL — a term or
        # a closure here is the computed exclusion target V4 names.
        else if ctor == "suppress" && !targetIsString then
          refuse "policy-body/exclude-target-unfixed" s.target
            "the `suppress` target must force to a literal policy reference at construction (V4, the ruled D3 dial) — a computed or context-dependent exclusion target cannot be admitted, and ${doorPointer}"
        # V3: computed payload keys. The spine either forces to a finite definite name set at
        # construction — a merge over registration-fixed data is ADMITTED (the Q3 reading) — or it
        # does not force, and refuses.
        else if elem "payload" row.fields && !spine.success then
          refuse "policy-body/payload-keys-unfixed" "payload"
            "the payload spine does not force to a finite definite name set at construction (V3) — the KEYS are ★ registration data even though the values are terms; ${doorPointer}"
        # V2: the `{...}@ctx` pass-through. A bare function at the payload slot re-emits the whole
        # context; an attrset whose values are terms keeps the keys fixed.
        else if elem "payload" row.fields && !isAttrs s.payload then
          refuse "policy-body/payload-not-keyed" s.payload
            "the payload slot must be an attrset of terms — a bare function here is the context pass-through shape (V2), whose keys nothing can read without firing; ${doorPointer}"
        else if fnSlot != [ ] then
          refuse "policy-body/term-function" fnSlot
            "`${head fnSlot}` holds a function; a rule body is first-order — `when` is a condition term (has/eq/all/any/always/not) and a target is a term; ${doorPointer}"
        else if isCoreRefusal checked then
          fromCore checked
        else if refs != [ ] then
          refPosition "the body of a `${ctor}` skeleton" refs
        else
          s
          // {
            __mint = ruleMint (
              clause // { inherit ctor; } // (if ctor == "member" then { inherit (s) kind; } else { })
            );
          };

  # The door clause: a first-order condition and the body `ref r`, with the codomain contract the
  # framework declared when it registered the closure. `binds`/`suppresses` are a finite name list,
  # or `null`, the written over-approximation: every name of the declared kinds (design Section 4).
  isNameSet = v: v == null || (isList v && all isString v);
  walkDoor =
    declared: c:
    let
      required = [
        "body"
        "emits"
        "binds"
        "suppresses"
      ];
      allowed = required ++ [
        "when"
        "__mint"
      ];
      extra = filter (f: !elem f allowed) (attrNames c);
      missing = filter (f: !(c ? ${f})) required;
      clause = {
        condition = c.when or term.always;
        inherit (c) body;
      };
      checked = checkClause (instanceOf declared) clause;
    in
    if extra != [ ] then
      refuse "policy-body/skeleton-malformed" extra
        "a door clause carries exactly ${toString allowed}, and this one also carries ${toString extra} — an out-of-row field is refused, never ignored"
    else if missing != [ ] then
      refuse "policy-body/skeleton-malformed" missing
        "a door clause declares its codomain at registration — ${toString required} are REQUIRED (`[ ]` is written, and `null` is the written over-approximation)"
    else if (c ? when) && isFunction c.when then
      refuse "policy-body/term-function" [ "when" ]
        "a door clause's condition is first-order: `has` over its required formals, or `always`; ${doorPointer}"
    else if !(isTerm c.body && c.body.__bodyTerm == "Ref" && isDoorId c.body.id) then
      refuse "policy-body/door-clause-body" (
        if isTerm c.body then c.body.__bodyTerm else builtins.typeOf c.body
      ) "a door clause's body is the reference term `ref r`, `r` a door-registration identifier (`refId`)"
    else if
      !(isList c.emits && all isString c.emits) || !isNameSet c.binds || !isNameSet c.suppresses
    then
      refuse "policy-body/skeleton-malformed" required
        "`emits` is a list of kinds; `binds` and `suppresses` are a list of names or `null` (every name of the declared kinds)"
    else if isCoreRefusal checked then
      fromCore checked
    else
      c // { __mint = ruleMint clause; };

  # A clause is a skeleton (discriminated by `ctor`), an iteration `{ over, emit }` (by `over`), or
  # a door clause (by `body`). ForEach carries EXACTLY `over` and `emit`: a per-item guard is the
  # skeleton-level `when`, which the scope convention (the item joins the scope) already serves.
  walkClause =
    declared: c:
    if isFunction c then
      refuse "policy-body/constructor-not-manifest" c
        "a bare lambda is not a clause — a normal-form body is a list of clauses whose constructor the walk can read without firing (V1); ${doorPointer}"
    else if !isAttrs c then
      refuse "policy-body/skeleton-malformed" c
        "a clause is an emission skeleton, `{ over, emit }`, or a door clause; ${doorPointer}"
    else if isWrapper c then
      wrapped "this clause" c
    else if isRefusal c then
      c
    else if c ? over then
      let
        extra = filter (
          f:
          !elem f [
            "over"
            "emit"
            "__mint"
          ]
        ) (attrNames c);
        emitIsList = addErrorContext "while gen-program's walk forced a `forEach` clause's `emit` slot to weak head normal form" (
          isList c.emit
        );
        checked = checkClause (instanceOf declared) {
          condition = overCondition c.over;
          body = c.over;
        };
        refs = doorRefsIn c.over;
      in
      if extra != [ ] then
        refuse "policy-body/skeleton-malformed" extra
          "`forEach` carries exactly `over` and `emit`, and this one also carries ${toString extra} — a per-item guard is the skeleton-level `when` (the item joins the scope); an out-of-row field is refused, never ignored"
      else if !(c ? emit) || !emitIsList then
        refuse "policy-body/skeleton-malformed" c
          "`forEach` needs `emit`, a list of emission skeletons, each of which fires once per item of `over`"
      else if isFunction c.over then
        refuse "policy-body/term-function" [
          "over"
        ] "`over` is a term valued as a keyed attrset or a list; ${doorPointer}"
      else if isCoreRefusal checked then
        fromCore checked
      else if refs != [ ] then
        refPosition "`over`" refs
      else
        let
          walked = map (walkSkeleton true declared) c.emit;
          bad = filter isRefusal walked;
          it = c // {
            emit = walked;
          };
        in
        if bad != [ ] then head bad else it // { __mint = iterationMint it; }
    else if c ? ctor then
      walkSkeleton false declared c
    else if c ? body then
      walkDoor declared c
    else
      refuse "policy-body/skeleton-malformed" (attrNames c)
        "a clause is discriminated by `ctor` (an emission skeleton), `over` (an iteration) or `body` (a door clause), and this attrset carries none of them; ${doorPointer}";

  # ── THE FORMERS ──
  # Each runs the walk at call time under the open world, so a violation refuses at the author's
  # construction site; `body` re-walks every clause under its declared set.
  emit = walkSkeleton false null;
  forEach = walkClause null;

  isDeclaredSet = d: d == null || (isList d && all isString d);

  # ONE KEYED RECORD, OPEN (the keyed-record ruling): the clauses are
  # what is admitted, and `name` and `declared` are two configuration operands with no natural
  # order, so the three stay one record. The door refuses a missing field by name and catchably at
  # the application, and admits an extra one (R5). `declared` is REQUIRED: `null` is written for
  # the open world, because absence is a decision (spec §4 OQ-D). `bodyCore` is the unchecked core
  # `admit` calls.
  bodyCore =
    checked:
    let
      inherit (checked) name clauses declared;
      # Forced to weak head normal form under a frame, never caught: a throw from what the clause
      # list depends on propagates with its own message, and only a non-list is malformed. A lazy
      # binding read after `declared`'s test, so an invalid `declared` refuses without forcing it.
      isListWhnf = addErrorContext "while gen-program's body forced `clauses` to weak head normal form" (
        isList clauses
      );
    in
    builtins.seq checked (
      if !isDeclaredSet declared then
        refuse "policy-body/skeleton-malformed" "declared"
          "`declared` is the framework's declared coordinate set: a list of names, or `null` for the open world"
      else if !isListWhnf then
        refuse "policy-body/skeleton-malformed" name
          "a body is `{ name; clauses = [ ... ]; declared; }` and `clauses` must force to a list at construction"
      else
        let
          walked = map (walkClause declared) clauses;
          bad = filter isRefusal walked;
        in
        if bad != [ ] then
          head bad
        else
          {
            refused = false;
            inherit name declared;
            clauses = walked;
          }
    );

  body = prelude.door {
    name = "gen-program.body";
    required = [
      "name"
      "clauses"
      "declared"
    ];
    open = true;
  } bodyCore;

  # ── THE REGISTRATION DOOR ──
  # The substrate re-runs the walk here when a policy is registered: hand-rolled records pass or
  # fail exactly as former-built ones do, a record that is not the normal form is refused
  # `policy-body/skeleton-malformed`, and a bare v1 lambda is refused with the signpost to the door.
  admit =
    v:
    if isFunction v then
      refuse "policy-body/constructor-not-manifest" v
        "a bare lambda is not a policy body — its constructors cannot be read without firing (V1); ${doorPointer}"
    else if !isAttrs v then
      refuse "policy-body/skeleton-malformed" v "a policy body is a record; ${doorPointer}"
    else if isWrapper v then
      wrapped "this policy body" v
    else if isRefusal v then
      v
    else if v ? clauses then
      let
        extra = filter (
          f:
          !elem f [
            "name"
            "clauses"
            "declared"
            "refused"
          ]
        ) (attrNames v);
      in
      # The out-of-row principle at record level: a declared-codomain field beside normal-form
      # clauses is the migration half-step whose stale declaration the derivation would silently
      # contradict — refused, never dropped.
      if extra != [ ] then
        refuse "policy-body/skeleton-malformed" extra
          "a normal-form body carries exactly `name`, `clauses` and `declared`, and this record also carries ${toString extra} — the codomain is DERIVED from the clauses here, so a declared field beside them is refused rather than silently dropped"
      else if !(v ? declared) then
        refuse "policy-body/skeleton-malformed" [ "declared" ]
          "a body states its declared coordinate set — absence is a decision, so `null` (the open world) is written"
      else
        bodyCore {
          name = v.name or "(unnamed)";
          inherit (v) clauses declared;
        }
    else
      refuse "policy-body/skeleton-malformed" (attrNames v)
        "a policy body is `{ name; clauses; declared; }` in the normal form; ${doorPointer}";

  # ── THE DERIVATIONS ──
  # Three syntactic folds over the clause list, with NO evaluation over any context — the
  # signature has no context parameter. ForEach contributes its skeletons exactly as Emit does:
  # the folds are invariant under multiplicity — `over` is never read (ADR-0022). A door clause
  # contributes its DECLARED contract; a `null` (the over-approximation) is never collapsed into a
  # finite set, so a body's `binds`/`suppresses` is `null` if any clause declares it. A value that
  # is not the normal form handed here directly is refused by name, as `admit` refuses it.
  deriveCodomain =
    b:
    if isRefusal b then
      b
    else if !(isAttrs b && b ? clauses) then
      refuse "policy-body/skeleton-malformed" (
        if isAttrs b then attrNames b else builtins.typeOf b
      ) "a policy body is `{ name; clauses; declared; }` in the normal form; ${doorPointer}"
    else
      let
        skeletons = concatMap (
          c:
          if c ? over then
            c.emit
          else if c ? ctor then
            [ c ]
          else
            [ ]
        ) b.clauses;
        doors = filter (c: !(c ? over) && !(c ? ctor)) b.clauses;
        nameSet =
          field: fromSkeletons:
          let
            sets = map (d: d.${field}) doors;
          in
          if elem null sets then null else sortUnique (fromSkeletons ++ concatLists sets);
      in
      {
        emits = sortUnique (
          concatMap (s: rows.${s.ctor}.emitted s) skeletons ++ concatMap (d: d.emits) doors
        );
        binds = nameSet "binds" (concatMap (s: rows.${s.ctor}.bindsFrom s) skeletons);
        suppresses = nameSet "suppresses" (
          concatMap (s: if s.ctor == "suppress" then [ s.target ] else [ ]) skeletons
        );
      };

  # ── THE PER-FIRING CODOMAIN CONTRACT ──
  # Contracted at EVERY FIRING (ADR-0008: the licence is the contract). A firing's actual
  # declarations are checked against the declared sets, and each breach names its field and delta.
  # Published so the closure's one path — the gen-rules door — reads this one row table rather than
  # a copy of it: `contract` is `{ emits; binds; suppresses; }`, and the result is the list of
  # breaches, `[ ]` when the declarations keep the contract. A `null`
  # `binds`/`suppresses` is the written over-approximation a door clause may declare: it admits every
  # name, so that field contributes no breach (its refusal belongs to a head analysis, not here).
  admits = names: n: names == null || elem n names;
  codomainBreaches =
    contract: declarations:
    builtins.seq
      (checkOperand
        "gen-program.codomainBreaches: the `contract` operand (a codomain `{ emits; binds; suppresses; }`)"
        {
          emits = "list";
          binds = "listOrNull";
          suppresses = "listOrNull";
        }
        contract
      )
      concatMap
      (
        d:
        # The shape arm (P-2, exec gate): a declaration outside the skeleton shape is a contract
        # breach at the author's door, not an internal crash blaming this module.
        if !(isAttrs d && d ? ctor && isString d.ctor && rows ? ${d.ctor}) then
          [
            {
              field = "shape";
              delta =
                if isAttrs d && d ? ctor then
                  "a declaration whose ctor is not a known constructor"
                else
                  "a declaration without a ctor";
            }
          ]
        else
          map (k: {
            field = "emits";
            delta = k;
          }) (filter (k: !elem k contract.emits) (rows.${d.ctor}.emitted d))
          ++ map (k: {
            field = "binds";
            delta = k;
          }) (if d.ctor == "member" then filter (k: !admits contract.binds k) (attrNames d.payload) else [ ])
          ++ map (n: {
            field = "suppresses";
            delta = n;
          }) (if d.ctor == "suppress" && !admits contract.suppresses d.target then [ d.target ] else [ ])
      )
      declarations;

  # ── THE INTERPRETER ──
  # Resolves an admitted body at a context under the body's own `declared` (one D for checking and
  # resolving, by construction) and resolves a door clause's `ref r` through the framework's door,
  # which receives `{ id; context; sources; captured; }` and answers `{ output; scope; }` (unifying
  # spec §2.8). The result is the list of fired declarations, data only, or a refusal. No closure is
  # held or applied: `captured` is handed back to the door unopened (G5). Validating the door's
  # output against its declared codomain is the door's (design Section 4), so it is not re-checked.
  #
  # OPTIONS FIRST, THEN POSITIONAL: `groundInstances { door ?
  # null; sources ? { }; } context body`. The two defaulted fields are one closed options set; the
  # body is what is interpreted, so it is the subject and goes last, and the context it is resolved
  # at is environment, which is configuration (rule 4).
  groundInstances =
    prelude.door
      {
        name = "gen-program.groundInstances";
        optional = [
          "door"
          "sources"
        ];
      }
      (
        o: context: body:
        groundInstancesCore (o // { inherit body context; })
      );
  groundInstancesCore =
    args:
    let
      a = args;
      b = a.body;
      door = args.door or null;

      envOf = context: declared: sources: scope: {
        inherit context declared sources;
        ref =
          if door == null then
            null
          else
            id:
            if isDoorId id then
              door {
                inherit id context sources;
                captured = scope.${id} or null;
              }
            else
              {
                left = {
                  code = "ref-unresolved";
                  witness = { inherit id; };
                };
              };
      };
      res =
        env: t:
        let
          r = resolveTerm env t;
        in
        if r ? left then fromCore r else r.right;
      collect =
        rs:
        let
          bad = filter isRefusal rs;
        in
        if bad != [ ] then head bad else concatLists rs;

      # A read's identity in a firing preimage: its source identity, never its value.
      # Under a declared set an ABSENT coordinate is a two-valued fact (Clark completion), so it
      # enters as the fixed absence tag; a present read with no source has no identity.
      readIds =
        env: reads:
        let
          idOf =
            n:
            if env.sources ? ${n} then
              env.sources.${n}
            else if env.declared != null && !(env.context ? ${n}) then
              { absent = true; }
            else
              null;
          ids = map idOf reads;
        in
        if elem null ids then
          null
        else
          builtins.listToAttrs (
            genList (i: {
              name = builtins.elemAt reads i;
              value = builtins.elemAt ids i;
            }) (length reads)
          );

      # R9: a fired declaration's identity is the rule identity plus its firing atoms, the derived
      # reads of the condition and the body, each by source.
      # `absent` beside the mint maps each declared coordinate the firing read and did not find to
      # whether the firing RESTS on that absence: whether supplying it could withdraw the firing. It
      # covers the firing's own reads and `outer`, those of the iteration or door clause it came
      # through. A firing that found everything it read carries no such field.
      # The value of a term rests on an absence where some arrival could change it, read off one support:
      # an `all` that holds, or an `any` that fails, needs every item; otherwise the first item that
      # decides it is the support, unless `has` alone fixes the outcome whatever arrives. Of an `if` the
      # condition and the branch taken count, of a `default` the fallback only where it was used.
      #
      # One walk returns three lazy answers per term, so a nested condition is read once: `value`, which
      # is asked for only where the firing resolved it too; `fixed`, the value `has` alone fixes, or
      # null; and `on`, the absent coordinates the value rests on.
      support =
        env: t:
        let
          f = t.__bodyTerm or null;
          sub = support env;
          leaf = on: {
            value = res env t;
            fixed = null;
            inherit on;
          };
          absentHead = n: if env.context ? ${n} then [ ] else [ n ];
          operand = sub t.operand;
          items = map sub t.items;
          stop = f == "Any";
          fails = i: i.value != stop;
          cond = sub t.cond;
          taken = sub (if cond.value then t.then_ else t.else_);
          reached = foldl' (
            v: seg: if v != null && isAttrs v.at && v.at ? ${seg} then { at = v.at.${seg}; } else null
          ) { at = env.context.${t.head}; } t.path;
        in
        if f == "Has" then
          leaf (absentHead t.name) // { fixed = if env.context ? ${t.name} then true else null; }
        else if f == "Always" then
          leaf [ ] // { fixed = true; }
        else if f == "Eq" then
          leaf (absentHead (head t.path))
        else if f == "ReadCtx" then
          leaf (absentHead t.head)
        else if f == "Default" then
          leaf (
            if !(env.context ? ${t.head}) then
              [ t.head ]
            else if reached != null then
              [ ]
            else
              (sub t.fallback).on
          )
        else if f == "Not" then
          {
            value = !operand.value;
            fixed = if operand.fixed == null then null else !operand.fixed;
            inherit (operand) on;
          }
        else if f == "All" || f == "Any" then
          rec {
            value = if all fails items then !stop else stop;
            fixed =
              if builtins.any (i: i.fixed == stop) items then
                stop
              else if all (i: i.fixed == !stop) items then
                !stop
              else
                null;
            on =
              if value != stop then
                concatMap (i: i.on) items
              else if fixed == stop then
                [ ]
              else
                (foldl' (found: i: if found == null && !(fails i) then i else found) null items).on;
          }
        else if f == "If" then
          {
            inherit (taken) value;
            fixed = null;
            on = cond.on ++ taken.on;
          }
        else
          leaf (if f == null then [ ] else concatMap (x: (sub x).on) (children t));
      restsOn = env: t: (support env t).on;
      absentOf =
        env: reads: condition: other:
        let
          missing = if env.declared == null then [ ] else filter (n: !(env.context ? ${n})) reads;
          resting = restsOn env condition ++ restsOn env other;
        in
        if missing == [ ] then { } else prelude.genAttrs missing (n: elem n resting);
      joinAbsent = a: b: if a == { } then b else a // mapAttrs (n: rests: rests || (a.${n} or false)) b;
      withAbsent =
        names: mint:
        if names == { } then mint else mint // { absent = joinAbsent names (mint.absent or { }); };
      firingMint =
        env: outer: rule: c:
        let
          reads = prelude.unique (readCtxHeads c.condition ++ readCtxHeads c.body);
          ids = readIds env reads;
        in
        if rule == null || ids == null then
          { unmintable = "a read of this firing has no source identity, or the rule has none"; }
        else
          withAbsent (joinAbsent outer (absentOf env reads c.condition c.body)) {
            minted = hashIdentity "rule-firing" [ "rule" "sources" ] (
              l:
              {
                inherit rule;
                sources = ids;
              }
              .${l}
            );
          };

      # An iteration item's source is the iteration's own: its rule identity, the sources of
      # `over`'s reads, and the item's supply route within `over`, never its value. A
      # keyed `over` supplies the item by its attribute name, a semantic identity; a list supplies it
      # by position, provenance only (OQ-H; the OQ-3 ruling). No supplier provides `item`.
      itemSource =
        env: c: route: at:
        let
          ids = readIds env (readCtxHeads c.over);
          it = digest c;
        in
        if it == null || ids == null then
          null
        else
          hashIdentity "rule-iteration-item" itemLabels.${route} (
            l:
            {
              iteration = it;
              sources = ids;
              ${route} = at;
            }
            .${l}
          );

      fireSkeleton =
        env: outer: s:
        let
          cond = res env (s.when or term.always);
          fired =
            if elem "payload" rows.${s.ctor}.fields then
              let
                vals = mapAttrs (_: res env) s.payload;
                bad = filter isRefusal (attrValues vals);
              in
              if bad != [ ] then
                head bad
              else
                {
                  inherit (s) ctor;
                  payload = vals;
                }
                // (if s ? kind then { inherit (s) kind; } else { })
            else if s.ctor == "suppress" then
              { inherit (s) ctor target; }
            else
              let
                t = res env s.target;
              in
              if isRefusal t then
                t
              else
                {
                  inherit (s) ctor;
                  target = t;
                };
        in
        if isRefusal cond then
          cond
        else if !cond then
          [ ]
        else if isRefusal fired then
          fired
        else
          [
            (
              fired
              // {
                __mint =
                  firingMint env outer (digest s) {
                    condition = s.when or term.always;
                    body = bodyTermOf s;
                  }
                  // (if args ? views && s.ctor == "member" then { passed = passedOf s.payload; } else { });
              }
            )
          ];

      # A door clause fires under `outer`, what the closures it came through rest on: `absent` as in a
      # firing's mint, `whole` where one of them was handed its whole context, `unsourced` where one took
      # a coordinate without a source. What a closure did with a name its context lacked cannot be seen,
      # so each such name of its header counts as rested on.
      fireDoor =
        env: scope: outer: c:
        let
          condition = c.when or term.always;
          header = headerOf c.body.id;
          rule = digest c;
          # The source of each name read. A name the context lacks enters as absent even where a source is
          # stated for it: the list the closure returns, and so what stands at a place in it, may hang on that.
          sources = prelude.genAttrs (
            readCtxHeads condition ++ (if header == null then attrNames env.context else header)
          ) (n: if env.context ? ${n} then env.sources.${n} or null else { absent = true; });
          rests = {
            absent =
              joinAbsent (outer.absent or { }) (
                absentOf env (prelude.unique (readCtxHeads condition ++ readCtxHeads c.body)) condition c.body
              )
              // prelude.genAttrs (filter (n: !(env.context ? ${n})) (if header == null then [ ] else header)) (
                _: true
              );
            whole = header == null || outer.whole or false;
            unsourced = elem null (attrValues sources) || outer.unsourced or false;
          };
          # One application of the closure, minted once however many declarations it returned.
          application = hashIdentity "rule-application" [ "rule" "sources" ] (
            l:
            {
              inherit rule sources;
            }
            .${l}
          );
          # A declaration a closure returned is told apart by its place in the returned list: the sources
          # above fix that list, and the author has no key to give for it, as `forEach` has for a delivery.
          mintAt =
            i:
            if rests.unsourced || rule == null then
              { unmintable = "a coordinate this closure takes has no source identity, or its clause has none"; }
            else
              {
                minted = hashIdentity "rule-firing" [ "application" "position" ] (
                  l:
                  {
                    inherit application;
                    position = i;
                  }
                  .${l}
                );
              };
          cond = res env condition;
          r = res env c.body;
        in
        if isRefusal cond then
          cond
        else if !cond then
          [ ]
        else if isRefusal r then
          r
        else
          let
            scope' = scope // (r.scope or { });
            env' = envOf env.context env.declared env.sources scope';
          in
          collect (prelude.imap0 (i: fireOutput env' scope' rests (mintAt i)) r.output);

      # The door's output is data: fired declarations, and nested door clauses. A nested door clause
      # passes the same walk as a written one, under the body's one `D`, before it fires under the
      # environment extended with the scope the door returned (design Section 3 (f), G5). A declaration
      # the door marked itself keeps its identity; any other gets `mint`, and both rest on what the
      # closure rested on.
      fireOutput =
        env: scope: rests: mint: o:
        if isAttrs o && o ? body && !(o ? ctor) then
          # Under `views`, the names it takes are read by the body, so a row `{ __takes; }` reports them beside
          # what it fired (`null`: its whole context). Where the caller declared no names, they are known here,
          # and one that is lacking is absent.
          let
            header = headerOf o.body.id;
            takes = if header == null then null else readCtxHeads (o.when or term.always) ++ header;
            known =
              if args ? views && args.views.open && takes != null then
                envOf env.context (prelude.unique (env.declared ++ takes)) env.sources scope
              else
                env;
            w = walkDoor known.declared o;
            fired = if isRefusal w then w else fireDoor known scope rests w;
          in
          if args ? views && !(isRefusal fired) then [ { __takes = takes; } ] ++ fired else fired
        else if isAttrs o && o ? ctor then
          [
            (
              o
              // {
                __mint =
                  withAbsent rests.absent (if isAttrs (o.__mint or null) then o.__mint else mint)
                  // (if rests.whole then { whole = true; } else { });
              }
            )
          ]
        else
          [ o ];

      fireClause =
        env: scope: c:
        if c ? over then
          let
            absent = absentOf env (readCtxHeads c.over) term.always c.over;
            ok = res env (overCondition c.over);
            items = res env c.over;
          in
          if isRefusal ok then
            ok
          else if !ok then
            [ ]
          else if isRefusal items then
            items
          else if isAttrs items then
            # Each item at its supply route: `key`, its name.
            collect (
              concatMap (
                k:
                let
                  src = itemSource env c "key" k;
                  env' = envOf (env.context // { item = items.${k}; }) (withItem env.declared) (
                    env.sources // (if src == null then { } else { item = src; })
                  ) scope;
                in
                map (fireSkeleton env' absent) c.emit
              ) (attrNames items)
            )
          else if !isList items then
            refuse "policy-body/over-not-iterable" (builtins.typeOf items)
              "`over` resolved to a ${builtins.typeOf items}; it iterates a keyed attrset (each item identified by its name) or a list (each item by its position, provenance only)"
          # A delivery's occurrence needs a semantic identity, and a list position is not one: refused,
          # never delivered under a positional identity (the OQ-3 ruling).
          else if builtins.any (s: s.ctor == "deliver") c.emit then
            refuse "policy-body/iterated-delivery-unkeyed" { over = "list"; }
              "a `forEach` that emits `deliver` iterates a list, so each delivery would be identified by its item's position, which is provenance only; key `over` as an attrset, whose names (with `over`'s source) identify each item"
          # Each item at its supply route: `index`, its position.
          else
            collect (
              concatLists (
                genList (
                  i:
                  let
                    src = itemSource env c "index" i;
                    env' = envOf (env.context // { item = builtins.elemAt items i; }) (withItem env.declared) (
                      env.sources // (if src == null then { } else { item = src; })
                    ) scope;
                  in
                  map (fireSkeleton env' absent) c.emit
                ) (length items)
              )
            )
        else if c ? ctor then
          fireSkeleton env { } c
        else
          fireDoor env scope { } c;
    in
    builtins.seq a (
      if isRefusal b then
        b
      else if !(isAttrs b && b ? clauses && (b.refused or true) == false) then
        refuse "policy-body/skeleton-malformed" "body" "`groundInstances` takes an admitted body"
      # One `D` by construction: the declared set is read from the admitted body, never defaulted —
      # a missing field would silently pick the open world (spec §4 OQ-D).
      else if !(b ? declared) then
        refuse "policy-body/skeleton-malformed" [ "declared" ]
          "`groundInstances` resolves under the body's own declared set, and this body carries none — admit it through `body`/`admit`, which require `declared` (`null` is the written open world)"
      # The context is a map of coordinate names to values, and the options are as `groundInstances`
      # documents them: `sources` a map, `door` a function or null. A wrong shape would otherwise be
      # read as "no coordinates" / "no sources" and answer silently (`[ ]`, or a firing with no
      # source identities), or abort in `attrNames`.
      else if !isAttrs a.context then
        refuse "policy-body/context-malformed" (builtins.typeOf a.context)
          "`groundInstances` resolves a body at a context, a map of coordinate names to values, and this one is a ${builtins.typeOf a.context}"
      else if !isAttrs (args.sources or { }) then
        refuse "policy-body/option-malformed" [ "sources" ]
          "`groundInstances`' option `sources` is a map from coordinate name to source identity, and this one is a ${builtins.typeOf args.sources}"
      else if !(door == null || prelude.isFunction door) then
        refuse "policy-body/option-malformed" [ "door" ]
          "`groundInstances`' option `door` is a function (the framework's door) or null, and this one is a ${builtins.typeOf door}"
      else
        collect (map (fireClause (envOf a.context b.declared (args.sources or { }) { }) { }) b.clauses)
    );
in
{
  # `groundInstancesCore` and `readsOf` are the bridge's, and are not published.
  inherit
    ctorNames
    emit
    forEach
    body
    admit
    deriveCodomain
    codomainBreaches
    groundInstances
    groundInstancesCore
    readsOf
    ;
}
