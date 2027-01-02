# Pure finite-domain relational grounding and 3-valued aggregates over gen-scope/gen-program.
#
# Invariants:
#   - Only plain data crosses this boundary (no schemas, no registries, no selectors, no closures).
#   - Relations are opaque keys (strings for derived relations, or structured attrsets/strings for
#     given fact relations); nothing parses a relation name out of a string.
#   - Uses `builtins.genericClosure` (`unary-worklist` and `conjunctive-fixpoint`) with zero depth cap.
#   - Reuses `gen-program`'s `declarationRecord`, `program`, and `model` (including `prior` and
#     `complete`), never bypassing `gen-program`'s doors or inventing a second solver.
{
  prelude,
  rules,
  modelling,
}:
let
  rulesLib = rules;
  inherit (builtins)
    all
    any
    attrNames
    concatMap
    elem
    elemAt
    filter
    foldl'
    genList
    groupBy
    hasAttr
    head
    isAttrs
    isBool
    isInt
    isList
    isString
    length
    listToAttrs
    tail
    toJSON
    ;

  isVar = a: isAttrs a && a ? var;

  # Opaque relation key: strings and attrsets live in disjoint namespaces so no string name
  # (including names with dots or colons) can collide with a tagged relation value.
  relKey =
    who: rel:
    if isString rel then
      if rel == "" then
        throw "gen-program.${who}: relation name must be a non-empty string"
      else
        "s:" + rel
    else if isAttrs rel then
      "a:" + toJSON rel
    else
      throw "gen-program.${who}: relation must be a string or an attrset, got ${builtins.typeOf rel}";

  atomOf = rel: ids: toJSON ([ (relKey "atom" rel) ] ++ ids);

  indexTable =
    tuples:
    if tuples == [ ] then
      [ ]
    else
      let
        arity = length (head tuples);
      in
      genList (col: groupBy (t: elemAt t col) tuples) arity;

  # Validate and normalize `facts` (either an attrset `{ <name> = { signature; tuples; } | [ tuple ]; }`
  # or a list `[ { relation; signature; tuples; } ]`).
  normalizeFacts =
    domains: facts:
    let
      fromEntry =
        rel: spec:
        let
          rk = relKey "relationalProgram" rel;
          sig =
            if isAttrs spec && spec ? signature then
              spec.signature
            else
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} must declare `signature`";
          tuples =
            if isAttrs spec && spec ? tuples then
              spec.tuples
            else
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} must declare `tuples`";
          arity = length sig;
          _sigOk = all (
            d:
            if domains ? ${d} then
              true
            else
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} references unknown domain '${d}'"
          ) sig;
          domainSets = map (d: prelude.genAttrs domains.${d} (_: true)) sig;
          _tuplesOk =
            if !isList tuples then
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} `tuples` must be a list"
            else
              all (
                t:
                if !isList t || length t != arity then
                  throw "gen-program.relationalProgram: fact relation ${toJSON rel} tuple ${toJSON t} has wrong arity (expected ${toString arity})"
                else
                  all (
                    i:
                    let
                      id = elemAt t i;
                    in
                    if !isString id || !((elemAt domainSets i) ? ${id}) then
                      throw "gen-program.relationalProgram: fact relation ${toJSON rel} tuple element ${toJSON id} is not in domain '${elemAt sig i}'"
                    else
                      true
                  ) (genList (i: i) arity)
              ) tuples;
        in
        builtins.seq (_sigOk && _tuplesOk) {
          key = rk;
          value = {
            inherit
              rel
              sig
              tuples
              ;
          };
        };
      entries =
        if isList facts then
          map (
            f:
            if !(isAttrs f && f ? relation) then
              throw "gen-program.relationalProgram: each entry in `facts` list must have `relation`, `signature`, `tuples`"
            else
              fromEntry f.relation f
          ) facts
        else if isAttrs facts then
          map (name: fromEntry name facts.${name}) (attrNames facts)
        else
          throw "gen-program.relationalProgram: `facts` must be an attrset or a list, got ${builtins.typeOf facts}";
      grouped = groupBy (e: e.key) entries;
      dups = filter (k: length grouped.${k} > 1) (attrNames grouped);
    in
    if dups != [ ] then
      throw "gen-program.relationalProgram: duplicate fact relation key ${head dups}"
    else
      builtins.mapAttrs (_: xs: (head xs).value) grouped;

  # Validate derived `relations` (`{ <name> = [ <domainName> ... ]; }`).
  normalizeRelations =
    domains: relations:
    if !isAttrs relations then
      throw "gen-program.relationalProgram: `relations` must be an attrset, got ${builtins.typeOf relations}"
    else
      listToAttrs (
        map (
          name:
          let
            sig = relations.${name};
            rk = relKey "relationalProgram" name;
            _sigOk =
              if !isList sig then
                throw "gen-program.relationalProgram: relation '${name}' signature must be a list of domain names"
              else
                all (
                  d:
                  if domains ? ${d} then
                    true
                  else
                    throw "gen-program.relationalProgram: relation '${name}' references unknown domain '${d}'"
                ) sig;
          in
          builtins.seq _sigOk {
            name = rk;
            value = {
              rel = name;
              inherit sig;
            };
          }
        ) (attrNames relations)
      );

  relationalProgram =
    prelude.door
      {
        name = "gen-program.relationalProgram";
        required = [
          "domains"
          "relations"
          "rules"
          "complete"
          "prior"
        ];
        optional = [
          "facts"
          "interpretation"
          "extraDeclarations"
        ];
        open = true;
      }
      (
        args:
        let
          inherit (args)
            domains
            relations
            rules
            complete
            prior
            ;
          facts = args.facts or [ ];
          interpretation = args.interpretation or [ ];
          extraDeclarations = args.extraDeclarations or [ ];

          _checkDomains =
            if !isAttrs domains then
              throw "gen-program.relationalProgram: `domains` must be an attrset"
            else
              all (
                d:
                let
                  xs = domains.${d};
                in
                if !isList xs then
                  throw "gen-program.relationalProgram: domain '${d}' must be a list of string identifiers"
                else
                  all (
                    id:
                    if isString id && id != "" then
                      true
                    else
                      throw "gen-program.relationalProgram: domain '${d}' contains invalid identifier ${toJSON id}"
                  ) xs
              ) (attrNames domains);

          _checkComplete =
            if !isBool complete then
              throw "gen-program.relationalProgram: `complete` must be a boolean"
            else
              true;

          factMap = builtins.seq _checkDomains (normalizeFacts domains facts);
          relMap = builtins.seq _checkDomains (normalizeRelations domains relations);

          collisions = filter (k: factMap ? ${k}) (attrNames relMap);
          _checkNoCollisions =
            if collisions != [ ] then
              throw "gen-program.relationalProgram: relation ${
                toJSON relMap.${head collisions}.rel
              } cannot be both a fact relation and a derived relation"
            else
              true;

          allSigs = builtins.mapAttrs (_: v: v.sig) factMap // builtins.mapAttrs (_: v: v.sig) relMap;
          isFact = rk: factMap ? ${rk};
          domainSets = builtins.mapAttrs (_: xs: prelude.genAttrs xs (_: true)) domains;

          # Prior-freeze check: no rule or extraDeclaration may target a relation declared in `prior`
          # (either a derived relation of `prior` or a fact relation of `prior`).
          priorRelMap =
            if prior == null then
              { }
            else if isAttrs prior && prior ? _relationalMeta then
              prior._relationalMeta.allRels
            else
              throw "gen-program.relationalProgram: `prior` must be `null` or a previous `relationalProgram` result";

          priorModel = if prior == null then null else prior.model;

          checkAndTypeRule =
            rule:
            let
              _rShape =
                if !isAttrs rule || !(rule ? name) || !(rule ? head) || !(rule ? pos) then
                  throw "gen-program.relationalProgram: each rule must have `name`, `head`, `pos`"
                else
                  true;
              headRk = relKey "relationalProgram" rule.head.rel;
              _headNotFact =
                if isFact headRk then
                  throw "gen-program.relationalProgram: rule '${rule.name}' cannot have fact relation ${toJSON rule.head.rel} as its head"
                else if priorRelMap ? ${headRk} then
                  throw "gen-program.relationalProgram: rule '${rule.name}' cannot target relation ${toJSON rule.head.rel}, which is already frozen by `prior`"
                else
                  true;
              checkLit =
                posLabel: lit:
                let
                  rk =
                    if isAttrs lit && lit ? rel && lit ? args then
                      relKey "relationalProgram" lit.rel
                    else
                      throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} literal must have `rel` and `args`";
                in
                if !(allSigs ? ${rk}) then
                  throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} references unknown relation ${toJSON lit.rel}"
                else
                  let
                    sig = allSigs.${rk};
                  in
                  if !isList lit.args || length lit.args != length sig then
                    throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} applies ${toJSON lit.rel} to ${toString (length lit.args)} arg(s), expected arity ${toString (length sig)}"
                  else
                    concatMap (
                      i:
                      let
                        a = elemAt lit.args i;
                        d = elemAt sig i;
                      in
                      if isVar a then
                        [
                          {
                            var = a.var;
                            domain = d;
                          }
                        ]
                      else if !(isAttrs a && isString (a.id or null)) then
                        throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} constant arg must be `{ id = <string>; }`"
                      else if !(domainSets.${d} ? ${a.id}) then
                        throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} constant '${a.id}' does not belong to domain '${d}'"
                      else
                        [ ]
                    ) (genList (i: i) (length sig));

              posBindings = builtins.seq (_rShape && _headNotFact) (concatMap (checkLit "pos") rule.pos);
              headBindings = checkLit "head" rule.head;
              negBindings = concatMap (checkLit "neg") (rule.neg or [ ]);
              allBindings = posBindings ++ headBindings ++ negBindings;

              posVarSet = prelude.genAttrs (map (b: b.var) posBindings) (_: true);
              unsafeHead = filter (b: !(posVarSet ? ${b.var})) headBindings;
              unsafeNeg = filter (b: !(posVarSet ? ${b.var})) negBindings;

              byVar = groupBy (b: b.var) allBindings;
              varDomains = builtins.mapAttrs (
                v: bs:
                let
                  ds = prelude.unique (map (b: b.domain) bs);
                in
                if length ds != 1 then
                  throw "gen-program.relationalProgram: rule '${rule.name}' uses variable '${v}' across mismatched domains ${toJSON ds}"
                else
                  head ds
              ) byVar;
            in
            if unsafeHead != [ ] then
              throw "gen-program.relationalProgram: rule '${rule.name}' has unbound head variable(s) ${
                toJSON (map (b: b.var) unsafeHead)
              }"
            else if unsafeNeg != [ ] then
              throw "gen-program.relationalProgram: rule '${rule.name}' has unbound negated variable(s) ${
                toJSON (map (b: b.var) unsafeNeg)
              }"
            else
              builtins.deepSeq (builtins.attrValues varDomains) (
                rule
                // {
                  inherit varDomains headRk;
                }
              );

          typedRules = builtins.seq (_checkComplete && _checkNoCollisions) (map checkAndTypeRule rules);

          # Refuse duplicate rules (same canonical head + pos + neg).
          ruleSignatureKey =
            r:
            toJSON {
              head = {
                rel = r.headRk;
                inherit (r.head) args;
                label = r.head.label or null;
                promote = r.head.promote or null;
              };
              pos = map (l: {
                rel = relKey "relationalProgram" l.rel;
                inherit (l) args;
              }) r.pos;
              neg = map (l: {
                rel = relKey "relationalProgram" l.rel;
                inherit (l) args;
              }) (r.neg or [ ]);
            };
          groupedRules = groupBy ruleSignatureKey typedRules;
          dupRules = filter (k: length groupedRules.${k} > 1) (attrNames groupedRules);
          _checkNoDupRules =
            if dupRules != [ ] then
              let
                rs = groupedRules.${head dupRules};
              in
              throw "gen-program.relationalProgram: duplicate rule (${toJSON (map (r: r.name) rs)})"
            else
              true;

          # Check extraDeclarations against prior frozen relations and current fact relations.
          protectedRels = priorRelMap // factMap;
          _checkExtraDecls = all (
            rawD:
            let
              d = rulesLib.declarationRecord rawD;
              hits = filter (
                rk:
                let
                  sig = protectedRels.${rk}.sig;
                in
                length sig == length d.relata && atomOf protectedRels.${rk}.rel d.relata == d.head
              ) (attrNames protectedRels);
            in
            if hits != [ ] then
              throw "gen-program.relationalProgram: extraDeclaration head '${d.head}' targets frozen or fact relation ${
                toJSON protectedRels.${head hits}.rel
              }"
            else
              true
          ) extraDeclarations;

          # Declared candidate metadata (distinct from pruned-for-want-of-support & declined).
          declaredCandidates = concatMap (
            r:
            prelude.optional (r.head ? label && r.head.label != null) {
              ruleName = r.name;
              rel = r.head.rel;
              inherit (r.head) label;
              sig = allSigs.${r.headRk};
            }
          ) typedRules;

          factIndex = builtins.mapAttrs (_: v: indexTable v.tuples) factMap;

          resolveArg = env: a: if isVar a then env.${a.var} else a.id;

          unifyTuple =
            lit: env: tuple:
            foldl' (
              acc: i:
              if acc == null then
                null
              else
                let
                  a = elemAt lit.args i;
                  v = elemAt tuple i;
                in
                if !(isVar a) then
                  if a.id == v then acc else null
                else if acc ? ${a.var} then
                  if acc.${a.var} == v then acc else null
                else
                  acc // { ${a.var} = v; }
            ) env (genList (i: i) (length lit.args));

          expandFromTable =
            tuples: idxList: lit: env:
            let
              arity = length lit.args;
              boundCols = filter (
                i:
                let
                  a = elemAt lit.args i;
                in
                !(isVar a) || (env ? ${a.var})
              ) (genList (i: i) arity);
              candLists = map (
                col:
                let
                  val = resolveArg env (elemAt lit.args col);
                in
                (elemAt idxList col).${val} or [ ]
              ) boundCols;
              candidates =
                if tuples == [ ] then
                  [ ]
                else if boundCols == [ ] then
                  tuples
                else
                  foldl' (a: b: if length a <= length b then a else b) (head candLists) (tail candLists);
            in
            concatMap (
              t:
              let
                env' = unifyTuple lit env t;
              in
              if env' == null then [ ] else [ env' ]
            ) candidates;

          expandFactLits =
            lits: env:
            foldl' (
              envs: lit:
              let
                rk = relKey "relationalProgram" lit.rel;
                tuples = factMap.${rk}.tuples;
                idxList = factIndex.${rk};
              in
              concatMap (expandFromTable tuples idxList lit) envs
            ) [ env ] lits;

          splitPos =
            rule:
            let
              factLits = filter (l: isFact (relKey "relationalProgram" l.rel)) rule.pos;
              derivedLits = filter (l: !(isFact (relKey "relationalProgram" l.rel))) rule.pos;
            in
            {
              inherit factLits derivedLits;
            };

          splitRules = map (r: r // splitPos r) typedRules;
          maxDerivedPos = foldl' (
            m: r:
            let
              n = length r.derivedLits;
            in
            if n > m then n else m
          ) 0 splitRules;

          baseFactsByRule = map (
            r:
            let
              envs = expandFactLits r.factLits { };
            in
            {
              rule = r;
              baseEnvs = envs;
            }
          ) splitRules;

          # Arm 1: Unary-worklist (`builtins.genericClosure`) when every rule has <= 1 derived positive literal.
          unaryClosure =
            let
              seedRules = filter (x: x.rule.derivedLits == [ ]) baseFactsByRule;
              stepRules = filter (x: length x.rule.derivedLits == 1) baseFactsByRule;
              byPredRk = groupBy (x: relKey "relationalProgram" (head x.rule.derivedLits).rel) stepRules;

              mkNode = rel: rk: tuple: {
                key = toJSON [
                  rk
                  tuple
                ];
                inherit rel rk tuple;
              };

              seedItems = concatMap (
                x:
                map (
                  env:
                  let
                    tuple = map (resolveArg env) x.rule.head.args;
                  in
                  mkNode x.rule.head.rel x.rule.headRk tuple
                ) x.baseEnvs
              ) seedRules;
            in
            builtins.genericClosure {
              startSet = seedItems;
              operator =
                item:
                let
                  consumers = byPredRk.${item.rk} or [ ];
                in
                concatMap (
                  x:
                  let
                    r = x.rule;
                    dlit = head r.derivedLits;
                  in
                  concatMap (
                    benv:
                    let
                      env' = unifyTuple dlit benv item.tuple;
                    in
                    if env' == null then [ ] else [ (mkNode r.head.rel r.headRk (map (resolveArg env') r.head.args)) ]
                  ) x.baseEnvs
                ) consumers;
            };

          # Arm 2: Conjunctive fixpoint (`builtins.genericClosure`) when any rule has >= 2 derived positive literals.
          conjunctiveClosure =
            let
              emptyDerived = listToAttrs (
                map (rk: {
                  name = rk;
                  value = [ ];
                }) (attrNames relMap)
              );

              derivedGroundRules = filter (x: x.rule.derivedLits != [ ]) baseFactsByRule;

              stepState =
                derived:
                let
                  derivedIdx = builtins.mapAttrs (_: indexTable) derived;
                  stepRule =
                    x:
                    let
                      r = x.rule;
                      envs = foldl' (
                        acc: dlit:
                        let
                          rk = relKey "relationalProgram" dlit.rel;
                        in
                        concatMap (expandFromTable derived.${rk} derivedIdx.${rk} dlit) acc
                      ) x.baseEnvs r.derivedLits;
                    in
                    map (env: {
                      rk = r.headRk;
                      tuple = map (resolveArg env) r.head.args;
                    }) envs;
                  newItems = concatMap stepRule derivedGroundRules;
                  newByRk = groupBy (it: it.rk) newItems;
                  nextDerived = builtins.mapAttrs (
                    rk: oldTuples:
                    let
                      added = map (it: it.tuple) (newByRk.${rk} or [ ]);
                    in
                    if added == [ ] then oldTuples else prelude.unique (oldTuples ++ added)
                  ) derived;
                  changed = any (rk: length nextDerived.${rk} != length derived.${rk}) (attrNames derived);
                in
                {
                  derived = nextDerived;
                  done = !changed;
                };

              seedDerived =
                let
                  seedRules = filter (x: x.rule.derivedLits == [ ]) baseFactsByRule;
                  seedItems = concatMap (
                    x:
                    map (env: {
                      rk = x.rule.headRk;
                      tuple = map (resolveArg env) x.rule.head.args;
                    }) x.baseEnvs
                  ) seedRules;
                  byRk = groupBy (it: it.rk) seedItems;
                in
                builtins.mapAttrs (rk: _: prelude.unique (map (it: it.tuple) (byRk.${rk} or [ ]))) emptyDerived;

              rounds = builtins.genericClosure {
                startSet = [
                  {
                    key = "0";
                    step = 0;
                    derived = seedDerived;
                    done = false;
                  }
                ];
                operator =
                  st:
                  if st.done then
                    [ ]
                  else
                    let
                      nxt = stepState st.derived;
                    in
                    [
                      {
                        key = toString (st.step + 1);
                        step = st.step + 1;
                        inherit (nxt) derived done;
                      }
                    ];
              };
              finalState = foldl' (a: b: if b.step > a.step then b else a) (head rounds) (tail rounds);
            in
            finalState.derived;

          derivedTuples =
            if maxDerivedPos <= 1 then
              let
                byRk = groupBy (it: it.rk) unaryClosure;
              in
              builtins.mapAttrs (rk: _: map (it: it.tuple) (byRk.${rk} or [ ])) relMap
            else
              conjunctiveClosure;

          derivedIndex = builtins.mapAttrs (_: indexTable) derivedTuples;

          # Emit ground `gen-program.declaration` records for every supported rule instance.
          groundRule =
            x:
            let
              r = x.rule;
              envs = foldl' (
                acc: dlit:
                let
                  rk = relKey "relationalProgram" dlit.rel;
                in
                concatMap (expandFromTable derivedTuples.${rk} derivedIndex.${rk} dlit) acc
              ) x.baseEnvs r.derivedLits;
            in
            map (
              env:
              let
                headIds = map (resolveArg env) r.head.args;
                headAtom = atomOf r.head.rel headIds;
                posAtoms = map (l: atomOf l.rel (map (resolveArg env) l.args)) r.pos;
                negAtoms = map (l: atomOf l.rel (map (resolveArg env) l.args)) (r.neg or [ ]);
                allRelata = prelude.unique (
                  headIds
                  ++ concatMap (l: map (resolveArg env) l.args) r.pos
                  ++ concatMap (l: map (resolveArg env) l.args) (r.neg or [ ])
                );
              in
              {
                head = headAtom;
                pos = posAtoms;
                neg = negAtoms;
                relata = allRelata;
                label = r.head.label or null;
                promote = r.head.promote or null;
              }
            ) envs;

          factDecls = concatMap (
            rk:
            let
              f = factMap.${rk};
            in
            map (tuple: {
              head = atomOf f.rel tuple;
              relata = prelude.unique tuple;
            }) f.tuples
          ) (attrNames factMap);

          derivedDecls = concatMap groundRule baseFactsByRule;
          allDecls = factDecls ++ derivedDecls ++ extraDeclarations;

          frozenIds = prelude.unique (
            concatMap (d: domains.${d}) (attrNames domains)
            ++ concatMap (
              d: if d.promote or null == null then d.relata else builtins.attrValues d.relata
            ) extraDeclarations
          );

          prog = builtins.seq (_checkNoDupRules && _checkExtraDecls) (rulesLib.program frozenIds allDecls);
          mdl = modelling.model {
            program = prog;
            inherit interpretation complete;
            prior = priorModel;
          };
        in
        {
          program = prog;
          model = mdl;
          declarations = allDecls;
          inherit declaredCandidates;
          atom = atomOf;
          _relationalMeta = {
            allRels = factMap // relMap // priorRelMap;
            inherit domainSets;
          };
        }
      );

  # 3-valued relational aggregate (`count`, `sum`, `min`, `max`) + data-only comparison.
  dedupTuples =
    tuples:
    let
      keyed = map (
        t:
        if !(isAttrs t && isString (t.group or null) && isString (t.member or null)) then
          throw "gen-program.aggregate: each tuple must carry string `group` and `member`"
        else if !(isInt (t.value or null)) then
          throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) has non-integer value of type '${
            builtins.typeOf (t.value or null)
          }'"
        else
          let
            atom =
              if t ? atom && isString t.atom then
                t.atom
              else if t ? rel && t ? args && isList t.args then
                atomOf t.rel t.args
              else
                throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) must carry `atom` (string) or `{ rel; args; }`";
          in
          {
            key = toJSON [
              t.group
              t.member
            ];
            tuple = t // {
              inherit atom;
            };
          }
      ) tuples;
      grouped = groupBy (x: x.key) keyed;
    in
    map (
      k:
      let
        xs = grouped.${k};
        first = (head xs).tuple;
        conflict = builtins.any (x: x.tuple.atom != first.atom || x.tuple.value != first.value) (tail xs);
      in
      if conflict then throw "gen-program.aggregate: conflicting duplicate tuple for key ${k}" else first
    ) (attrNames grouped);

  evalComparison =
    comparison: groupName: aggRecord:
    let
      _shape =
        if
          !isAttrs comparison
          || !(elem (comparison.measure or null) [
            "count"
            "sum"
            "min"
            "max"
          ])
          || !(elem (comparison.op or null) [
            "<"
            "<="
            ">"
            ">="
            "=="
            "!="
          ])
          || !(comparison ? bound)
        then
          throw "gen-program.aggregate: `comparison` must be { measure = \"count\"|\"sum\"|\"min\"|\"max\"; op = \"<\"|\"<=\"|\">\"|\">=\"|\"==\"|\"!=\"; bound; }"
        else
          true;
      boundVal =
        if isInt comparison.bound then
          comparison.bound
        else if isAttrs comparison.bound then
          if comparison.bound ? ${groupName} then
            let
              b = comparison.bound.${groupName};
            in
            if isInt b then
              b
            else
              throw "gen-program.aggregate: bound for group '${groupName}' must be an integer, got ${builtins.typeOf b}"
          else
            throw "gen-program.aggregate: missing bound for group '${groupName}'"
        else
          throw "gen-program.aggregate: `bound` must be an integer or an attrset mapping group names to integers";
      cmp =
        op: lhs: rhs:
        if op == "<" then
          lhs < rhs
        else if op == "<=" then
          lhs <= rhs
        else if op == ">" then
          lhs > rhs
        else if op == ">=" then
          lhs >= rhs
        else if op == "==" then
          lhs == rhs
        else
          lhs != rhs;
      fromInterval =
        lo: hi:
        let
          op = comparison.op;
          b = boundVal;
        in
        if op == "<" then
          if hi < b then
            "true"
          else if lo >= b then
            "false"
          else
            "undefined"
        else if op == "<=" then
          if hi <= b then
            "true"
          else if lo > b then
            "false"
          else
            "undefined"
        else if op == ">" then
          if lo > b then
            "true"
          else if hi <= b then
            "false"
          else
            "undefined"
        else if op == ">=" then
          if lo >= b then
            "true"
          else if hi < b then
            "false"
          else
            "undefined"
        else if op == "==" then
          if lo == b && hi == b then
            "true"
          else if hi < b || lo > b then
            "false"
          else
            "undefined"
        else if hi < b || lo > b then
          "true"
        else if lo == b && hi == b then
          "false"
        else
          "undefined";
    in
    builtins.seq _shape (
      builtins.seq boundVal (
        if aggRecord.status == "withheld" then
          "withheld"
        else if aggRecord.status == "exact" then
          let
            exactVal = aggRecord.${comparison.measure};
          in
          if exactVal == null then
            "false"
          else if cmp comparison.op exactVal boundVal then
            "true"
          else
            "false"
        else if comparison.measure == "count" then
          fromInterval aggRecord.countBounds.min aggRecord.countBounds.max
        else if comparison.measure == "sum" then
          fromInterval aggRecord.sumBounds.min aggRecord.sumBounds.max
        else
          "undefined"
      )
    );

  aggregate =
    prelude.door
      {
        name = "gen-program.aggregate";
        required = [
          "groups"
          "tuples"
        ];
        optional = [
          "source"
          "program"
          "model"
          "comparison"
        ];
        open = true;
      }
      (
        args:
        let
          source = args.source or null;
          program =
            if args ? program then
              args.program
            else if source != null && source ? program then
              source.program
            else
              throw "gen-program.aggregate: missing `program` (or `source`)";
          model =
            if args ? model then
              args.model
            else if source != null && source ? model then
              source.model
            else
              throw "gen-program.aggregate: missing `model` (or `source`)";
          inherit (args)
            groups
            tuples
            ;
          comparison = args.comparison or null;
          _checkGroups =
            if !isList groups || !all isString groups then
              throw "gen-program.aggregate: `groups` must be a list of string group names"
            else
              true;
          groupSet = builtins.seq _checkGroups (prelude.genAttrs groups (_: true));
          programAtomSet = prelude.genAttrs program.atoms (_: true);
          meta = if source != null && source ? _relationalMeta then source._relationalMeta else null;
          isDeclaredRelTuple =
            rel: ids:
            if meta == null then
              false
            else
              let
                rk = relKey "aggregate" rel;
              in
              if !(meta.allRels ? ${rk}) then
                false
              else
                let
                  sig = meta.allRels.${rk}.sig;
                in
                isList ids
                && length ids == length sig
                && all (
                  i:
                  let
                    id = elemAt ids i;
                    d = elemAt sig i;
                  in
                  isString id && (meta.domainSets.${d} ? ${id})
                ) (genList (i: i) (length sig));
          isKnownAtom =
            t:
            if programAtomSet ? ${t.atom} then
              true
            else if t ? rel && t ? args then
              isDeclaredRelTuple t.rel t.args
            else if meta != null then
              let
                parsed = builtins.tryEval (builtins.fromJSON t.atom);
              in
              if !parsed.success || !isList parsed.value || parsed.value == [ ] then
                false
              else
                let
                  rk = head parsed.value;
                  ids = tail parsed.value;
                in
                isString rk && (meta.allRels ? ${rk}) && isDeclaredRelTuple meta.allRels.${rk}.rel ids
            else
              false;
          uniqueTuples = dedupTuples tuples;

          _checkTuples = all (
            t:
            if !(groupSet ? ${t.group}) then
              throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) references undeclared group '${t.group}'"
            else if !(isKnownAtom t) then
              throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) references unknown atom '${t.atom}'"
            else
              true
          ) uniqueTuples;

          withheldSet = prelude.genAttrs model.withheldAtoms (_: true);
          byGroup = groupBy (t: t.group) uniqueTuples;

          foldGroup =
            g:
            let
              members = byGroup.${g} or [ ];
              classified = map (
                t:
                let
                  r = model.resolve t.atom;
                  isW = withheldSet ? ${t.atom};
                  state =
                    if isW || (!model.complete && r.flag == "P" && isW) then
                      "withheld"
                    else if r.flag == "U" then
                      "undefined"
                    else if r.flag == "T" && r.included then
                      "true"
                    else if r.flag == "P" && !isW && r.included then
                      "true"
                    else
                      "false";
                in
                t // { inherit state; }
              ) members;

              defTrue = filter (c: c.state == "true") classified;
              undefs = filter (c: c.state == "undefined") classified;
              withhelds = filter (c: c.state == "withheld") classified;
              uncertain = undefs ++ withhelds;

              sumOf = xs: foldl' (acc: x: acc + x.value) 0 xs;
              minOf =
                xs:
                if xs == [ ] then
                  null
                else
                  foldl' (acc: x: if x.value < acc then x.value else acc) (head xs).value (tail xs);
              maxOf =
                xs:
                if xs == [ ] then
                  null
                else
                  foldl' (acc: x: if x.value > acc then x.value else acc) (head xs).value (tail xs);

              status =
                if !model.complete || withhelds != [ ] then
                  "withheld"
                else if undefs != [ ] then
                  "undefined"
                else
                  "exact";

              defSum = sumOf defTrue;
              posUncertainSum = sumOf (filter (c: c.value > 0) uncertain);
              negUncertainSum = sumOf (filter (c: c.value < 0) uncertain);
              allNonNegative = all (c: c.value >= 0) members;
              exactCount = length defTrue;

              baseRec = {
                group = g;
                inherit status;
                empty = status == "exact" && exactCount == 0;
                count = if status == "exact" then exactCount else null;
                sum = if status == "exact" then defSum else null;
                min = if status == "exact" then minOf defTrue else null;
                max = if status == "exact" then maxOf defTrue else null;
                countBounds =
                  if status == "withheld" then
                    null
                  else
                    {
                      min = exactCount;
                      max = exactCount + length uncertain;
                    };
                sumBounds =
                  if status == "withheld" then
                    null
                  else
                    {
                      min = defSum + negUncertainSum;
                      max = defSum + posUncertainSum;
                      monotone = allNonNegative;
                    };
                undefinedMembers = map (c: c.member) undefs;
                withheldMembers = map (c: c.member) withhelds;
              };
            in
            if comparison == null then
              baseRec
            else
              baseRec // { decision = evalComparison comparison g baseRec; };
        in
        builtins.seq _checkTuples (
          listToAttrs (
            map (g: {
              name = g;
              value = foldGroup g;
            }) groups
          )
        )
      );
in
{
  inherit
    relationalProgram
    aggregate
    ;
}
