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

  checkDomains =
    domains:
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
            inherit rel sig tuples;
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

  checkRule =
    {
      allSigs,
      isFrozenFact,
      priorRelMap,
      domainSets,
    }:
    rule:
    let
      _rShape =
        if !isAttrs rule || !(rule ? name) || !(rule ? head) || !(rule ? pos) then
          throw "gen-program.relationalProgram: each rule must have `name`, `head`, `pos`"
        else
          true;
      headRk = relKey "relationalProgram" rule.head.rel;
      _headAllowed =
        if isFrozenFact headRk then
          if priorRelMap ? ${headRk} then
            throw "gen-program.relationalProgram: rule '${rule.name}' cannot target relation ${toJSON rule.head.rel}, which is already frozen by `prior`"
          else
            throw "gen-program.relationalProgram: rule '${rule.name}' cannot have fact relation ${toJSON rule.head.rel} as its head"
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

      posBindings = builtins.seq (_rShape && _headAllowed) (concatMap (checkLit "pos") rule.pos);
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

  computeClosure =
    {
      relMap,
      baseFactsByRule,
    }:
    let
      maxDerivedPos = foldl' (
        m: x:
        let
          n = length x.rule.derivedLits;
        in
        if n > m then n else m
      ) 0 baseFactsByRule;

      unaryClosure =
        let
          seedRules = filter (x: x.rule.derivedLits == [ ]) baseFactsByRule;
          stepRules = map (
            x:
            let
              dlit = head x.rule.derivedLits;
              arity = length dlit.args;
              sampleEnv = if x.baseEnvs == [ ] then { } else head x.baseEnvs;
              joinCols = filter (
                i:
                let
                  a = elemAt dlit.args i;
                in
                isVar a && (sampleEnv ? ${a.var})
              ) (genList (i: i) arity);
              joinCol = if joinCols == [ ] then null else head joinCols;
              joinVar = if joinCol == null then null else (elemAt dlit.args joinCol).var;
              indexedBaseEnvs = if joinVar == null then null else groupBy (benv: benv.${joinVar}) x.baseEnvs;
            in
            x
            // {
              inherit
                dlit
                joinCol
                indexedBaseEnvs
                ;
            }
          ) (filter (x: length x.rule.derivedLits == 1) baseFactsByRule);
          byPredRk = groupBy (x: relKey "relationalProgram" x.dlit.rel) stepRules;
          mkNode = rel: rk: tuple: {
            key = toJSON [
              rk
              tuple
            ];
            inherit rel rk tuple;
          };
          seedItems = concatMap (
            x:
            map (env: mkNode x.rule.head.rel x.rule.headRk (map (resolveArg env) x.rule.head.args)) x.baseEnvs
          ) seedRules;
        in
        builtins.genericClosure {
          startSet = seedItems;
          operator =
            item:
            concatMap (
              x:
              let
                r = x.rule;
                candEnvs =
                  if x.joinCol == null then x.baseEnvs else x.indexedBaseEnvs.${elemAt item.tuple x.joinCol} or [ ];
              in
              concatMap (
                benv:
                let
                  env' = unifyTuple x.dlit benv item.tuple;
                in
                if env' == null then [ ] else [ (mkNode r.head.rel r.headRk (map (resolveArg env') r.head.args)) ]
              ) candEnvs
            ) (byPredRk.${item.rk} or [ ]);
        };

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
              newItems = concatMap (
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
                }) envs
              ) derivedGroundRules;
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
    in
    if maxDerivedPos <= 1 then
      let
        byRk = groupBy (it: it.rk) unaryClosure;
      in
      builtins.mapAttrs (rk: _: map (it: it.tuple) (byRk.${rk} or [ ])) relMap
    else
      conjunctiveClosure;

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

          _checkComplete =
            if !isBool complete then
              throw "gen-program.relationalProgram: `complete` must be a boolean"
            else
              true;
          _domainsOk = checkDomains domains;
          factMap = builtins.seq _domainsOk (normalizeFacts domains facts);
          relMap = builtins.seq _domainsOk (normalizeRelations domains relations);

          collisions = filter (k: factMap ? ${k}) (attrNames relMap);
          _checkNoCollisions =
            if collisions != [ ] then
              throw "gen-program.relationalProgram: relation ${
                toJSON relMap.${head collisions}.rel
              } cannot be both a fact relation and a derived relation"
            else
              true;

          priorRelMap =
            if prior == null then
              { }
            else if isAttrs prior && prior ? _relationalMeta then
              prior._relationalMeta.allRels
            else
              throw "gen-program.relationalProgram: `prior` must be `null` or a previous `relationalProgram` result";
          priorTuples = if prior == null then { } else prior._relationalMeta.allTuples;
          priorDecls = if prior == null then [ ] else prior.declarations;
          priorDomainSets = if prior == null then { } else prior._relationalMeta.domainSets;
          priorModel = if prior == null then null else prior.model;

          priorFactRedefs = filter (k: priorRelMap ? ${k}) (attrNames factMap);
          priorRelRedefs = filter (k: priorRelMap ? ${k}) (attrNames relMap);
          _checkNoPriorRedef =
            if priorFactRedefs != [ ] then
              throw "gen-program.relationalProgram: fact relation ${
                toJSON factMap.${head priorFactRedefs}.rel
              } is already frozen by `prior` and cannot be re-declared or seeded"
            else if priorRelRedefs != [ ] then
              throw "gen-program.relationalProgram: derived relation ${
                toJSON relMap.${head priorRelRedefs}.rel
              } is already frozen by `prior` and cannot be re-declared"
            else
              true;

          allSigs =
            builtins.mapAttrs (_: v: v.sig) priorRelMap
            // builtins.mapAttrs (_: v: v.sig) factMap
            // builtins.mapAttrs (_: v: v.sig) relMap;
          frozenTableMap = priorTuples // builtins.mapAttrs (_: v: v.tuples) factMap;
          isFrozenFact = rk: frozenTableMap ? ${rk};
          domainSets =
            builtins.mapAttrs (
              d: pSet: if domains ? ${d} then pSet // prelude.genAttrs domains.${d} (_: true) else pSet
            ) priorDomainSets
            // builtins.mapAttrs (_: xs: prelude.genAttrs xs (_: true)) domains;

          typedRules = builtins.seq (_checkComplete && _checkNoCollisions && _checkNoPriorRedef) (
            map (checkRule {
              inherit
                allSigs
                isFrozenFact
                priorRelMap
                domainSets
                ;
            }) rules
          );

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
              throw "gen-program.relationalProgram: duplicate rule (${
                toJSON (map (r: r.name) groupedRules.${head dupRules})
              })"
            else
              true;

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

          declaredCandidates = concatMap (
            r:
            prelude.optional (r.head ? label && r.head.label != null) {
              ruleName = r.name;
              rel = r.head.rel;
              inherit (r.head) label;
              sig = allSigs.${r.headRk};
            }
          ) typedRules;

          factIndex = builtins.mapAttrs (_: indexTable) frozenTableMap;
          expandFactLits =
            lits: env:
            foldl' (
              envs: lit:
              let
                rk = relKey "relationalProgram" lit.rel;
              in
              concatMap (expandFromTable frozenTableMap.${rk} factIndex.${rk} lit) envs
            ) [ env ] lits;

          baseFactsByRule = map (
            r:
            let
              factLits = filter (l: isFrozenFact (relKey "relationalProgram" l.rel)) r.pos;
              derivedLits = filter (l: !(isFrozenFact (relKey "relationalProgram" l.rel))) r.pos;
            in
            {
              rule = r // {
                inherit factLits derivedLits;
              };
              baseEnvs = expandFactLits factLits { };
            }
          ) typedRules;

          derivedTuples = computeClosure {
            inherit relMap baseFactsByRule;
          };
          derivedIndex = builtins.mapAttrs (_: indexTable) derivedTuples;

          derivedDecls = concatMap (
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
              in
              {
                head = atomOf r.head.rel headIds;
                pos = map (l: atomOf l.rel (map (resolveArg env) l.args)) r.pos;
                neg = map (l: atomOf l.rel (map (resolveArg env) l.args)) (r.neg or [ ]);
                relata = prelude.unique (
                  headIds
                  ++ concatMap (l: map (resolveArg env) l.args) r.pos
                  ++ concatMap (l: map (resolveArg env) l.args) (r.neg or [ ])
                );
                label = r.head.label or null;
                promote = r.head.promote or null;
              }
            ) envs
          ) baseFactsByRule;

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

          allDecls = priorDecls ++ factDecls ++ derivedDecls ++ extraDeclarations;
          frozenIds = prelude.unique (
            concatMap (d: attrNames domainSets.${d}) (attrNames domainSets)
            ++ concatMap (
              d: if d.promote or null == null then d.relata else builtins.attrValues d.relata
            ) allDecls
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
            allTuples = frozenTableMap // derivedTuples;
            inherit domainSets;
          };
        }
      );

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
            hasAtom = t ? atom;
            hasRelArgs = t ? rel || t ? args;
            atom =
              if hasAtom && hasRelArgs then
                throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) must specify either `atom` or `{ rel; args; }`, not both"
              else if hasAtom && isString t.atom then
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
        conflict = any (x: x.tuple.atom != first.atom || x.tuple.value != first.value) (tail xs);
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
    builtins.seq (_shape && builtins.seq boundVal true) (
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
    );

  foldGroup =
    {
      model,
      withheldSet,
      byGroup,
      comparison,
    }:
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
              monotone = all (c: c.value >= 0) members;
            };
        undefinedMembers = map (c: c.member) undefs;
        withheldMembers = map (c: c.member) withhelds;
      };
    in
    if comparison == null then
      baseRec
    else
      baseRec // { decision = evalComparison comparison g baseRec; };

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
          inherit (args) groups tuples;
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
          uniqueTuples = dedupTuples tuples;
          _checkTuples = all (
            t:
            if !(groupSet ? ${t.group}) then
              throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) references undeclared group '${t.group}'"
            else if
              !(
                if t ? rel then
                  if meta != null then isDeclaredRelTuple t.rel t.args else programAtomSet ? ${t.atom}
                else
                  programAtomSet ? ${t.atom}
              )
            then
              throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) references unknown atom '${t.atom}'"
            else
              true
          ) uniqueTuples;

          withheldSet = prelude.genAttrs model.withheldAtoms (_: true);
          byGroup = groupBy (t: t.group) uniqueTuples;
        in
        builtins.seq _checkTuples (
          listToAttrs (
            map (g: {
              name = g;
              value = foldGroup {
                inherit
                  model
                  withheldSet
                  byGroup
                  comparison
                  ;
              } g;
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
