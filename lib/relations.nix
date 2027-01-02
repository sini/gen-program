# Pure finite-domain relational grounding and 3-valued aggregates over gen-scope/gen-program.
#
# Invariants:
#   - Only plain data crosses this boundary (no schemas, no registries, no selectors, no closures).
#   - Relations are opaque keys (strings for derived relations, or structured attrsets/strings for
#     given fact relations); nothing parses a relation name out of a string.
#   - Uses `builtins.genericClosure` (one semi-naive fixpoint) with zero depth cap.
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

  # Relation-level prefix check for `atomOf rel ids` (never uses `fromJSON` or `relata` length).
  atomMatchesRelKey =
    rk: atomStr:
    isString atomStr && (prelude.hasPrefix "[${toJSON rk}," atomStr || atomStr == "[${toJSON rk}]");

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
          _specOk =
            if !isAttrs spec then
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} must be an attrset `{ signature; tuples; }`"
            else
              prelude.checkOptions "gen-program.relationalProgram fact"
                [
                  "signature"
                  "tuples"
                  "undefined"
                ]
                (
                  prelude.checkRequired "gen-program.relationalProgram fact" [
                    "signature"
                    "tuples"
                  ] spec
                );
          inherit (builtins.seq _specOk spec) signature tuples;
          undefined = spec.undefined or [ ];
          _sigList =
            if !isList signature then
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} `signature` must be a list"
            else
              true;
          arity = builtins.seq _sigList (length signature);
          _sigOk = all (
            d:
            if isString d && (domains ? ${d}) then
              true
            else
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} references unknown domain ${toJSON d}"
          ) signature;
          domainSets = map (d: prelude.genAttrs domains.${d} (_: true)) signature;
          checkTupleList =
            fieldName: xs:
            if !isList xs then
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} `${fieldName}` must be a list"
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
                      throw "gen-program.relationalProgram: fact relation ${toJSON rel} tuple element ${toJSON id} is not in domain '${elemAt signature i}'"
                    else
                      true
                  ) (genList (i: i) arity)
              ) xs;
          _tuplesOk = checkTupleList "tuples" tuples && checkTupleList "undefined" undefined;
          trueKeySet = prelude.genAttrs (map toJSON tuples) (_: true);
          overlap = filter (t: trueKeySet ? ${toJSON t}) undefined;
          _noOverlap =
            if overlap != [ ] then
              throw "gen-program.relationalProgram: fact relation ${toJSON rel} tuple ${toJSON (head overlap)} cannot be both true and undefined"
            else
              true;
        in
        builtins.seq (_sigOk && _tuplesOk && _noOverlap) {
          key = rk;
          value = {
            inherit rel tuples undefined;
            sig = signature;
          };
        };
      entries =
        if isList facts then
          map (
            f:
            let
              _fOk =
                if !isAttrs f then
                  throw "gen-program.relationalProgram: each entry in `facts` list must be an attrset"
                else
                  prelude.checkOptions "gen-program.relationalProgram fact"
                    [
                      "relation"
                      "signature"
                      "tuples"
                      "undefined"
                    ]
                    (
                      prelude.checkRequired "gen-program.relationalProgram fact" [
                        "relation"
                        "signature"
                        "tuples"
                      ] f
                    );
            in
            builtins.seq _fOk (fromEntry f.relation (removeAttrs f [ "relation" ]))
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
                  if isString d && (domains ? ${d}) then
                    true
                  else
                    throw "gen-program.relationalProgram: relation '${name}' references unknown domain ${toJSON d}"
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
    rawRule:
    let
      _rCheck =
        if !isAttrs rawRule then
          throw "gen-program.relationalProgram: each rule must be an attrset"
        else
          prelude.checkOptions "gen-program.relationalProgram rule"
            [
              "name"
              "head"
              "pos"
              "neg"
            ]
            (
              prelude.checkRequired "gen-program.relationalProgram rule" [
                "name"
                "head"
                "pos"
              ] rawRule
            );
      rule = builtins.seq _rCheck rawRule;
      _nameOk =
        if isString rule.name && rule.name != "" then
          true
        else
          throw "gen-program.relationalProgram: rule `name` must be a non-empty string";
      _headShape =
        if !isAttrs rule.head then
          throw "gen-program.relationalProgram: rule '${rule.name}' `head` must be an attrset"
        else
          prelude.checkOptions "gen-program.relationalProgram head"
            [
              "rel"
              "args"
              "label"
              "promote"
            ]
            (
              prelude.checkRequired "gen-program.relationalProgram head" [
                "rel"
                "args"
              ] rule.head
            );
      _posList =
        if isList rule.pos then
          true
        else
          throw "gen-program.relationalProgram: rule '${rule.name}' `pos` must be a list";
      _negList =
        if !(rule ? neg) || isList rule.neg then
          true
        else
          throw "gen-program.relationalProgram: rule '${rule.name}' `neg` must be a list";
      headRk = builtins.seq _nameOk (builtins.seq _headShape (relKey "relationalProgram" rule.head.rel));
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
          allowedFields =
            if posLabel == "head" then
              [
                "rel"
                "args"
                "label"
                "promote"
              ]
            else
              [
                "rel"
                "args"
              ];
          _litShape =
            if !isAttrs lit then
              throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} literal must be an attrset"
            else
              prelude.checkOptions "gen-program.relationalProgram literal" allowedFields (
                prelude.checkRequired "gen-program.relationalProgram literal" [ "rel" "args" ] lit
              );
          rk = builtins.seq _litShape (relKey "relationalProgram" lit.rel);
        in
        if !(allSigs ? ${rk}) then
          throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} references unknown relation ${toJSON lit.rel}"
        else
          let
            sig = allSigs.${rk};
          in
          if !isList lit.args then
            throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} applies ${toJSON lit.rel} to a ${builtins.typeOf lit.args}, expected a list of ${toString (length sig)} argument(s)"
          else if length lit.args != length sig then
            throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} applies ${toJSON lit.rel} to ${toString (length lit.args)} arg(s), expected arity ${toString (length sig)}"
          else
            concatMap (
              i:
              let
                a = elemAt lit.args i;
                d = elemAt sig i;
              in
              if isVar a then
                let
                  _vOk =
                    if isString a.var && a.var != "" && attrNames a == [ "var" ] then
                      true
                    else
                      throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} variable arg must be `{ var = <non-empty string>; }`";
                in
                builtins.seq _vOk [
                  {
                    var = a.var;
                    domain = d;
                  }
                ]
              else if !(isAttrs a && isString (a.id or null) && attrNames a == [ "id" ]) then
                throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} constant arg must be `{ id = <string>; }`"
              else if !(domainSets.${d} ? ${a.id}) then
                throw "gen-program.relationalProgram: rule '${rule.name}' ${posLabel} constant '${a.id}' does not belong to domain '${d}'"
              else
                [ ]
            ) (genList (i: i) (length sig));

      posBindings = builtins.seq (_headAllowed && _posList && _negList) (
        concatMap (checkLit "pos") rule.pos
      );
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

  # Connected-first greedy join over a list of `{ rel; args; }` literals given `tableFor` and `indexFor`.
  joinLits =
    {
      tableFor,
      indexFor,
    }:
    lits: initEnvs:
    let
      boundCount = env: lit: length (filter (a: !(isVar a) || (env ? ${a.var})) lit.args);
      go =
        remaining: envs:
        if remaining == [ ] || envs == [ ] then
          envs
        else
          let
            sampleEnv = head envs;
            scored = genList (
              i:
              let
                l = elemAt remaining i;
              in
              {
                idx = i;
                lit = l;
                bound = boundCount sampleEnv l;
                size = length (tableFor l);
              }
            ) (length remaining);
            best = foldl' (
              a: b:
              if (b.bound > 0 && a.bound == 0) then
                b
              else if (a.bound > 0 && b.bound == 0) then
                a
              else if b.bound > a.bound then
                b
              else if b.bound < a.bound then
                a
              else if b.size < a.size then
                b
              else
                a
            ) (head scored) (tail scored);
            rest = map (s: s.lit) (filter (s: s.idx != best.idx) scored);
            tbl = tableFor best.lit;
            idx = indexFor best.lit;
            nextEnvs = concatMap (expandFromTable tbl idx best.lit) envs;
          in
          go rest nextEnvs;
    in
    go lits initEnvs;

  # Semi-naive fixpoint closure over ONE path (handles both unary chains and multi-literal joins).
  computeClosure =
    {
      relMap,
      frozenTableMap,
      factIndex,
      seedAtoms,
      typedRules,
    }:
    let
      isDerivedLit = l: !(frozenTableMap ? ${relKey "relationalProgram" l.rel});
      seedRules = filter (r: !(any isDerivedLit r.pos)) typedRules;
      derivedRules = filter (r: any isDerivedLit r.pos) typedRules;

      factJoin = joinLits {
        tableFor = l: frozenTableMap.${relKey "relationalProgram" l.rel};
        indexFor = l: factIndex.${relKey "relationalProgram" l.rel};
      };

      emptyDerived = listToAttrs (
        map (rk: {
          name = rk;
          value = [ ];
        }) (attrNames relMap)
      );

      seedItems =
        map (s: {
          inherit (s) rk tuple;
        }) seedAtoms
        ++ concatMap (
          r:
          map (env: {
            rk = r.headRk;
            tuple = map (resolveArg env) r.head.args;
          }) (factJoin r.pos [ { } ])
        ) seedRules;

      seedByRk = groupBy (it: it.rk) seedItems;
      seedDelta = builtins.mapAttrs (
        rk: _: prelude.unique (map (it: it.tuple) (seedByRk.${rk} or [ ]))
      ) emptyDerived;
      seedSeen = builtins.mapAttrs (_: ts: prelude.genAttrs (map toJSON ts) (_: true)) seedDelta;

      stepState =
        {
          total,
          totalIdx,
          totalSeen,
          delta,
        }:
        let
          allJoin = joinLits {
            tableFor =
              l:
              let
                rk = relKey "relationalProgram" l.rel;
              in
              if frozenTableMap ? ${rk} then frozenTableMap.${rk} else total.${rk};
            indexFor =
              l:
              let
                rk = relKey "relationalProgram" l.rel;
              in
              if factIndex ? ${rk} then factIndex.${rk} else totalIdx.${rk};
          };

          stepRule =
            r:
            let
              nPos = length r.pos;
              derivedPositions = filter (i: isDerivedLit (elemAt r.pos i)) (genList (i: i) nPos);
            in
            concatMap (
              j:
              let
                dlit = elemAt r.pos j;
                drk = relKey "relationalProgram" dlit.rel;
                dtuples = delta.${drk};
              in
              if dtuples == [ ] then
                [ ]
              else
                let
                  initEnvs = concatMap (
                    t:
                    let
                      e = unifyTuple dlit { } t;
                    in
                    if e == null then [ ] else [ e ]
                  ) dtuples;
                  otherLits = map (i: elemAt r.pos i) (filter (i: i != j) (genList (i: i) nPos));
                  envs = allJoin otherLits initEnvs;
                in
                map (env: {
                  rk = r.headRk;
                  tuple = map (resolveArg env) r.head.args;
                }) envs
            ) derivedPositions;

          rawNew = concatMap stepRule derivedRules;
          newByRk = groupBy (it: it.rk) rawNew;
          nextDelta = builtins.mapAttrs (
            rk: seen:
            let
              cands = prelude.unique (map (it: it.tuple) (newByRk.${rk} or [ ]));
            in
            filter (t: !(seen ? ${toJSON t})) cands
          ) totalSeen;
          nextTotal = builtins.mapAttrs (rk: old: old ++ nextDelta.${rk}) total;
          nextTotalSeen = builtins.mapAttrs (
            rk: oldSeen:
            if nextDelta.${rk} == [ ] then
              oldSeen
            else
              oldSeen // prelude.genAttrs (map toJSON nextDelta.${rk}) (_: true)
          ) totalSeen;
          nextTotalIdx = builtins.mapAttrs (
            rk: oldIdx: if nextDelta.${rk} == [ ] then oldIdx else indexTable nextTotal.${rk}
          ) totalIdx;
          done = all (rk: nextDelta.${rk} == [ ]) (attrNames relMap);
        in
        {
          total = nextTotal;
          totalIdx = nextTotalIdx;
          totalSeen = nextTotalSeen;
          delta = nextDelta;
          inherit done;
        };

      rounds = builtins.genericClosure {
        startSet = [
          {
            key = "0";
            step = 0;
            total = seedDelta;
            totalIdx = builtins.mapAttrs (_: indexTable) seedDelta;
            totalSeen = seedSeen;
            delta = seedDelta;
            done = all (rk: seedDelta.${rk} == [ ]) (attrNames relMap);
          }
        ];
        operator =
          st:
          if st.done then
            [ ]
          else
            let
              nxt = stepState {
                inherit (st)
                  total
                  totalIdx
                  totalSeen
                  delta
                  ;
              };
            in
            [
              (
                nxt
                // {
                  key = toString (st.step + 1);
                  step = st.step + 1;
                }
              )
            ];
      };
      finalState = foldl' (a: b: if b.step > a.step then b else a) (head rounds) (tail rounds);
    in
    finalState.total;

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
        open = false;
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
          rawInterpretation = args.interpretation or [ ];
          rawExtraDecls = args.extraDeclarations or [ ];

          _checkLists =
            if !isList rules then
              throw "gen-program.relationalProgram: `rules` must be a list"
            else if !isList rawInterpretation then
              throw "gen-program.relationalProgram: `interpretation` must be a list"
            else if !isList rawExtraDecls then
              throw "gen-program.relationalProgram: `extraDeclarations` must be a list"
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
          priorInterp = if prior == null then [ ] else prior._relationalMeta.allInterp;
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
          frozenTableMap = priorTuples // builtins.mapAttrs (_: v: v.tuples ++ v.undefined) factMap;
          isFrozenFact = rk: frozenTableMap ? ${rk};
          domainSets =
            (builtins.mapAttrs (_: xs: prelude.genAttrs xs (_: true)) domains)
            // (builtins.mapAttrs (
              d: pSet: if domains ? ${d} then pSet // prelude.genAttrs domains.${d} (_: true) else pSet
            ) priorDomainSets);

          typedRules = builtins.seq (_checkLists && _checkNoCollisions && _checkNoPriorRedef) (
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
          allRelKeys = attrNames allSigs;

          checkRelArgs =
            who: rel: argsList:
            let
              rk = relKey "relationalProgram" rel;
              sig = allSigs.${rk};
            in
            if !isList argsList || length argsList != length sig then
              throw "gen-program.relationalProgram: ${who} for ${toJSON rel} has wrong arity (expected ${toString (length sig)})"
            else
              all (
                i:
                let
                  id = elemAt argsList i;
                  d = elemAt sig i;
                in
                if isString id && (domainSets.${d} ? ${id}) then
                  true
                else
                  throw "gen-program.relationalProgram: ${who} arg ${toJSON id} is not in domain '${d}'"
              ) (genList (i: i) (length sig));

          # Normalize and check `interpretation` entries:
          #   { rel; args; verdict; } for this program's relations, or { atom; verdict; } for plain atoms.
          parsedInterp = map (
            it:
            if !isAttrs it || !(it ? verdict) then
              throw "gen-program.relationalProgram: each `interpretation` entry must be an attrset with `verdict` and `{ rel; args; }` (or plain `atom`)"
            else if
              !(elem it.verdict [
                "true"
                "false"
                "undefined"
              ])
            then
              throw "gen-program.relationalProgram: `interpretation` verdict must be \"true\", \"false\", or \"undefined\""
            else if it ? rel || it ? args then
              if (it ? atom) || !(it ? rel && it ? args && isList it.args) then
                throw "gen-program.relationalProgram: `interpretation` entry must specify either `{ rel; args; }` or plain `atom`"
              else
                let
                  rk = relKey "relationalProgram" it.rel;
                  _notProt =
                    if protectedRels ? ${rk} then
                      throw "gen-program.relationalProgram: `interpretation` cannot override frozen or fact relation ${toJSON it.rel}"
                    else if !(relMap ? ${rk}) then
                      throw "gen-program.relationalProgram: `interpretation` references unknown relation ${toJSON it.rel}"
                    else
                      true;
                  _argsOk = builtins.seq _notProt (checkRelArgs "`interpretation`" it.rel it.args);
                in
                builtins.seq _argsOk {
                  entry = {
                    atom = atomOf it.rel it.args;
                    inherit (it) verdict;
                  };
                  seed =
                    if it.verdict == "true" || it.verdict == "undefined" then
                      [
                        {
                          rel = it.rel;
                          inherit rk;
                          tuple = it.args;
                        }
                      ]
                    else
                      [ ];
                }
            else if !(it ? atom && isString it.atom) then
              throw "gen-program.relationalProgram: `interpretation` entry must carry `{ rel; args; }` or plain string `atom`"
            else
              let
                hits = filter (rk: atomMatchesRelKey rk it.atom) allRelKeys;
              in
              if hits != [ ] then
                throw "gen-program.relationalProgram: `interpretation` cannot pass string `atom` for declared relation; use `{ rel; args; verdict; }`"
              else
                {
                  entry = {
                    inherit (it) atom verdict;
                  };
                  seed = [ ];
                }
          ) rawInterpretation;

          factUndefinedInterp = concatMap (
            rk:
            let
              f = factMap.${rk};
            in
            map (tuple: {
              atom = atomOf f.rel tuple;
              verdict = "undefined";
            }) f.undefined
          ) (attrNames factMap);

          interpretation = priorInterp ++ factUndefinedInterp ++ map (x: x.entry) parsedInterp;

          # Normalize and check `extraDeclarations`:
          #   { rel; args; pos?; neg?; ... } for this program's relations, or plain `declarationRecord`.
          normalizeExtraLit =
            lit:
            if isAttrs lit then
              let
                _litOk =
                  prelude.checkOptions "gen-program.relationalProgram extraDeclaration literal" [ "rel" "args" ]
                    (
                      prelude.checkRequired "gen-program.relationalProgram extraDeclaration literal" [ "rel" "args" ] lit
                    );
                rk = builtins.seq _litOk (relKey "relationalProgram" lit.rel);
                _known =
                  if allSigs ? ${rk} then
                    true
                  else
                    throw "gen-program.relationalProgram: extraDeclaration literal references unknown relation ${toJSON lit.rel}";
              in
              builtins.seq (_known && checkRelArgs "extraDeclaration literal" lit.rel lit.args) (
                atomOf lit.rel lit.args
              )
            else if isString lit then
              let
                hits = filter (rk: atomMatchesRelKey rk lit) allRelKeys;
              in
              if hits != [ ] then
                throw "gen-program.relationalProgram: extraDeclaration literal cannot pass string atom for declared relation; use `{ rel; args; }`"
              else
                lit
            else
              throw "gen-program.relationalProgram: extraDeclaration literal must be `{ rel; args; }` or a plain string";

          parsedExtraDecls = map (
            rawD:
            let
              _isAttr =
                if isAttrs rawD then
                  true
                else
                  throw "gen-program.relationalProgram: each `extraDeclarations` entry must be an attrset";
              isTypedHead = builtins.seq _isAttr (rawD ? rel || rawD ? args);
              _posList =
                if !(rawD ? pos) || isList rawD.pos then
                  true
                else
                  throw "gen-program.relationalProgram: extraDeclaration `pos` must be a list";
              _negList =
                if !(rawD ? neg) || isList rawD.neg then
                  true
                else
                  throw "gen-program.relationalProgram: extraDeclaration `neg` must be a list";
              posOverride = if rawD ? pos then { pos = map normalizeExtraLit rawD.pos; } else { };
              negOverride = if rawD ? neg then { neg = map normalizeExtraLit rawD.neg; } else { };
              headInfo =
                if isTypedHead then
                  if (rawD ? head) || !(rawD ? rel && rawD ? args && isList rawD.args) then
                    throw "gen-program.relationalProgram: `extraDeclarations` entry must specify either `{ rel; args; }` or plain `head`, not both"
                  else
                    let
                      rk = relKey "relationalProgram" rawD.rel;
                      _notProt =
                        if protectedRels ? ${rk} then
                          throw "gen-program.relationalProgram: extraDeclaration targets frozen or fact relation ${toJSON rawD.rel}"
                        else if !(relMap ? ${rk}) then
                          throw "gen-program.relationalProgram: extraDeclaration references unknown relation ${toJSON rawD.rel}"
                        else
                          true;
                      _argsOk = builtins.seq _notProt (checkRelArgs "extraDeclaration" rawD.rel rawD.args);
                    in
                    builtins.seq _argsOk {
                      record =
                        removeAttrs rawD [
                          "rel"
                          "args"
                        ]
                        // {
                          head = atomOf rawD.rel rawD.args;
                          relata = rawD.args;
                        }
                        // posOverride
                        // negOverride;
                      seed = [
                        {
                          rel = rawD.rel;
                          inherit rk;
                          tuple = rawD.args;
                        }
                      ];
                    }
                else
                  {
                    record = rawD // posOverride // negOverride;
                    seed = [ ];
                  };
              d =
                if rawD ? __pending then
                  builtins.seq (_posList && _negList) (
                    rulesLib.declarationRecord (
                      removeAttrs headInfo.record [
                        "__pending"
                        "undefined"
                      ]
                    )
                    // {
                      inherit (rawD) __pending;
                      ${if rawD ? undefined then "undefined" else null} = rawD.undefined;
                    }
                  )
                else
                  builtins.seq (_posList && _negList) (rulesLib.declarationRecord headInfo.record);
              _headNotStrRel =
                if isTypedHead then
                  true
                else if filter (rk: atomMatchesRelKey rk d.head) allRelKeys != [ ] then
                  throw "gen-program.relationalProgram: extraDeclaration cannot pass string `head` for declared relation; use `{ rel; args; }`"
                else
                  true;
              _bodyNotStrRel =
                if !(rawD ? when) then
                  true
                else
                  all (
                    s:
                    if filter (rk: atomMatchesRelKey rk s) allRelKeys != [ ] then
                      throw "gen-program.relationalProgram: extraDeclaration body cannot pass string atom for declared relation; use `{ rel; args; }`"
                    else
                      true
                  ) (d.pos ++ d.neg);
            in
            builtins.seq (_headNotStrRel && _bodyNotStrRel) {
              decl = d;
              inherit (headInfo) seed;
            }
          ) rawExtraDecls;

          extraDeclarations = map (x: x.decl) parsedExtraDecls;
          seedAtoms = concatMap (x: x.seed) parsedInterp ++ concatMap (x: x.seed) parsedExtraDecls;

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

          derivedTuples = computeClosure {
            inherit
              relMap
              frozenTableMap
              factIndex
              seedAtoms
              typedRules
              ;
          };
          derivedIndex = builtins.mapAttrs (_: indexTable) derivedTuples;

          allJoin = joinLits {
            tableFor =
              l:
              let
                rk = relKey "relationalProgram" l.rel;
              in
              if frozenTableMap ? ${rk} then frozenTableMap.${rk} else derivedTuples.${rk};
            indexFor =
              l:
              let
                rk = relKey "relationalProgram" l.rel;
              in
              if factIndex ? ${rk} then factIndex.${rk} else derivedIndex.${rk};
          };

          unconditionalFactKeys =
            (if prior == null then { } else prior._relationalMeta.unconditionalFactKeys)
            // builtins.mapAttrs (_: _: true) (prelude.filterAttrs (_: f: f.undefined == [ ]) factMap);

          derivedDecls = concatMap (
            r:
            map (
              env:
              let
                headIds = map (resolveArg env) r.head.args;
              in
              {
                head = atomOf r.head.rel headIds;
                pos = map (l: atomOf l.rel (map (resolveArg env) l.args)) (
                  filter (l: !(unconditionalFactKeys ? ${relKey "relationalProgram" l.rel})) r.pos
                );
                neg = map (l: atomOf l.rel (map (resolveArg env) l.args)) (r.neg or [ ]);
                relata = headIds;
                label = r.head.label or null;
                promote = r.head.promote or null;
              }
            ) (allJoin r.pos [ { } ])
          ) typedRules;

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
          frozenIds = prelude.unique (concatMap (d: attrNames domainSets.${d}) (attrNames domainSets));

          prog = builtins.seq _checkNoDupRules (rulesLib.program frozenIds allDecls);
          mdl = modelling.model {
            program = prog;
            inherit interpretation complete;
            prior = priorModel;
          };
        in
        let
          allRels = factMap // relMap // priorRelMap;
          checkedAtom =
            rel: ids:
            let
              rk = relKey "atom" rel;
            in
            if !(allRels ? ${rk}) then
              throw "gen-program.atom: undeclared relation ${toJSON rel}"
            else
              let
                sig = allRels.${rk}.sig;
              in
              if !isList ids then
                throw "gen-program.atom: relation ${toJSON rel} arguments must be a list, got ${builtins.typeOf ids}"
              else if length ids != length sig then
                throw "gen-program.atom: relation ${toJSON rel} expects ${toString (length sig)} arguments, got ${toString (length ids)}"
              else if
                !all (
                  i:
                  let
                    id = elemAt ids i;
                    d = elemAt sig i;
                  in
                  isString id && (domainSets.${d} ? ${id})
                ) (genList (i: i) (length sig))
              then
                throw "gen-program.atom: relation ${toJSON rel} tuple ${toJSON ids} contains an entity outside its declared domain"
              else
                atomOf rel ids;
        in
        {
          program = prog;
          model = mdl;
          declarations = allDecls;
          inherit declaredCandidates;
          atom = checkedAtom;
          domains = builtins.mapAttrs (_: s: attrNames s) domainSets;
          signatures = listToAttrs (
            map (k: {
              name = allRels.${k}.rel;
              value = allRels.${k}.sig;
            }) (filter (k: isString allRels.${k}.rel) (attrNames allRels))
          );
          inherit interpretation;
          _relationalMeta = {
            inherit allRels unconditionalFactKeys domainSets;
            allTuples = frozenTableMap // derivedTuples;
            allInterp = interpretation;
          };
        }
      );

  dedupTuples =
    tuples:
    let
      _isList = if isList tuples then true else throw "gen-program.aggregate: `tuples` must be a list";
      keyed = map (
        t:
        let
          _tOk =
            if !isAttrs t then
              throw "gen-program.aggregate: each tuple must be an attrset"
            else
              prelude.checkOptions "gen-program.aggregate tuple"
                [
                  "group"
                  "member"
                  "value"
                  "atom"
                  "rel"
                  "args"
                ]
                (
                  prelude.checkRequired "gen-program.aggregate tuple" [
                    "group"
                    "member"
                    "value"
                  ] t
                );
        in
        builtins.seq _tOk (
          if !(isString t.group && isString t.member) then
            throw "gen-program.aggregate: each tuple must carry string `group` and `member`"
          else if !(isInt t.value) then
            throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) has non-integer value of type '${builtins.typeOf t.value}'"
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
        )
      ) (builtins.seq _isList tuples);
      grouped = groupBy (x: x.key) keyed;
      uniqueByMember = map (
        k:
        let
          xs = grouped.${k};
          first = (head xs).tuple;
          conflict = any (x: x.tuple.atom != first.atom || x.tuple.value != first.value) (tail xs);
        in
        if conflict then throw "gen-program.aggregate: conflicting duplicate tuple for key ${k}" else first
      ) (attrNames grouped);
      byAtom = groupBy (t: t.atom) uniqueByMember;
      dupAtoms = filter (a: length byAtom.${a} > 1) (attrNames byAtom);
    in
    if dupAtoms != [ ] then
      throw "gen-program.aggregate: atom '${head dupAtoms}' in group '${(head uniqueByMember).group}' appears under multiple member names"
    else
      uniqueByMember;

  evalComparison =
    comparison: groupName: aggRecord:
    let
      _shape =
        if !isAttrs comparison then
          throw "gen-program.aggregate: `comparison` must be an attrset"
        else
          prelude.checkOptions "gen-program.aggregate comparison" [ "measure" "op" "bound" ] (
            prelude.checkRequired "gen-program.aggregate comparison" [ "measure" "op" "bound" ] comparison
          );
      _fields =
        if
          !(elem comparison.measure [
            "count"
            "sum"
            "min"
            "max"
          ])
          || !(elem comparison.op [
            "<"
            "<="
            ">"
            ">="
            "=="
            "!="
          ])
        then
          throw "gen-program.aggregate: `comparison` must have `measure` in [count, sum, min, max] and `op` in [<, <=, >, >=, ==, !=]"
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
      builtins.seq (_fields && builtins.seq boundVal true) (
        if aggRecord.status == "withheld" then
          "withheld"
        else if aggRecord.status == "exact" then
          let
            exactVal = aggRecord.${comparison.measure};
          in
          if exactVal == null then "false" else fromInterval exactVal exactVal
        else if comparison.measure == "count" then
          fromInterval aggRecord.countBounds.min aggRecord.countBounds.max
        else if comparison.measure == "sum" then
          fromInterval aggRecord.sumBounds.min aggRecord.sumBounds.max
        else if comparison.measure == "min" then
          if aggRecord.minBounds == null then
            "undefined"
          else
            fromInterval aggRecord.minBounds.min aggRecord.minBounds.max
        else if aggRecord.maxBounds == null then
          "undefined"
        else
          fromInterval aggRecord.maxBounds.min aggRecord.maxBounds.max
      )
    );

  foldGroup =
    {
      model,
      withheldSet,
      byGroup,
      checkMemberAtom,
      comparison,
    }:
    g:
    let
      members = dedupTuples (byGroup.${g} or [ ]);
      _checkGroupAtoms = all (
        t:
        if checkMemberAtom t then
          true
        else
          throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON t.member}) references unknown atom '${t.atom}'"
      ) members;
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
      ) (builtins.seq _checkGroupAtoms members);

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
        minBounds =
          if status == "withheld" || defTrue == [ ] then
            null
          else
            {
              min = minOf (defTrue ++ uncertain);
              max = minOf defTrue;
            };
        maxBounds =
          if status == "withheld" || defTrue == [ ] then
            null
          else
            {
              min = maxOf defTrue;
              max = maxOf (defTrue ++ uncertain);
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
          "source"
          "groups"
          "tuples"
        ];
        optional = [
          "comparison"
        ];
        open = false;
      }
      (
        args:
        let
          inherit (args) source groups tuples;
          _sourceOk =
            if
              !(
                isAttrs source
                && isAttrs (source.program or null)
                && isList (source.program.atoms or null)
                && isAttrs (source.model or null)
                && isList (source.model.withheldAtoms or null)
                && isBool (source.model.complete or null)
              )
            then
              throw "gen-program.aggregate: `source` must be a `relationalProgram` result"
            else
              true;
          inherit (builtins.seq _sourceOk source) program model;
          comparison = args.comparison or null;
          _checkGroups =
            if !isList groups || !all isString groups then
              throw "gen-program.aggregate: `groups` must be a list of string group names"
            else
              true;
          groupSet = builtins.seq _checkGroups (prelude.genAttrs groups (_: true));
          _checkTuplesList =
            if !isList tuples then
              throw "gen-program.aggregate: `tuples` must be a list"
            else
              all (
                t:
                if !(isAttrs t && isString (t.group or null)) then
                  throw "gen-program.aggregate: each tuple must carry string `group`"
                else if !(groupSet ? ${t.group}) then
                  throw "gen-program.aggregate: tuple (${toJSON t.group}, ${toJSON (t.member or null)}) references undeclared group '${t.group}'"
                else
                  true
              ) tuples;
          programAtomSet = prelude.genAttrs program.atoms (_: true);
          meta = source._relationalMeta or null;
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
          checkMemberAtom =
            t:
            if t ? rel then
              if meta != null then isDeclaredRelTuple t.rel t.args else programAtomSet ? ${t.atom}
            else
              programAtomSet ? ${t.atom};

          withheldSet = prelude.genAttrs model.withheldAtoms (_: true);
          byGroup = groupBy (t: t.group) (builtins.seq _checkTuplesList tuples);
        in
        let
          groupResults = listToAttrs (
            map (g: {
              name = g;
              value = foldGroup {
                inherit
                  model
                  withheldSet
                  byGroup
                  checkMemberAtom
                  comparison
                  ;
              } g;
            }) groups
          );
        in
        {
          groups = groupResults;
          facts =
            domain:
            if comparison == null then
              throw "gen-program.aggregate: `.facts` requires a `comparison`"
            else
              let
                withheldGroups = filter (g: groupResults.${g}.decision == "withheld") groups;
              in
              if withheldGroups != [ ] then
                throw "gen-program.aggregate: cannot emit `.facts` while group(s) ${toJSON withheldGroups} have withheld decision"
              else
                {
                  signature = [ domain ];
                  tuples = map (g: [ g ]) (filter (g: groupResults.${g}.decision == "true") groups);
                  undefined = map (g: [ g ]) (filter (g: groupResults.${g}.decision == "undefined") groups);
                };
        }
      );
in
{
  inherit
    relationalProgram
    aggregate
    ;
}
