# THE SOLVED MODEL'S EDGES: a labelled declaration's head, when included, IS an edge of the graph.
#
# A declaration carrying a `label` asserts that its head denotes `{ from = relata[0]; to =
# relata[1]; label; }` — the record gen-scope's mint emits and the corpus's edge list carries. The
# endpoints are the RELATA, so every one has already passed the frozen-set check in `program`
# (ADR-0016 ruling 7, ADR-0033 clause 1): an endpoint missing from that set refuses. That the set is
# finished is the caller's duty, which the check cannot see. The label is the rule's own and never
# parsed out of the atom, which is caller text this library does not read.
#
# ── WHY THIS LIVES HERE AND NOT IN gen-scope ──
# gen-scope's model is over opaque atoms and its rules carry no relata: `rule` drops them before
# `mkRule`. The map from a verdict back to the declaration's relation is the declarations→program
# translation run backwards, and that translation is what this library owns (ADR-0008 §1).
#
# ── TWO FIELDS, BOTH PLAIN DATA ──
# · `candidates` — the edge of every labelled declaration, whatever it resolves to. A function of
#   the declarations ALONE: it never forces `model`. That is ADR-0008 §3's declared edge set,
#   complete at registration, and it is what a gate over the policy edges reads.
# · `reached` — the candidates whose head the model includes: ADR-0019's reached projection. An edge
#   that resolves off is absent, indistinguishable from one that never existed. `reached ⊆
#   candidates` by construction: it is a filter of the same keyed set.
# · `declined` — the labelled edges whose every head the model resolves FALSE: ADR-0019's FALSE set,
#   published beside the edges. `reached` and `declined` partition the labelled edges, so an edge one
#   head includes is never declined while another head of it is false; an edge is a property of the
#   membership, not of one rule. It is read off the same verdict map under the same refusals, so a U
#   head refuses it as it refuses `reached`: under ADR-0019 a refused condition is not off. A consumer
#   reads it to explain an absence, never to fold, count or order over it.
# Neither is a graph and neither is a resolver: the caller appends `reached` to its declared edges,
# one edge list, one graph (ADR-0012).
#
# ── A PROMOTED HEAD IS A NODE, AND ITS NODE IS THE MINT'S ──
# A declaration carrying `promote` asserts that its head, when included, denotes a reified relation:
# a node identified by the labelled tuple of its relata (ADR-0016 rulings 2-4). Two more fields:
# · `promotions` — one PROMOTION RECORD per promoted head, model-free like `candidates`. It is
#   gen-scope's emitter MINUS `pass`, `{ identifier = head; kind; relata; content = { }; site; }`,
#   and it carries NO identity: an identity is a hash over the relata's MINTED identities (ruling
#   4), which exist only inside a mint run, and this library holds identifiers. ⇒ A promotion
#   record is not a node. Only the mint makes one, so the caller hands `promoted` to `mintStrata`
#   beside its relata's emitters, at a pass of its own that is strictly later than theirs (ruling 7).
# · `promoted` — the promotion records whose head the model includes, under the same refusals and
#   off the same verdict map as `reached`. So the two REFUSE TOGETHER: an unsettled answer on any
#   edge or promoted head refuses both reads.
# `candidates` carries each promotion's incident edges, head -> relatum labelled by role, in label
# order, which is the mint's own edge rule: the declared edge set is complete at registration
# (ADR-0008 §3), and a promoted head adds edges when it is included. `reached` does NOT: the node
# and its incident edges come from one construction, the mint, and a second derivation of the
# edges here would double them in a caller that appended both.
#
# ★ AN EDGE IS A PROPERTY OF THE ATOM, NOT OF THE RULE. A head with several rules is an ordinary
# disjunction, so the labelled set is built KEYED BY HEAD: agreeing claims collapse to one edge and
# conflicting ones refuse by name — gen-scope's mint rule (identical collapses, conflicting refuses)
# applied as the construction, so a duplicate cannot form rather than being filtered out after. The
# conflict is decidable from the declarations, so it refuses in `candidates`, model-free.
#
# ★★ EVERY UNSETTLED ANSWER REFUSES, NAMING EVERY OFFENDING HEAD. An edge list carries no third
# value and no flag, so a set read off a model it cannot represent would collapse the answer:
#   · a head whose flag is `U` — ADR-0020's third value has no edge to be, and dropping it is the
#     silence that clause rules out;
#   · a relation still growing (`complete = false`) — the set asserts a negative for every absent
#     candidate, and the model withholds exactly those until the relation closes. Under
#     `complete = false` no flag is `T`, so this is one read of `model.complete`, not a scan;
#   · a labelled declaration that is not a rule of this model — the model was solved from other
#     declarations and would answer about the wrong program. Keyed by the same canonical-rule index
#     the `prior` omission guard reads.
# One membership's own answer stays available through `model.resolve` in every case. Each refusal
# names an edge head as an edge and a promoted head as a node.
#
# COST: linear in the labelled and promoted declarations — one keyed grouping by head per kind, one
# rule-index lookup per declaration and one `resolve` per head; `declined` adds one keyed set over
# the labelled heads, built only when it is read.
{
  prelude,
  declaration,
  ruleKey,
  checkModelRecord,
}:
let
  quoteAll = names: prelude.concatMapStringsSep ", " (n: "'${n}'") names;

  edgeOf = d: {
    from = builtins.elemAt d.relata 0;
    to = builtins.elemAt d.relata 1;
    inherit (d) label;
  };

  keepContext = import ./keep-string-context.nix;

  keepEdge =
    readFrom: readTo: readLabel: edge: others:
    if
      !(builtins.any (
        e:
        builtins.hasContext (readLabel e)
        || builtins.hasContext (readFrom e)
        || builtins.hasContext (readTo e)
      ) others)
    then
      edge
    else
      {
        from = keepContext readFrom edge.from others;
        to = keepContext readTo edge.to others;
        label = keepContext readLabel edge.label others;
      };

  # POSITIONAL: `ruleEdges model declarations`. The declarations are
  # what is read, so they are the subject and go last; the model they are read against is
  # configuration. Positional arity is structural, so the P1 record check retires.
  ruleEdges =
    model: declarations:
    let
      normalized = map declaration declarations;
      labelled = builtins.filter (d: d.label != null) normalized;
      promotedDecls = builtins.filter (d: d.promote != null) normalized;

      misArity = builtins.filter (d: builtins.length d.relata != 2) labelled;
      byHead = builtins.groupBy (d: d.head) labelled;
      conflicting = builtins.filter (
        h:
        let
          ds = byHead.${h};
          first = edgeOf (builtins.head ds);
        in
        builtins.any (d: edgeOf d != first) (builtins.tail ds)
      ) (builtins.attrNames byHead);

      agreedEdges = builtins.mapAttrs (
        _: ds:
        let
          first = edgeOf (builtins.head ds);
        in
        if builtins.length ds == 1 then
          first
        else
          keepEdge (d: builtins.elemAt d.relata 0) (d: builtins.elemAt d.relata 1) (d: d.label) first (
            builtins.tail ds
          )
      ) byHead;

      settledKeyed =
        if misArity != [ ] then
          throw "gen-program.ruleEdges: ${
            prelude.concatMapStringsSep ", " (
              d: "'${d.head}' (${toString (builtins.length d.relata)} relata)"
            ) misArity
          } carries a label, but an edge relates exactly two relata, from and to"
        else if conflicting != [ ] then
          throw "gen-program.ruleEdges: ${quoteAll conflicting} is labelled by declarations naming different edges; an edge is a property of the membership, so its declarations must agree on from, to and label"
        else
          agreedEdges;

      # The promotion records, keyed by head under the same construction: agreeing declarations of
      # one head collapse, disagreeing ones refuse, and a head that is labelled by one declaration
      # and promoted by another refuses, all model-free.
      recordOf = d: {
        identifier = d.head;
        kind = d.promote;
        inherit (d) relata;
        content = { };
        site = "gen-program.ruleEdges:${d.head}";
      };
      pByHead = builtins.groupBy (d: d.head) promotedDecls;
      pConflicting = builtins.filter (
        h:
        let
          ds = pByHead.${h};
          first = recordOf (builtins.head ds);
        in
        builtins.any (d: recordOf d != first) (builtins.tail ds)
      ) (builtins.attrNames pByHead);
      agreedPromotions = builtins.mapAttrs (
        _: ds:
        let
          first = recordOf (builtins.head ds);
          others = builtins.tail ds;
          contextual =
            d: builtins.hasContext d.promote || builtins.any builtins.hasContext (builtins.attrValues d.relata);
        in
        if builtins.length ds == 1 || !(builtins.any contextual others) then
          first
        else
          first
          // {
            kind = keepContext (d: d.promote) first.kind others;
            relata = builtins.mapAttrs (
              role: value: keepContext (d: d.relata.${role}) value others
            ) first.relata;
          }
      ) pByHead;
      bothWays = builtins.attrNames (builtins.intersectAttrs pByHead byHead);
      settledPromotions =
        if bothWays != [ ] then
          throw "gen-program.ruleEdges: ${quoteAll bothWays} is labelled by one declaration and promoted by another; an included head is an edge or a node, not both"
        else if pConflicting != [ ] then
          throw "gen-program.ruleEdges: ${quoteAll pConflicting} is promoted by declarations naming different nodes; a promotion is a property of the membership, so its declarations must agree on kind and relata"
        else
          agreedPromotions;

      promotions = builtins.attrValues settledPromotions;
      incidentEdges =
        p:
        map (l: {
          from = p.identifier;
          to = p.relata.${l};
          label = l;
        }) (builtins.attrNames p.relata);

      candidates = builtins.attrValues settledKeyed ++ builtins.concatMap incidentEdges promotions;

      # ONE verdict map over both keyed sets, so `reached` and `promoted` refuse together. Each
      # refusal names the edge heads as edges and the promoted heads as nodes.
      verdicts = builtins.mapAttrs (h: _: model.resolve h) (settledKeyed // settledPromotions);
      undefinedIn = keyed: builtins.filter (h: verdicts.${h}.flag == "U") (builtins.attrNames keyed);
      unsolvedIn =
        ds: prelude.unique (map (d: d.head) (builtins.filter (d: !(model.rules ? ${ruleKey d})) ds));
      clauses = parts: builtins.concatStringsSep "; " (builtins.filter (p: p != null) parts);
      unsolvedClause =
        heads: verb:
        if heads == [ ] then
          null
        else
          "${quoteAll heads} is ${verb} by a declaration that is not a rule of this model";
      undefinedClause =
        heads: what:
        if heads == [ ] then
          null
        else
          "${quoteAll heads} is UNDEFINED (U); ${what} has no third value, so the membership can be carried into the graph neither as ${what} nor as its absence, and is refused rather than collapsed";
      unsolved = [
        (unsolvedClause (unsolvedIn labelled) "labelled")
        (unsolvedClause (unsolvedIn promotedDecls) "promoted")
      ];
      undefined = [
        (undefinedClause (undefinedIn settledKeyed) "an edge")
        (undefinedClause (undefinedIn settledPromotions) "a node")
      ];
      growingSet =
        if promotedDecls == [ ] then
          "an edge set"
        else if labelled == [ ] then
          "a node set"
        else
          "an edge or node set";
      growingRead =
        if promotedDecls == [ ] then
          "`reached` and `declined`"
        else if labelled == [ ] then
          "`promoted`"
        else
          "`reached`, `declined` and `promoted`";

      # The model is checked where it is READ, not before: with nothing labelled or promoted the
      # reads never touch it, and a degenerate subject that carries no model of its own
      # (gen-inspect's, gen-demo's C25) is a legitimate caller of that read-free path.
      included =
        if labelled == [ ] && promotedDecls == [ ] then
          verdicts
        else
          builtins.seq (checkModelRecord "gen-program.ruleEdges" model) (
            if clauses unsolved != "" then
              throw "gen-program.ruleEdges: ${clauses unsolved}; the model was solved from other declarations, so it cannot answer for these"
            else if !model.complete then
              throw "gen-program.ruleEdges: the relation is still growing (complete = false), so ${growingSet} read from it would assert a negative for every absent candidate that a later pass may still falsify; read ${growingRead} from the pass that closes the relation, or one membership's answer through the model's `resolve`"
            else if clauses undefined != "" then
              throw "gen-program.ruleEdges: ${clauses undefined}. Read its answer through the model's `resolve` and handle 'U'"
            else
              verdicts
          );
      reached = builtins.attrValues (prelude.filterAttrs (h: _: included.${h}.included) settledKeyed);
      # The serialized edge is an index key. The dependency context belongs to the returned value.
      edgeName = e: builtins.unsafeDiscardStringContext (builtins.toJSON e);
      reachedEdges = builtins.listToAttrs (map (e: prelude.nameValuePair (edgeName e) null) reached);
      declined = builtins.attrValues (
        builtins.mapAttrs
          (
            _: es:
            let
              first = builtins.head es;
            in
            if builtins.length es == 1 then
              first
            else
              keepEdge (e: e.from) (e: e.to) (e: e.label) first (builtins.tail es)
          )
          (
            builtins.groupBy edgeName (
              builtins.filter (e: !(reachedEdges ? ${edgeName e})) (
                builtins.attrValues (prelude.filterAttrs (h: _: !included.${h}.included) settledKeyed)
              )
            )
          )
      );
      promoted = builtins.attrValues (
        prelude.filterAttrs (h: _: included.${h}.included) settledPromotions
      );
    in
    {
      inherit
        candidates
        reached
        declined
        promotions
        promoted
        ;
    };
in
{
  inherit ruleEdges;
}
