# gen-program

The consumer that turns a framework's declarations into a **logic program**, drives gen-scope's
well-founded engine over it, and carries the third value out under its own name.

gen-scope ships the semantics — `program`, `least-model`, `well-founded`, `engine`, `stratify` —
all exported, all tested, and, measured before this library existed, **called by nothing**. This
library is that consumer. It implements no semantics of its own.

```nix
genProgram = import gen-program/lib {
  prelude = gen-prelude.lib;
  scope = gen-scope.lib;
  algebra = gen-algebra.lib;
  identity = gen-identity.lib;
};

# `program frozen declarations`: the frozen set (what strictly earlier passes settled), then the
# declarations it is read against.
program = genProgram.program [ ] [
  { head = "guard:B"; relata = [ ]; }
  { head = "member:X"; pos = [ "guard:B" ]; relata = [ ]; }
  { head = "guard:A"; pos = [ "member:X" ]; neg = [ "excluded:X" ]; relata = [ ]; }
];

model = genProgram.model {
  inherit program;
  interpretation = [ ];   # verdicts the caller asserts; required, so an empty one is said
  prior = null;           # the previous pass's record; required, so the first pass says so
  complete = true;
};

model.resolve "member:X"    # => { flag = "T"; included = true; }
model.adjudication.outcome  # => "admitted"
```

## Why it exists

**A ruled, built, tested semantics was called by nothing.** The substrate settles the meaning of a
policy stratum — well-founded semantics (Van Gelder, Ross & Schlipf 1991) under a confluence
commitment; gen-scope computes it; nothing turned a declaration into a program. That gap
had a second cost beyond the obvious one: **the confluence commitment's recorded exit is armed by
benchmark acceptance failure**, and with nothing reaching the solve the benchmark never ran, so
the exit could never fire. A consumer makes the confluence commitment testable rather than merely stated.

**One construction, not one per framework.** With each framework building its own
declarations→program step, the confluence guarantee would hold only for the programs each framework
happened to construct correctly.

**The workload is measured, not anticipated.** den v1 at `ecaefcb` composes a negation over the
**in-flight** include set and runs two named fixpoint loops, capping at `maxPolicyIterations = 10`
and failing at the bound. The report states the standard in v1's own terms: it *"does not
establish convergence statically — it **bounds** it and fails at the bound."* A budget standing in
for a convergence condition is the defect. Well-founded semantics gives that shape a meaning; this
library computes it.

## What it does

### The translation

`head` is the fact a declaration asserts; `pos` is its enabling membership plus the positive
literals of its guard; `neg` is its negated literals. A declaration with neither body is a **fact**
— gen-scope's `mkRule`'s own base case.

An **atom is one fact** — one ⟨scope, member⟩ membership, one promotion — never a relation symbol.
That granularity is deliberate, and it is what lets one contested pair be contested while
its neighbours in the same relation settle. A translation that atomised per relation would contest
a whole relation on one contested pair.

**Atom names are the caller's.** A library may not encode topology or kind relationships into the
names it mints, and a topology-free program datatype removes only one channel for that: an atom
scheme keyed `host:…→user:…` encodes the forbidden relationship just as effectively, and the
datatype cannot tell. So this library mints no atom name from a scheme of its own. The only names
it introduces are the reserved partners below, which name no kind and no relationship.

### The pass boundary

`engine.solve interpretation program` takes the program last, and verdicts reach it as the
**interpretation** — a list of `{ atom, verdict }`, travelling as themselves. In `model` that list
is the caller's own and nothing else: the general **assertion** channel, an input of the pass that
states it. It carries no default (a defaulted empty list is the silent collapse it exists to
prevent, so a caller asserting nothing supplies `[ ]` and says so), and **an assertion does not
persist**: a later pass holds it only if it restates it. No verdict of a prior pass is ever carried
into this list (below).

The three values are three different kinds of thing, and gen-scope's engine is where that is
stated. **TRUE** is an external fact and seeds both of the engine's operators. **FALSE** is inert —
`verdict` is already total, so a FALSE carry asks for the answer the model gives anyway, and the
only way to make it operative would be to let it suppress a derivation this pass justifies, which
is pinning. **UNDEFINED** is a *suspension of falsity*: a carried-undefined atom is one whose
support lies outside this program, and it enters by being exempt from the greatest unfounded set.

```nix
model = genProgram.model {
  prior = null;
  program = genProgram.program frozen declarations;
  interpretation = [ { atom = "member:X"; verdict = "undefined"; } ];
  complete = false;
};
```

#### What this replaced, and why the deletion is the point

The boundary used to be a **two-rule gadget** per contested atom — `x :- not x′` and `x′ :- not x`,
a negative cycle whose well-founded verdict is UNDEFINED. It reproduced the third value per atom,
and it was measured **wrong in the direction that matters**: the partner rule makes a carried atom
freely supported in every candidate containing it, so a program with **no stable model acquired
one** at the boundary. On a recurring declaration set the coherence adjudication flipped
REFUSED → ADMITTED at the first pass and never returned.

Three constructions died with it, and each was a place content could vanish:

- the **fresh atoms**, which entered the Herbrand base and every verdict list;
- the **subtraction** that hid them again — itself a place content could vanish, which is why it
  needed a leak control rather than trust;
- the **reserved namespace** that made the collision impossible rather than improbable.

⇒ **The vanishing surface is not fixed; it has no expression.** By construction, not repair.

★ **And the unenforced contract died with it.** `carried` was documented as *the atoms whose
verdict was UNDEFINED* and nothing checked it — carrying a settled atom injected undefinedness
silently. It could not be checked, because the prior pass's model was not an argument to the
construction. Under the parameter **it is the argument**: an interpretation carries each atom's
verdict with it, so asserting undefinedness of an atom that did not have it has no expression
either. No check was added, because there is nothing left to check.

★★ **The agnosticism discharge is stronger than the prefix ever made it.** The whole exposure was a
library minting atom names of its own. With the minter gone, every atom in an
authored position is a string the caller wrote — not "the library's own names are fenced off" but
**the library has none**.

#### The claim, and its oracle

The design is stated in two vocabularies — the unfounded-set account and the alternating-fixpoint
account — and VG93's **Theorem 7.8** makes their un-interpreted forms an *identity*, with no slack.
But with a non-empty undefined carry the engine's two seeded operators belong to two **different**
augmented programs, while the alternating transformation composes one program's operator with
itself. **So the construction is `A_Q` for no `Q`, Theorem 7.8 does not reach it, and the
interpreted analogue is claimed and not proved.**

`ci/tests/identity.nix` is what stands in for the proof: a test-only reference implementation of
the unfounded-set account, run beside the shipped construction and asserted **identical atom by
atom**. Its control is a measured disagreement — removing the exemption makes a positive reader of
a carried atom read FALSE where the shipped construction says UNDEFINED, which is the exact defect
that rejected the spec's first revision. **If that suite ever fails, the claim is refuted; that is
a finding, not a bug.**

### The coherence criterion

**Stable-model existence** (Gelfond & Lifschitz 1988) is the refusal oracle. gen-scope states in
its own README that the oracle *"is NOT built here"*. It is built here, and it runs under a derived budget.

**The normal path is polynomial.** The well-founded computation is the sole value path and runs on
every program. The search below decides admissibility only.

| the model                  | what happens                                                                                                                        |
| -------------------------- | ----------------------------------------------------------------------------------------------------------------------------------- |
| **total**                  | short-circuits — it **is** the unique stable model (VGRS 1991, **Corollary 5.6**), so existence is certified free by the value path |
| **partial**, within budget | searches the candidate space **Corollary 5.7** bounds, exhaustively                                                                 |
| **partial**, past budget   | `not-evaluated` — a named outcome stating an *absence* of adjudication, never an admission                                          |

The search space is not a heuristic. Corollary 5.7 — *"The well-founded partial model of P is a
subset of every stable model of P"* — with Definition 2.4's partial interpretation being *"a
consistent **set of literals**"* constrains **both signs**: every stable model contains every
well-founded true atom and excludes every well-founded false one, bounding every stable model to
`trueAtoms ∪ S` for `S ⊆ undefinedAtoms`. Because `reduct` reads a candidate only at atoms
occurring in some rule's `neg`, every remaining atom's membership follows from `leastModel` of that
reduct, so the search walks only the **`2^g`** assignments to the `g` **negated contested** atoms
and stays exhaustive over every stable model — which is what licenses the `refused` outcome. It is
a decision, not a sample.

Stability is tested with gen-scope's own `reduct` and `leastModel`. Nothing here re-implements a
reduct or a fixpoint.

### The resolved relation

The semantics gives the atom a named third value; den's include surface has two. The fork over what
an undefined gate means there was **settled**: the relation acquires a third value every consumer
handles, in van Antwerpen et al. 2016 §4.1–4.2's published `T` / `P` / `U` shape with vA2018
§4.3's delayed queries.

There is no shape of the result record from which a consumer can take a bare boolean:

| flag | when                                                                                                                                            | `included`                                                                                     |
| ---- | ----------------------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------- |
| `T`  | the relation is closed, the atom has a two-valued verdict                                                                                       | answers both ways                                                                              |
| `P`  | the relation is still growing, the atom **is** derived and its whole support is negation-free                                                   | answers `true` — the positive fragment is monotone, so no later pass retracts it               |
| `P`  | the relation is still growing, the atom **is** derived but its support rests on `not` at any depth, or on an atom only `interpretation` asserts | **refuses by name** — a later pass may derive what the `not` reads; an assertion is not a rule |
| `P`  | the relation is still growing, the atom is **not** derived                                                                                      | **refuses by name** — a later pass may derive it                                               |
| `U`  | the atom has no two-valued verdict                                                                                                              | **refuses by name** — the semantics' third value                                               |

The three withheld answers are **fields that throw**, never absent fields and never `null`. Every
`if r.included` in the world reads `null` as false, which is the silent collapse the ruling ended.
On a growing relation `verdict` refuses a withheld atom by the same name, and the atom is enumerated
in `withheldAtoms` rather than `trueAtoms` or `falseAtoms`, so no reader of the record serves it.

**At `complete = false`, an asserted atom withholds too.** "Negation-free" is gen-scope's least
model over the program's negation-free RULES, and an assertion is not a rule: with `x` asserted
`true` and `y :- x`, both `x` and `y` read `P` and refuse while the relation grows, and both answer
`T`, in, once it closes. That is conservative — latency, never an unsound answer — and
`ci/tests/withhold.nix` pins it.

**The passes are the caller's to drive** — this library owns no driver — **and each pass takes
the previous one's record as `prior`:**

```nix
pass1 = genProgram.model { program = p1; interpretation = [ ]; complete = false; prior = null; };
pass2 = genProgram.model { program = p2; interpretation = [ ]; complete = true; prior = pass1; };
```

**No verdict crosses a pass.** Each pass solves its own cumulative program from scratch, at its own
`complete`, under its own `interpretation`, so the final pass's answers are the final graph's
answers whatever the pass boundaries were, provided contexts only gain coordinates and a supplied
value does not change: the semantics never mentions arrival. A carried `undefined` used to pin an atom a
later rule settled — a negation cycle broken by a later fact stayed `U` — and the protocol no longer
derives any carry. A caller can still rebuild that pin by hand, by forwarding a prior pass's
verdicts as its own `interpretation`: that is this pass's assertion, answered as asserted, and it is
not the protocol. `prior` is the **omission guard** and nothing else:
`p2` must contain **every** rule of `pass1.rules` — a prior pass's verdicts are not rules, so a
delta-only program re-derives nothing earlier passes settled — or `model` refuses by name,
catchably. If a rule came from `instanceDeclarations` with a `suppliedFact` namer and the context only gained coordinates, resubmit it
too: what it read as absent is in the rule. If it came from any other firing that this pass's context
no longer produces, do not resubmit it: solve with `prior = null`; that starts a new first pass, so
answers read from the earlier records no longer hold. A body is a set of literals, so a resubmission may reorder a body or repeat a literal.
`pass1.rules` is an index keyed by each rule's canonical JSON rendering (bodies sorted and
deduplicated), so the check is a lookup per rule rather than a scan. `prior` is required: a first or single pass states `prior = null`.
What remains the caller's is `complete = true`, set only once it knows, by its own external
knowledge, that no further declarations can arrive; an unchanged answer set between two passes is
consistent with that and does not entail it.

★ **The letters are kept rather than spelled, and that is a transplant guard.** This library cites
two primaries that both use *total* and *partial* for **different things**: VGRS Definition 2.6
makes a *model* total when it is two-valued over the Herbrand base, while van Antwerpen's `T` is
about whether an answer **set** is complete. A field named `total` would read as one and mean the
other.

### The frozen set must be finished

`program frozen declarations` checks one thing about relata: each is **in** the set you give it.
That the set is **finished** — settled by passes strictly before this one — is your duty. The library
cannot check it, because an honest later pass whose policy recurs passes exactly the same arguments
as a pass that lists its own new nodes.

The right way is one pass after the other, where the next pass gets the result of the settled one:

```nix
hosts = [ "host:a" "host:b" ];
mint = { head = "user:x"; relata = { on = "host:a"; }; pos = [ "hired:x" ]; promote = "user"; };
audit = { head = "edge:x-b"; relata = [ "user:x" "host:b" ]; label = "logs"; };

pass1 = genProgram.model {
  program = genProgram.program hosts [ mint { head = "hired:x"; relata = [ ]; } ];
  interpretation = [ ];
  complete = false;
  prior = null;
};

# the next pass's set: the earlier one, plus the nodes pass 1 settled as present
settled = hosts ++ builtins.filter (n: (pass1.resolve n).included) [ "user:x" ];

decls = [ mint { head = "hired:x"; relata = [ ]; } audit ];
pass2 = genProgram.model {
  program = genProgram.program settled decls;
  interpretation = [ ];
  complete = true;
  prior = pass1;
};

settled                                  # => [ "host:a" "host:b" "user:x" ]
(genProgram.ruleEdges pass2 decls).reached
# => [ { from = "user:x"; label = "logs"; to = "host:b"; } ]
```

Do not build the set from the declarations of the pass you are running. The pass would then relate
nodes it is still deciding, a policy consuming its own output, and nothing refuses it: drop the
`hired:x` fact, put `"user:x"` in the set by hand, and `reached` still holds the edge from `user:x`
while `promoted` says there is no such node. With the set built from earlier passes only, `audit` is
refused by name until one of them has settled `user:x`.

### The solved model's edges

A declaration may carry a **`label`**. It then asserts that its head, when included, **is** the
edge `{ from = relata[0]; to = relata[1]; label; }` — the label is the rule's own, never parsed out
of the atom, and the endpoints are relata that already passed the frozen-set check.
`ruleEdges model declarations` returns three plain edge lists (and two promotion lists, below):

- **`candidates`** — every labelled edge, whatever it resolves to. A function of the declarations
  alone: it never forces `model`, so a gate over the declared edges reads it at registration.
- **`reached`** — the candidates whose head the model includes. An edge that resolves off is
  absent. The caller appends it to its declared edges: one edge list, one graph.
- **`declined`** — the candidates whose every head the model resolves false: the false set, published
  beside the edges. `reached` and `declined` partition the labelled edges. It explains an absence;
  it is never folded, counted or ordered over.

An edge is a property of the membership, so the set is keyed by head: agreeing declarations of one
head collapse and conflicting ones refuse. An edge list has no third value and no flag, so
`reached` and `declined` refuse by name on a `U` head, on a relation still growing (`complete = false`: its
absences are the negatives that relation withholds), and on a model solved from other
declarations. One membership's answer stays readable through `resolve`.

A declaration may instead carry **`promote`**, a relation kind. Its head, when included, then
denotes a **node**: a reified relation over its relata, so its `relata` are a labelled
tuple, an attrset label → identifier. Edge or node is declared on the rule, never read off the
relata count, and a declaration carrying both `label` and `promote` is refused. Two more fields:

- **`promotions`** — one **promotion record** per promoted head, model-free:
  `{ identifier = head; kind; relata; content = { }; site; }`, gen-scope's emitter without `pass`.
- **`promoted`** — the promotion records whose head the model includes. It reads the same verdicts
  as `reached` under the same refusals, so the two refuse together, and a refusal names a promoted
  head as a node.

★ **A promotion record is not a node.** It carries no identity, because the identity is a hash over
the relata's minted identities and only the mint holds those. Only the mint makes the node: the
caller hands `promoted` to gen-scope's `mintStrata` beside its relata's emitters, at a pass strictly
later than theirs —
`mintStrata kinds (relataEmitters ++ map (p: p // { pass = N; }) r.promoted)`. `candidates` carries
each promotion's incident edges (head → relatum, labelled by role); `reached` does not, because the
mint publishes the node and its edges together.

### The policy-body algebra

The authoring surface for policy bodies, and the interpreter that resolves one. A normal-form
policy body is a list of clauses: a single skeleton (`emit`), an iteration over a computed list
(`forEach { over, emit }`, the item joining the scope; `over` is a keyed attrset or a list), or a **door clause** whose body is a
reference to a closure the framework registered. Four slots are registration data — the
constructor (closed enum `member` · `deliver` · `edge` · `suppress` · `realize`, published as
`ctorNames`), the emitted kind, the payload attrset's **spine**, and the suppress target — and the
firing context is **unreachable from them by construction**. Every other slot — guards, `over`,
payload values, free targets — is a **term** of gen-algebra's first-order term algebra: data the
walk can read, never a function. A body names the coordinates it may read (`declared`), and each
clause is checked at construction: a body reads a coordinate only where its condition guarantees it
is present.

`deriveCodomain` reads `{ emits; binds; suppresses }` off the structure with no context parameter,
so the recovered-empty-head failure class (fire a value-conditional body at a sentinel, read back
the empty codomain) has no expression: **a term is read, not fired**. A malformed body is refused
at construction as a **tagged value** naming the violated slot, the author as the blamed party,
and the remedy. `groundInstances` resolves an admitted body at a context and returns the fired
declarations as data; a door clause resolves through the door the framework passes in, which is
the only place a closure is applied. Context keys are an open world: `groundInstances` does not
inspect them, so an option placed in the context map (`{ thimble = "x"; sources = { … }; }`) is
read as a coordinate named `sources`, never as the option, which is ignored, by design. Options go
in the first argument: `groundInstances { sources = { … }; } context body`. Each rule and each
firing carries an identity minted through gen-identity,
the firing's over the sources of what it read, never the values.

The per-firing codomain check is published as `codomainBreaches contract declarations`, so the
gen-rules door validates a closure's output against the same row table at **every firing**; a
breach is named by field and delta. `admit` is the registration door: hand-rolled records fail the
same walk the formers run, and a bare lambda is refused with the signpost to the gen-rules door.
`admit` and `deriveCodomain` refuse any record that
is not the normal form `policy-body/skeleton-malformed`. A module-system wrapper (`mkIf`,
`mkForce`, `mkMerge`, …) where a skeleton, a clause or a body is read is refused
`policy-body/wrapped`, naming the wrapper: a body is data, and nothing in it merges.

A refusal's `message` is a string on every code. A refusal the term algebra returns keeps its code
as `policy-body/<code>` and its witness as the algebra wrote it; where that witness carries no
string message, the record states one. A literal whose value throws when read
(`lit (throw …)`) is refused `policy-body/lit-payload-throws`, naming the literal path: Nix keeps
only that the value failed, not why, so the value itself must be corrected.

A declaration can also write its body as a condition term: `declaration { when = all [ (has "a") (not (has "b")) ]; } relata head` is `pos = [ "a" ]; neg = [ "b" ];`, solved by the same
well-founded engine.

### Fired bodies as declarations

`instanceDeclarations { fact; abnormal; suppliedFact ?; supplies ?; prior ?; } applications` joins the two algebras. Each application
`{ body; context; at; when; sources ? { }; door ? null; }` is fired through `groundInstances`, and
each fired record becomes a declaration `program` takes, so suppression among fired policies is
solved by the same well-founded engine as any other program. The caller names every atom:
`fact` names the fact of a `member`, `deliver`, `edge` or `realize` firing, and `abnormal { policy; at; }` names the abnormality that defeats `policy`'s firings at `at`. The bridge writes
only the rule body, McCarthy's pair: every conclusion holds under its application's `when` and
`not` its own policy's abnormality, and a fired `suppress` concludes its target's abnormality under
the same defeat, so a suppression can itself be suppressed. A chain resolves, an even cycle is
undefined and admitted, a self-suppression is undefined and refused, each named rather than
guessed. Only fired suppression defeats: a suppress clause whose condition is false at the context
suppresses nothing, whatever the declared codomain says.

**A firing can rest on an absence**, and a later pass can supply what was absent. `suppliedFact { name; at; }`
names the fact that the coordinate `name` is supplied at `at`. The bridge then adds `not` that fact to
the rule of every firing that read `name` and did not find it, and states the fact for every
coordinate a context supplies. So a later pass that supplies `name` withdraws the earlier conclusion,
with the earlier declarations resubmitted as they were.

A firing rests on an absence only where an arrival could change it. `any [ (has "x") (has "y") ]` with
`x` supplied does not, and neither does `any [ (not (has "y")) (has "x") ]`: `x` alone decides it. In an
`any` that holds, the first true item counts, unless some item built from `has`, `not`, `all` and `any`
holds whatever arrives; an `all` that fails is read the same way. Of an `ifThenElse` the condition and
the branch taken count, of a `default` the fallback where it was used. An `eq` standing after the item
that decides is never looked at, because that would read a value the firing did not; and two items that
only together cover every case, as in `any [ (has "y") (not (has "y")) ]`, still count as resting.

**Without `suppliedFact`, a firing that rests on an absence is good for one pass.** That pass answers
over its own context. When the declaration reaches a further pass, one whose `prior` already holds
it, `model` refuses it by name, unless the pass also states the same rule through a declaration that
rests on nothing. The declaration carries
this as `__unnamedAbsence`. Hand declarations on as `instanceDeclarations` returned them: one rebuilt
from its `head`, `relata` and `when` loses the mark, and a stale conclusion is then not refused. The
same holds for earlier declarations solved with `prior = null`, which states that no pass came before.
A `fact` head built from `v.firing` needs the namer as well, even where the condition only asks for
presence: a firing's identity records which coordinates were absent, so it changes when one arrives
and the earlier fact stays beside the new one. Stating a source for the absent coordinate from the
first pass on also keeps the identity.

With `suppliedFact`, four duties stay the caller's, and none is checked: the same namer is passed at
every pass, since a pass without it states no arrival and an earlier conclusion then stays; when the context at `at` grows,
every application at that `at` is applied again in the pass, since an earlier firing that read the
coordinate as absent is withdrawn and only a new firing can restate its conclusion; a supplied
coordinate keeps its value; and coordinate heads are kept apart from every other atom, by a prefix for example, since a clash is seen
only with something that fired in the same pass.

**A name in a context is a fact**, for terms and closures alike. If you assert it without a condition, it is
true, and the library does not doubt it. If a firing gave it and something can suppress that firing, it is
derived: it holds only while its giver does, and you must carry that condition along. The library cannot
infer a source you left out, because both kinds look the same in a context. So do not put a derived name
into a second context. Ask in one pass:

- Apply each body that does not take the name at one place.
- Apply each body that takes it at two places: one whose context has the name, with `when = has` the
  giver's head, and one whose context lacks it, with `when = not (has …)` of that head. List the name in
  `declared`: under `null`, a body that requires it is refused where it is lacking.
- Give one head to all firings that give one value, and let `abnormal` name a policy alike at all these
  places.
- Unequal values have a head and a place each. A body that takes several such names has a place for each
  combination of them, and none for a name it does not take. A place lacks a name under `not` of every
  head that gives it.

The model then decides, and says undefined where the program does not.

Where bodies at one place give names to each other, `supplies` below does all of this for you.

When repeated firings collapse, equal member kinds and string targets of `edge`, `suppress` and
`realize` keep every source's store dependencies. The first firing supplies `deliver` and `member`
payloads and strings inside a set target. If your namer builds an attribute name from a kind or
target, Nix refuses the resulting contextual string, so use `builtins.unsafeDiscardStringContext`
on the name alone in the namer.

**A closure behind a door rests on what its header names.** Nobody sees into a closure, so its
registration identifier (`refId`'s `reads`) says what it read. Every name of its header that the context
lacked, `x` in `{ desk, x ? null, ... }:`, counts as rested on, whatever the body did with it, and so does
what an outer closure lacked, for a closure in the list it returned. Every name it was given needs a
source, or the firing is refused as unmintable. A closure with no such names, `args:` or `{ ... }:`, was
handed its whole context and rests on every name that context lacked. Nothing can list those, so its
declaration is good for one pass, with `suppliedFact` as well: at a further pass `model` refuses it by
name. Apply such a closure once, in the last pass, or name what it reads. The same holds where the
identifier is not `refId`'s encoding and so does not say.

A closure's declaration is identified by the closure's clause, the source or the absence of every name it
read, and its place in the list the closure returned. Two equal declarations in one list are two firings.
A list that changes with a name the closure reads gives other identities, because the name's source is in
each, and a name the context lacks counts as absent there even where a source is stated for it. Reordering
the list renames its firings and decides nothing. A declaration that the door marked with a `__mint` of
its own keeps that identity, and rests on the header all the same: marked or not, what `{ ... }:` returned
is refused at a further pass, even if its body read nothing.

```nix
r = instanceDeclarations {
  fact = v: { head = "${v.ctor}:${v.policy}@${v.at}"; relata = [ ]; };
  abnormal = { policy, at }: { head = "ab:${policy}@${at}"; relata = [ ]; };
  suppliedFact = { name, at }: { head = "supplied:${name}@${at}"; relata = [ ]; };
} [
  { body = pleat; context = ctx; at = "bolt:a"; when = has "bolt:a"; sources.spool = "spool:a"; }
  { body = hem;   context = ctx; at = "bolt:a"; when = has "bolt:a"; sources.spool = "spool:a"; }
];
# r.declarations : what `program` takes, the supplied coordinates included; r.firings : firing identity -> the fired record and its head
```

A firing's identity is minted over the interpreter's firing identity, the policy and `at`; a
fact's identity is the caller's head, and two firings naming one head are two supports of one
fact. The order of applications and clauses is in no identity. A `forEach` over a keyed attrset identifies each item by
its name; over a list, a firing carries its item's index as provenance only, so it moves with the
order of `over`, and a list iteration that emits `deliver` is refused by name. What the bridge does not construct is a
delivered occurrence: a `deliver` firing lowers to whether it holds, never to where its content
arrives.

#### Bodies that give names to each other: `supplies`

Some bodies give a name that others at the same place take, and any of them can be suppressed. Name the
member kinds that give names, and call until the result is `settled`:

```nix
names = {
  fact = v: { head = if v.ctor == "member" then "gives:${v.firing}" else "says:${v.payload.said}@${v.at}"; relata = [ ]; };
  abnormal = { policy, at }: { head = "ab:${policy}@${at}"; relata = [ ]; };
  supplies = [ "context" ];
};
call = prior: genProgram.instanceDeclarations (names // { inherit prior; });

done = genScope.ascend {
  members = [ "r" ];
  bottomOf = _: call null applications;
  advance = v: { r = call v.r [ ]; };
  settledBy = _: _: r: r.settled;
  bound = builtins.genList (i: i) 50;     # how long you wait; it says nothing about the program
};
model = genProgram.model {
  program = genProgram.program [ ] done.values.r.declarations;
  interpretation = [ ];
  complete = true;
  prior = null;
};
```

Put no given name into a context yourself. A fired `member` of a kind in `supplies` gives its payload's names
to every body applied at the same `at`. Each body is then fired once for each **view**: one choice, for each
name it reads, among the values given there and the base, which is what its own context holds, or else that the
name is absent. The rule of a view says when its choice is right: somebody else who gives this value holds, or
nobody who gives the name does. So a value given at the place goes before one the context brought, a default
never stands beside a given value, and a body never takes a value that only it gives. A name that a function
inside a body takes counts as read by the body.

- `settled` says that the call fired nothing new. Until then `declarations` refuses by name.
- `supplied.<at>.<name>` lists the values of a name, `{ id; value; givers; }`, and `firings` what was fired.
  Both say what may hold. What holds is the model's to say, for each giver's `head`.
- `prior` is the result of the call before. `applications` are only those it does not hold.
- A name can have several values that hold. A body that takes it is then fired for each, and all are told.

A body with *n* names is fired once for each combination: 2ⁿ times where each name has one value, 3ⁿ with
two. Any of these firings may suppress a giver, so none can be left out. A combination has one rule, however
many bodies give a value.

So a body meets every value that is given at its place, also one whose giver turns out to be suppressed. It must
cope with each, as must a `fact` that reads the payload: an error there ends the call, although that view would
not have held. A value that nobody reads is not opened.

**What `fact` must say.** The head of a giver stands for "this firing gives its names here". Use `v.firing` in
it. One head for several firings is right only if they give the same entry of `supplied`, at one place, and
none of their bodies reads the name. Any other shared head is refused: it would call a name given where only
another name, another value, another place or nothing at all is given, or tell a body of its own value. A
firing that gives two names has one head for both: give each such name by a member of its own if one can hold
without the other.

Heads that begin with `gen-program:` are refused, because the bridge names atoms of its own so: one that says
"some giver of this value holds" where there are several, and the like. They stand among the declarations
and in the model's `trueAtoms`. Do not read them: neither their names nor their number is promised. `firings`
and `supplied` do not have them.

**One value or two.** Two givers open one view only where something shows that they give one value: a body of
terms hands a name on as it read it; both values carry an identity of Gen, a minted one or a construction of
`mkIntensional`; both have the same content; or `==` holds them equal and the later giver cannot hold without
the earlier one. The second and third exclude a bare float, a string with context or a derivation. A finite float in
a registered function's arguments is compared by its checked numeric representation, also when that
function is in a set or list. Integer and float arguments stay distinct, as do the signs of zero. The second does not count either where something
was written over a minted value since. Where `==` holds two values equal and nothing more is known (two
derivations with one `outPath`), a reader is told the first whose giver holds. An integer of 2^53 or beyond
and a float are never taken for equal here, because `==` rounds the integer. No function is ever called to
compare it. Where a value was written is not part of it. So `builtins.unsafeGetAttrPos` on a given value may
answer for another giver of an equal one.

A construction of `mkIntensional` is known by its registry's member names and `revision`, its constructor and
its arguments, also inside a set or a list. So change `revision` when a builder, or what it captures, changes:
under one revision two such functions are one value, and a reader can be told that of a giver that does not
hold.

**Overwritten and opaque values.** If a registered function was changed with `//`, or a value contains an
opaque function that prevents comparing it by its declared subject, peers of the same shape may have to
be compared one by one. To use the registered comparison for a changed function, register the new
builder and give it a new revision. To preserve the sharing of a value containing opaque content, bind
the whole value once and hand it on whole. A reader that compares two separately built registrations by boxed
`==` now sees one representative for identical finite float arguments, just as for integer arguments.
Nonfinite arguments and typed arguments that exceed the digest's size or depth budget keep
pairwise comparison. A float beside a list of 4,000 integers, or inside 170 nested sets, can reach
that limit. An overwritten construction that presents an integer
subject in place of a captured float still follows the existing integer rule.
When a minted value itself holds a registration, the float case can keep separate
representatives where the corresponding integer case shares one.

A value without a digest is compared only down to 256 levels and 4096 positions. One that reaches past that,
as an entity does whose member points back to it, is a value of its own for each closure that gives it: two
such bodies have their readers fired twice, and handed round in a circle it does not settle. Give it from one
body, or hand it on by terms.

Three limits, each with its way out:

- **A bare function handed round in a circle does not settle.** Gen cannot see that a closure returned the
  function it was given, so each round gives a new one, and `declarations` refuses. Build the function with
  `mkIntensional`, write the bodies that hand it on as terms, or put it into an attribute set and hand on that
  set whole. A set taken apart and written anew round the same function settles on Lix and is refused on Nix
  and Determinate, so do not rely on it.
- **A body that takes its whole context (`args:`) is not split into views.** Apply it last, with the names of
  the finished place as its context, and state for each given name the `id` of its entry in `supplied` as its
  source. Without it such a body is refused where the values do not show which one it was handed. If it gives
  a name or suppresses a giver itself, what hangs on that is undefined. A function *inside* a body that takes
  its whole context is refused: name what it reads.
- **Values that never stop changing never settle.** `y = x + 1` beside `x = y + 1` has no end, and a long finite
  chain looks the same from inside. The refusal says that the calls did not settle and which bodies still fire,
  not that the program has no answer. Call more often, or break the circle.

#### Bodies that were not applied yet: `pending`

A body is opaque: what it says is known only once it was applied. Some bodies must not be applied before it is clear
that they stand, and some throw. Until then they are neither silent nor heard. Say who they are, and nothing is
answered too early:

```nix
names = {
  # fact, abnormal and supplies, as above
  pending = {
    fact = { policy, at }: { head = "may:${policy}@${at}"; relata = [ ]; };
    bodies = [ { policy = "beta"; at = "desk"; when = has "listed:beta"; } ];   # listed, not applied
    unknown = view: view ? payload.lost;          # the firing by which your door says "it threw"
    effects = { policy, at, state }: {            # what it may still do; left out, or null, is anything
      binds = [ "colour" ];                       # or { except = [ "user" ]; }
      suppresses = [ ];                           # or { except = [ "beta" ]; }
      concludes = null;                           # the atoms it may conclude
    };
  };
};
```

`ruleEdges`, `unresolvedRelata`, and `rule` accept `declarations` directly while a body is pending.

Hand in `bodies` at every call, each body until you apply it. Then solve, and ask whom an answer waits for:

```nix
model = genProgram.model { program = genProgram.program [ ] r.declarations; interpretation = [ ]; complete = true; prior = null; };
whom = genProgram.demand model [ "says:dark@desk" ];
# whom.apply    the held bodies to apply next, [ { policy; at; } ]; [ ]: nobody held can add anything
# whom.because  the undefined atoms that the answer hangs on
```

Apply those and ask again. Each turn is a new first pass, so `prior = null`. It ends, for each turn names bodies that
were not applied. gen-scope's `ascend` drives the turns, as it does the calls.

**What is answered while somebody is pending.**

- **A yes is final.** Whatever an unheard body could change was open when the yes was given: his own fact, a name
  that he may give and everything that rests on its absence, whom he may suppress, and each atom that a condition
  reads, with or without `not`, also in rules of your own.
- **A no is not.** `resolve` says `P` and refuses by name, and so do `verdict`, `falseAtoms` and `withheldAtoms`.
  `model.pending` lists who may still speak, `{ policy; at; state; head; … }` each: `held`, `unknown` (his answer
  cannot be known), or `waiting` (applied, and a name that he read may still come). If you know that an atom is out of
  reach for all of them, the no is yours to give.
- **One who throws refuses only what he could have moved.** Your door catches the throw and marks the firing; the
  library catches nothing.

**Who is applied.** A body whose condition is false, or that is surely suppressed, never is. By default anybody may
suppress anybody, and then nobody surely stands and a body that aborts is not protected: say `suppresses` where you
know it. Say also which names no body gives, those that identify the place, with `binds.except`. Else everybody who
reads one waits for everybody.

**What is believed.** `effects` of a body that was not applied is believed. If it says too little, an answer can be
wrong, and nobody can see it. When the body is applied it is held to what it said for `held`, and refused by name.
What it says for `waiting` is what it may still do, and nobody holds it to that. A body whose three effects are all
`[ ]` may do nothing, so its `fact` does not stand and `demand` never names it.

- A giver's head counts among what it concludes. Where somebody at the place already gave under that head, `binds`
  is enough. Where nobody did yet, or where he gives no names at all, name it in `concludes`: else the giver is
  refused by name when he is applied. A head that is made from `v.firing` need not be named.
- `binds` that lists no names (`null` or `except`) beside a closed `concludes` leaves open which `suppliedFact` may
  still come, and no atom shows that it is one. So with `suppliedFact` every atom that a condition reads is open
  until that giver is heard: nothing that rests on the atom, or on its absence, is a yes, and a body whose condition
  reads an atom that is not so may be applied. List the names and none of this happens.
- A name that the context of a place holds is not known before somebody at that place is applied, and nobody may
  ever be. If a condition reads its `suppliedFact`, state that fact in a declaration of your own.

A caller's own rules are seen where a condition reads an atom; where in your structure a pending body bears is yours
to say, by `has` of its `fact`.

**Equal values.** Of several values that `==` holds equal a reader is told the first that was *heard*. So a body that
looks past `==`, at the context of a string for example, can be told another one if you ask in another order.

A framework maps its own vocabulary onto the five constructors. As an example a framework might
declare: resolving a member is `member`, routing a contribution is `deliver`, including is `edge`,
excluding is `suppress`, and instantiating is `realize`.

## The budget, and the curve it is derived from

The figure is never a bare number. It is derived from this library's own measured cost curve and
recorded with its derivation, and `reDerivationOwedOn` names the constructions whose editing owes a
re-derivation. **The budget's unit is NEGATED contested atoms (`negatedContested`)**, not total
`contested` atoms: narrowing candidate enumeration and stability checking in `lib/stable-model.nix`
to contested atoms occurring in some rule's `neg` triggered `reDerivationOwedOn`, so the curve below
was re-derived on that construction.

```bash
nix eval --impure --json -f ci/bench/coherence-cost.nix at --apply 'f: f "unstable" 16'
```

**The worst-case arm** — `unstable`, `g` independent `p :- not p`, where every contested atom is
negated (`g == u`) and no stable model exists, so the walk is exhaustive and nothing short-circuits:

| g (negated contested) | candidates | wall clock (Nix 2.36.0)                              |
| --------------------- | ---------- | ---------------------------------------------------- |
| 14                    | 16,384     | 1.12 – 1.17 s                                        |
| 15                    | 32,768     | 1.42 – 2.47 s                                        |
| 16                    | 65,536     | 2.53 – 3.05 s (five uninstrumented readings)         |
| **17**                | 131,072    | **6.16 – 7.25 s** ← exceeds 5 s on all five readings |
| 18                    | 262,144    | 16.94 – 21.98 s (with stats)                         |

⇒ **`negatedContested = 16`, re-derived and unmoved — now counting NEGATED contested atoms.**
Unnegated contested atoms (such as positive followers of a negative cycle, or carried atoms never
read under `not`) no longer enter the exponent: at 256 contested atoms with 2 negated, refusal tests
4 candidates in 0.06 s, and at 256 contested with 8 negated, refusal tests 256 candidates in 0.32 s.
On `unstable`, every contested atom is negated (`g == u`), so the worst-case arm keeps the same
exponent and still crosses the 5 s criterion between 16 and 17. Read against the **worst** reading,
per this file's own correction.

### Where the parameter actually pays: the carried recovery

Under the retired boundary each carried atom brought a **partner** into the Herbrand base, so a
pass carrying `n` contested atoms arrived at the next with roughly twice the contested count —
measured `2n+1` — and the budget was effectively **halved** in carried terms: about 7 atoms could
cross one boundary. The partners are gone.

★★ **What replaces the `2n` is not a constant.** The total `contested` count at the next pass is
still the carried set **closed under reachability over both signs** — carried undefinedness
propagates through a positive body exactly as it does through negation. Measured on the three-axis
`carriedAt n p q`:

| n   | positive readers | negative readers | contested                                                           |
| --- | ---------------- | ---------------- | ------------------------------------------------------------------- |
| 4   | 0                | 0                | **4** — the partners are gone: `n` carried costs `n`                |
| 4   | 4                | 0                | 8                                                                   |
| 4   | 0                | 4                | 8 — a family holding this axis fixed could not see half the closure |
| 4   | 2                | 2                | 8                                                                   |
| 2   | 1                | 1                | 4                                                                   |

⇒ **The budget is no longer halved in carried terms, and positive readers no longer spend it**: up
to 16 **negated** contested atoms may stand under `not` across one boundary (where before about 7
contested atoms could cross at all), while unnegated carried atoms and positive followers raise
`contested` without entering `2^g`. ★★ And the closure above is an **upper bound**, not an identity
— a reader whose body cannot be satisfied does not become contested — so the real count is generally
smaller. Safe in direction, and called a bound.

★★ **Measuring refuted an assumption that looked safe, and the arm stays with its reason
corrected.** `anticorrelated` was written up as the *cheap* corner because a program with stable
models short-circuits. It does — but where the first stable model sits in the enumeration is a
property of the program, and for that family it sits **exactly one third of the way through at
every rung** (86/256, 1366/4096, 21846/65536). Having stable models buys a factor of three, never
an exponent.

A third reading, which checks the design rather than the figure: **`mixed`** — four negated
contested atoms beside a settled bulk of 10, 100 and 400 cost 6 candidates and 0.04 s at all three
sizes. Together with the 256-contested / 2-negated measurement above, that is Corollary 5.7's
restriction plus reduct-based guessing working: the budget prices only the negated contested corner,
not the settled bulk or its unnegated contested followers.

## Finite relational programs and aggregates

`relationalProgram` grounds finite-domain relational rules via one semi-naive `builtins.genericClosure`
fixpoint and solves the resulting program through `program` and `model`. `aggregate` reads a solved
`relationalProgram` to compute 3-valued `count`, `sum`, `min`, and `max` with conservative bounds
and an optional data-only comparison. Neither owns a pass driver: who drives passes is `gen-scope`
or the caller.

```nix
let
  s1 = genProgram.relationalProgram {
    domains = { s = [ "s0" "s1" ]; };
    facts = { active = { signature = [ "s" ]; tuples = [ [ "s0" ] ]; }; };
    relations = { q = [ "s" ]; };
    rules = [
      {
        name = "q";
        head = { rel = "q"; args = [ { var = "x"; } ]; };
        pos = [ { rel = "active"; args = [ { var = "x"; } ]; } ];
      }
    ];
    complete = true;
    prior = null;
  };
  agg = genProgram.aggregate {
    source = s1;
    groups = [ "g" ];
    tuples = [
      { group = "g"; member = "s0"; rel = "q"; args = [ "s0" ]; value = 2; }
      { group = "g"; member = "s1"; rel = "q"; args = [ "s1" ]; value = 3; }
    ];
    comparison = { measure = "sum"; op = ">"; bound = 1; };
  };
in
agg.groups.g # { group = "g"; status = "exact"; count = 1; sum = 2; min = 2; max = 2; decision = "true"; ... }
```

- **Declared relations and `undefined` in `facts`**: `facts` (given tables, keyed by string or
  opaque tagged attrset, never parsed) accept `undefined` tuples alongside `tuples` (`true`), and
  `prior` hands them on so later passes preserve undecided facts without `interpretation`. `relations`
  declares derived relation signatures over `domains`.
- **Groups, comparisons, and `.facts`**: `aggregate` returns `{ groups; facts; }`, evaluating
  over an explicit finite `groups` list and `comparison = { measure = "count"|"sum"|"min"|"max"; op = "<"|"<="|">"|">="|"=="|"!="; bound; }`
  purely as data (where `bound` is an integer or an attrset mapping each group name to an integer).
  `agg.facts <domain>` returns `{ signature = [ <domain> ]; tuples; undefined; }` for feeding a
  later `relationalProgram`'s `facts`, and refuses by name if any group's decision is `"withheld"`.
- **What `undefined` means**: in `relationalProgram`, an atom whose well-founded verdict is
  `"undefined"` (`flag = "U"`); in `aggregate`, a group whose `status` is `"undefined"` (some
  member atom is `"undefined"`), or whose `decision` straddles `bound` across `countBounds` /
  `sumBounds` / `minBounds` / `maxBounds`.
- **What is refused** (catchably, by name): unknown domains or domain elements; colliding fact and
  derived relations; overlapping `tuples` and `undefined` in `facts`; rules targeting fact or
  `prior`-frozen relations; re-declaring `prior` relations in `facts` or `relations`; unknown
  relations or wrong arities; constants outside their domain; unbound head or negated variables;
  variables across mismatched domains; duplicate rules; `extraDeclarations` targeting frozen or
  fact relations or carrying wrong arity / out-of-domain args; unresolved relata in
  `extraDeclarations`; string-encoded `atom` / `head` / literal strings for declared relations (use
  `{ rel; args; }`; in `extraDeclarations`, plain string atoms in `pos`/`neg` are unchecked plain
  atoms — `pos = [ "seen" ]` reads `false` and `neg = [ "seen" ]` reads `true` when not declared as
  a head — while `.atom`, rule `head`/literals, and `tuples` refuse undeclared relations and wrong
  arities); undeclared groups; unknown atoms or
  ambiguous tuples carrying both `atom` and `{ rel; args; }`; one atom under multiple member names
  in a group; non-integer tuple weights; conflicting duplicate `(group, member)` tuples; missing
  or non-integer group bounds; unknown door arguments; and `.facts` while any group decision is
  `"withheld"`.
- **Public reading**: `relationalProgram` exposes lazy `{ domains; signatures; interpretation; }`
  beside `{ program; model; declarations; declaredCandidates; atom; }`, accumulating across
  `prior` passes without forcing `program`, `model`, or `extraDeclarations`.
- **Scaling note**: Grounding over indexed input joins is linear in the measured cases. Recursive
  two-derived-literal chains use an indexed frontier rather than rescanning the whole program each
  round; the measured thunk cost is near-linear, including an unrelated two-body rule. Growing
  derived-set copies may still have quadratic allocation cost, and unconstrained products retain
  their inherent cost.

## What it does not do, and does not claim

- **It owns no driver.** `stratify` is the ABW completeness driver and is already instantiated;
  `engine.solve` is the meaning of one pass's rules. This library owns the program handed to the
  second, once per pass.
- **It mints no identity**, publishes **no query surface**, **no ordering door** and **no
  materialisation** of a view of the graph (`ruleEdges` is a source of the graph's edges, not a view
  of it), and **re-exports nothing of gen-scope**.
- **It reproduces no shape it retires**: no keyset-equality convergence test, no
  union-accumulation without retraction, no in-flight membership predicate handed to a caller's
  guard. The program is closed before it is solved; the model is a function of the rules.
- **It claims the construction and not the theorem.** ABW's theorem is about a *stratified*
  program, and a pass here carries negative cycles by premise, so the pass sequence is not an
  instance of their iteration. What replaces it is a frozen set per pass, which makes
  each pass's input closed when the caller passes a finished set. **No archived primary states that a sequence of
  well-founded models over successively frozen inputs inherits what a single one has.**
- **An acquisition gap is recorded as one.** VGRS 1991 is archived; Van Gelder 1993, which gives
  the alternating-fixpoint construction gen-scope actually iterates, is cited-not-held.

### Two standing conditions it rests on and does not control

- **The input-type discipline.** A consumed query cannot observe a conditional edge, so the
  `includes → ¬holds → includes` cycle cannot be written. If that is ever relaxed the cycle becomes
  writable and **the failure is silent**.
- **`bounded well-defined`**, which takes two of Vogt's three conjuncts. An
  arbitrary user-supplied function inside a declaration is what makes the translation's totality a
  question, and that debt is open.

## Running it

```bash
nix develop ./ci --command ci                # the suites, guarded
nix develop ./ci --command ci --tests-error  # cells whose subject is an error MESSAGE, guarded
nix develop ./ci --command ci --tests-process  # the success-path cost pin, per evaluator family
nix-unit --flake ./ci#tests                  # the suites, unguarded
nix-unit --flake ./ci#testsError             # the error cells, unguarded
# `ci` refuses when anything under a declared read root is unknown to git (any extension or
# name, `_`-prefixed included); `git add` it or move it. The unguarded forms read a git-filtered
# copy of the tree, so an untracked cell is silently absent and the run stays green.

# The constructor's refusal of an omitted `adjudication`, exhibited as an exit status.
# Read it UNPIPED — under zsh a pipeline's per-stage status is `$pipestatus`, lowercase.
nix eval --impure -f ci/bench/requiredness-probe.nix dropped    # MUST fail, naming the field
nix eval --impure -f ci/bench/requiredness-probe.nix attached   # MUST succeed — the control

cd ci && nix fmt -- --ci          # from the MAIN checkout, never a linked worktree
```

Count ❌ **and** ☢️; a run with none of the first and some of the second has not passed.

## Naming

`program` is the term that resolves at **both** archived primaries this library cites — measured
on the paper transcriptions, word-bounded, with a live in-file control and a negative control at
zero in the same runs: **ABW 100 · VGRS 152**. `stratum` resolves at ABW only (20 / 0) and
`well-founded model` at VGRS only (0 / 20), so neither names a construct here — they belong to the
driver and the semantics, both of which live in gen-scope.

**`policy` appears in no published identifier**, and that is measured rather than preferred: the
word is four-way overloaded, including as van Antwerpen's own term for the `(E, <)` carrier pair —
which under the 2018 arrangement is attached **per query**, this library's own granularity. And no
identifier names the **act**: `grounding` measures 0 occurrences across both corpora, so the
library names the *result* and the *inputs* and gives the act no name. Both absences are asserted
in `ci/tests/surface.nix` with positive controls beside them.

Full per-primary table and the ligature-damage measurement: `AGENTS.md`.
