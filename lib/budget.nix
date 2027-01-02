# THE RECORDED FIGURE, AND ITS DERIVATION, AS DATA.
#
# It lives in its own file for one reason: the construction it bounds is the thing the cost curve
# has to be measured ON, so a derivation run must be able to reach that construction PAST the
# figure. `ci/bench/coherence-cost.nix` imports `stable-model.nix` directly with a raised
# `contested` to plot the ladder this figure is then read off.
#
# ★ THAT DOES NOT MAKE THE BUDGET A MODE A CALLER SELECTS, AND THE DIFFERENCE IS STRUCTURAL. The
# published surface (`lib/default.nix`) wires exactly this record and exposes it as
# `stableModelBudget` — a value to READ. There is no argument anywhere on `.lib` through which a
# consumer can supply a different one, so a caller cannot select the budget under which their own
# program is adjudicated. Only a derivation run, importing the module directly, can — which is
# what makes the recorded figure re-derivable instead of a number nobody can check.
#
# ── THE FIGURE IS NEVER A BARE NUMBER ──
# It is derived at implementation from this library's own measured cost curve and recorded WITH
# its derivation, so a later reader can say what it means and re-derive it, and it is re-derived
# whenever the constructions below change (ADR-0032 ruling 5). "Changes" is made checkable rather
# than left to judgement: `reDerivationOwedOn` names the constructions whose editing owes one.
#
# ── THE DERIVATION READS THE WORST-CASE ARM, AND THE MEASUREMENT SAYS WHY ──
# The `unstable` family has NO stable model anywhere, so its walk is EXHAUSTIVE: all 2^u
# candidates are built and tested and none short-circuits.
#
# ★★ AND THE SHORT-CIRCUIT TURNS OUT TO BE A CONSTANT FACTOR RATHER THAN AN ORDER REDUCTION, WHICH
# IS THE MEASUREMENT'S OWN CORRECTION TO AN ASSUMPTION THAT LOOKED SAFE. A program that HAS stable
# models stops at the first one it reaches — but where that one sits in the enumeration is a
# property of the program, not a small number. Measured on `anticorrelated`, whose k independent
# two-cycles have 2^k stable models: the walk tests **exactly one third** of the space at every
# rung (86/256, 1366/4096, 21846/65536 — 33.6%, 33.3%, 33.3%). ⇒ Having stable models buys a
# factor of three, not an exponent, so a budget derived from that family would price the same
# curve one rung lower and call it safety. The worst-case arm is the honest instrument.
#
# ── THE RECORDED LADDER, RE-DERIVED FOR NEGATED-CONTESTED GUESSING ──
# `reDerivationOwedOn` named the candidate enumeration and stability test in `stable-model.nix`,
# and this work narrowed the candidate enumeration to contested atoms that appear in some rule's
# `neg` (deriving every other atom from `scope.leastModel` of the reduct, and checking stability
# on the negated contested set alone). On `unstable`, every contested atom is negated (`g == u`),
# so the worst-case arm remains exhaustive over `2^u` candidates.
#
# `unstable`, one adjudication per reading, uninstrumented wall clock (five readings per rung)
# beside serial-eval statistics, on the environment terms below:
#
#   u=14   16,384 candidates   3,770,878 thunks   172.5 MB   1.12 – 1.17 s
#   u=15   32,768 candidates   7,948,923 thunks   364.7 MB   1.42 – 2.47 s
#   u=16   65,536 candidates  16,714,488 thunks   768.8 MB   2.53 – 3.05 s   (five readings)
#   u=17  131,072 candidates  35,064,693 thunks  1616.6 MB   6.16 – 7.25 s   ← exceeds 5 s on all five
#   u=18  262,144 candidates  73,403,378 thunks  3391.3 MB  16.94 – 21.98 s  (with stats)
#
# ⇒ **THE FIGURE IS RE-DERIVED AND DOES NOT MOVE: 16 (now counted in negated contested atoms).**
# Unnegated contested atoms (positive followers of a negative cycle, or unnegated carried atoms)
# no longer enter the exponent: at 256 contested atoms with 2 negated, refusal tests 4 candidates
# (48,623 thunks, 2.69 MB, 0.06 s); at 256 contested with 8 negated, refusal tests 256 candidates
# (962,561 thunks, 50.18 MB, 0.32 s). Where every contested atom is negated (`unstable`), checking
# agreement on the negated set saves ~19% thunks over full-attrset equality (`16.7M` vs `20.6M`
# at u=16) without shifting the 5 s rung.
#
# ★ THE CRITERION IS READ AGAINST THE WORST READING, NOT THE BEST. u=16 stays under 5 s on all
# five readings (worst 3.05 s); u=17 exceeds 5 s on all five (best 6.16 s).
#
# ── THE CARRIED RECOVERY, WHICH IS WHERE THE PARAMETER ACTUALLY PAYS ──
# Under the retired boundary each carried atom brought a PARTNER into the Herbrand base, so a pass
# carrying `n` contested atoms forward arrived at the next pass with roughly TWICE the contested
# count — measured `2n+1` — and the budget was effectively HALVED in carried terms: about 7 atoms
# could cross one boundary. The partners are gone.
#
# ★★ AND WHAT REPLACES THE `2n` IS NOT A CONSTANT. The contested count at pass *N+1* is the carried
# set CLOSED UNDER REACHABILITY in this pass's program, over **BOTH SIGNS** — carried undefinedness
# propagates through a POSITIVE body (through the overestimate's seeded fixpoint) exactly as it
# does through negation. Positive readers raise `contested` without raising the negated guess count;
# only contested atoms that stand under a `neg` in this pass's program count against the budget.
#
# ── WHAT THE OTHER TWO FAMILIES MEASURED, because they check the design rather than the figure ──
#   mixed    — a contested corner of four beside a settled bulk of 10, 100 and 400 atoms costs
#              0.04 s and tests 6 candidates AT ALL THREE SIZES. That is Corollary 5.7's
#              restriction working: the budget prices the contested corner and not the program.
#   carried  — the three-axis family above.
{
  # The greatest NEGATED CONTESTED count at which the exhaustive candidate walk is run.
  # Van Gelder, Ross & Schlipf 1991 Corollary 5.7 bounds every stable model to `trueAtoms ∪ S` for
  # `S ⊆ undefinedAtoms`, and `scope.reduct program guess` reads `guess` only at atoms occurring in
  # some rule's `neg`; every remaining atom's membership follows from `scope.leastModel` of the
  # reduct. The walk is therefore `2^g` in the negated contested count `g` and polynomial in
  # unnegated contested atoms. The field keeps the name `contested` for surface stability.
  contested = 16;

  derivation = "the greatest negated contested count g at which EVERY reading of the worst-case arm of ci/bench/coherence-cost.nix — the exhaustive `unstable` family (where every contested atom is negated, so g == u, and no candidate is stable) — completed a single adjudication in under 5 seconds of wall clock, over five uninstrumented readings per rung, under the environment terms recorded beside it";

  fixtures = [
    "anticorrelated"
    "carried"
    "mixed"
    "unstable"
  ];

  # Part of the comparison rather than a note beside it: a figure read under a different evaluator
  # or a different call-depth guard is a figure about a different machine.
  environment = {
    nix = "2.36.0";
    maxCallDepth = 10000;
    stackLimitKb = 8192;
  };

  # The constructions whose editing owes a re-derivation, as data rather than as prose, so the
  # trigger's content is one thing and not two that drift.
  reDerivationOwedOn = [
    "the negated-contested candidate enumeration in stable-model.nix"
    "the SEEDED stability test in stable-model.nix"
    "gen-scope's reduct"
    "gen-scope's least-model door, and the starting set it takes"
    "gen-scope's two seeded operators, which fix the contested count"
  ];
}
