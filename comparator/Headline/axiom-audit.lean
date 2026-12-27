import Headline.Solution

/-
Axiom audit. Prints the axioms of every theorem listed in `config.json`. Each report must be a
subset of {propext, Classical.choice, Quot.sound}: no `sorryAx`, no custom axiom and no
`Lean.ofReduceBool`.

Run after `lake build Headline`: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.landauK_lt
#print axioms Headline.harmonic_le
#print axioms Headline.survivor_upper
#print axioms Headline.reduction
#print axioms Headline.windows_sharp
#print axioms Headline.many_pairs
#print axioms Headline.max_gap
