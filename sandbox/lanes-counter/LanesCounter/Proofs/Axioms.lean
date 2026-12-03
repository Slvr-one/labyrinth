import LanesCounter.Proofs

/-!
The axiom gate (Lanes rule 5.5): each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'LanesCounter.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LanesCounter.preserves

/-- info: 'LanesCounter.within_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LanesCounter.within_always

/-- info: 'LanesCounter.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LanesCounter.first_keeps
