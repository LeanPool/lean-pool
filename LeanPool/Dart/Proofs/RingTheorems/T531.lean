/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P164.Def
public import LeanPool.Dart.Proofs.RingProperties.P171.Def
public import LeanPool.Dart.RingProperties.P173.Def
public import LeanPool.Dart.Proofs.RingTheorems.T532

/-! # Database of Ring Theory logic entry 000531 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000531`: *"ring is maximal ring AND ring is valuation ring `<==>`
ring is maximal valuation ring."*

All three properties (`P171`, `P173`, `P164`) are `SymmetricRingProperty`s built with
`ofCommRingProperty` (DART side code `0`), so no sidedness is involved.

Unfolded, the two sides are

* LHS: `R` is commutative, linearly compact (`P170`, *every finitely solvable system of
  congruences is solvable*) and a `PreValuationRing`;
* RHS: `R` is commutative, its ideal lattice is linearly ordered (`P76`), and every
  *pairwise* solvable system of congruences is solvable (`CongruenceSolvable`).

This is the unquotiented analogue of `LOG_000532` and reuses its two bridges verbatim
(`DartLean/Slop/RingTheorems/T532.lean`):

1. for commutative rings, `PreValuationRing` ↔ linearly ordered ideal lattice
   (`ideal_total_of_preValuationRing` / `preValuationRing_of_ideal_total`);
2. linear compactness ↔ congruence-solvability *in the presence of a total ideal order*
   (`linearlyCompact_of_congruenceSolvable` is unconditional; the converse
   `congruenceSolvable_of_linearlyCompact` genuinely needs totality — over a general ring
   "every pairwise-solvable system is solvable" is strictly stronger than "every
   finitely-solvable system is solvable", which is exactly why the equivalence is stated
   with the valuation hypothesis on both sides). -/
@[dart_ring_theorem]
theorem T531 : P171 R ∧ P173 R ↔ P164 R := by
  dsimp [P171, P173, P164]
  constructor
  · rintro ⟨⟨hcomm, hlc⟩, _, hval⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have htot := ideal_total_of_preValuationRing hval
    exact ⟨hcomm, htot, congruenceSolvable_of_linearlyCompact htot hlc⟩
  · rintro ⟨hcomm, htot, hcong⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨⟨hcomm, linearlyCompact_of_congruenceSolvable hcong⟩,
      hcomm, preValuationRing_of_ideal_total htot⟩

end DartLean
