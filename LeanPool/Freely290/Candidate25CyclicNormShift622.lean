/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.CyclicNormShiftCover
public import LeanPool.Freely290.DetFiftyEightMultipleTwentyNineResidue

/-! # Candidate 25 cyclic norm shift 622

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

theorem candidate25CyclicNormShift622 (r : ℕ) :
    ∃ s : ℕ,
      TwentyNinePositiveQuadraticNonresidue (29 - (2448 * s ^ 2) % 29) ∧
        PrimeCosetLocalGood
              [0, 1, 4, 5, 6, 9, 10, 11, 14, 16, 19, 20, 21, 24, 25, 26, 29, 31, 34, 35,
                36, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 56, 59, 61, 64, 66, 69, 70,
                71, 74, 76, 79, 80, 81, 84, 86, 89, 90, 91, 94, 95, 96, 99, 100, 101, 104,
                106, 109, 111, 114, 116, 119, 121, 124, 125, 126, 129, 131, 134, 136, 139,
                140, 141, 144, 146, 149, 151, 154]
              155 ((29 : ℤ) * (29 * (r : ℤ) - ((2448 * s ^ 2 : ℕ) : ℤ))) =
            true ∧
          (2448 * s ^ 2 + 28) / 29 ≤ 2028043 :=
  by
  apply
    exists_prime_norm_shift (p := 29) (d := 2448) (base :=
      0x4a5394a7294a539ce5394e5294e739ca7394e73) (q := 155) (bound := 2028043) (xs :=
      [0, 1, 4, 5, 6, 9, 10, 11, 14, 16, 19, 20, 21, 24, 25, 26, 29, 31, 34, 35, 36, 39,
        40, 41, 44, 45, 46, 49, 50, 51, 54, 56, 59, 61, 64, 66, 69, 70, 71, 74, 76, 79,
        80, 81, 84, 86, 89, 90, 91, 94, 95, 96, 99, 100, 101, 104, 106, 109, 111, 114,
        116, 119, 121, 124, 125, 126, 129, 131, 134, 136, 139, 140, 141, 144, 146, 149,
        151, 154])
      (by decide) [1, 2, 5, 10, 15, 20, 30, 155]
      (fun t ↦ TwentyNinePositiveQuadraticNonresidue (29 - t % 29)) (by decide +kernel)
      (by decide +kernel) _ r
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Freely290
