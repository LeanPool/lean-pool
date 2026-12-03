/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.PackedCandidate27OrdinaryCriterion182
public import LeanPool.Freely290.PeriodicUnitPullback

/-! # Candidate 27 normalized norm 182

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The packed integer data used for candidate 27 normalized norm 182 word. -/
def candidate27NormalizedNorm182Word : ℕ :=
  0x20912000840a20681180060
theorem candidate27NormalizedNorm182Valid (x : ℕ) :
    candidate27NormalizedNorm182Word.testBit (x % 91) =
      packedCandidate27OrdinaryCriterion182.good (1369 * (x : ℤ)) :=
  by
  change
    candidate27NormalizedNorm182Word.testBit (x % 91) =
      (0x20912000840a20681180060 : ℕ).testBit (((1369 * (x : ℤ)) % 91).toNat)
  have he : (((1369 * (x : ℤ)) % 91).toNat) = (1369 * x) % 91 :=
    by
    change (((((1369 : ℕ) : ℤ) * (x : ℤ)) % ((91 : ℕ) : ℤ)).toNat) = _
    rw [← Nat.cast_mul]
    exact Int.toNat_emod (Int.natCast_nonneg _) (by decide)
  rw [he,
    show
      (0x20912000840a20681180060 : ℕ) =
        normResidueBits
          [5, 6, 19, 20, 24, 31, 33, 34, 41, 45, 47, 54, 59, 73, 76, 80, 83, 89]
      by decide +kernel,
    normResidueBits_testBit]
  apply
    unitPullback_testBit (a := 1369) (b := 23) (by decide)
      [5, 6, 19, 20, 24, 31, 33, 34, 41, 45, 47, 54, 59, 73, 76, 80, 83, 89] _
      (by decide +kernel)
  intro v hv
  exact
    of_decide_eq_true
      (List.all_eq_true.mp
        (by decide +kernel :
          ([5, 6, 19, 20, 24, 31, 33, 34, 41, 45, 47, 54, 59, 73, 76, 80, 83, 89] :
                  List ℕ).all
              (fun z ↦ decide (z < 91)) =
            true)
        v hv)

end Freely290
