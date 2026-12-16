/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Options
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Finite sets of heights and option kinds for the repair union bounds. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

/-- The integer heights of absolute value at most (R). -/
def repairHeights (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

theorem repair_mem_heights {R : ℕ} {y : ℤ} :
    y ∈ repairHeights R ↔ |(y : ℝ)| ≤ R := by
  rw [repairHeights, Finset.mem_Icc, abs_le]
  exact_mod_cast (Iff.rfl : ((-(R : ℤ) ≤ y ∧ y ≤ R) ↔ _))

theorem repair_card_heights (R : ℕ) : (repairHeights R).card = 2 * R + 1 := by
  rw [repairHeights, Int.card_Icc]
  omega

/-- All admissible kinds occur among these cutoffs and choices of displacements. -/
noncomputable def repairOptionKinds (n : ℕ) : Finset OptionKind := by
  classical
  let cutoffs : Finset (Option EReal) :=
    insert none (insert (some ⊤) (insert (some ⊥)
      ((repairHeights (n ^ 3)).image fun y : ℤ => some ((y : ℝ) : EReal))))
  exact ((cutoffs ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool)).image
    fun ii => ⟨ii.1.1, ii.1.2, ii.2⟩

theorem repair_mem_optionKinds {n : ℕ} {κ : OptionKind} (h : κ.IsExtAdmissible n) :
    κ ∈ repairOptionKinds n := by
  classical
  unfold repairOptionKinds
  refine Finset.mem_image.mpr ⟨((κ.cut, κ.dispCut), κ.dispNext), ?_, by cases κ; rfl⟩
  simp only [Finset.mem_product, Finset.mem_univ, and_true]
  rcases h with ⟨h, _⟩ | ⟨z, h, _, hz⟩
  · rw [h]
    exact Finset.mem_insert_self _ _
  · rw [h]
    rcases hz with rfl | rfl | ⟨y, hy, rfl⟩
    · simp
    · simp
    · simp only [Finset.mem_insert]
      right
      right
      right
      exact Finset.mem_image.mpr ⟨y, (repair_mem_heights (R := n ^ 3) (y := y)).mpr (by simpa only
        [Nat.cast_pow] using hy), rfl⟩

theorem repair_card_optionKinds (n : ℕ) : (repairOptionKinds n).card ≤ 4 * (2 * n ^ 3 + 4) := by
  classical
  let cutoffs : Finset (Option EReal) :=
    insert none (insert (some ⊤) (insert (some ⊥)
      ((repairHeights (n ^ 3)).image fun y : ℤ => some ((y : ℝ) : EReal))))
  have hcut : cutoffs.card ≤ 2 * n ^ 3 + 4 := by
    have himage := Finset.card_image_le
      (s := repairHeights (n ^ 3)) (f := fun y : ℤ => some ((y : ℝ) : EReal))
    rw [repair_card_heights] at himage
    have h₀ := Finset.card_insert_le (a := none)
      (s := insert (some ⊤) (insert (some ⊥)
        ((repairHeights (n ^ 3)).image fun y : ℤ => some ((y : ℝ) : EReal))))
    have h₁ := Finset.card_insert_le (a := some (⊤ : EReal))
      (s := insert (some ⊥) ((repairHeights (n ^ 3)).image fun y : ℤ => some ((y : ℝ) : EReal)))
    have h₂ := Finset.card_insert_le (a := some (⊥ : EReal))
      (s := (repairHeights (n ^ 3)).image fun y : ℤ => some ((y : ℝ) : EReal))
    dsimp only [cutoffs]
    omega
  change (((cutoffs ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool)).image
    (fun ii => (⟨ii.1.1, ii.1.2, ii.2⟩ : OptionKind))).card ≤ _
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

theorem repair_abs_boolShift_le {d : ℕ} (e : Bool) : |(boolShift d e : ℝ)| ≤ d := by
  cases e <;> simp [boolShift]

theorem repair_abs_kind_shift_le {d n : ℕ} {κ : OptionKind} (h : κ.IsExtAdmissible n) :
    |((boolShift d κ.dispCut + boolShift d κ.dispNext : ℤ) : ℝ)| ≤ d := by
  rcases h with ⟨_, hcut⟩ | ⟨_, _, hnext, _⟩
  · simpa only [hcut, boolShift, Bool.false_eq_true, ite_false, zero_add]
      using repair_abs_boolShift_le (d := d) κ.dispNext
  · simpa only [hnext, boolShift, Bool.false_eq_true, ite_false, add_zero]
      using repair_abs_boolShift_le (d := d) κ.dispCut

end FPPCurvature
