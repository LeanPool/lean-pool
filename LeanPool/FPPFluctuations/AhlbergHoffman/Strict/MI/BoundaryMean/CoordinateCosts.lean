/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.LocalMoments
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The coordinate-path bound for vertex-box passage times

Horizontal costs are shared by every target; vertical costs are summed within each column.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

/-- Total weight of the horizontal edges along the reference row between `-N` and `N`. -/
def horizontalCost (N : ℕ) (ω : Config) : ℝ :=
  ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (Shape.hCost ω (j, 0) : ℝ)

/-- Total weight of the vertical edges in column `i` between heights `-N` and `N`. -/
def columnCost (N : ℕ) (i : ℤ) (ω : Config) : ℝ :=
  ∑ j ∈ Finset.Ico (-(N : ℤ)) N, (Shape.vCost ω (i, j) : ℝ)

theorem horizontalCost_nonneg (N : ℕ) (ω : Config) : 0 ≤ horizontalCost N ω :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

theorem sum_range_le_sum_Ico {f : ℤ → ℝ} (hf : ∀ j, 0 ≤ f j)
    {φ : ℕ → ℤ} (hφ : Function.Injective φ) {n N : ℕ}
    (hb : ∀ k < n, -(N : ℤ) ≤ φ k ∧ φ k < N) :
    ∑ k ∈ Finset.range n, f (φ k) ≤ ∑ j ∈ Finset.Ico (-(N : ℤ)) N, f j := by
  classical
  calc ∑ k ∈ Finset.range n, f (φ k)
      = ∑ j ∈ (Finset.range n).image φ, f j := (Finset.sum_image
        (fun a _ b _ hab => hφ hab)).symm
    _ ≤ ∑ j ∈ Finset.Ico (-(N : ℤ)) N, f j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
        exact Finset.mem_Ico.2 (hb k (Finset.mem_range.1 hk))
      · intro j _ _
        exact hf j

theorem passageTime_horizontal_le (ω : Config) {N : ℕ} {a : ℤ} (ha : |a| ≤ N) :
    (passageTime ω 0 (a, 0) : ℝ) ≤ horizontalCost N ω := by
  have h := Shape.passageTime_le_hSum_int ω 0 a
  simp only [zero_add] at h
  by_cases hpos : 0 ≤ a
  · rw [ite_eq_left hpos] at h
    apply (NNReal.coe_le_coe.2 h).trans
    change (↑(∑ k ∈ Finset.range a.toNat, Shape.hCost ω (0 + ((k : ℤ), 0))) : ℝ) ≤ _
    simp only [NNReal.coe_sum, zero_add]
    unfold horizontalCost
    apply sum_range_le_sum_Ico (f := fun j => (Shape.hCost ω (j, 0) : ℝ))
      (φ := fun k => (k : ℤ)) (fun _ => NNReal.coe_nonneg _) Int.ofNat_injective
    intro k hk
    have hnat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hpos
    have hab := abs_le.1 ha
    constructor <;> omega
  · rw [ite_eq_right hpos] at h
    apply (NNReal.coe_le_coe.2 h).trans
    change (↑(∑ k ∈ Finset.range (-a).toNat,
      Shape.hCost ω (0 - ((k : ℤ) + 1, 0))) : ℝ) ≤ _
    simp only [NNReal.coe_sum, zero_sub, Prod.neg_mk, neg_zero]
    unfold horizontalCost
    apply sum_range_le_sum_Ico (f := fun j => (Shape.hCost ω (j, 0) : ℝ))
      (φ := fun k => -((k : ℤ) + 1)) (fun _ => NNReal.coe_nonneg _)
      (fun a b hab => by dsimp at hab; omega)
    intro k hk
    have hnat : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hab := abs_le.1 ha
    constructor <;> omega

theorem passageTime_vertical_le (ω : Config) {N : ℕ} (i : ℤ) {a : ℤ} (ha : |a| ≤ N) :
    (passageTime ω (i, 0) (i, a) : ℝ) ≤ columnCost N i ω := by
  have h := Shape.passageTime_le_vSum_int ω (i, 0) a
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h
  by_cases hpos : 0 ≤ a
  · rw [ite_eq_left hpos] at h
    apply (NNReal.coe_le_coe.2 h).trans
    change (↑(∑ k ∈ Finset.range a.toNat, Shape.vCost ω ((i, 0) + (0, (k : ℤ)))) : ℝ) ≤ _
    simp only [NNReal.coe_sum, Prod.mk_add_mk, add_zero, zero_add]
    unfold columnCost
    apply sum_range_le_sum_Ico (f := fun j => (Shape.vCost ω (i, j) : ℝ))
      (φ := fun k => (k : ℤ)) (fun _ => NNReal.coe_nonneg _) Int.ofNat_injective
    intro k hk
    have hnat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hpos
    have hab := abs_le.1 ha
    constructor <;> omega
  · rw [ite_eq_right hpos] at h
    apply (NNReal.coe_le_coe.2 h).trans
    change (↑(∑ k ∈ Finset.range (-a).toNat,
      Shape.vCost ω ((i, 0) - (0, (k : ℤ) + 1))) : ℝ) ≤ _
    simp only [NNReal.coe_sum, Prod.mk_sub_mk, sub_zero, zero_sub]
    unfold columnCost
    apply sum_range_le_sum_Ico (f := fun j => (Shape.vCost ω (i, j) : ℝ))
      (φ := fun k => -((k : ℤ) + 1)) (fun _ => NNReal.coe_nonneg _)
      (fun a b hab => by dsimp at hab; omega)
    intro k hk
    have hnat : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
    have hab := abs_le.1 ha
    constructor <;> omega

/-- The same horizontal sum serves all vertices in the box. -/
theorem passageTime_le_coordinateCosts (ω : Config) {N : ℕ} {z : ℤ × ℤ}
    (h0 : |z.1| ≤ N) (h1 : |z.2| ≤ N) :
    (passageTime ω 0 z : ℝ) ≤ horizontalCost N ω + columnCost N z.1 ω := by
  have h := NNReal.coe_le_coe.2 (Shape.passageTime_triangle ω 0 (z.1, 0) z)
  exact h.trans (add_le_add (passageTime_horizontal_le ω h0) (passageTime_vertical_le ω z.1 h1))

theorem columnCost_eq_range (N : ℕ) (i : ℤ) (ω : Config) :
    columnCost N i ω = ∑ k ∈ Finset.range (2 * N),
      (Shape.vCost ω (i, -(N : ℤ) + (k : ℤ)) : ℝ) := by
  rw [columnCost, Int.Ico_eq_finset_map, Finset.sum_map]
  have hN : ((N : ℤ) - -(N : ℤ)).toNat = 2 * N := by omega
  simp only [hN, Function.Embedding.trans_apply, Nat.castEmbedding_apply,
    addLeftEmbedding_apply]

end AhlbergHoffman.Strict.BoundaryMean
