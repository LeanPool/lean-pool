/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessFieldIidAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxWorld

/-!
# Deterministic bookkeeping for the covariance of the candidate controls (helpers for
`cutExcess_stationary`)

Source: Part V, Sections 7.1 and 7.3.

For a translation `(Δ₁, Δ₂)` of the `(A,B)` coordinates, `tr a b Δ₁ Δ₂` is the transformation of
worlds that relabels
the grid roads by `labelShift Δ₁ Δ₂` and translates all inputs by the lattice vector `Δ₁ a + Δ₂ b`
(`AccessFieldIidAux.transform` with `Δ = z - z'`). On the combinatorial side it moves

* the candidate walls of the cell `b' + (Δ₁, Δ₂)` to those of `b'` (`candidateWall_add`),
* the longitudinal coordinate of a cell by `longShift` (`longitudinal_add`),
* the Chebyshev balls (`mem_chebyshevBall_add_iff`),

and the suprema and sums indexed by the corresponding sets and ranges are reindexed
(`iSup_mem_shift`,
`sum_Icc_add`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux (labelShift)

namespace AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux

/-! ### The transformation of worlds -/

/-- The transformation of worlds for the translation `(Δ₁, Δ₂)` of the `(A,B)` coordinates. -/
noncomputable def tr (a b : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (U : PrivateField) (x : World U (Bool × ℤ)) :
    World U (Bool × ℤ) :=
  GridCornerPotentialMeanAux.worldTransform U (labelShift Δ₁ Δ₂) (Δ₁ • a + Δ₂ • b) x

theorem transform_eq_tr (a b z z' : ℤ × ℤ) (U : PrivateField) (x : World U (Bool × ℤ)) :
    AccessFieldIidAux.transform a b z z' U x = tr a b (z.1 - z'.1) (z.2 - z'.2) U x := rfl

/-- The relabelling of the grid roads as a permutation of the labels. -/
def labelShiftEquiv (Δ₁ Δ₂ : ℤ) : Bool × ℤ ≃ Bool × ℤ where
  toFun := labelShift Δ₁ Δ₂
  invFun := labelShift (-Δ₁) (-Δ₂)
  left_inv ℓ := by
    rcases ℓ with ⟨b, k⟩
    cases b <;> simp [labelShift]
  right_inv ℓ := by
    rcases ℓ with ⟨b, k⟩
    cases b <;> simp [labelShift]

theorem tr_eq_worldTransform (a b : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (U : PrivateField) (x : World U (Bool × ℤ)) :
    tr a b Δ₁ Δ₂ U x =
      LinkLawTranslateAux.worldTransform U (Δ₁ • a + Δ₂ • b) (labelShiftEquiv Δ₁ Δ₂) x := rfl

/-! ### The longitudinal shift and the candidate walls -/

/-- The shift of the longitudinal coordinate of a road of the given type under the translation `(Δ₁,
Δ₂)`.
-/
def longShift (isB : Bool) (Δ₁ Δ₂ : ℤ) : ℤ := cond isB Δ₂ Δ₁

theorem longitudinal_add (isB : Bool) (b' : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) :
    longitudinal isB (b' + (Δ₁, Δ₂)) = longitudinal isB b' + longShift isB Δ₁ Δ₂ := by
  cases isB <;> simp [longitudinal, longShift]

theorem candidateWall_add (b' : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (face : Face) (j : ℕ) :
    candidateWall (b' + (Δ₁, Δ₂)) face j = labelShift Δ₁ Δ₂ (candidateWall b' face j) := by
  cases face <;> simp [candidateWall, labelShift] <;> ring

theorem mem_chebyshevBall_add_iff (b' : ℤ × ℤ) (Δ₁ Δ₂ : ℤ) (R : ℕ) (ζ : ℤ × ℤ) :
    ζ ∈ chebyshevBall (b' + (Δ₁, Δ₂)) R ↔ ζ - (Δ₁, Δ₂) ∈ chebyshevBall b' R := by
  unfold chebyshevBall
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rw [show ζ.1 - (b'.1 + Δ₁) = ζ.1 - Δ₁ - b'.1 by ring, show ζ.2 - (b'.2 + Δ₂) = ζ.2 - Δ₂ - b'.2 by
    ring]

/-! ### Reindexing suprema and sums -/

/-- A supremum over a set is the supremum over the translate of the set, with the translated
argument.
-/
theorem iSup_mem_shift {α : Type*} [AddGroup α] {S S' : Set α} (d : α) (h : ∀ u, u ∈ S ↔ u - d ∈ S')
    (F : α → ℝ≥0∞) : (⨆ u ∈ S, F u) = ⨆ u ∈ S', F (u + d) := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    exact le_iSup₂_of_le (u - d) ((h u).1 hu) (by simp)
  · refine iSup₂_le fun u hu => ?_
    exact le_iSup₂_of_le (u + d) ((h _).2 (by simpa using hu)) le_rfl

theorem sum_Icc_add (F : ℤ → ℝ) (a c m : ℤ) :
    ∑ j ∈ Finset.Icc (a + m) (c + m), F j = ∑ j ∈ Finset.Icc a c, F (j + m) := by
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

end AhlbergHoffman.Strict.Improvement.CutExcessStationaryAux
