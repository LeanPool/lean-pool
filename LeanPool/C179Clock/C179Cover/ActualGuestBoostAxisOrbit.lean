/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestNoInvariantPlane
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum

/-! Appendix E: Actual Guest Boost Axis Orbit. -/

@[expose] public section
namespace C179Cover

open Matrix Set Module UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem c179_original_guest_nonzero_axis_orbit_span
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (w : CoverVector) (hw : w ≠ 0) :
    Submodule.span ℝ (Set.range (fun g : Λ =>
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w)) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (fun g : Λ =>
    (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w))
  have hGen (g : Λ) : (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w ∈ W :=
    Submodule.subset_span (Set.mem_range_self g)
  have hW (g : Λ) (x : CoverVector) (hx : x ∈ W) :
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec x ∈ W := by
    have hle : W ≤ Submodule.comap (actualDeckMatrix (g : PGL(2, ℝ))).mulVecLin W := by
      apply Submodule.span_le.2
      rintro _ ⟨a, rfl⟩
      change (actualDeckMatrix (g : PGL(2, ℝ))).mulVec
        ((actualDeckMatrix (a : PGL(2, ℝ))).mulVec w) ∈ W
      rw [Matrix.mulVec_mulVec, ← actual_deck_mul, ← Subgroup.coe_mul]
      exact hGen (g * a)
    exact hle hx
  have hwW : w ∈ W := by
    have hh := hGen 1
    rw [Subgroup.coe_one, actual_deck_one, Matrix.one_mulVec] at hh
    exact hh
  rcases original_guest_invariant_submodule_eq_bot_or_top Λ hD W hW with he | he
  · have hh : w ∈ (⊥ : Submodule ℝ CoverVector) := he ▸ hwW
    exact (hw (by simpa using hh)).elim
  · exact he

/-- The spatial axis carried by a native projective transformation in Lorentz coordinates. -/
def c179NativeBoostAxis (q : PGL(2, ℝ)) : CoverVector :=
  (actualDeckMatrix q).mulVec ![0, 1, 0]

theorem c179_native_boost_axis_ne_zero (q : PGL(2, ℝ)) :
    c179NativeBoostAxis q ≠ 0 := by
  intro hzero
  have hi : actualDeckMatrix q⁻¹ * actualDeckMatrix q = 1 := by
    rw [← actual_deck_mul, inv_mul_cancel, actual_deck_one]
  have h := congrArg (actualDeckMatrix q⁻¹).mulVec hzero
  change (actualDeckMatrix q⁻¹).mulVec ((actualDeckMatrix q).mulVec ![0, 1, 0]) =
    (actualDeckMatrix q⁻¹).mulVec 0 at h
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  have h1 := congrFun h (1 : Fin 3)
  change (1 : ℝ) = 0 at h1
  exact one_ne_zero h1

theorem c179_original_guest_three_conjugate_boost_axes
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (q : PGL(2, ℝ)) :
    ∃ (B : Basis (Fin 3) ℝ CoverVector) (g : Fin 3 → Λ),
      ∀ j : Fin 3, (actualDeckMatrix ((g j : PGL(2, ℝ)) * q)).mulVec ![0, 1, 0] = B j := by
  classical
  let S : Set CoverVector := Set.range (fun g : Λ =>
    (actualDeckMatrix (g : PGL(2, ℝ))).mulVec (c179NativeBoostAxis q))
  have hS : (⊤ : Submodule ℝ CoverVector) ≤ Submodule.span ℝ S :=
    (c179_original_guest_nonzero_axis_orbit_span Λ hD
      (c179NativeBoostAxis q) (c179_native_boost_axis_ne_zero q)).ge
  let I : Set CoverVector := (linearIndepOn_empty ℝ id).extend (Set.empty_subset S)
  let B : Basis I ℝ CoverVector := Basis.ofSpan hS
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex B
  have hCard : Fintype.card I = Fintype.card (Fin 3) := by
    rw [← Module.finrank_eq_card_basis B]
    norm_num [CoverVector, Module.finrank_pi]
  let e : I ≃ Fin 3 := Fintype.equivOfCardEq hCard
  have hLabels (j : Fin 3) : ∃ g : Λ,
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec (c179NativeBoostAxis q) = (B.reindex e) j := by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hS ⟨e.symm j, rfl⟩
  let g (j : Fin 3) := Classical.choose (hLabels j)
  refine ⟨B.reindex e, g, ?_⟩
  intro j
  rw [actual_deck_mul, ← Matrix.mulVec_mulVec]
  exact Classical.choose_spec (hLabels j)

end
end C179Cover
