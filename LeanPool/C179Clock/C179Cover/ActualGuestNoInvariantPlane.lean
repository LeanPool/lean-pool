/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestNoInvariantLine
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest No Invariant Plane. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Module A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The linear equivalence sending a Lorentz vector to its Lorentz-pairing functional. -/
def actualGuestLorentzDual : CoverVector ≃ₗ[ℝ] Module.Dual ℝ CoverVector :=
  (LinearEquiv.ofInvolutive guestCovector guest_covector_twice).trans (dotProductEquiv ℝ (Fin 3))

theorem actual_guest_lorentz_dual_apply (w z : CoverVector) :
    actualGuestLorentzDual w z = lorentzPair w z := by
  change dotProduct (guestCovector w) z = lorentzPair w z
  rw [guest_covector_literal, Matrix.vec3_dotProduct]
  change w 0 * z 0 + (-w 1) * z 1 + (-w 2) * z 2 =
    w 0 * z 0 - w 1 * z 1 - w 2 * z 2
  ring

/-- The orthogonal complement of a subspace for the guest Lorentz pairing. -/
def actualGuestLorentzOrthogonal (W : Submodule ℝ CoverVector) : Submodule ℝ CoverVector :=
  W.dualAnnihilator.comap actualGuestLorentzDual.toLinearMap

theorem mem_actual_guest_lorentz_orthogonal (W : Submodule ℝ CoverVector) (w : CoverVector) :
    w ∈ actualGuestLorentzOrthogonal W ↔ ∀ z ∈ W, lorentzPair w z = 0 := by
  change actualGuestLorentzDual w ∈ W.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  simp only [actual_guest_lorentz_dual_apply]

theorem actual_guest_lorentz_orthogonal_finrank (W : Submodule ℝ CoverVector) :
    finrank ℝ W + finrank ℝ (actualGuestLorentzOrthogonal W) = 3 := by
  have hrange : LinearMap.range actualGuestLorentzDual.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 actualGuestLorentzDual.surjective
  have hle : W.dualAnnihilator ≤ LinearMap.range actualGuestLorentzDual.toLinearMap := by
    rw [hrange]
    exact le_top
  have he : finrank ℝ (actualGuestLorentzOrthogonal W) = finrank ℝ W.dualAnnihilator :=
    (Submodule.comap_equiv_self_of_inj_of_le actualGuestLorentzDual.injective hle).finrank_eq
  calc
    finrank ℝ W + finrank ℝ (actualGuestLorentzOrthogonal W) =
        finrank ℝ W + finrank ℝ W.dualAnnihilator := congrArg (fun n => finrank ℝ W + n) he
    _ = finrank ℝ CoverVector := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    _ = 3 := Module.finrank_fin_fun ℝ

theorem actual_guest_lorentz_orthogonal_invariant
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h₀ : 0 ≤ D) (v : ℍ)
    (W : Submodule ℝ CoverVector)
    (hW : ∀ (g : Λ) (z : CoverVector), z ∈ W →
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec z ∈ W)
    (g : Λ) (w : CoverVector) (hw : w ∈ actualGuestLorentzOrthogonal W) :
    (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w ∈ actualGuestLorentzOrthogonal W := by
  apply (mem_actual_guest_lorentz_orthogonal W _).2
  intro z hz
  let y := (actualDeckMatrix ((g⁻¹ : Λ) : PGL(2, ℝ))).mulVec z
  have hy : y ∈ W := hW g⁻¹ z hz
  have hPair := (mem_actual_guest_lorentz_orthogonal W w).1 hw y hy
  have hBack : (actualDeckMatrix (g : PGL(2, ℝ))).mulVec y = z := by
    change (actualDeckMatrix (g : PGL(2, ℝ))).mulVec
      ((actualDeckMatrix ((g⁻¹ : Λ) : PGL(2, ℝ))).mulVec z) = z
    rw [Matrix.mulVec_mulVec, ← actual_deck_mul, Subgroup.coe_inv, mul_inv_cancel,
      actual_deck_one, Matrix.one_mulVec]
  have he := actual_guest_lorentz_invariant Λ hD h₀ v g w y
  rw [hBack] at he
  exact he.trans hPair

private theorem original_guest_no_invariant_finrank_one
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (W : Submodule ℝ CoverVector)
    (hDim : finrank ℝ W = 1)
    (hW : ∀ (g : Λ) (w : CoverVector), w ∈ W →
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w ∈ W) : False := by
  have hNonzero : W ≠ ⊥ := Submodule.one_le_finrank_iff.mp hDim.ge
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hNonzero
  have he := eq_span_singleton_of_mem_of_finrank_eq_one hDim hw hw0
  apply original_guest_no_common_invariant_line Λ hD w hw0
  intro g
  have hg := hW g w hw
  rw [he] at hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hg
  exact ⟨r, hr.symm⟩

theorem original_guest_no_invariant_plane
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (W : Submodule ℝ CoverVector)
    (hDim : finrank ℝ W = 2)
    (hW : ∀ (g : Λ) (w : CoverVector), w ∈ W →
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w ∈ W) : False := by
  let i : ℍ := ⟨⟨0, 1⟩, by norm_num⟩
  obtain ⟨_, hdist⟩ := orbit_net Λ hD i i
  have h₀ : 0 ≤ D := dist_nonneg.trans hdist
  have hSum := actual_guest_lorentz_orthogonal_finrank W
  have hRank : finrank ℝ (actualGuestLorentzOrthogonal W) = 1 := by omega
  exact original_guest_no_invariant_finrank_one Λ hD (actualGuestLorentzOrthogonal W) hRank
    (actual_guest_lorentz_orthogonal_invariant Λ hD h₀ i W hW)

theorem original_guest_invariant_submodule_eq_bot_or_top
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (W : Submodule ℝ CoverVector)
    (hW : ∀ (g : Λ) (w : CoverVector), w ∈ W →
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  by_cases htop : W = ⊤
  · exact Or.inr htop
  have hV : finrank ℝ CoverVector = 3 := Module.finrank_fin_fun ℝ
  have hLow : 1 ≤ finrank ℝ W := Submodule.one_le_finrank_iff.mpr hbot
  have hHigh : finrank ℝ W ≤ 3 := W.finrank_le.trans hV.le
  have hNe : finrank ℝ W ≠ 3 :=
    fun h => htop (Submodule.eq_top_of_finrank_eq (h.trans hV.symm))
  have hCases : finrank ℝ W = 1 ∨ finrank ℝ W = 2 := by omega
  rcases hCases with h | h
  · exact False.elim (original_guest_no_invariant_finrank_one Λ hD W h hW)
  · exact False.elim (original_guest_no_invariant_plane Λ hD W h hW)

end
end C179Cover
