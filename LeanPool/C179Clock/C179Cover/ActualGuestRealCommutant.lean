/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestNoInvariantPlane
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Real Commutant. -/

@[expose] public section
namespace C179Cover

open Matrix Set UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem actual_monic_cubic_has_real_root (a b c : ℝ) :
    ∃ r : ℝ, r ^ 3 + a * r ^ 2 + b * r + c = 0 := by
  let B := |a| + |b| + |c| + 1
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hBsq : B ≤ B ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hB hB0.le
  have hBsq1 : 1 ≤ B ^ 2 := hB.trans hBsq
  have hSmall : (|a| + |b| + |c|) * B ^ 2 < B ^ 3 := by
    have hb : |a| + |b| + |c| < B := by
      dsimp only [B]
      linarith
    calc
      _ < B * B ^ 2 := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hB0)
      _ = _ := by ring
  have hRem (u : ℝ) (hu : |u| = B) :
      |a * u ^ 2 + b * u + c| ≤ (|a| + |b| + |c|) * B ^ 2 := by
    have hb : |b| * B ≤ |b| * B ^ 2 := mul_le_mul_of_nonneg_left hBsq (abs_nonneg b)
    have hc : |c| ≤ |c| * B ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hBsq1 (abs_nonneg c)
    calc
      _ ≤ |a * u ^ 2 + b * u| + |c| := abs_add_le _ _
      _ ≤ (|a * u ^ 2| + |b * u|) + |c| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a| * B ^ 2 + |b| * B + |c| := by simp only [abs_mul, abs_pow, hu]
      _ ≤ |a| * B ^ 2 + |b| * B ^ 2 + |c| * B ^ 2 :=
        add_le_add (add_le_add le_rfl hb) hc
      _ = _ := by ring
  let F : ℝ → ℝ := fun u => u ^ 3 + a * u ^ 2 + b * u + c
  have hF : Continuous F :=
    (((continuous_id.pow 3).add (continuous_const.mul (continuous_id.pow 2))).add
      (continuous_const.mul continuous_id)).add continuous_const
  have hPos : 0 < F B := by
    have hp := (neg_le_abs (a * B ^ 2 + b * B + c)).trans
      (hRem B (abs_of_pos hB0))
    dsimp only [F]
    linarith
  have hNeg : F (-B) < 0 := by
    have hn := (le_abs_self (a * (-B) ^ 2 + b * (-B) + c)).trans
      (hRem (-B) (by rw [abs_neg, abs_of_pos hB0]))
    have hCube : (-B) ^ 3 = -(B ^ 3) := by ring
    dsimp only [F]
    rw [hCube]
    linarith
  have hEnds : -B ≤ B := by linarith
  have hzero : (0 : ℝ) ∈ Set.Icc (F (-B)) (F B) := ⟨hNeg.le, hPos.le⟩
  obtain ⟨r, _, hr⟩ := (intermediate_value_Icc hEnds hF.continuousOn) hzero
  exact ⟨r, hr⟩

theorem actual_real_matrix_three_has_eigenvector (A : CoverMatrix) :
    ∃ (r : ℝ) (w : CoverVector), w ≠ 0 ∧ A.mulVec w = r • w := by
  let a := -(A 0 0 + A 1 1 + A 2 2)
  let b := A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 -
    A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1
  let c := -A.det
  have hDet (r : ℝ) : ((r • (1 : CoverMatrix)) - A).det =
      r ^ 3 + a * r ^ 2 + b * r + c := by
    dsimp only [a, b, c]
    simp [Matrix.det_fin_three]; ring
  obtain ⟨r, hroot⟩ := actual_monic_cubic_has_real_root a b c
  have hD : ((r • (1 : CoverMatrix)) - A).det = 0 := (hDet r).trans hroot
  obtain ⟨w, hw, hKer⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := (r • (1 : CoverMatrix)) - A)).mpr hD
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hKer
  exact ⟨r, w, hw, hKer.symm⟩

theorem actual_guest_real_commuting_matrix_scalar
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (A : CoverMatrix)
    (hComm : ∀ g : Λ, A * actualDeckMatrix (g : PGL(2, ℝ)) =
      actualDeckMatrix (g : PGL(2, ℝ)) * A) :
    ∃ r : ℝ, A = r • (1 : CoverMatrix) := by
  obtain ⟨r, w, hw, hEig⟩ := actual_real_matrix_three_has_eigenvector A
  let E := LinearMap.ker ((A - r • (1 : CoverMatrix)).mulVecLin)
  have hE (z : CoverVector) : z ∈ E ↔ A.mulVec z = r • z := by
    change (A - r • (1 : CoverMatrix)).mulVec z = 0 ↔ A.mulVec z = r • z
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hStable (g : Λ) (z : CoverVector) (hz : z ∈ E) :
      (actualDeckMatrix (g : PGL(2, ℝ))).mulVec z ∈ E := by
    let M := actualDeckMatrix (g : PGL(2, ℝ))
    change M.mulVec z ∈ E
    apply (hE _).2
    calc
      A.mulVec (M.mulVec z) = (A * M).mulVec z := Matrix.mulVec_mulVec _ _ _
      _ = (M * A).mulVec z := by rw [show A * M = M * A from hComm g]
      _ = M.mulVec (A.mulVec z) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = r • M.mulVec z := by rw [(hE z).1 hz, Matrix.mulVec_smul]
  have hNonzero : E ≠ ⊥ := by
    intro hb
    have hMem : w ∈ E := (hE w).2 hEig
    rw [hb] at hMem
    exact hw (by simpa using hMem)
  have hTop : E = ⊤ :=
    (original_guest_invariant_submodule_eq_bot_or_top Λ hD E hStable).resolve_left hNonzero
  refine ⟨r, matrix_ext_on_future_ports ?_⟩
  intro v
  have hv : futurePort v ∈ E := by rw [hTop]; exact Submodule.mem_top
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (hE _).1 hv

end
end C179Cover
