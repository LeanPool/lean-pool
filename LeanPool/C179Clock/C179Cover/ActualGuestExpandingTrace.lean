/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualGuestHostTraceGram
public import LeanPool.C179Clock.C179Cover.NativeGuestColumnOrbit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Guest Expanding Trace. -/

@[expose] public section
namespace C179Cover

open Matrix Metric Set UpperHalfPlane A62U5.Deck
open scoped MatrixGroups UpperHalfPlane BigOperators
noncomputable section

theorem c179_original_guest_deck_entry00_unbounded (Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D)
    (C : ℝ) : ∃ g : Λ, C < actualDeckMatrix (g : PGL(2, ℝ)) 0 0 := by
  let v : ℍ := ⟨⟨0, 1⟩, zero_lt_one⟩
  have hv : futurePort v = ![1, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [futurePort, v, UpperHalfPlane.re, UpperHalfPlane.im,
      Matrix.vecHead, Matrix.vecTail]
  let R : ℝ := max C 0 + 1
  have hCR : C < R := by
    have h := le_max_left C (0 : ℝ)
    dsimp only [R]
    linarith
  have hR : 0 < R := by
    have h := le_max_right C (0 : ℝ)
    dsimp only [R]
    linarith
  have h2R : 0 < 2 * R := mul_pos two_pos hR
  have hCl : (0 : ℂ) ∈ closure (Set.range (fun g : Λ => ((g • v : ℍ) : ℂ))) := by
    simpa only [Complex.ofReal_zero] using original_guest_orbit_real_axis_closure Λ hD h0 v 0
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1 hCl ((2 * R)⁻¹) (inv_pos.mpr h2R)
  let z : ℍ := g • v
  have hNorm : ‖(z : ℂ)‖ < (2 * R)⁻¹ := by
    have hDist : dist (0 : ℂ) (z : ℂ) < (2 * R)⁻¹ := hg
    rw [dist_comm, dist_eq_norm, sub_zero] at hDist
    exact hDist
  have hIm : z.im < (2 * R)⁻¹ := lt_of_le_of_lt (Complex.im_le_norm (z : ℂ)) hNorm
  have hSmall : (2 * R) * z.im < 1 :=
    (mul_lt_mul_of_pos_left hIm h2R).trans_eq (mul_inv_cancel₀ h2R.ne')
  have hPort : R < futurePort z 0 := by
    change R < (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)
    apply (lt_div_iff₀ (mul_pos two_pos z.im_pos)).2
    exact (show R * (2 * z.im) < 1 by nlinarith only [hSmall]).trans_le
      (by linarith [sq_nonneg z.re, sq_nonneg z.im])
  have hEntry : actualDeckMatrix (g : PGL(2, ℝ)) 0 0 = futurePort z 0 := by
    have h := congrFun (actual_deck_intertwines (g : PGL(2, ℝ)) v) (0 : Fin 3)
    rw [hv] at h
    change actualDeckMatrix (g : PGL(2, ℝ)) 0 0 = futurePort ((g : PGL(2, ℝ)) • v) 0
    simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three] using h
  exact ⟨g, hCR.trans (hPort.trans_eq hEntry.symm)⟩

theorem c179_original_guest_deck_trace_unbounded (Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D)
    (C : ℝ) : ∃ g : Λ, C < |Matrix.trace (actualDeckMatrix (g : PGL(2, ℝ)))| := by
  classical
  by_contra hNone
  have hAll (g : Λ) : |Matrix.trace (actualDeckMatrix (g : PGL(2, ℝ)))| ≤ C :=
    le_of_not_gt (fun h => hNone ⟨g, h⟩)
  obtain ⟨B, hB⟩ := actual_guest_real_basis_from_original_deck Λ hD
  let E : CoverMatrix := Matrix.single 0 0 1
  let c (i : Fin 9) := B.repr E i
  have hE : (∑ i : Fin 9, c i • B i) = E := B.sum_repr E
  let R := ∑ i : Fin 9, |c i| * C
  have hBound (g : Λ) : actualDeckMatrix (g : PGL(2, ℝ)) 0 0 ≤ R := by
    let X := actualDeckMatrix (g : PGL(2, ℝ))
    let L : CoverMatrix →ₗ[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulRight ℝ X)
    have hSum : X 0 0 = ∑ i : Fin 9, c i * Matrix.trace (B i * X) := by
      calc
        X 0 0 = Matrix.trace (E * X) := by simp only [E, Matrix.trace_single_mul, one_smul]
        _ = L E := rfl
        _ = L (∑ i : Fin 9, c i • B i) := congrArg L hE.symm
        _ = _ := by
          simp only [map_sum, map_smul, smul_eq_mul]
          rfl
    have hTerm (i : Fin 9) : |Matrix.trace (B i * X)| ≤ C := by
      obtain ⟨b, hb⟩ := hB i
      rw [← hb]
      change |Matrix.trace (actualDeckMatrix (b : PGL(2, ℝ)) *
        actualDeckMatrix (g : PGL(2, ℝ)))| ≤ C
      rw [← actual_deck_mul, ← Subgroup.coe_mul]
      exact hAll (b * g)
    change X 0 0 ≤ R
    rw [hSum]
    calc
      _ ≤ |∑ i : Fin 9, c i * Matrix.trace (B i * X)| := le_abs_self _
      _ ≤ ∑ i : Fin 9, |c i * Matrix.trace (B i * X)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ R := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hTerm i) (abs_nonneg _)
  obtain ⟨g, hg⟩ := c179_original_guest_deck_entry00_unbounded Λ hD h0 R
  exact (not_lt_of_ge (hBound g)) hg

theorem c179_normalized_lorentz_trace (A : A62U5.Deck.RGL) :
    Matrix.trace (normalizedLorentz A) =
      (A 0 0 + A 1 1) ^ 2 - A.det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  simp [Matrix.trace, normalizedLorentz, Fin.sum_univ_three]
  ring

private theorem c179_matrix_two_square_trace (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * A) 0 0 + (A * A) 1 1 = (A 0 0 + A 1 1) ^ 2 - 2 * A.det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem c179_original_guest_has_genuine_expanding_trace (Λ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Λ ℍ] {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) :
    ∃ (g : Λ) (A : A62U5.Deck.RGL),
      ProjGenLinGroup.mk A = (g : PGL(2, ℝ)) ∧ A.det.val = 1 ∧ 2 < A 0 0 + A 1 1 := by
  obtain ⟨g, hg⟩ := c179_original_guest_deck_trace_unbounded Λ hD h0 5
  let B := Classical.choose (A62U5.Deck.exists_normalized (g : PGL(2, ℝ)))
  have hB : |B.det.val| = 1 ∧ ProjGenLinGroup.mk B = (g : PGL(2, ℝ)) :=
    Classical.choose_spec (A62U5.Deck.exists_normalized (g : PGL(2, ℝ)))
  have hDets : -(1 : ℝ) ≤ B.det.val ∧ B.det.val ≤ 1 := abs_le.mp hB.1.le
  change 5 < |Matrix.trace (normalizedLorentz B)| at hg
  rw [c179_normalized_lorentz_trace] at hg
  have hLarge : 4 < (B 0 0 + B 1 1) ^ 2 := by
    by_contra h
    have hLe := le_of_not_gt h
    have hPos := sq_nonneg (B 0 0 + B 1 1)
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith [hDets.2], by linarith [hDets.1, hLe]⟩)) hg
  have hBdetSq : (B.det.val) ^ 2 = 1 := by
    calc
      _ = |B.det.val| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [hB.1, one_pow]
  have hDetSq : (B * B).det.val = 1 := by
    rw [map_mul, Units.val_mul]
    simpa only [pow_two] using hBdetSq
  have hTraceSq : (B * B) 0 0 + (B * B) 1 1 =
      (B 0 0 + B 1 1) ^ 2 - 2 * B.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact c179_matrix_two_square_trace (B : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨g * g, B * B, ?_, hDetSq, ?_⟩
  · rw [map_mul, hB.2, Subgroup.coe_mul]
  · rw [hTraceSq]
    linarith [hDets.2]

end
end C179Cover
