/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale comparisons and the normalized error of the joined tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Two-sided growth bounds give a power upper bound below any fixed multiple of (r). -/
theorem compact_scaleR_upper {c D : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : ℝ → ℝ) (r : ℝ), 1 ≤ r → 0 < Q r →
      (∀ l s : ℝ, 1 ≤ l → l ≤ s →
        c * (s / l) ^ (1 / 10 : ℝ) * Q l ≤ Q s ∧ Q s ≤ Real.sqrt (s / l) * Q l) →
      ∀ l : ℝ, 1 ≤ l → l ≤ D * r →
      Q l ≤ K * (l / r) ^ (1 / 10 : ℝ) * Q r := by
  let K := max (1 / c) (Real.sqrt D)
  have hK : 0 < K := (one_div_pos.mpr hc).trans_le (le_max_left ..)
  refine ⟨K, hK, ?_⟩
  intro Q r hr hQ hg l hl hle
  have hr' : 0 < r := by linarith
  have hl' : 0 < l := by linarith
  rcases le_total l r with hlr | hrl
  · have hh := (hg l r hl hlr).1
    have hp : 0 < (l / r) ^ (1 / 10 : ℝ) := by positivity
    have hinv : (r / l) ^ (1 / 10 : ℝ) * (l / r) ^ (1 / 10 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by positivity : 0 ≤ r / l) (by positivity : 0 ≤ l / r)]
      rw [show r / l * (l / r) = 1 by field_simp, Real.one_rpow]
    have hb := mul_le_mul_of_nonneg_right hh hp.le
    rw [show c * (r / l) ^ (1 / 10 : ℝ) * Q l * (l / r) ^ (1 / 10 : ℝ) =
      c * Q l * ((r / l) ^ (1 / 10 : ℝ) * (l / r) ^ (1 / 10 : ℝ)) by ring, hinv, mul_one] at hb
    calc
      Q l ≤ (Q r * (l / r) ^ (1 / 10 : ℝ)) / c :=
        (le_div_iff₀ hc).mpr (by rwa [mul_comm])
      _ = (1 / c) * (l / r) ^ (1 / 10 : ℝ) * Q r := by ring
      _ ≤ _ := by gcongr; exact le_max_left ..
  · have hratiolo : 1 ≤ l / r := (one_le_div hr').mpr hrl
    have hratiohi : l / r ≤ D := (div_le_iff₀ hr').mpr hle
    have hfac : Real.sqrt (l / r) ≤ K * (l / r) ^ (1 / 10 : ℝ) := calc
      _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hratiohi
      _ ≤ K := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right hK.le (Real.one_le_rpow hratiolo (by norm_num))
    exact (hg r l hr hrl).2.trans (mul_le_mul_of_nonneg_right hfac hQ.le)

/-- Turn an endpoint height bound into a bound for the joined-test error. -/
theorem compact_joined_error {C D γ : ℝ}
    (hC : 0 < C) (hD : 1 ≤ D) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20)
    {K : ℝ} (hK : 0 < K) {H₀ : ℝ} (hH₀ : 1 ≤ H₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : PtNorm 1) (t h Z r : ℝ) (o : Vertex 1),
      0 < r → 0 ≤ Z → 0 < scaleR μ r t →
      (∀ l : ℝ, 1 ≤ l → l ≤ 2 * D * r →
        scaleR μ l t ≤ K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t) →
      (∀ M : ℝ, 0 ≤ M → ∀ x y : Vertex 1,
        |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
        profileH μ t h (D * r) x y ≤ H₀ * (1 + M)) →
      ∀ M l : ℝ, 0 ≤ M → 1 ≤ l → l ≤ 2 * D * r → ∀ x y : Vertex 1,
      |scaledY μ t o r x| ≤ M → |scaledY μ t o r y| ≤ M →
      C * (Z + Real.log (profileH μ t h (D * r) x y)) ^ C *
        chiRatio (D * r) r ^ γ * (1 + D * r / l) ^ γ * scaleR μ l t ≤
      A * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ) * (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t := by
  obtain ⟨A₁, hA₁, hlog⟩ := compact_log_error_bound hC hH₀
  obtain ⟨A₂, hA₂, hlen⟩ := compact_length_error_bound hD hγ hγ'
  refine ⟨C * D ^ γ * K * A₁ * A₂, by positivity, ?_⟩
  intro μ t h Z r o hr hZ hQ hq hh M l hM hl hlmax x y hx hy
  have hchi : chiRatio (D * r) r = D := by
    unfold chiRatio
    rw [mul_div_cancel_right₀ _ hr.ne', show r / (D * r) = 1 / D by field_simp]
    exact max_eq_left ((one_div_le_one_div_of_le zero_lt_one hD).trans (by simpa using hD))
  have hl' : 0 < l := by linarith
  have hH : 1 ≤ profileH μ t h (D * r) x y := by
    unfold profileH scaleW
    have hp : 0 ≤ (|lineOffset t h x| + |lineOffset t h y|) / scaleR μ (D * r) t ^ 2 :=
      by positivity
    linarith
  have hxx : 0 < l / r := by positivity
  have hxx' : l / r ≤ 2 * D := (div_le_iff₀ hr).mpr hlmax
  have he := hlen (l / r) hxx hxx'
  rw [show D / (l / r) = D * r / l by field_simp] at he
  rw [hchi]
  calc
    _ ≤ C * (A₁ * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ)) * D ^ γ *
      (1 + D * r / l) ^ γ * (K * (l / r) ^ (1 / 10 : ℝ) * scaleR μ r t) := by
        have hR : 0 ≤ scaleR μ l t := Real.sSup_nonneg fun _ h => h.1.le
        gcongr
        · exact hlog Z M _ hZ hM hH (hh M hM x y hx hy)
        · exact hq l hl hlmax
    _ = (C * D ^ γ * K * A₁) * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ) *
      ((1 + D * r / l) ^ γ * (l / r) ^ (1 / 10 : ℝ)) * scaleR μ r t := by ring
    _ ≤ (C * D ^ γ * K * A₁) * (1 + Z) ^ C * (1 + M) ^ (1 / 2 : ℝ) *
      (A₂ * (l / r) ^ (1 / 20 : ℝ)) * scaleR μ r t := by gcongr
    _ = _ := by ring

end FPPCurvature
