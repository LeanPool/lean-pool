/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.EThinning

/-! Exit age against a product exponential reference. The budget carries the
selected intensity, not unconditioned crossing traffic. -/

@[expose] public section
noncomputable section
namespace A62U12
open MeasureTheory
theorem entropy_minorant_zero_ok {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u-v ≤ entropyTerm u v := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]; simp [entropyTerm,hv.le]
  · exact entropy_minorant h hv

theorem exit_age_pointwise {z π c t μ : ℝ} (hz : 0 ≤ z) (hπ : 0 < π) (hc : 0 < c) :
    -entropyTerm z π ≤ c*π*Real.exp (-t/μ) - z - z*Real.log c + z*t/μ := by
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    have hnonneg : 0 ≤ c * π * Real.exp (-t / μ) := by positivity
    simpa [entropyTerm] using hnonneg
  · have hr : 0 < c*π*Real.exp (-t/μ) := by positivity
    have he := entropy_minorant h hr
    simp only [entropyTerm,Real.log_div h.ne' hr.ne',Real.log_mul (mul_pos hc hπ).ne' (Real.exp_pos
      _).ne',
      Real.log_mul hc.ne' hπ.ne',Real.log_exp,Real.log_div h.ne' hπ.ne'] at he ⊢
    simp only [div_eq_mul_inv,neg_mul] at he ⊢; linarith

theorem exit_age_entropy_bound {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (age z π : X → ℝ) {c μ ρ : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hp : ∀ᵐ x ∂ν, 0 ≤ z x ∧ 0 < π x)
    (hz : Integrable z ν) (ht : Integrable (fun x => z x * age x) ν)
    (he : Integrable (fun x => -entropyTerm (z x) (π x)) ν)
    (hr : Integrable (fun x => c * π x * Real.exp (-(age x) / μ)) ν)
    (hmz : ∫ x, z x ∂ν = ρ) (hmt : ∫ x, z x * age x ∂ν = ρ * μ)
    (hmr : ∫ x, c * π x * Real.exp (-(age x) / μ) ∂ν = ρ) :
    (∫ x, -entropyTerm (z x) (π x) ∂ν) ≤ ρ*(1-Real.log c) := by
  have h := integral_mono_ae he (((hr.sub hz).sub (hz.mul_const (Real.log c))).add (ht.div_const μ))
    (hp.mono fun _ h => exit_age_pointwise h.1 h.2 hc)
  have hsub : Integrable (fun x => c*π x*Real.exp (-(age x)/μ) - z x) ν := hr.sub hz
  have hsub' : Integrable (fun x => c*π x*Real.exp (-(age x)/μ) - z x - z x * Real.log c) ν :=
    hsub.sub (hz.mul_const _)
  change _ ≤ ∫ x, c*π x*Real.exp (-(age x)/μ)-z x-z x*Real.log c+(z x*age x)/μ ∂ν at h
  rw [integral_add hsub' (ht.div_const μ), integral_sub hsub (hz.mul_const _), integral_sub hr hz,
    integral_mul_const, integral_div, hmz,hmt,hmr] at h
  field_simp [hμ.ne'] at h ⊢; linarith

theorem passage_fisher_budget {I S L σ ρ Λ μ p : ℝ}
    (hr : 0 < ρ) (hl : 0 < Λ) (hm : 0 < μ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hμ : μ ≤ 1 / ρ) (hL : L ≤ σ + ρ)
    (hS : S ≤ L + ρ * Real.log Λ + ρ * Real.log Λ + ρ * (1 - Real.log (ρ / (μ * p))) - ρ)
    (hF : I ≤ ρ + S / 2) :
    I ≤ σ/2 + ρ*(3/2+Real.log (Λ/ρ)) := by
  have hmp : μ*p ≤ 1/ρ := (mul_le_of_le_one_right hm.le hp1).trans hμ
  have hLog := Real.log_le_log (mul_pos hm hp) hmp
  rw [Real.log_div one_ne_zero hr.ne',Real.log_one,zero_sub] at hLog
  rw [Real.log_div hr.ne' (mul_pos hm hp).ne'] at hS
  rw [Real.log_div hl.ne' hr.ne']
  linarith [mul_le_mul_of_nonneg_left hLog hr.le]
end A62U12
