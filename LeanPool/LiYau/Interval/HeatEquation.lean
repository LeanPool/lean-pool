/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.TimeIntegral

/-! # The classical Neumann heat equation for the full series

Extend in the second spatial argument by the same cosines to obtain
ordinary two-sided derivatives even at the endpoints. -/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace LiYau.Interval
noncomputable section

/-- A single cosine term in the kernel row extended to the real line. -/
def rowTerm (n : ℕ) (t : ℝ) (x : X) (z : ℝ) := weight n * wave n t x * cosine n z
/-- The spatial derivative of one term of the extended kernel row. -/
def fluxTerm (n : ℕ) (t : ℝ) (x : X) (z : ℝ) := weight n * wave n t x * flux n z
/-- The Neumann cosine kernel row evaluated at a real spatial coordinate. -/
def row (t : ℝ) (x : X) (z : ℝ) := ∑' n, rowTerm n t x z
/-- The cosine series for the spatial derivative of the extended kernel row. -/
def rowFlux (t : ℝ) (x : X) (z : ℝ) := ∑' n, fluxTerm n t x z
/-- The cosine series for the time derivative of the extended kernel row. -/
def rowTime (t : ℝ) (x : X) (z : ℝ) := ∑' n, -rate n * rowTerm n t x z

lemma row_eq (t : ℝ) (x y : X) : row t x y = kernel t x y := rfl

lemma rowTime_eq (t : ℝ) (x y : X) : rowTime t x y = timeSeries 1 t x y := by
  simp only [timeSeries,timeTerm,pow_one]
  rfl

lemma coefficient_bound (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖weight n * wave n t x‖ ≤ 2 * exp (-t)^n := by
  simpa only [term,show cosine n ((0:X) : ℝ) = 1 by simp [cosine],mul_one] using
    term_bound n ht le_rfl x 0

lemma fluxTerm_bound (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) (z : ℝ) :
    ‖fluxTerm n t x z‖ ≤ timeBound 0 t n + timeBound 1 t n := by
  have hf : 0 ≤ freq n := by unfold freq; positivity
  have h : ‖flux n z‖ ≤ 1 + rate n := by
    rw [flux,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hf,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right hf (abs_sin_le_one _)).trans (by
      unfold rate
      nlinarith [sq_nonneg (freq n - 1)])
  rw [fluxTerm,norm_mul]
  refine (mul_le_mul (coefficient_bound n ht x) h (norm_nonneg _) (by positivity)).trans ?_
  unfold timeBound
  exact le_of_eq (by ring)

lemma rowTime_bound (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) (z : ℝ) :
    ‖-rate n * rowTerm n t x z‖ ≤ timeBound 1 t n := by
  have hr : 0 ≤ rate n := sq_nonneg _
  rw [norm_mul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hr,timeBound,pow_one,rowTerm,norm_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _)
    (show ‖cosine n z‖ ≤ 1 by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans
    (coefficient_bound n ht x)) hr

theorem row_deriv {t : ℝ} (ht : 0 < t) (x : X) (z : ℝ) :
    HasDerivAt (row t x) (rowFlux t x z) z :=
  hasDerivAt_tsum (g := fun n => rowTerm n t x) (g' := fun n => fluxTerm n t x)
    ((timeBound_summable 0 ht).add (timeBound_summable 1 ht))
    (fun n y => (cosine_deriv n y).const_mul _) (fun n y => fluxTerm_bound n ht x y)
    (y₀ := 0) (kernel_summable ht x 0) z

theorem rowFlux_deriv {t : ℝ} (ht : 0 < t) (x : X) (z : ℝ) :
    HasDerivAt (rowFlux t x) (rowTime t x z) z := by
  apply hasDerivAt_tsum (g := fun n => fluxTerm n t x)
    (g' := fun n y => -rate n * rowTerm n t x y) (timeBound_summable 1 ht)
    _ (fun n y => rowTime_bound n ht x y) (y₀ := 0) _ z
  · intro n y
    unfold fluxTerm rowTerm
    convert (flux_deriv n y).const_mul (weight n * wave n t x) using 1
    ring
  · simp [fluxTerm,flux]

theorem row_neumann {t : ℝ} (ht : 0 < t) (x : X) :
    deriv (row t x) 0 = 0 ∧ deriv (row t x) 1 = 0 := by
  rw [(row_deriv ht x 0).deriv,(row_deriv ht x 1).deriv]
  simp [rowFlux,fluxTerm,flux,freq,Real.sin_nat_mul_pi]

theorem kernel_heat_equation {t : ℝ} (ht : 0 < t) (x y : X) :
    deriv (fun s => kernel s x y) t = deriv (deriv (row t x)) y := by
  have he : deriv (row t x) = rowFlux t x := funext fun z => (row_deriv ht x z).deriv
  rw [he,(rowFlux_deriv ht x y).deriv,rowTime_eq,(kernel_hasDerivAt ht x y).deriv]

/-- For each positive time the kernel row belongs to the Neumann
generator domain and its weak Laplacian is the time derivative. -/
theorem kernel_poisson {t : ℝ} (ht : 0 < t) (x : X) :
    ∃ (u : F) (b : H), (∀ᵐ (y : X) ∂volume, form.j u y = kernel t x y) ∧
      (∀ᵐ (y : X) ∂volume, b y = deriv (fun s => kernel s x y) t) ∧ Poisson u b := by
  have hc : Continuous (rowFlux t x) :=
    continuous_iff_continuousAt.mpr fun z => (rowFlux_deriv ht x z).continuousAt
  have hd : Continuous (rowTime t x) := by
    apply continuous_tsum (f := fun n z => -rate n * rowTerm n t x z)
      _ (timeBound_summable 1 ht) (fun n z => rowTime_bound n ht x z)
    intro n
    unfold rowTerm cosine
    fun_prop
  let u := classical _ _ (row_deriv ht x) hc
  let b := embed (restrictFn _ hd)
  have he : ∀ᵐ (y : X) ∂volume, b y = rowTime t x y :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (restrictFn _ hd)
  refine ⟨u,b,classical_value _ _ (row_deriv ht x) hc,?_,?_⟩
  · filter_upwards [he] with y hy
    rw [hy,rowTime_eq,(kernel_hasDerivAt ht x y).deriv]
  have hC : ContDiff ℝ 1 (rowFlux t x) := contDiff_one_iff_deriv.mpr
    ⟨fun z => (rowFlux_deriv ht x z).differentiableAt,by
      rw [show deriv (rowFlux t x) = rowTime t x from funext fun z => (rowFlux_deriv ht x z).deriv]
      exact hd⟩
  have hn := row_neumann ht x
  rw [(row_deriv ht x 0).deriv,(row_deriv ht x 1).deriv] at hn
  refine (poisson_iff u b).mpr ⟨_,hC.contDiffOn.absolutelyContinuousOnInterval,
    hn.1,hn.2,classical_grad _ _ (row_deriv ht x) hc,?_⟩
  filter_upwards [he] with y hy
  exact (rowFlux_deriv ht x y).deriv.trans hy.symm

end
end LiYau.Interval
