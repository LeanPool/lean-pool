/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.APhase
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite-density and full measured versions of the S7 proposed audit target.
Unnormalized selected likelihood ratios can exceed the original KL. -/

@[expose] public section
noncomputable section
namespace A62U12
open MeasureTheory
/-- Contribution `u log (u/v)` from a single pair of weights. -/
def entropyTerm (u v : ℝ) := u * Real.log (u/v)
theorem entropy_minorant {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u-v ≤ entropyTerm u v := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hu hv)
  have hm := mul_le_mul_of_nonneg_left h hu.le
  unfold entropyTerm; convert hm using 1; field_simp

theorem selected_pointwise {s u v : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 < u) (hv : 0 < v) :
    s * entropyTerm u v ≤ entropyTerm u v + s*u - (u-v) := by
  have h := mul_le_mul_of_nonneg_left (entropy_minorant hu hv) (sub_nonneg.mpr hs.2)
  nlinarith [mul_nonneg hs.1 hv.le]

theorem thinned_sum {X : Type*} [Fintype X] (U V s : X → ℝ)
    (hU : ∀ x, 0 < U x) (hV : ∀ x, 0 < V x) (hs : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∑ x, U x = ∑ x, V x) :
    (∑ x, s x * entropyTerm (U x) (V x)) ≤
    (∑ x, entropyTerm (U x) (V x)) + ∑ x, s x * U x := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    selected_pointwise (hs x) (hU x) (hV x))
  simpa [Finset.sum_sub_distrib,Finset.sum_add_distrib,hm] using h

theorem thinned_logRatio_le_fullKL_add_selectedMass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U V s : X → ℝ)
    (hu : Integrable U μ) (hv : Integrable V μ)
    (he : Integrable (fun x => entropyTerm (U x) (V x)) μ)
    (hs : AEStronglyMeasurable s μ) (hb : ∀ᵐ x ∂μ, s x ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ᵐ x ∂μ, 0 < U x ∧ 0 < V x) (hm : ∫ x, U x ∂μ = ∫ x, V x ∂μ) :
    (∫ x, s x * entropyTerm (U x) (V x) ∂μ) ≤
      (∫ x, entropyTerm (U x) (V x) ∂μ) + ∫ x, s x * U x ∂μ := by
  have hsb : ∀ᵐ x ∂μ, ‖s x‖ ≤ 1 := hb.mono fun x hx => by
    simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hsu := hu.bdd_mul hs hsb
  have hse := he.bdd_mul hs hsb
  have h := integral_mono_ae hse ((he.add hsu).sub (hu.sub hv))
    (hb.and hp |>.mono fun x ⟨sx,ux,vx⟩ => selected_pointwise sx ux vx)
  change _ ≤ ∫ x, (entropyTerm (U x) (V x) + s x * U x) - (U x - V x) ∂μ at h
  have ha : Integrable (fun x => entropyTerm (U x) (V x) + s x * U x) μ := he.add hsu
  have hd : Integrable (fun x => U x - V x) μ := hu.sub hv
  rw [integral_sub ha hd, integral_add he hsu, integral_sub hu hv,hm] at h
  simpa using h
end A62U12
