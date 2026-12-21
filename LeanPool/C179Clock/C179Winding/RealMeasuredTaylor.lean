/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ScalarTaylorGerm
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Real Measured Taylor

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.RealMeasuredTaylor
open C179Winding.ScalarTaylorGerm Set Filter
open scoped Topology

/-- Ordinary uncentered values, power-series variable is the *increment*
from c. Thus the constant coefficient is the physical value f(c), not zero. -/
@[expose] def realJet (c : ℝ) (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n : ℕ => (n.factorial : ℝ)⁻¹ * iteratedDeriv n f c

theorem coeff_realJet (c : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    (realJet c f).coeff n = (n.factorial : ℝ)⁻¹ * iteratedDeriv n f c := by simp [realJet]

theorem realJet_zero_value (c : ℝ) (f : ℝ → ℝ) : PowerSeries.constantCoeff (realJet c f) = f c := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_realJet,Nat.factorial_zero,
    Nat.cast_one,inv_one,one_mul,iteratedDeriv_zero]

theorem realJet_const (c r : ℝ) : realJet c (fun _ => r) = PowerSeries.C r := by
  ext n
  rw [coeff_realJet,PowerSeries.coeff_C,iteratedDeriv_const]
  split <;> rename_i h
  · simp [h]
  · simp

theorem realJet_add {c : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) :
    realJet c (f+g) = realJet c f+realJet c g := by
  ext n
  simp only [map_add,coeff_realJet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem realJet_mul {c : ℝ} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) :
    realJet c (f*g) = realJet c f*realJet c g := by
  ext n
  simp only [coeff_realJet,iteratedDeriv_mul hf.contDiffAt
    hg.contDiffAt,Finset.mul_sum,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

/-- The real subalgebra of functions analytic at the chosen center. -/
@[expose] def analyticFuncs (c : ℝ) : Subalgebra ℝ (ℝ → ℝ) where
  carrier := {f | AnalyticAt ℝ f c}
  add_mem' {f g} (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) := hf.add hg
  mul_mem' {f g} (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) := hf.mul hg
  algebraMap_mem' := fun _ => analyticAt_const

/-- A genuine ring map on the actual real-analytic input functions.
The formal values are complex; no holomorphic extension is selected for guests. -/
@[expose] def realComplexMap (c : ℝ) : analyticFuncs c →+* PowerSeries ℂ where
  toFun f := PowerSeries.map Complex.ofRealHom (realJet c f.val)
  map_one' := by
    change PowerSeries.map Complex.ofRealHom (realJet c (fun _ => 1))=1
    rw [realJet_const,map_one,map_one]
  map_mul' f g := by
    change PowerSeries.map Complex.ofRealHom (realJet c (f.val*g.val))=_
    rw [realJet_mul f.property g.property,map_mul]
  map_zero' := by
    change PowerSeries.map Complex.ofRealHom (realJet c (fun _ => 0))=0
    rw [realJet_const,map_zero,map_zero]
  map_add' f g := by
    change PowerSeries.map Complex.ofRealHom (realJet c (f.val+g.val))=_
    rw [realJet_add f.property g.property,map_add]

private theorem derivative_matches {c : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticAt ℂ F (c : ℂ)) (hf : AnalyticAt ℝ f c)
    (he : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 c] (fun t => (f t : ℂ))) :
    (fun t : ℝ => deriv F (t:ℂ)) =ᶠ[𝓝 c] (fun t => Complex.ofReal (deriv f t)) := by
  have hN : ∀ᶠ t : ℝ in 𝓝 c, AnalyticAt ℂ F (t:ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hF.eventually_analyticAt
  filter_upwards [he.deriv,hN,hf.eventually_analyticAt] with t h h1 h2
  exact h1.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm.trans
    (h.trans h2.differentiableAt.hasDerivAt.ofReal_comp.deriv)

private theorem slices_iterated {c : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticAt ℂ F (c : ℂ)) (hf : AnalyticAt ℝ f c)
    (he : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 c] (fun t => (f t : ℂ))) (n : ℕ) :
    iteratedDeriv n F (c:ℂ) = Complex.ofReal (iteratedDeriv n f c) := by
  induction n generalizing F f with
  | zero => simpa only [iteratedDeriv_zero] using he.eq_of_nhds
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    exact ih hF.deriv hf.deriv (derivative_matches hF hf he)

/-- Every coefficient, not merely the constant term, matches the chosen
holomorphic physical logarithm whenever the measured real germ matches it. -/
theorem physical_holomorphic_equals_real_map {c : ℝ} (f : analyticFuncs c) (F : ℂ → ℂ)
    (hF : AnalyticAt ℂ F (c : ℂ))
    (he : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 c] (fun t => (f.val t : ℂ))) :
    jet (c:ℂ) F = realComplexMap c f := by
  ext n
  change (jet (c:ℂ) F).coeff n = (PowerSeries.map Complex.ofRealHom (realJet c f.val)).coeff n
  rw [PowerSeries.coeff_map,coeff_jet,coeff_realJet,slices_iterated hF f.property he n]
  simp

end C179Winding.RealMeasuredTaylor
