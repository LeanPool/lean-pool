/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-! # Scalar Taylor Germ

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.ScalarTaylorGerm
open Set Filter MvPolynomial
open scoped Topology

/-- Ordinary uncentered values, power-series variable is the *increment*
from c. Thus the constant coefficient is the physical value f(c), not zero. -/
@[expose] def jet (c : ℂ) (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c

theorem coeff_jet (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    (jet c f).coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c := by simp [jet]

theorem jet_zero_value (c : ℂ) (f : ℂ → ℂ) : PowerSeries.constantCoeff (jet c f) = f c := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_jet,Nat.factorial_zero,
    Nat.cast_one,inv_one,one_mul,iteratedDeriv_zero]

theorem jet_const (c r : ℂ) : jet c (fun _ => r) = PowerSeries.C r := by
  ext n
  rw [coeff_jet,PowerSeries.coeff_C,iteratedDeriv_const]
  split <;> rename_i h
  · simp [h]
  · simp

theorem jet_add {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    jet c (f+g) = jet c f+jet c g := by
  ext n
  simp only [map_add,coeff_jet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,mul_add]

theorem jet_mul {c : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) :
    jet c (f*g) = jet c f*jet c g := by
  ext n
  simp only [coeff_jet,iteratedDeriv_mul hf.contDiffAt
    hg.contDiffAt,Finset.mul_sum,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem germ_zero_of_jet_zero {c : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f c)
    (h : jet c f = 0) : f =ᶠ[𝓝 c] 0 := by
  apply analyticOrderAt_eq_top.mp
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
  intro i _
  have hc := congrArg (PowerSeries.coeff (R := ℂ) i) h
  simpa [coeff_jet,Nat.factorial_ne_zero] using hc

/-- Native analytic polynomial vanishing is exactly the appropriate
criterion for polynomial independence of uncentered scalar Taylor series;
a coefficientwise zero series cannot be mistaken for a single zero value. -/
theorem poly_jet {ι : Type*} (p : MvPolynomial ι ℂ) {f : ι → ℂ → ℂ} {c : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) c) :
    AnalyticAt ℂ (fun z => eval (fun i => f i z) p) c ∧
    aeval (fun i => jet c (f i)) p = jet c (fun z => eval (fun i => f i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C,MvPolynomial.aeval_C]
    exact ⟨analyticAt_const,(jet_const c a).symm⟩
  | add a b ha hb =>
    simp only [map_add]
    refine ⟨ha.1.add hb.1,?_⟩
    exact (congrArg₂ (·+·) ha.2 hb.2).trans (jet_add ha.1 hb.1).symm
  | mul_X a i ha =>
    simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.aeval_X]
    refine ⟨ha.1.mul (hf i),?_⟩
    exact (congrArg (·*jet c (f i)) ha.2).trans (jet_mul ha.1 (hf i)).symm

theorem independent_series_of_no_germ_relation {ι : Type*} {c : ℂ} (f : ι → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) c)
    (hn : ∀ p : MvPolynomial ι ℂ, (fun z => eval (fun i => f i z) p) =ᶠ[𝓝 c] 0 → p=0) :
    AlgebraicIndependent ℂ (fun i => jet c (f i)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨ha,he⟩ := poly_jet p hf
  exact hn p (germ_zero_of_jet_zero ha (he.symm.trans hp))

end C179Winding.ScalarTaylorGerm
