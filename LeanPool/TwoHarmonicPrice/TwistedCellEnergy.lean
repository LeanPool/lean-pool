/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Native energy and uniqueness for a twisted positive-density cell

The state is the actual complex scalar and momentum. No process, stationarity,
or boundary-value existence assertion is made here.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Interval ComplexConjugate

namespace C201.AppendixB.CellEnergy

/-- Adds the real momentum–amplitude pairing to half the damping times squared amplitude. -/
def energy (b : ℝ) (f p : ℝ → ℂ) (t : ℝ) : ℝ :=
  (p t * conj (f t)).re + (b / 2) * Complex.normSq (f t)

/-- Adds squared momentum over mobility to the potential-weighted squared amplitude. -/
def dissipation (m : ℝ) (c : ℝ → ℝ) (f p : ℝ → ℂ) (t : ℝ) : ℝ :=
  Complex.normSq (p t) / m + c t * Complex.normSq (f t)

/-- Takes the real pairing of the complex forcing with the scalar solution. -/
def work (g f : ℝ → ℂ) (t : ℝ) : ℝ :=
  (g t * conj (f t)).re

/-- The literal momentum equations, including one-sided endpoint derivatives.
Real scalar multiplication makes explicit that the damping and potential are real. -/
def Solves (m b : ℝ) (c : ℝ → ℝ) (g : ℝ → ℂ) (L : ℝ) (f p : ℝ → ℂ) : Prop :=
  (∀ t ∈ Icc 0 L, HasDerivWithinAt f ((1 / m : ℝ) • p t) (Icc 0 L) t) ∧
    ∀ t ∈ Icc 0 L, HasDerivWithinAt p ((-b / m : ℝ) • p t + (c t) • f t - g t) (Icc 0 L) t

/-- Direct differentiation of the real boundary energy, with no energy premise. -/
theorem energy_hasDerivWithinAt {m b : ℝ} {c : ℝ → ℝ} {g f p : ℝ → ℂ} {L t : ℝ}
    (h : Solves m b c g L f p) (ht : t ∈ Icc 0 L) :
    HasDerivWithinAt (energy b f p) (dissipation m c f p t - work g f t) (Icc 0 L) t := by
  have hf := h.1 t ht
  have hp := h.2 t ht
  have hfr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hfi := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hpr := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hp
  have hpi := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hp
  convert
        ((hpr.mul hfr).add (hpi.mul hfi)).add
          (((hfr.mul hfr).add (hfi.mul hfi)).const_mul (b / 2)) using
        1 <;>
      (try ext x) <;>
    simp [energy, dissipation, work, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Function.comp_def];
  ring

/-- A common unit-complex twist preserves the actual real boundary energy. -/
theorem energy_twist {b L : ℝ} {f p : ℝ → ℂ} {k : ℂ} (hk : Complex.normSq k = 1)
    (hf : f L = k * f 0) (hp : p L = k * p 0) : energy b f p L = energy b f p 0 := by
  simp only [energy, hf, hp, Complex.normSq_mul, hk, one_mul]
  have hprod : k * p 0 * conj (k * f 0) = p 0 * conj (f 0) := by
    calc
      k * p 0 * conj (k * f 0) = (k * conj k) * (p 0 * conj (f 0)) := by
        simp only [map_mul]
        ring
      _ = p 0 * conj (f 0) := by rw [Complex.mul_conj, hk]; simp
  rw [hprod]

/-- Real FTC gives the forced cell's exact integral identity. -/
theorem integral_energy_identity {m b L : ℝ} {c : ℝ → ℝ} {g f p : ℝ → ℂ} (hL : 0 ≤ L)
    (h : Solves m b c g L f p) (hc : ContinuousOn c (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    {k : ℂ} (hk : Complex.normSq k = 1) (hf : f L = k * f 0) (hp : p L = k * p 0) :
    ∫ t in 0..L, dissipation m c f p t - work g f t = 0 := by
  have hfc := HasDerivWithinAt.continuousOn h.1
  have hpc := HasDerivWithinAt.continuousOn h.2
  have hdc : ContinuousOn (fun t ↦ dissipation m c f p t - work g f t) (Icc 0 L) := by
    fun_prop [dissipation, work]
  have hEc : ContinuousOn (energy b f p) (Icc 0 L) := by fun_prop [energy]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hEc]
  · rw [energy_twist hk hf hp, sub_self]
  · intro t ht
    exact
      (energy_hasDerivWithinAt h (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact hdc.intervalIntegrable_of_Icc hL

/-- Positive potential and a unit twist force the homogeneous scalar and momentum
to vanish throughout the entire closed cell, including both endpoints. -/
theorem homogeneous_eq_zero {m b L : ℝ} {c : ℝ → ℝ} {f p : ℝ → ℂ} (hm : 0 < m) (hL : 0 < L)
    (hc : ∀ t ∈ Icc 0 L, 0 < c t) (h : Solves m b c (fun _ ↦ 0) L f p) {k : ℂ}
    (hk : Complex.normSq k = 1) (hf : f L = k * f 0) (hp : p L = k * p 0) :
    ∀ t ∈ Icc 0 L, f t = 0 ∧ p t = 0 := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 L) :
    HasDerivWithinAt (energy b f p) (dissipation m c f p t) (Icc 0 L) t := by
    simpa [work] using energy_hasDerivWithinAt h ht
  have hn (t : ℝ) (ht : t ∈ Icc 0 L) : 0 ≤ dissipation m c f p t :=
    add_nonneg (div_nonneg (Complex.normSq_nonneg _) hm.le)
      (mul_nonneg (hc t ht).le (Complex.normSq_nonneg _))
  have hmono : MonotoneOn (energy b f p) (Icc 0 L) := by
    apply
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L)
        (HasDerivWithinAt.continuousOn hd)
    · intro t ht
      exact (hd t (interior_subset ht)).mono interior_subset
    · intro t ht
      exact hn t (interior_subset ht)
  have hconst (t : ℝ) (ht : t ∈ Icc 0 L) : energy b f p t = energy b f p 0 := by
    apply le_antisymm
    · calc
        energy b f p t ≤ energy b f p L := hmono ht ⟨hL.le, le_rfl⟩ ht.2
        _ = energy b f p 0 := energy_twist hk hf hp
    · exact hmono ⟨le_rfl, hL.le⟩ ht ht.1
  intro t ht
  have hzder : HasDerivWithinAt (energy b f p) 0 (Icc 0 L) t :=
    (hasDerivWithinAt_const t (Icc 0 L) (energy b f p 0)).congr_of_mem hconst ht
  have hz : dissipation m c f p t = 0 :=
    ((hd t ht).derivWithin (uniqueDiffOn_Icc hL t ht)).symm.trans
      (hzder.derivWithin (uniqueDiffOn_Icc hL t ht))
  have hpn := div_nonneg (Complex.normSq_nonneg (p t)) hm.le
  have hfn := mul_nonneg (hc t ht).le (Complex.normSq_nonneg (f t))
  have hpf : Complex.normSq (p t) / m = 0 := by
    dsimp [dissipation] at hz
    linarith
  have hff : c t * Complex.normSq (f t) = 0 := by
    dsimp [dissipation] at hz
    linarith
  constructor
  · exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hff).resolve_left (ne_of_gt (hc t ht)))
  · exact Complex.normSq_eq_zero.mp ((div_eq_zero_iff).mp hpf |>.resolve_right hm.ne')

/-- Gives exp(i n t) at integer frequency n and real time t. -/
def phase (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℝ) * t : ℝ))

theorem phase_normSq (n : ℤ) (t : ℝ) : Complex.normSq (phase n t) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [phase, Complex.norm_exp, Complex.mul_re]

/-- Explicit specialization to rho+eps*n² from the physical mode equation. -/
theorem physical_homogeneous_eq_zero {m b L eps : ℝ} (n : ℤ) (rho : ℝ → ℝ) (hm : 0 < m)
    (hL : 0 < L) (heps : 0 ≤ eps) (hrho : ∀ t ∈ Icc 0 L, 0 < rho t) {f p : ℝ → ℂ}
    (h : Solves m b (fun t ↦ rho t + eps * (n : ℝ) ^ 2) (fun _ ↦ 0) L f p)
    (hf : f L = phase n L * f 0) (hp : p L = phase n L * p 0) :
    ∀ t ∈ Icc 0 L, f t = 0 ∧ p t = 0 := by
  apply homogeneous_eq_zero hm hL _ h (phase_normSq n L) hf hp
  intro t ht
  exact add_pos_of_pos_of_nonneg (hrho t ht) (mul_nonneg heps (sq_nonneg _))

end C201.AppendixB.CellEnergy
