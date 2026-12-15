/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AliasScalar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Tactic

/-! Alias Limit for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace C153.AliasLimit

/-- Rate-independent convergence of generator logarithms for a fixed target and
fixed sector constant. The exponential equality is only pointwise at the
moving target `mu n`; no eigenbranch is selected. -/
theorem tendsto_of_exp_tendsto_and_sector
    (C : ℝ) (ell : ℂ) (mu lam : ℕ → ℂ)
    (hC : 0 ≤ C)
    (hmargin : C * (-ell.re) + |ell.im| < 2 * Real.pi)
    (hmu : Tendsto mu atTop (𝓝 (Complex.exp ell)))
    (hexp : ∀ n, Complex.exp (lam n) = mu n)
    (hsector : ∀ n, |(lam n).im| ≤ C * (-(lam n).re)) :
    Tendsto lam atTop (𝓝 ell) := by
  have hre : Tendsto (fun n => (lam n).re) atTop (𝓝 ell.re) := by
    have hlog : Tendsto (fun n => Real.log ‖mu n‖) atTop
        (𝓝 (Real.log ‖Complex.exp ell‖)) :=
      ((Real.continuousAt_log (by simp)).comp
        continuous_norm.continuousAt).tendsto.comp hmu
    convert hlog using 1
    · ext n
      rw [← hexp n, Complex.norm_exp, Real.log_exp]
    · rw [Complex.norm_exp, Real.log_exp]
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_range_of_tendsto (fun n => (lam n).re) hre).exists_norm_le
  have hb : Bornology.IsBounded (Set.range lam) := by
    apply isBounded_iff_forall_norm_le.2
    refine ⟨R + C * R, ?_⟩
    rintro z ⟨n, rfl⟩
    have hr : |(lam n).re| ≤ R := by
      simpa only [Real.norm_eq_abs] using hR ((lam n).re) ⟨n, rfl⟩
    have hi : |(lam n).im| ≤ C * R :=
      (hsector n).trans (mul_le_mul_of_nonneg_left
        ((neg_le_abs (lam n).re).trans hr) hC)
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨L, -, φ, hφ, hL⟩ :=
    tendsto_subseq_of_bounded hb (fun n => ⟨ns n, rfl⟩)
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop :=
    hns.comp hφ.tendsto_atTop
  have hmu' : Tendsto (fun n => mu (ns (φ n))) atTop (𝓝 (Complex.exp ell)) :=
    hmu.comp hnsφ
  have hExp' : Tendsto (fun n => Complex.exp (lam (ns (φ n)))) atTop
      (𝓝 (Complex.exp L)) :=
    Complex.continuous_exp.tendsto L |>.comp hL
  have hexpL : Complex.exp L = Complex.exp ell := by
    apply tendsto_nhds_unique hExp'
    exact hmu'.congr' (Eventually.of_forall fun n => (hexp (ns (φ n))).symm)
  have hsectorL : |L.im| ≤ C * (-L.re) := by
    apply le_of_tendsto_of_tendsto'
      ((Complex.continuous_im.tendsto L |>.comp hL).abs)
      (((Complex.continuous_re.tendsto L |>.comp hL).neg).const_mul C)
    exact fun n => hsector (ns (φ n))
  have hLeq : L = ell :=
    C153.AliasScalar.eq_of_exp_eq_and_sector_margin ell L C hC hexpL hsectorL hmargin
  rw [hLeq] at hL
  exact ⟨φ, by simpa only [Function.comp_def] using hL⟩


end C153.AliasLimit
