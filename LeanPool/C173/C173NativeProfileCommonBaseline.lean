/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRoot
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! # Exact baseline constant root and transport on an equality of native reference laws -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise Call46 RootDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- With zero physical displacement in all three parameters, the
actual B5 real full-state likelihood is exactly one at every path. -/
theorem nativeGraphPathDensity_baseline_eq_one {H : ℝ} (hH : 0 ≤ H)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (p : StatePath ι H) :
    nativeGraphPathDensity G hH p (harmonicGraphMatrix G α κ) T (α,κ,0) = 1 := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G α κ
  have hZ : gibbsNormalizer 0 0 K T ≠ 0 := by
    have h := nativeGraphMixedPartitionJet_nil_pos G hT (α,κ,0) hα hκ le_rfl
    rw [nativeGraphMixedPartitionJet_nil] at h
    exact h.ne'
  have hA : mixedFullAction K K T 0 H (extendPath hH p) = 0 := by
    simp [mixedFullAction,extraForce,Call33.deltaForce,quarticPotential]
  change (gibbsNormalizer 0 0 K T / gibbsNormalizer 0 0 K T) *
    Real.exp (mixedFullAction K K T 0 H (extendPath hH p)) = 1
  rw [hA,Real.exp_zero,div_self hZ,mul_one]

/-- Both native harmonic readout likelihood square roots are represented
by the constant one at the shared baseline; the conditional kernel stays
the actual kernel. -/
theorem nativeGraphConditionalMixedRootJet_baseline_eq_one {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ]
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (y : C(Horizon H, ℝ)) :
    nativeGraphConditionalMixedRootJet G hH μ (harmonicGraphMatrix G α κ) T [] (α,κ,0) y = 1 := by
  let K : ι → ι → ℝ := harmonicGraphMatrix G α κ
  have hN := nativeGraphConditionalMixedRootJet_nil G hH μ K T (α,κ,0) y
  change nativeGraphConditionalMixedRootJet G hH μ K T [] (α,κ,0) y = 1
  rw [hN]
  unfold nativeGraphConditionalMixedJet
  change Real.sqrt (∫ p, nativeGraphPathDensity G hH p K T (α,κ,0) * (1:ℝ) ∂
    condDistrib id (fun p ↦ unweightedReadout.comp p) μ y) = 1
  have hOne (p : StatePath ι H) : nativeGraphPathDensity G hH p K T (α,κ,0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one G hH hα hκ hT p
  simp only [hOne,mul_one,integral_const,probReal_univ,smul_eq_mul,Real.sqrt_one]

variable {Y : Type*} [MeasurableSpace Y]

/-- The identity isometry between L² spaces with equal original measures.
No reweighting and no alternative experiment is involved. -/
def nativeL2EqualLaw (μ ν : Measure Y) (h : μ = ν) : Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 ν := by
  subst ν
  exact ContinuousLinearEquiv.refl ℝ (Lp ℝ 2 μ)

/-- The equal-law identity retains the same almost-everywhere function. -/
theorem nativeL2EqualLaw_ae (μ ν : Measure Y) (h : μ = ν) (f : Lp ℝ 2 μ) :
    nativeL2EqualLaw μ ν h f =ᵐ[ν] (f : Y → ℝ) := by
  subst ν
  rfl

end C173.Call47
