/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, and Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, and Shenhao Xu
-/

/- Modified by Lean Pool for its pinned Lean and Mathlib versions. -/

module

public import LeanPool.ExponentialGraph.SublevelInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalInt.Basic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.Interval.BinarySplit
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar

/-! # Integrating one-dimensional sublevel bounds -/

public section
namespace ExponentialGraph
open Set MeasureTheory
open scoped ENNReal

/-- If the sections of a measurable event have measure at most `B`, and the
other variables are restricted to `T`, Fubini bounds its total measure by
`B * μ T`. -/
theorem measure_prod_le_of_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (S : Set (X × Y)) (T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ p ∈ S, p.1 ∈ T) (B : ℝ≥0∞)
    (hB : ∀ x ∈ T, ν (Prod.mk x ⁻¹' S) ≤ B) : μ.prod ν S ≤ B * μ T := by
  classical
  rw [Measure.prod_apply hS]
  have hm : (fun x ↦ ν (Prod.mk x ⁻¹' S)) ≤ T.indicator (fun _ ↦ B) := by
    intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      exact hB x hx
    · rw [Set.indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun y hy ↦ hx (hST (x, y) hy))
      change ν (Prod.mk x ⁻¹' S) ≤ 0
      rw [he, measure_empty]
  exact (lintegral_mono hm).trans_eq (by rw [lintegral_indicator hT, setLIntegral_const])

/-- Uniform first- and second-derivative conditions on a real slice give the
product measure bound for the associated complex-valued sublevel event. -/
theorem measure_complex_sublevel_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : Set X) (hT : MeasurableSet T)
    {F F₁ F₂ : X → ℝ → ℂ} {R L lam η : ℝ}
    (hR : 0 ≤ R) (hL₀ : 0 < L) (hlam : 0 < lam) (hη : 0 ≤ η)
    (hF : Measurable (Function.uncurry F)) (hF₁ : Measurable (Function.uncurry F₁))
    (hd : ∀ x ∈ T, ∀ t ∈ Icc (-R) R, HasDerivAt (F x) (F₁ x t) t)
    (hdd : ∀ x ∈ T, ∀ t ∈ Icc (-R) R, HasDerivAt (F₁ x) (F₂ x t) t)
    (hL : ∀ x ∈ T, ∀ t ∈ Icc (-R) R, ‖F₂ x t‖ ≤ L) :
    μ.prod volume {p : X × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-R) R ∧
      ‖F p.1 p.2‖ ≤ η ∧ lam ≤ ‖F₁ p.1 p.2‖} ≤
      ENNReal.ofReal (8 * (1 + 8 * R * L / lam) * η / lam) * μ T := by
  refine measure_prod_le_of_sections μ volume
    {p : X × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-R) R ∧ ‖F p.1 p.2‖ ≤ η ∧ lam ≤ ‖F₁ p.1 p.2‖}
    T ?_ hT (fun p hp ↦ hp.1) _ ?_
  · exact (hT.preimage measurable_fst).inter ((measurableSet_Icc.preimage measurable_snd).inter
      ((measurableSet_le hF.norm measurable_const).inter
        (measurableSet_le measurable_const hF₁.norm)))
  · intro x hx
    have he : Prod.mk x ⁻¹' {p : X × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-R) R ∧
        ‖F p.1 p.2‖ ≤ η ∧ lam ≤ ‖F₁ p.1 p.2‖} =
        {t ∈ Icc (-R) R | ‖F x t‖ ≤ η ∧ lam ≤ ‖F₁ x t‖} := by
      ext t
      simp [hx]
    rw [he]
    exact volume_complex_sublevel_interval hR hL₀ hlam hη (hd x hx) (hdd x hx) (hL x hx)

end ExponentialGraph
