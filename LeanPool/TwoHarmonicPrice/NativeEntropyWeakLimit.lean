/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeEntropyVariational
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular

/-! # The weak limit of the Euler path entropy bounds -/

@[expose] public section

open Filter MeasureTheory InformationTheory Set TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

namespace C201.AppendixB.Path

variable {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [MeasurableSpace X]
  [BorelSpace X]

private theorem boundedTests_ae_approx (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ x, |f x| ≤ b) :
    ∃ g : ℕ → X →ᵇ ℝ,
      (∀ n x, |g n x| ≤ b) ∧ ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable b (ae_of_all _ hbound)
  have hL := memLp_one_iff_integrable.mpr hi
  let T := BoundedContinuousFunction.toLp (α := X) (E := ℝ) 1 μ ℝ
  have hd : DenseRange T := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (hd (hL.toLp f))
  choose u hu using hv
  obtain ⟨seq, _, hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hvlim).exists_seq_tendsto_ae
  have hrepr (n : ℕ) : (v (seq n) : X → ℝ) =ᵐ[μ] u (seq n) := by
    rw [← hu (seq n)]
    exact BoundedContinuousFunction.coeFn_toLp 1 μ ℝ _
  have hap : ∀ᵐ x ∂μ, Tendsto (fun n => u (seq n) x) atTop (𝓝 (f x)) := by
    filter_upwards [hseq, ae_all_iff.2 hrepr, hL.coeFn_toLp] with x hx hrep hfx
    simpa only [hrep, hfx] using hx
  let clip := fun t : ℝ => max (-b) (min t b)
  have hclip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have hclipb (t : ℝ) : |clip t| ≤ b :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let g := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => clip (u (seq n) x))
      (hclip.comp (u (seq n)).continuous) b (fun x => hclipb _)
  refine ⟨g, fun _ _ => hclipb _, hap.mono fun x hx => ?_⟩
  have hfixed : clip (f x) = f x := by
    obtain ⟨hl, hu'⟩ := abs_le.mp (hbound x)
    simp [clip, min_eq_left hu', max_eq_right hl]
  change Tendsto (fun n => clip (u (seq n) x)) atTop (𝓝 (f x))
  exact hfixed ▸ (hclip.continuousAt.tendsto.comp hx)

private theorem klDiv_le_of_continuous_tests (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {C : ℝ≥0∞}
    (H : ∀ f : X →ᵇ ℝ, ENNReal.ofReal (entropyTest P Q f) ≤ C) : klDiv P Q ≤ C := by
  apply klDiv_le_of_all_entropyTests
  intro f hmeas b hbound
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨g, gb, hg⟩ :=
    boundedTests_ae_approx (P + Q) hmeas hB (fun x => (hbound x).trans (le_max_left _ _))
  obtain ⟨hgP, hgQ⟩ := ae_add_measure_iff.mp hg
  have h1 :=
    tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B)
      (fun n => (g n).continuous.aestronglyMeasurable) (integrable_const B)
      (fun n => ae_of_all _ (gb n)) hgP
  have h2 :=
    tendsto_integral_of_dominated_convergence (μ := Q) (fun _ => Real.exp B) (F := fun n x =>
      Real.exp (g n x))
      (fun n => (Real.continuous_exp.comp (g n).continuous).aestronglyMeasurable)
      (integrable_const _)
      (fun n =>
        ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (gb n x)))
      (hgQ.mono fun x hx => Real.continuous_exp.continuousAt.tendsto.comp hx)
  apply le_of_tendsto' (ENNReal.tendsto_ofReal ((h1.sub h2).add_const 1))
  exact fun n => H (g n)

/-- Joint weak lower semicontinuity of native KL for Borel probability laws. It applies
to singular limits and to divergence equal to infinity. -/
theorem klDiv_le_liminf_weak {P Q : ProbabilityMeasure X} {Pₙ Qₙ : ℕ → ProbabilityMeasure X}
    (hP : Tendsto Pₙ atTop (𝓝 P)) (hQ : Tendsto Qₙ atTop (𝓝 Q)) :
    klDiv (P : Measure X) (Q : Measure X) ≤
      liminf (fun n => klDiv (Pₙ n : Measure X) (Qₙ n : Measure X)) atTop := by
  apply klDiv_le_of_continuous_tests
  intro f
  let e : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (f x))
      (Real.continuous_exp.comp f.continuous) (Real.exp ‖f‖) fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (f.norm_coe_le_norm x))
  have hlim :=
    ENNReal.tendsto_ofReal
      (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP f).sub
            (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ e)).add_const
        1)
  calc
    _ = liminf (fun n => ENNReal.ofReal (entropyTest (Pₙ n) (Qₙ n) f)) atTop :=
      hlim.liminf_eq.symm
    _ ≤ _ :=
      liminf_le_liminf <|
        .of_forall fun _ =>
          entropyTest_le_klDiv f.continuous.measurable (fun x => f.norm_coe_le_norm x)

/-- A convergent finite-history entropy budget therefore controls the limiting path laws. -/
theorem klDiv_weak_limit_le_budget {P Q : ProbabilityMeasure X}
    {Pₙ Qₙ : ℕ → ProbabilityMeasure X} {c : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hP : Tendsto Pₙ atTop (𝓝 P))
    (hQ : Tendsto Qₙ atTop (𝓝 Q)) (hc : Tendsto c atTop (𝓝 C))
    (h : ∀ n, klDiv (Pₙ n : Measure X) (Qₙ n : Measure X) ≤ c n) :
    klDiv (P : Measure X) (Q : Measure X) ≤ C :=
  (klDiv_le_liminf_weak hP hQ).trans ((liminf_le_liminf (.of_forall h)).trans_eq hc.liminf_eq)

end C201.AppendixB.Path
