/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorCharacterMartingale

/-! # Native Selector Bounded Sampling -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path

section Sampling
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {U : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℂ} (mg : Martingale M U μ) (T : Ω → ℝ≥0)
  (ht : IsStoppingTime U (fun x => (T x : WithTop ℝ≥0))) (H : ℝ≥0) (bd : ∀ x, T x ≤ H)
  {A : Set Ω} (hA : MeasurableSet[ht.measurableSpace] A)

include ht bd hA mg in
theorem ceiling_test (d : ℝ≥0) (hd : 1 ≤ d) :
    let f x := A.indicator (fun y => M (nativeStoppingCeiling d (T y)) y) x
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ x in A, M (H + 1) x ∂μ := by
  classical
  intro f
  have hpos := zero_lt_one.trans_le hd
  let J (x : Ω) : ℕ := ⌈d * T x⌉₊
  let N : ℕ := ⌈d * H⌉₊ + 1
  let C (j : ℕ) : Set Ω := A ∩ {x | J x = j}
  let r (j : ℕ) := (j : ℝ≥0) / d
  have hJ (x : Ω) : J x < N :=
    Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_of_nonneg_left (bd x) hpos.le))
  have hC (j : ℕ) : MeasurableSet[U (r j)] (C j) :=
    nativeStoppingCeiling_fiber_measurable U T ht hpos hA j
  have cm j := U.le _ _ (hC j)
  have e (g : ℕ → Ω → ℂ) :
    A.indicator (fun x => g (J x) x) = fun x =>
      ∑ j ∈ Finset.range N, (C j).indicator (g j) x := by
    ext x
    by_cases hx : x ∈ A <;> simp [C, Set.indicator, hx, eq_comm, hJ x]
  have h (a : ℕ → ℝ≥0) :
    Integrable (A.indicator (fun x => M (a (J x)) x)) μ ∧
      (∫ x, A.indicator (fun y => M (a (J y)) y) x ∂μ) =
        ∑ j ∈ Finset.range N, ∫ x in C j, M (a j) x ∂μ := by
    rw [e (fun j => M (a j))]
    have u (j : ℕ) (_ : j ∈ Finset.range N) := (mg.integrable (a j)).indicator (cm j)
    refine ⟨integrable_finsetSum _ u, ?_⟩
    rw [integral_finsetSum _ u]
    simp_rw [integral_indicator (cm _)]
  have a := h (fun _ => H + 1)
  rw [integral_indicator (ht.measurableSpace_le _ hA)] at a
  refine ⟨(h r).1, (h r).2.trans (Eq.trans ?_ a.2.symm)⟩
  apply Finset.sum_congr rfl
  intro j hj
  have he : (j : ℝ≥0) ≤ (⌈d * H⌉₊ : ℕ) := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hr : r j ≤ H + 1 :=
    (div_le_div_of_nonneg_right he hpos.le).trans
      ((nativeStoppingCeiling_lt hpos H).le.trans
        (add_le_add_right (inv_le_one_of_one_le₀ hd) H))
  exact mg.setIntegral_eq hr (hC j)

include ht bd hA mg in
theorem bounded_test (c : ∀ x, Continuous (M · x)) (b : ∃ K, ∀ s ≤ H + 1, ∀ x, ‖M s x‖ ≤ K) :
    (∫ x in A, M (T x) x ∂μ) = ∫ x in A, M (H + 1) x ∂μ := by
  obtain ⟨K, hK⟩ := b
  let f (n : ℕ) := A.indicator (fun x => M (nativeStoppingCeiling (n + 1) (T x)) x)
  have e (n : ℕ) := ceiling_test mg T ht H bd hA (n + 1) (by simp)
  have u (n : ℕ) (x : Ω) : ‖f n x‖ ≤ K := by
    have hs : nativeStoppingCeiling (n + 1) (T x) ≤ H + 1 :=
      (nativeStoppingCeiling_lt (by positivity) _).le.trans
        (add_le_add (bd x) (inv_le_one_of_one_le₀ (by simp)))
    by_cases hx : x ∈ A
    · simpa only [f, indicator_of_mem hx] using hK _ hs x
    · simp only [f, indicator_of_notMem hx, norm_zero]
      exact (norm_nonneg _).trans (hK _ hs x)
  have g (x : Ω) : Tendsto (fun n => f n x) atTop (𝓝 (A.indicator (fun y => M (T y) y) x)) := by
    by_cases hx : x ∈ A
    · simp only [f, indicator_of_mem hx]
      exact ((c x).tendsto _).comp (nativeStoppingCeiling_tendsto (T x))
    · simp only [f, indicator_of_notMem hx]
      exact tendsto_const_nhds
  have l :=
    tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => K)
      (fun n => (e n).1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (u n)) (ae_of_all _ g)
  rw [← integral_indicator (ht.measurableSpace_le _ hA)]
  exact tendsto_nhds_unique l (tendsto_const_nhds.congr fun n => (e n).2.symm)
end Sampling
end Restart
end C201.AppendixB.Selector.Common
