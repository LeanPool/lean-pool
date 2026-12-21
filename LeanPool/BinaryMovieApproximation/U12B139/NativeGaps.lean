/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B139.OrderedGaps
public import LeanPool.BinaryMovieApproximation.U12B105.ProxyLaw
public import Mathlib.Probability.Independence.Integration

/-! The expectation of actual-skeleton transition weights over the literal
ordered epochs is the native Poissonized transition weight at each gap. -/

@[expose] public section
namespace U12B139
open Finset Set MeasureTheory ProbabilityTheory A62U12 A62U12.Path A62U12.Flow
  A62U12.Ideal U12B105
open scoped NNReal ENNReal
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem gap_factor {m : ℕ} {T : ℝ} (a : Partition m T) (T0 : 0 < T) (h : ℝ)
    (F : Fin (m + 1) → ℕ → ℝ≥0∞) :
    (∫⁻ ω, ∏ i, F i (gaps a ω i) ∂epochLaw (T / h).toNNReal) =
      ∏ i, ∫⁻ n, F i n ∂poissonMeasure ((width a i) / h).toNNReal := by
  let P (i : Fin (m + 1)) := poissonMeasure ((width a i) / h).toNNReal
  have mF (i : Fin (m + 1)) : Measurable (F i) := measurable_of_countable _
  have mp : Measurable (fun w : Fin (m + 1) → ℕ => ∏ i, F i (w i)) :=
    Finset.measurable_prod _ (fun i _ => (mF i).comp (measurable_pi_apply i))
  rw [← lintegral_map mp (gaps_meas a), ordered_gaps_law a T0 h]
  let : ∀ i, IsProbabilityMeasure (P i) := fun _ => inferInstance
  have ind : iIndepFun (fun i (w : Fin (m + 1) → ℕ) => F i (w i)) (Measure.pi P) :=
    iIndepFun_pi (fun i => (mF i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ ind
      (fun i => (mF i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  exact (measurePreserving_eval P i).lintegral_comp (mF i)

/-- This is the joint gap factor for a *fixed hidden chain of states*, not
just individual increment marginals. It is a numerical identity under the
same retained-clock law used in finite observed playback. -/
theorem native_gap_factor (C : Rival X) {m : ℕ} {T : ℝ} (a : Partition m T) (T0 : 0 < T)
    {h : ℝ} (hh : 0 < h) (x : Fin (m + 2) → X) :
    (∫⁻ ω,∏ i,ENNReal.ofReal ((sampledKernel C h^(gaps a ω i)) (x i.castSucc) (x i.succ))
        ∂epochLaw (T/h).toNNReal) =
      ∏ i,ENNReal.ofReal (propM (generatorQ (retimedRival C h hh)) (width a i) (x i.castSucc)
        (x i.succ)) := by
  rw [gap_factor a T0 h (fun i n=>ENNReal.ofReal ((sampledKernel C h^n) (x i.castSucc) (x i.succ)))]
  exact Finset.prod_congr rfl (fun i _=>(poisson_count_integral C hh (width_nonneg a i) _ _).symm)

end
end U12B139
