/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.SecondMoment
import Mathlib.Tactic

/-! Chebyshev's inequality as used for one signed candidate type in Lemma 5.2. -/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace IrregularRegular

/-- If the mean count of events is positive, its lower tail below half the mean
has probability at most `4D/mean`, where `D` bounds the dependence neighborhoods. -/
theorem lower_tail_count_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (dep : ι → Finset ι) (D : ℕ)
    (hD : ∀ i ∈ I, (dep i).card ≤ D)
    (hind : ∀ i ∈ I, ∀ j ∈ I, j ∉ dep i →
      (A i).indicator (1 : Ω → ℝ) ⟂ᵢ[μ] (A j).indicator (1 : Ω → ℝ))
    (hpos : 0 < ∑ i ∈ I, μ.real (A i)) :
    μ {ω | (∑ i ∈ I, (A i).indicator (1 : Ω → ℝ) ω) < (∑ i ∈ I, μ.real (A i)) / 2} ≤
      ENNReal.ofReal (4 * (D : ℝ) / ∑ i ∈ I, μ.real (A i)) := by
  classical
  let f i := (A i).indicator (1 : Ω → ℝ)
  let X ω := ∑ i ∈ I, f i ω
  let m := ∑ i ∈ I, μ.real (A i)
  have hLp (i : ι) : MemLp (f i) 2 μ :=
    (memLp_const (1 : ℝ)).indicator (hA i).nullMeasurableSet
  have hLpX : MemLp X 2 μ := memLp_finsetSum _ (fun i _ => hLp i)
  have hm : μ[X] = m := by
    unfold X m
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    exact sum_congr rfl fun i _ => integral_indicator_one (hA i)
  have hv : Var[X; μ] ≤ (D : ℝ) * m := variance_count_le μ I A hA dep D hD hind
  have hm0 : 0 < m := hpos
  have hsub : {ω | X ω < m / 2} ⊆ {ω | m / 2 ≤ |X ω - μ[X]|} := by
    intro ω hω
    change X ω < m / 2 at hω
    change m / 2 ≤ |X ω - μ[X]|
    rw [hm, abs_of_nonpos (by linarith)]
    linarith
  change μ {ω | X ω < m / 2} ≤ ENNReal.ofReal (4 * (D : ℝ) / m)
  calc
    _ ≤ μ {ω | m / 2 ≤ |X ω - μ[X]|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[X; μ] / (m / 2) ^ 2) := meas_ge_le_variance_div_sq hLpX (by positivity)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((D : ℝ) * m) / (m / 2) ^ 2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
        _ = _ := by field_simp [hm0.ne']; ring

end IrregularRegular
