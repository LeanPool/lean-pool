/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleBracketDensity

/-! # Bracket energy bounded by the original time-weighted coefficient error -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal MeasureTheory

namespace C201.AppendixB.Path

variable {Ω ι : Type*} [Fintype ι]

private theorem matrix_quadratic_norm_le (x : ι → ℝ) (D : ι → ι → ℝ) (C : ℝ)
    (hD : ∀ i j, ‖D i j‖ ≤ C) :
    ‖∑ i, ∑ j, x i * x j * D i j‖ ≤ (Fintype.card ι : ℝ)^2 * C * ∑ i, (x i)^2 := by
  let E := ∑ i, (x i)^2
  have e (i : ι) : (x i)^2 ≤ E := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have p (i j : ι) : ‖x i * x j‖ ≤ E := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), e i, e j]
  have b (i j : ι) : ‖x i * x j * D i j‖ ≤ C * E := by
    rw [norm_mul, mul_comm C]
    exact mul_le_mul (p i j) (hD i j) (norm_nonneg _) (sum_nonneg fun i _ => sq_nonneg (x i))
  calc
    _ ≤ ∑ i, ∑ j, ‖x i * x j * D i j‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, C * E :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => b i j
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, pow_two, E]; ring

/-- A bounded matrix density dominates the exact grid moments by the
ordinary left coefficient squares, weighted by literal cell durations. -/
theorem native_martingale_density_grid_energy_le [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ}
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (t : ℕ → ℝ≥0) (tm : Monotone t) (H : ℕ → ι → Ω → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (Hm : ∀ k i, StronglyMeasurable[F (t k)] (H k i))
    (HC : ∀ k i ω, ‖H k i ω‖ ≤ C) (n : ℕ) :
    let d k i := M i (t (k + 1)) - M i (t k)
    (∫ ω, (nativeAdaptedCurrent H d n ω) ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) ^ 2 * K *
        ∑ k ∈ range n, ((t (k + 1) : ℝ) - (t k : ℝ)) * ∫ ω, ∑ i, (H k i ω) ^ 2 ∂P := by
  let d k i := M i (t (k + 1)) - M i (t k)
  let lag k := (t (k + 1) : ℝ) - (t k : ℝ)
  let L := (Fintype.card ι : ℝ) ^ 2 * K
  let E k (ω : Ω) := ∑ i, (H k i ω) ^ 2
  let D k i j (ω : Ω) := ∫ u in (t k : ℝ)..(t (k + 1) : ℝ), a u.toNNReal ω i j
  let Q k (ω : Ω) := ∑ i, ∑ j, H k i ω * H k j ω * D k i j ω
  have lag0 (k : ℕ) : 0 ≤ lag k := sub_nonneg.mpr (tm (Nat.le_succ k))
  have hb (k : ℕ) (ω : Ω) : ‖Q k ω‖ ≤ (L * lag k) * E k ω := by
    have b :=
      matrix_quadratic_norm_le (fun i => H k i ω) (fun i j => D k i j ω) (K * lag k)
        (fun i j => by
          simpa only [D, lag, abs_of_nonneg (lag0 k)] using
            native_martingale_compensator_cell_norm cap i j (t k) (t (k + 1)) ω)
    simpa only [Q, L, E, mul_assoc] using b
  have EI (k : ℕ) : Integrable (E k) P := by
    apply integrable_finsetSum
    intro i _
    have meas := (((Hm k i).mono (F.le (t k))).measurable).pow_const 2
    refine (integrable_const (C ^ 2)).mono' meas.aestronglyMeasurable ?_
    exact
      Eventually.of_forall fun ω => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (HC k i ω) _
  have QI (k : ℕ) : Integrable (Q k) P := by
    have Qm : Measurable (Q k) := by
      apply Finset.measurable_fun_sum
      intro i _
      apply Finset.measurable_fun_sum
      intro j _
      have hD : Measurable (D k i j) := by
        simp only [D, ← native_martingale_compensator_sub am K cap]
        exact
          (native_martingale_compensator_measurable am i j (t (k + 1))).sub
            (native_martingale_compensator_measurable am i j (t k))
      exact
        ((((Hm k i).mono (F.le (t k))).measurable).mul
              (((Hm k j).mono (F.le (t k))).measurable)).mul
          hD
    refine
      ((EI k).const_mul (L * lag k)).mono' Qm.aestronglyMeasurable
        (Eventually.of_forall (hb k))
  have isom := (native_martingale_density_grid_isometry hM hQ am K cap t tm H C hC Hm HC n).2
  change
    (∫ ω, (nativeAdaptedCurrent H d n ω) ^ 2 ∂P) ≤ L * ∑ k ∈ range n, lag k * ∫ ω, E k ω ∂P
  rw [isom, mul_sum]
  apply sum_le_sum
  intro k _
  change (∫ ω, Q k ω ∂P) ≤ L * (lag k * ∫ ω, E k ω ∂P)
  rw [← mul_assoc, ← integral_const_mul]
  exact
    integral_mono (QI k) ((EI k).const_mul (L * lag k))
      (fun ω => (le_abs_self (Q k ω)).trans (hb k ω))

end C201.AppendixB.Path
