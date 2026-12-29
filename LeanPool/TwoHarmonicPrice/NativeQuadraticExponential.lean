/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticOscillation
public import LeanPool.TwoHarmonicPrice.NativeQuadraticPastCell

/-! # Original-filtration exponential martingale from the compensated square -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Complex
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.Levy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {U : ℝ≥0 → Ω → ℝ} {v : ℝ}

theorem original_past_phase (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (hv : 0 ≤ v)
    (h0 : U 0 =ᵐ[P] 0) (hc : ∀ᵐ ω ∂P, Continuous (fun r => U r ω)) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, phase (U t ω) ∂P) =
      (Real.exp (-(v * ((t : ℝ) - (s : ℝ)) / 2)) : ℂ) * (∫ ω in A, phase (U s ω) ∂P) := by
  let b (r : ℝ≥0) := ∫ ω in A, phase (U r ω) ∂P
  let w (r : ℝ≥0) : ℂ := Real.exp (-(v * ((t : ℝ) - (r : ℝ)) / 2))
  let d := gridDate s t
  let g := gridWeight s t U
  let E (n : ℕ) := ∫ ω, g n ω * squareSum (d n) U (n + 1) ω ∂P
  let h (n : ℕ) := v * dt s t n / 2
  have gM (n : ℕ) : Measurable (g n) :=
    gridWeight_measurable s t (fun r => ((hU.stronglyMeasurable r).mono (F.le r)).measurable)
      n
  have gb (n : ℕ) := gridWeight_mem s t U n
  have e0 : Tendsto E atTop (𝓝 0) :=
    weighted_squareSum_tendsto hU hQ h0 hv d (· + 1) (gridDate_mono s t) (gridDate_end hst) g
      gM gb (hc.mono fun _ => gridWeight_tendsto hst)
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using ((dt_zero s t).const_mul v).div_const 2
  have big :
    ∀ᶠ n in atTop, ‖b t - w s * b s‖ ≤ 4 * E n + (v * ((t : ℝ) - (s : ℝ)) / 2) * h n := by
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    let D := d n
    let W (k : ℕ) := w (D k) * b (D k)
    let B (k : ℕ) := ∫ ω, g n ω * (U (D (k + 1)) ω - U (D k) ω) ^ 2 ∂P
    have ti (k : ℕ) (_hk : k ∈ range (n + 1)) :
      Integrable (fun ω => g n ω * (U (D (k + 1)) ω - U (D k) ω) ^ 2) P := by
      have h2 (r : ℝ≥0) :=
        AppendixB.Path.native_martingale_memLp_two_of_square_compensator (B := fun r _ =>
          v * (r : ℝ)) hU hQ (fun _ => integrable_const _) r
      exact
        ((h2 _).sub (h2 _)).integrable_sq.bdd_mul (gM n).aestronglyMeasurable
          (ae_of_all P fun ω => by rw [Real.norm_of_nonneg (gb n ω).1]; exact (gb n ω).2)
    have bd (k : ℕ) (hk : k ∈ range (n + 1)) : ‖W (k + 1) - W k‖ ≤ 4 * B k + (h n) ^ 2 := by
      have mk := gridDate_mono s t n
      have sk : s ≤ D k := gridDate_start s t n ▸ mk (Nat.zero_le k)
      have kr : D (k + 1) ≤ t := gridDate_end hst n ▸ mk (mem_range.mp hk)
      have lag : (D (k + 1) : ℝ) - (D k : ℝ) = dt s t n := gridDate_lag hst n k
      have cell :=
        phase_cell_bound hU hQ hv (mk (Nat.le_succ k)) (F.mono sk _ hA)
          (by rw [lag]; exact hn.le) (g n) (gM n) (gb n)
          (fun ω =>
            min_le_min_left 1
              (le_prefixMax (fun j => |U (D (j + 1)) ω - U (D j) ω|) (mem_range.mp hk)))
      rw [lag] at cell
      have split : w (D k) = w (D (k + 1)) * (Real.exp (-(h n)) : ℂ) := by
        dsimp only [w, h]
        rw [← ofReal_mul, ← Real.exp_add, ← lag]
        apply congrArg Complex.ofReal
        congr 1; ring
      have small : ‖w (D (k + 1))‖ ≤ 1 := by
        dsimp only [w]
        rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (div_nonneg (mul_nonneg hv (sub_nonneg.mpr kr)) (by norm_num))
      change ‖w (D (k + 1)) * b (D (k + 1)) - w (D k) * b (D k)‖ ≤ _
      rw [split, mul_assoc, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) small).trans cell
    have sumB : ∑ k ∈ range (n + 1), B k = E n := by
      rw [← integral_finsetSum _ ti]
      apply integral_congr_ae
      exact ae_of_all P fun ω => (Finset.mul_sum _ _ _).symm
    have time : ((n + 1 : ℕ) : ℝ) * (h n) ^ 2 = (v * ((t : ℝ) - (s : ℝ)) / 2) * h n := by
      dsimp only [h, dt]
      have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have e := (norm_sum_le (range (n + 1)) (fun k => W (k + 1) - W k)).trans (sum_le_sum bd)
    rw [sum_range_sub W, sum_add_distrib, ← mul_sum, sumB, sum_const, card_range,
      nsmul_eq_mul, time] at e
    simpa [W, D, d, gridDate_end hst, gridDate_start, w] using e
  have lim := ((e0.const_mul 4).add (hlim.const_mul (v * ((t : ℝ) - (s : ℝ)) / 2)))
  have bound := le_of_tendsto_of_tendsto tendsto_const_nhds lim big
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [mul_zero, add_zero] using bound))

/-- Full native scalar exponential martingale, with all conditional expectations
taken on the supplied original filtration. -/
theorem exponential_of_square_compensator (hU : Martingale U F P)
    (hQ : Martingale (fun r ω => (U r ω) ^ 2 - v * (r : ℝ)) F P) (hv : 0 ≤ v)
    (h0 : U 0 =ᵐ[P] 0) (hc : ∀ᵐ ω ∂P, Continuous (fun r => U r ω)) :
    Martingale (fun r ω => Complex.exp ((U r ω : ℂ) * I + ((v * (r : ℝ) / 2 : ℝ) : ℂ))) F P := by
  let Z (r : ℝ≥0) (ω : Ω) := Complex.exp ((U r ω : ℂ) * I + ((v * (r : ℝ) / 2 : ℝ) : ℂ))
  let a (r : ℝ≥0) : ℂ := Real.exp (v * (r : ℝ) / 2)
  have e (r : ℝ≥0) (ω : Ω) : Z r ω = a r * phase (U r ω) := by
    dsimp only [Z, a, phase]
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm]
  have Zm (r : ℝ≥0) : StronglyMeasurable[F r] (Z r) := by
    let : MeasurableSpace Ω := F r
    have um := (hU.stronglyMeasurable r).measurable
    apply Measurable.stronglyMeasurable
    unfold Z
    fun_prop
  have Zi (r : ℝ≥0) : Integrable (Z r) P := by
    simp_rw [funext (e r)]
    exact (phase_integrable hU r).const_mul _
  refine ⟨Zm, fun {s t} hst => ?_⟩
  apply Filter.EventuallyEq.symm
  refine
    ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (Zi t) (fun _ _ _ => (Zi s).integrableOn)
      ?_ (Zm s).aestronglyMeasurable
  intro A hA _
  change (∫ ω in A, Z s ω ∂P) = ∫ ω in A, Z t ω ∂P
  simp_rw [e, integral_const_mul]
  rw [original_past_phase hU hQ hv h0 hc hst hA, ← mul_assoc]
  congr 1
  dsimp only [a]
  rw [← ofReal_mul, ← Real.exp_add]
  apply congrArg Complex.ofReal
  congr 1
  ring

end C201.Levy
