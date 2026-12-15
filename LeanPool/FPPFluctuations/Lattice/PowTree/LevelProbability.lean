/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.PowTree.Maximum
import LeanPool.FPPFluctuations.Lattice.PowTree.Exception

/-! A simultaneous upper envelope at one tree depth. Short edges use prescribed paths.
For long edges the strip comparison is used, with its exceptions charged individually. -/

public section

namespace FPPLattice

open MeasureTheory Set Filter
open scoped ENNReal

theorem powTree_exists_level_envelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A D L Q : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hL : 0 < L) (hQ : 0 < Q) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ {ι : Type*} (I : Finset ι)
      {n m : ℕ}, N ≤ n → 2 ≤ m → m ≤ n → (I.card : ℝ) ≤ n →
      ∀ {d b : ℝ}, 1 ≤ d → (I.card : ℝ) ≤ Real.exp d → 0 < b →
      ∀ (T S : ι → Ω → ℝ) (g : ι → ℝ),
      (∀ i ∈ I, 0 ≤ g i) →
      (∀ i ∈ I, Measurable (T i) ∧ Integrable (T i) P) →
      (∀ i ∈ I, Measurable (S i) ∧ Integrable (S i) P ∧ ∀ ω, 0 ≤ S i ω) →
      (∀ i ∈ I, ∀ x : ℝ, 1 ≤ x →
        P {ω | b * x ^ 2 < T i ω - g i} ≤ ENNReal.ofReal (Real.exp (-x))) →
      (∀ i ∈ I, ∀ x : ℝ, 1 ≤ x →
        P {ω | A * (3 * m + 2) + D * x ^ 2 < S i ω} ≤ ENNReal.ofReal (Real.exp (-x))) →
      (∀ i ∈ I, P {ω | T i ω + L * Real.log m ^ L < S i ω} ≤
        ENNReal.ofReal (Q * (m : ℝ) ^ (-160 : ℝ))) →
      ∃ V : Ω → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤
          K * (b * d ^ 2 + (n : ℝ) ^ (1 / 40 : ℝ) + d ^ 2 + Real.log n ^ L + 1) ∧
        ∀ i ∈ I, ∀ ω, S i ω - g i ≤ V ω := by
  obtain ⟨K₀, hK₀, hmax⟩ := powTree_exists_maximum_envelope P
  obtain ⟨K₁, hK₁, hind⟩ := powTree_integral_indicator_le P
  obtain ⟨N, hN⟩ := eventually_atTop.mp (powTree_eventually_exp_neg_sqrt_le 4)
  let R := (4 * A + 2 * D) * Q + 2 * D * K₁
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K := K₀ + 5 * A + K₀ * D + L + R
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, max N 2, le_max_right .., ?_⟩
  intro ι I n m hn hm hmn hcard d b hd hcard' hb T S g hg hT hS ht hpath hstrip
  have hn₂ : 2 ≤ n := (le_max_right ..).trans hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hm₂ : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hd₂ : 0 ≤ d ^ 2 := sq_nonneg _
  have hnr : 1 ≤ (n : ℝ) ^ (1 / 40 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have hlogpow : 0 ≤ Real.log n ^ L := Real.rpow_nonneg hnlog _
  have hbd : 0 ≤ b * d ^ 2 := mul_nonneg hb.le hd₂
  by_cases hshort : (m : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ)
  · let baseline := A * (3 * (m : ℝ) + 2)
    let Y := fun i ω => S i ω - baseline
    obtain ⟨V, hV, hV₀, hVmean, hVle⟩ := hmax I Y hD hd hcard'
      (fun i hi => (hS i hi).2.1.sub (integrable_const _)) (by
        intro i hi x hx
        simpa only [Y, lt_sub_iff_add_lt, add_comm, baseline] using hpath i hi x hx)
    have hbase : 0 ≤ baseline := by dsimp only [baseline]; positivity
    refine ⟨fun ω => baseline + V ω, (integrable_const _).add hV,
      fun ω => add_nonneg hbase (hV₀ ω), ?_, ?_⟩
    · have hbase' : baseline ≤ (5 * A) * (n : ℝ) ^ (1 / 40 : ℝ) := by
        dsimp only [baseline]
        nlinarith only [mul_le_mul_of_nonneg_left hshort hA.le,
          mul_le_mul_of_nonneg_left hnr hA.le]
      rw [integral_add (integrable_const _) hV]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hK₁ : 5 * A ≤ K := by
        dsimp only [K]
        linarith only [hK₀, hL, hR, mul_pos hK₀ hD]
      have hK₂ : K₀ * D ≤ K := by
        dsimp only [K]
        linarith only [hK₀, hA, hL, hR]
      have h₁ := mul_le_mul_of_nonneg_right hK₁ (zero_le_one.trans hnr)
      have h₂ := mul_le_mul_of_nonneg_right hK₂ hd₂
      nlinarith only [hbase', hVmean, h₁, h₂, mul_nonneg hK.le hbd,
        mul_nonneg hK.le hlogpow, hK]
    · intro i hi ω
      have hh := hVle i hi ω
      change S i ω - baseline ≤ V ω at hh
      linarith only [hh, hg i hi]
  · let B (i : ι) := {ω | T i ω + L * Real.log m ^ L < S i ω}
    have hB (i) (hi : i ∈ I) : MeasurableSet (B i) :=
      measurableSet_lt ((hT i hi).1.add_const _) (hS i hi).1
    have hBprob (i) (hi : i ∈ I) : P.real (B i) ≤ Q * (n : ℝ) ^ (-4 : ℝ) := by
      have hpow : (m : ℝ) ^ (-160 : ℝ) ≤ (n : ℝ) ^ (-4 : ℝ) := by
        calc
          _ ≤ ((n : ℝ) ^ (1 / 40 : ℝ)) ^ (-160 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hnr) (le_of_not_ge hshort) (by
              norm_num)
          _ = _ := by rw [← Real.rpow_mul hn₀.le]; norm_num
      exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mp
        (hstrip i hi)).trans (mul_le_mul_of_nonneg_left hpow hQ.le)
    let U := fun i => (B i).indicator (S i)
    have hU (i) (hi : i ∈ I) : Integrable (U i) P := (hS i hi).2.1.indicator (hB i hi)
    have hU₀ (i) (hi : i ∈ I) (ω) : 0 ≤ U i ω := indicator_nonneg (fun z _ => (hS i hi).2.2 z) ω
    have hexp : Real.exp (-Real.sqrt n) ≤ (n : ℝ) ^ (-4 : ℝ) := hN n ((le_max_left ..).trans hn)
    have humean (i) (hi : i ∈ I) : (∫ ω, U i ω ∂P) ≤ R * (n : ℝ) ^ (-3 : ℝ) := by
      have h := hind (hS i hi).2.1 hD (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁)
        (show 0 ≤ A * (3 * (m : ℝ) + 2) by positivity) (hpath i hi) (hB i hi)
      rw [Real.sq_sqrt hn₀.le] at h
      have ha : A * (3 * (m : ℝ) + 2) + 2 * D * n ≤ (4 * A + 2 * D) * n := by
        have h₂ : (2 : ℝ) ≤ n := hm₂.trans hmn'
        nlinarith only [mul_le_mul_of_nonneg_left hmn' hA.le,
          mul_le_mul_of_nonneg_left h₂ hA.le]
      have he : (n : ℝ) * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (-3 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn₀]
        norm_num
      refine h.trans ?_
      calc
        _ ≤ ((4 * A + 2 * D) * n) * (Q * (n : ℝ) ^ (-4 : ℝ)) +
              2 * D * (n : ℝ) ^ (-4 : ℝ) * K₁ :=
          add_le_add (mul_le_mul ha (hBprob i hi) measureReal_nonneg (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) hK₁)
        _ ≤ _ := by
          have hp : (n : ℝ) ^ (-4 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
          dsimp [R]
          calc
            _ = (4 * A + 2 * D) * Q * ((n : ℝ) * (n : ℝ) ^ (-4 : ℝ)) +
                2 * D * K₁ * (n : ℝ) ^ (-4 : ℝ) := by ring
            _ ≤ _ := by
              rw [he, add_mul]
              have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * D * K₁ by positivity)
              linarith only [hh]
    have hsum : ∑ i ∈ I, ∫ ω, U i ω ∂P ≤ R := by
      calc
        _ ≤ ∑ _i ∈ I, R * (n : ℝ) ^ (-3 : ℝ) := Finset.sum_le_sum humean
        _ = (I.card : ℝ) * (R * (n : ℝ) ^ (-3 : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) * (R * (n : ℝ) ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = R * (n : ℝ) ^ (-2 : ℝ) := by
          rw [mul_left_comm]
          nth_rw 1 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn₀]
          norm_num
        _ ≤ R := by
          calc
            _ ≤ R * 1 := mul_le_mul_of_nonneg_left (by
            simpa only [Real.rpow_zero] using
              Real.rpow_le_rpow_of_exponent_le hn₁ (show (-2 : ℝ) ≤ 0 by norm_num)) hR
            _ = R := mul_one R
    obtain ⟨V, hV, hV₀, hVmean, hVle⟩ := hmax I (fun i ω => T i ω - g i) hb hd hcard'
      (fun i hi => (hT i hi).2.sub (integrable_const _)) ht
    let slack := L * Real.log m ^ L
    have hmLog : 0 ≤ Real.log m := Real.log_nonneg (by linarith only [hm₂])
    have hslack : 0 ≤ slack := mul_nonneg hL.le (Real.rpow_nonneg hmLog _)
    have hslack' : slack ≤ L * Real.log n ^ L :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmLog
        (Real.log_le_log (by linarith only [hm₂]) hmn') hL.le) hL.le
    have hU₁ := integrable_finsetSum I hU
    refine ⟨fun ω => V ω + slack + ∑ i ∈ I, U i ω, (hV.add (integrable_const _)).add hU₁,
      fun ω => add_nonneg (add_nonneg (hV₀ ω) hslack)
        (Finset.sum_nonneg fun i hi => hU₀ i hi ω), ?_, ?_⟩
    · rw [integral_add (f := fun ω => V ω + slack) (g := fun ω => ∑ i ∈ I, U i ω)
        (hV.add (integrable_const _)) hU₁, integral_add hV (integrable_const _), integral_finsetSum
          _ hU]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hK₁ : K₀ ≤ K := by dsimp [K]; linarith only [hA, hL, hR, mul_pos hK₀ hD]
      have hK₂ : L ≤ K := by dsimp [K]; linarith only [hK₀, hA, hR, mul_pos hK₀ hD]
      have hK₃ : R ≤ K := by dsimp [K]; linarith only [hK₀, hA, hL, mul_pos hK₀ hD]
      nlinarith only [hsum, hVmean, hslack', hK₃, mul_le_mul_of_nonneg_right hK₁ hbd,
        mul_le_mul_of_nonneg_right hK₂ hlogpow, mul_nonneg hK.le hd₂,
        mul_nonneg hK.le (zero_le_one.trans hnr)]
    · classical
      intro i hi ω
      have hsum₀ := Finset.sum_nonneg (s := I) fun j hj => hU₀ j hj ω
      by_cases hw : ω ∈ B i
      · have hu : U i ω = S i ω := indicator_of_mem hw _
        have hh := Finset.single_le_sum (f := fun j => U j ω) (fun j hj => hU₀ j hj ω) hi
        linarith only [hu, hh, hV₀ ω, hslack, hg i hi]
      · have hw' : S i ω ≤ T i ω + slack := le_of_not_gt hw
        linarith only [hw', hVle i hi ω, hsum₀]

end FPPLattice
