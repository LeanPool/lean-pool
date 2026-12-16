/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntNegative.Finite
import LeanPool.FPPFluctuations.Lattice.IntNegative.Connection
import LeanPool.FPPFluctuations.Lattice.IntNegative.Lengths
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative deviation at every large length

The finite family of cheap durations from the subsequence argument is used
at a fixed fraction of the target length. The blocks and the remainder meet
at the points obtained by rounding the line at cumulative lengths.
-/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

private theorem int_negative_eventually_scale_ge (μ : PtNorm 1) {C : ℝ} (hC : 0 < C)
    (hcompare : ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
      envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t) (B : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → ∀ t : ℝ, |t| ≤ 1 → B ≤ scaleR μ n t := by
  obtain ⟨b, _, hb, _, hbounds⟩ :=
    envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (C * B / b))
  refine ⟨n₀, fun n hn hn₁ t ht => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hB := ((hbounds t (ht.trans (by norm_num)) 1 n le_rfl hn').1).trans
    (hcompare t ht n hn')
  rw [one_pow, mul_one] at hB
  have hsize : C * B ≤ b * (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (hn₀ n hn)
  exact le_of_mul_le_mul_left (hsize.trans hB) hC

private theorem int_negative_scale_le_of_length_le (μ : PtNorm 1) (t : ℝ)
    {r n L : ℕ} (hr : 0 < r) (hn : 0 < n) (hL : 1 ≤ L) (hrn : r ≤ L * n) :
    scaleR μ r t ≤ Real.sqrt L * scaleR μ n t := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLn : n ≤ L * n := by simpa only [one_mul] using Nat.mul_le_mul_right n hL
  have hLnr : (r : ℝ) ≤ (L : ℝ) * n := by exact_mod_cast hrn
  have hLnn : (n : ℝ) ≤ (L : ℝ) * n := by exact_mod_cast hLn
  have hratio := scaleR_le_sqrt_mul μ hn' hLnn t
  rw [mul_div_cancel_right₀ _ hn'.ne'] at hratio
  exact (scaleR_mono μ hr' hLnr t).trans hratio

private theorem int_negative_standard_remainder (P : Measure (Config 1))
    [IsProbabilityMeasure P] (μ : PtNorm 1) {n r L : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hL : 1 ≤ L) (hrn : r ≤ L * n) (t : ℝ) {C A : ℝ} (hA : 0 < A)
    (hcompare : envelopeB μ (1 / 10) 1 r t ≤ C * scaleR μ r t)
    (hC : 0 < C)
    (htail : P {ω | A * (3 : ℝ) ^ 2 * envelopeB μ (1 / 10) 1 r t <
      |(passageTime ω 0 (vtx r (round ((r : ℝ) * t))) : ℝ) - r * slopeCost μ t|} ≤
        ENNReal.ofReal (Real.exp (-3))) :
    3 / 4 ≤ P.real {ω | (passageTime ω 0 (vtx r (round ((r : ℝ) * t))) : ℝ) ≤
      r * slopeCost μ t + (A * 3 ^ 2 * C * Real.sqrt L) * scaleR μ n t} := by
  let z := vtx r (round ((r : ℝ) * t))
  let D := A * 3 ^ 2 * C * Real.sqrt L
  let E := {ω | (passageTime ω 0 z : ℝ) ≤ r * slopeCost μ t + D * scaleR μ n t}
  have hEm : MeasurableSet E := measurableSet_le (measurable_passageTime_real 0 z) measurable_const
  have hthreshold : A * 3 ^ 2 * envelopeB μ (1 / 10) 1 r t ≤ D * scaleR μ n t := calc
    _ ≤ (A * 3 ^ 2) * (C * scaleR μ r t) :=
      mul_le_mul_of_nonneg_left hcompare (by positivity)
    _ = (A * 3 ^ 2 * C) * scaleR μ r t := by ring
    _ ≤ (A * 3 ^ 2 * C) * (Real.sqrt L * scaleR μ n t) :=
      mul_le_mul_of_nonneg_left (int_negative_scale_le_of_length_le μ t hr hn hL hrn)
        (by positivity)
    _ = _ := by dsimp [D]; ring
  have htail' : P Eᶜ ≤ ENNReal.ofReal (Real.exp (-3)) := by
    refine (measure_mono ?_).trans htail
    intro ω hω
    have hg : r * slopeCost μ t + D * scaleR μ n t < (passageTime ω 0 z : ℝ) :=
      lt_of_not_ge hω
    exact hthreshold.trans_lt ((show D * scaleR μ n t <
      (passageTime ω 0 z : ℝ) - r * slopeCost μ t by linarith only [hg]).trans_le (le_abs_self _))
  have hprob := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail'
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Measure.real,
    measureReal_compl hEm, probReal_univ] at hprob
  have hexp : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith only [Real.add_one_le_exp (3 : ℝ)]
  change 3 / 4 ≤ P.real E
  linarith only [hprob, hexp]

private theorem int_negative_repeat_blocks (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (z : ℕ → Vertex 1) (p A : ℝ) (hp : 0 ≤ p) (k : ℕ)
    (hblocks : ∀ j < k, p ≤ P.real {ω | (passageTime ω (z j) (z (j + 1)) : ℝ) ≤ A}) :
    p ^ k ≤ P.real {ω | (passageTime ω (z 0) (z k) : ℝ) ≤ k * A} := by
  induction k with
  | zero =>
    simp only [pow_zero, passageTime_self, NNReal.coe_zero, Nat.cast_zero, zero_mul,
      le_refl, Set.ofPred_true, probReal_univ]
  | succ k ih =>
    have hprefix := ih (fun j hj => hblocks j (Nat.lt_succ_of_lt hj))
    have hlast := hblocks k (Nat.lt_succ_self k)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul hprefix hlast hp measureReal_nonneg).trans
      (int_negative_mul_le_passageTime_bound F P hP (z 0) (z k) (z (k + 1)) (k * A) A)

/-- A uniform negative deviation at every sufficiently large integer length. -/
theorem int_negative_deviation_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_envelope_le_scaleR :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
          envelopeB μ (1 / 10) 1 s t ≤ C * scaleR μ s t)
    (h_int_cheap_subseq_of_envelope_le :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K)
        (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
        (_hcmp : ∀ᶠ j in atTop,
          envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)),
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℚ, 0 < h ∧ ∃ η : ℝ, 0 < η ∧
          ∀ᶠ j in atTop, ENNReal.ofReal η ≤ P (intCheapEvent μ (n (φ j)) (t (φ j)) h η))
    (h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ρ : ℝ) (_hρ : 0 < ρ) (_hρ' : ρ < 1 / 2),
        ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 1 ≤ x →
          P {ω | C * x ^ 2 * envelopeB μ ρ 1 n t <
              |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
            ENNReal.ofReal (Real.exp (-x)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
      ENNReal.ofReal c ≤ P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
        n * slopeCost μ t - c * scaleR μ n t} := by
  obtain ⟨C, hC, hcompare⟩ := h_int_envelope_le_scaleR F hexp hatom P hP μ hμ
  obtain ⟨H, _, hH, η, hη, n₀, hn₀, hcheap⟩ :=
    int_exists_finite_cheap_durations_of_inputs (Adm := Adm) h_int_cheap_subseq_of_envelope_le
      F hexp hatom P hP μ hμ ⟨C, hC, hcompare⟩
  obtain ⟨A, hA, htail⟩ := h_measure_abs_passageTime_round_sub_gt_le_envelopeB_of_atom_lt_half
    F hexp hatom P hP μ hμ (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨L, hL, hlength⟩ := int_negative_duration_bounds H hH
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hε₁ : ε ≤ 1 := min_le_right ..
  obtain ⟨B, hB, hedge⟩ := int_negative_vertical_cost_quantile F hexp P hP (ε / 4)
    (by positivity)
  obtain ⟨n₁, hscale⟩ := int_negative_eventually_scale_ge μ hC hcompare (2 * B / ε)
  let D := A * 3 ^ 2 * C * Real.sqrt L + 1
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_ge ((D + 1) / (ε / 2))
  let M := max 1 (J * L)
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  let K := 2 * M * L
  let p := ε / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith only [hε₁]
  let S := Real.sqrt (2 * (M : ℝ))
  have hS : 0 < S := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    dsimp [S]
    positivity
  let c := min (p ^ K * (1 / 2)) ((2 * S)⁻¹)
  have hc : 0 < c := by dsimp [c]; positivity
  let nmin := max n₀ (max n₁ L)
  have hnmin : 1 ≤ nmin := hn₀.trans (le_max_left ..)
  refine ⟨c, hc, M * nmin, Nat.mul_pos hM hnmin, fun t ht N hNmin => ?_⟩
  let n := N / M
  have hn : nmin ≤ n := (Nat.le_div_iff_mul_le hM).mpr (by
    simpa only [Nat.mul_comm] using hNmin)
  have hn₁' : 1 ≤ n := hnmin.trans hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₁'
  have hnN : M * n ≤ N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self N M
  have hNn : N ≤ 2 * M * n := int_negative_target_le N M hM hn₁'
  let Q := scaleR μ n t
  have hQ : 0 < Q := (scaleR_spec μ hn' t).1
  have hBQ : B ≤ p * Q := by
    have h := (div_le_iff₀ hε).mp (hscale n
      ((le_max_left n₁ L).trans ((le_max_right n₀ _).trans hn)) hn₁' t ht)
    dsimp [p, Q]
    change 2 * B ≤ scaleR μ n t * ε at h
    linarith only [h]
  have hBQ₁ : B ≤ Q := hBQ.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp₁ hQ.le)
  obtain ⟨h, hh, hsuccess⟩ := hcheap t ht n ((le_max_left ..).trans hn)
  let m := intDuration h n
  obtain ⟨hmlo, hmhi⟩ := hlength h hh n ((le_max_right n₁ L).trans ((le_max_right n₀ _).trans hn))
  have hm : 0 < m := by
    by_contra! hzero
    have he : m = 0 := Nat.eq_zero_of_le_zero hzero
    have hbad : n ≤ L * m := hmlo
    rw [he, Nat.mul_zero] at hbad
    omega
  let k := N / m
  let r := N % m
  obtain ⟨hkJ, hkK⟩ := int_negative_block_count hm hmlo hmhi (le_max_right 1 (J * L)) hnN hNn
  have hrm : r < m := Nat.mod_lt _ hm
  have hsplit : k * m + r = N := by
    simpa only [k, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N m
  let Z (a : ℕ) := vtx a (round ((a : ℝ) * t))
  let a := (m : ℝ) * slopeCost μ t - p * Q
  have hbase : ε ≤ P.real {ω | (passageTime ω 0 (Z m) : ℝ) ≤
      (m : ℝ) * slopeCost μ t - ε * Q} := by
    rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal]
    refine (ENNReal.ofReal_le_ofReal (min_le_left η 1)).trans (hsuccess.trans (measure_mono ?_))
    intro ω hω
    exact hω.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left η 1) hQ.le) _)
  have hblocks (j : ℕ) (_hj : j < k) : p ≤
      P.real {ω | (passageTime ω (Z (j * m)) (Z ((j + 1) * m)) : ℝ) ≤ a} := by
    have hadj := int_negative_rounded_passage F P hP B (ε / 4) hedge (j * m) m t
      ((m : ℝ) * slopeCost μ t - ε * Q)
    have hprob : p ≤ P.real {ω | (passageTime ω 0 (Z m) : ℝ) ≤
        (m : ℝ) * slopeCost μ t - ε * Q} - ε / 4 := by
      dsimp [p]
      linarith only [hbase, hε]
    rw [Nat.add_mul, Nat.one_mul]
    refine hprob.trans (hadj.trans (measureReal_mono ?_))
    intro ω hω
    have hab : (m : ℝ) * slopeCost μ t - ε * Q + B ≤ a := by
      have he : ε * Q = 2 * (p * Q) := by dsimp [p]; ring
      dsimp [a]
      linarith only [hBQ, he]
    exact hω.trans hab
  have hZ₀ : Z 0 = 0 := by
    simp only [Z, Nat.cast_zero, zero_mul, round_zero]
    rfl
  have hprefix : p ^ k ≤ P.real {ω | (passageTime ω 0 (Z (k * m)) : ℝ) ≤ k * a} := by
    have h := int_negative_repeat_blocks F P hP (fun j => Z (j * m)) p a hp.le k hblocks
    simpa only [Nat.zero_mul, hZ₀] using h
  have hremainder : 1 / 2 ≤ P.real {ω | (passageTime ω (Z (k * m)) (Z N) : ℝ) ≤
      r * slopeCost μ t + D * Q} := by
    by_cases hr : r = 0
    · have he : k * m = N := by simpa only [hr, Nat.add_zero] using hsplit
      have hnon : 0 ≤ D * Q := mul_nonneg hD.le hQ.le
      simp only [he, hr, passageTime_self, NNReal.coe_zero, Nat.cast_zero, zero_mul, zero_add,
        hnon, Set.ofPred_true, probReal_univ]
      norm_num
    have hr' : 0 < r := Nat.pos_of_ne_zero hr
    have hrr : 1 ≤ (r : ℝ) := by exact_mod_cast hr'
    let A₀ := (r : ℝ) * slopeCost μ t + (A * 3 ^ 2 * C * Real.sqrt L) * Q
    have hrem := int_negative_standard_remainder P μ hn₁' hr' hL (hrm.le.trans hmhi) t
      hA (hcompare t ht r hrr) hC (htail t (ht.trans (by norm_num)) r hr' 3 (by norm_num))
    have hadj := int_negative_rounded_passage F P hP B (ε / 4) hedge (k * m) r t A₀
    rw [hsplit] at hadj
    have hprob : 1 / 2 ≤ P.real {ω | (passageTime ω 0 (Z r) : ℝ) ≤ A₀} - ε / 4 := by
      change 3 / 4 ≤ P.real {ω | (passageTime ω 0 (Z r) : ℝ) ≤ A₀} at hrem
      linarith only [hrem, hε₁]
    refine hprob.trans (hadj.trans (measureReal_mono ?_))
    intro ω hω
    have hbudget : A₀ + B ≤ r * slopeCost μ t + D * Q := by
      dsimp [A₀, D]
      rw [add_mul, one_mul]
      linarith only [hBQ₁]
    exact hω.trans hbudget
  have hcombined : p ^ k * (1 / 2) ≤
      P.real {ω | (passageTime ω 0 (Z N) : ℝ) ≤ k * a + (r * slopeCost μ t + D * Q)} :=
    (mul_le_mul hprefix hremainder (by norm_num) measureReal_nonneg).trans
      (int_negative_mul_le_passageTime_bound F P hP 0 (Z (k * m)) (Z N) _ _)
  have hsave : D + 1 ≤ (k : ℝ) * p := by
    have hJ' : (D + 1) / p ≤ (J : ℝ) := hJ
    have hk' : (J : ℝ) ≤ k := by exact_mod_cast hkJ
    exact (div_le_iff₀ hp).mp (hJ'.trans hk')
  have hcost : (k : ℝ) * a + ((r : ℝ) * slopeCost μ t + D * Q) ≤
      N * slopeCost μ t - Q := by
    have hsplit' : (k : ℝ) * m + r = N := by exact_mod_cast hsplit
    have hcost₁ := mul_le_mul_of_nonneg_right hsave hQ.le
    calc
      _ = ((k : ℝ) * m + r) * slopeCost μ t + D * Q - ((k : ℝ) * p) * Q := by
        dsimp [a]
        ring
      _ ≤ _ := by rw [hsplit']; linarith only [hcost₁]
  have hNscale : scaleR μ N t ≤ S * Q := by
    have hMn : n ≤ M * n := by
      simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ M from hM)
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hMn.trans hnN
    have hNn' : (N : ℝ) ≤ (2 * (M : ℝ)) * n := by exact_mod_cast hNn
    have hratio : (N : ℝ) / n ≤ 2 * M := (div_le_iff₀ hn').mpr hNn'
    exact (scaleR_le_sqrt_mul μ hn' hnN' t).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) hQ.le)
  have hcSave : c * scaleR μ N t < Q := by
    have hcS : c * S ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_right (min_le_right (p ^ K * (1 / 2)) ((2 * S)⁻¹)) hS.le
      calc
        c * S ≤ (2 * S)⁻¹ * S := h
        _ = 1 / 2 := by field_simp [hS.ne']
    calc
      c * scaleR μ N t ≤ (c * S) * Q := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hNscale hc.le
      _ ≤ (1 / 2) * Q := mul_le_mul_of_nonneg_right hcS hQ.le
      _ < Q := by linarith only [hQ]
  have hcProb : c ≤ p ^ k * (1 / 2) :=
    (min_le_left ..).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hp₁ hkK) (by
      norm_num))
  refine (ENNReal.ofReal_le_ofReal (hcProb.trans hcombined)).trans ?_
  rw [ofReal_measureReal]
  apply measure_mono
  intro ω hω
  exact (hω.trans hcost).trans_lt (sub_lt_sub_left hcSave _)

end FPPLattice
