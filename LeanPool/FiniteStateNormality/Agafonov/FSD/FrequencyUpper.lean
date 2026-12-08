/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SetDimension
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Bernoulli betting and frequency bounds

For Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 5.5 and Corollary 5.6.
A fixed rational wager converts the number of ones in a word directly
into its cross entropy. The same wager covers every stream in a class.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num
open Classical in
private theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

open Classical in
/-- Binary entropy is continuous, including at the two constant frequencies (DLLM 5.5). -/
theorem binaryEntropy_continuous : Continuous binaryEntropy := by
  have h : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
  exact (Real.continuous_mul_log.add (Real.continuous_mul_log.comp h)).neg.div_const _

open Classical in
/-- The entropy of an all-zero or all-one word vanishes (DLLM 5.5). -/
theorem binaryEntropy_endpoints : binaryEntropy 0 = 0 ∧ binaryEntropy 1 = 0 := by
  norm_num [binaryEntropy, binaryCrossEntropy, Real.log_one]

open Classical in
private theorem cross_continuous_left (p : ℝ) :
    Continuous (fun a => binaryCrossEntropy a p) := by
  unfold binaryCrossEntropy
  fun_prop

open Classical in
private theorem cross_mono {p : ℝ} (hp : 0 < p) (hh : p ≤ 1 / 2) :
    Monotone (fun a => binaryCrossEntropy a p) := by
  intro x y hxy
  have hlog : Real.log p ≤ Real.log (1-p) := Real.log_le_log hp (by linarith)
  unfold binaryCrossEntropy
  apply (div_le_div_iff_of_pos_right log_two_pos).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hlog)]

open Classical in
private def bernoulli (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Gambler where
  states := 1
  accounts := 1
  positive := Nat.one_pos
  start := 0
  step _ _ := 0
  bet _ _ := p
  bet_mem _ _ := ⟨hp, hp'⟩
  seed _ := 1
  seed_nonneg _ := zero_le_one

open Classical in
private theorem bernoulli_multiplier (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Word) :
    (bernoulli p hp hp').multiplier (0 : Fin 1) (0 : Fin 1) w =
      2 ^ w.length * p ^ (w.count true) * (1-p) ^ (w.length - w.count true) := by
  induction w with
  | nil => simp [Gambler.multiplier]
  | cons b w ih =>
    have hc := List.count_le_length (a := true) (l := w)
    cases b with
    | false =>
      rw [show (bernoulli p hp hp').multiplier (0 : Fin 1) (0 : Fin 1) (false :: w) =
        2 * (1-p) * (bernoulli p hp hp').multiplier (0 : Fin 1) (0 : Fin 1) w from rfl, ih]
      have he : (false :: w).count true = w.count true := by simp
      rw [he, List.length_cons, show w.length + 1 - w.count true =
        (w.length - w.count true) + 1 by omega, pow_succ, pow_succ]
      ring
    | true =>
      rw [show (bernoulli p hp hp').multiplier (0 : Fin 1) (0 : Fin 1) (true :: w) =
        2 * p * (bernoulli p hp hp').multiplier (0 : Fin 1) (0 : Fin 1) w from rfl, ih]
      have he : (true :: w).count true = w.count true + 1 := by simp
      rw [he, List.length_cons, Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
      ring

open Classical in
private theorem bernoulli_gale (p : ℚ) (hp : 0 < p) (hp' : p < 1) (s : ℝ)
    (S : Sequence) (n : ℕ) (hn : 0 < n) :
    (bernoulli p hp.le hp'.le).gale s (pref S n) =
      (2 : ℝ) ^ ((s - binaryCrossEntropy (oneFrequency S n) p) * n) := by
  let w := pref S n
  have hw : w.length = n := List.length_ofFn
  have hh : w.count true ≤ w.length := List.count_le_length
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < 1 - (p : ℝ) := sub_pos.mpr (by exact_mod_cast hp')
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hone : (bernoulli p hp.le hp'.le).accounts = 1 := rfl
  have hcap : (bernoulli p hp.le hp'.le).capital w =
      2 ^ w.length * p ^ (w.count true) * (1-p) ^ (w.length - w.count true) := by
    rw [Gambler.capital_single _ hone]
    change 1 * (bernoulli p hp.le hp'.le).multiplier (0 : Fin 1) (0 : Fin 1) w = _
    rw [one_mul, bernoulli_multiplier]
  change (2 : ℝ) ^ ((s - 1) * w.length) *
    ((bernoulli p hp.le hp'.le).capital w : ℝ) = _
  rw [hcap, hw]
  push_cast
  unfold binaryCrossEntropy oneFrequency
  change (2 : ℝ) ^ ((s - 1) * n) *
    ((2 : ℝ) ^ n * (p : ℝ) ^ (w.count true) *
      (1 - (p : ℝ)) ^ (n - w.count true)) = _
  simp only [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (p : ℝ),
    ← Real.rpow_natCast (1 - (p : ℝ)), Nat.cast_sub (hw ▸ hh)]
  simp only [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hpR,
    Real.rpow_def_of_pos hqR, ← Real.exp_add]
  congr 1
  field_simp [log_two_pos.ne']
  ring

open Classical in
private theorem dim_le_of_bernoulli {X : Set Sequence} {s t : ℝ} {p : ℚ}
    (hs : 0 ≤ s) (ht : t < s) (hp : 0 < p) (hp' : p < 1)
    (hX : ∀ S ∈ X, ∀ᶠ n : ℕ in atTop, binaryCrossEntropy (oneFrequency S n) p ≤ t) :
    paperDim X ≤ s := by
  refine paperDim_le_of_mem ⟨hs, bernoulli p hp.le hp'.le, ?_⟩
  intro S hS M N
  have hbase : 1 < (2 : ℝ) ^ (s-t) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr ht)
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hbase).eventually (eventually_gt_atTop M)
  have he : ∀ᶠ n : ℕ in atTop, N ≤ n ∧ M < (bernoulli p hp.le hp'.le).gale s (pref S n) := by
    filter_upwards [hX S hS, hg, eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with
      n hc hn hN hn0
    refine ⟨hN, hn.trans_le ?_⟩
    rw [bernoulli_gale p hp hp' s S n hn0, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) (Nat.cast_nonneg n)
  obtain ⟨n, hN, hn⟩ := he.exists
  exact ⟨n, hN, hn⟩

open Classical in
private theorem upperFrequency_eventually {a b : ℝ} (hab : a < b) {S : Sequence}
    (hS : S ∈ UpperFrequency a) : ∀ᶠ n : ℕ in atTop, oneFrequency S n < b := by
  refine eventually_lt_of_limsup_lt (hS.trans_lt hab) ?_
  refine ⟨1, ?_⟩
  change ∀ᶠ n : ℕ in atTop, oneFrequency S n ≤ 1
  apply Filter.Eventually.of_forall
  intro n
  unfold oneFrequency
  by_cases hn : n = 0
  · simp [hn]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
    rw [one_mul]
    exact_mod_cast (show (pref S n).count true ≤
      n from List.count_le_length.trans_eq List.length_ofFn)

open Classical in
/-- Upper-frequency classes have dimension at most the binary entropy (DLLM 5.6). -/
theorem upperFrequency_dim_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    paperDim (UpperFrequency a) ≤ binaryEntropy a := by
  rcases ha'.eq_or_lt with rfl | hah
  · have hhalf : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy binaryCrossEntropy
      have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [he, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      field_simp [log_two_pos.ne']
      ring
    rw [hhalf]
    exact paperDim_le_one _
  apply le_of_forall_pos_le_add
  intro ε hε
  let s := binaryEntropy a + ε
  have hs : binaryEntropy a < s := lt_add_of_pos_right _ hε
  have he : ∀ᶠ x in 𝓝 a, binaryEntropy x < s :=
    binaryEntropy_continuous.continuousAt.eventually (gt_mem_nhds hs)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨p, hap, hp⟩ := exists_rat_btwn (lt_min hah (lt_add_of_pos_right _ hδ))
  have hp0 : 0 < (p : ℝ) := ha.trans_lt hap
  have hph := hp.trans_le (min_le_left _ _)
  have hp1 : (p : ℝ) < 1 := hph.trans (by norm_num)
  have hdist : dist (p : ℝ) a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hap)]
    linarith [hp.trans_le (min_le_right _ _)]
  have hsmall := hnear (y := (p : ℝ)) hdist
  have hent : 0 ≤ binaryEntropy (p : ℝ) := by
    unfold binaryEntropy binaryCrossEntropy
    have h1 := Real.log_nonpos hp0.le hp1.le
    have h2 := Real.log_nonpos (sub_nonneg.mpr hp1.le) (by linarith)
    exact div_nonneg (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le h1,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1.le) h2]) log_two_pos.le
  apply dim_le_of_bernoulli (hent.trans hsmall.le) hsmall
    (by exact_mod_cast hp0) (by exact_mod_cast hp1)
  intro S hS
  exact (upperFrequency_eventually hap hS).mono
    (fun _ hn => cross_mono hp0 hph.le hn.le)

open Classical in
/-- At a rational limiting frequency, Bernoulli betting gives the entropy upper bound (DLLM 5.5). -/
theorem rationalExactFrequency_dim_le (a : ℚ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    paperDim (ExactFrequency (a : ℝ)) ≤ binaryEntropy (a : ℝ) := by
  have hnonneg : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  have hle : (a : ℝ) ≤ 1 := by exact_mod_cast ha'
  apply le_of_forall_pos_le_add
  intro ε hε
  let s := binaryEntropy (a : ℝ) + ε
  have hs : binaryEntropy (a : ℝ) < s := lt_add_of_pos_right _ hε
  have hwager : ∃ p : ℚ, 0 < p ∧ p < 1 ∧ binaryCrossEntropy (a : ℝ) p < s := by
    rcases ha.eq_or_lt with rfl | ha0
    · have hcont : ContinuousAt (fun y : ℝ => -Real.log (1-y) / Real.log 2) 0 := by
        apply ContinuousAt.div_const
        apply ContinuousAt.neg
        exact (Real.continuousAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp
          (continuous_const.sub continuous_id).continuousAt
      have hvalue : s > 0 := by simpa [s, binaryEntropy_endpoints.1] using hε
      have he := hcont.eventually (gt_mem_nhds (by simpa using hvalue))
      obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he
      obtain ⟨p, hp0, hp⟩ := exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1) hδ)
      have hp1 := hp.trans_le (min_le_left _ _)
      refine ⟨p, by exact_mod_cast hp0, by exact_mod_cast hp1, ?_⟩
      have hd : dist (p : ℝ) (0 : ℝ) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp0]
        exact hp.trans_le (min_le_right _ _)
      simpa [binaryCrossEntropy] using hnear (y := (p : ℝ)) hd
    · rcases ha'.eq_or_lt with rfl | ha1
      · have hcont : ContinuousAt (fun y : ℝ => -Real.log y / Real.log 2) 1 :=
          (Real.continuousAt_log one_ne_zero).neg.div_const _
        have hvalue : s > 0 := by simpa [s, binaryEntropy_endpoints.2] using hε
        have he := hcont.eventually (gt_mem_nhds (by simpa using hvalue))
        obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he
        obtain ⟨p, hp, hp1⟩ := exists_rat_btwn
          (max_lt (by norm_num : (0 : ℝ) < 1) (sub_lt_self _ hδ))
        have hp0 := (le_max_left _ _).trans_lt hp
        refine ⟨p, by exact_mod_cast hp0, by exact_mod_cast hp1, ?_⟩
        have hdist : dist (p : ℝ) 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hp1)]
          linarith [(le_max_right _ _).trans_lt hp]
        simpa [binaryCrossEntropy] using hnear (y := (p : ℝ)) hdist
      · exact ⟨a, ha0, ha1, hs⟩
  obtain ⟨p, hp, hp', hsmall⟩ := hwager
  obtain ⟨t, ht, hts⟩ := exists_between hsmall
  have hH : 0 ≤ binaryEntropy (a : ℝ) := by
    unfold binaryEntropy binaryCrossEntropy
    exact div_nonneg (neg_nonneg.mpr (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hnonneg (Real.log_nonpos hnonneg hle))
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
        (Real.log_nonpos (sub_nonneg.mpr hle) (by linarith))))) log_two_pos.le
  apply dim_le_of_bernoulli (hH.trans hs.le) hts hp hp'
  intro S hS
  have hf : Tendsto (oneFrequency S) atTop (𝓝 (a : ℝ)) := hS
  exact ((cross_continuous_left (p : ℝ)).continuousAt.tendsto.comp hf).eventually
    (Iio_mem_nhds ht) |>.mono (fun _ h => le_of_lt h)


end Agafonov.FSD
