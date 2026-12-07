/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.StatementsDLLM
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counting words of an exact binary frequency

Dai, Lathrop, Lutz and Mayordomo (2004), Theorem 5.5.
The probability of the exact type is a maximum among the binomial masses
with the same mean. Comparing that maximum with the average avoids
factorial estimates.
-/

@[expose] public section



namespace Agafonov.FSD

open Filter Topology
open scoped BigOperators

open Classical in
private theorem two_pos : (0 : ℝ) < 2 := by norm_num

open Classical in
/-- Boolean membership function of a finite subset. -/
def characteristic {n : ℕ} (t : Finset (Fin n)) (i : Fin n) : Bool :=
  decide (i ∈ t)

open Classical in
private theorem characteristic_injective (n : ℕ) :
    Function.Injective (characteristic (n := n)) := by
  intro t u h
  ext i
  have he := congrFun h i
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp_all [characteristic]

open Classical in
private theorem count_ofFn (n : ℕ) (u : Fin n → Bool) :
    (List.ofFn u).count true = ∑ i, if u i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.count_append, Fin.sum_univ_castSucc, ih]
    cases h : u (Fin.last n) <;> simp

open Classical in
private theorem count_characteristic {n : ℕ} (t : Finset (Fin n)) :
    (List.ofFn (characteristic t)).count true = t.card := by
  rw [count_ofFn, Finset.sum_boole]
  have he : (Finset.univ.filter (fun i => characteristic t i = true)) = t := by
    ext i
    simp [characteristic]
  simp only [he, Nat.cast_id]

open Classical in
/-- Words with a prescribed set size of true positions (DLLM 5.5). -/
def frequencyType (n k : ℕ) : Finset (Fin n → Bool) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).image characteristic

open Classical in
/-- Every member of a binary type has the prescribed number of ones (DLLM 5.5). -/
theorem count_of_mem_frequencyType {n k : ℕ} {u : Fin n → Bool} (hu : u ∈ frequencyType n k) :
    (List.ofFn u).count true = k := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  exact (count_characteristic t).trans (Finset.mem_powersetCard.mp ht).2

open Classical in
private theorem frequencyType_card (n k : ℕ) : (frequencyType n k).card = n.choose k := by
  rw [frequencyType, Finset.card_image_of_injective _ (characteristic_injective n),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

open Classical in
private noncomputable def binomialMass (a : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * a ^ j * (1-a) ^ (n-j)

open Classical in
private theorem binomialMass_nonneg {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (n j : ℕ) :
    0 ≤ binomialMass a n j := by
  unfold binomialMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))
    (pow_nonneg (sub_nonneg.mpr ha') _)

open Classical in
private theorem binomialMass_step (a : ℝ) {n j : ℕ} (hj : j < n) :
    binomialMass a n (j+1) * ((j+1 : ℕ) : ℝ) * (1-a) =
      binomialMass a n j * ((n-j : ℕ) : ℝ) * a := by
  have hc : (n.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ) =
      (n.choose j : ℝ) * ((n-j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  have he : n-j = (n-(j+1))+1 := by omega
  unfold binomialMass
  rw [pow_succ a, he, pow_succ (1-a)]
  calc
    _ = ((n.choose (j+1) : ℝ) * ((j+1 : ℕ) : ℝ)) *
        (a ^ j * a * (1-a) ^ (n-(j+1)) * (1-a)) := by ring
    _ = _ := by rw [hc, he]; ring

open Classical in
private theorem binomialMass_le_mean {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {n k : ℕ} (hkn : k ≤ n) (hk : (k : ℝ) = a * n) (j : ℕ) :
    binomialMass a n j ≤ binomialMass a n k := by
  have hn (j : ℕ) := binomialMass_nonneg ha.le ha'.le n j
  have hfactor (j : ℕ) : 0 < ((j+1 : ℕ) : ℝ) * (1-a) :=
    mul_pos (by positivity) (sub_pos.mpr ha')
  have hstep (i : ℕ) (hi : i < n) :
      binomialMass a n (i+1) * (((i+1 : ℕ) : ℝ) * (1-a)) =
        binomialMass a n i * (((n-i : ℕ) : ℝ) * a) := by
    simpa only [← mul_assoc] using binomialMass_step a hi
  have hinc (i : ℕ) (hi : i < k) : binomialMass a n i ≤ binomialMass a n (i+1) := by
    have hin := hi.trans_le hkn
    have hik : ((i+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
    have hf : ((i+1 : ℕ) : ℝ) * (1-a) ≤ ((n-i : ℕ) : ℝ) * a := by
      push_cast [Nat.cast_sub hin.le]
      push_cast at hik
      linarith
    apply le_of_mul_le_mul_right _ (hfactor i)
    rw [hstep i hin]
    exact mul_le_mul_of_nonneg_left hf (hn i)
  have hdec (i : ℕ) (hi : k ≤ i) : binomialMass a n (i+1) ≤ binomialMass a n i := by
    by_cases hin : i < n
    · have hik : (k : ℝ) ≤ i := by exact_mod_cast hi
      have hf : ((n-i : ℕ) : ℝ) * a ≤ ((i+1 : ℕ) : ℝ) * (1-a) := by
        push_cast [Nat.cast_sub hin.le]
        linarith
      apply le_of_mul_le_mul_right _ (hfactor i)
      rw [hstep i hin]
      exact mul_le_mul_of_nonneg_left hf (hn i)
    · have hz : n.choose (i+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simpa only [binomialMass, hz, Nat.cast_zero, zero_mul] using hn i
  rcases le_total j k with hj | hj
  · have hm : Monotone (fun i : ℕ => binomialMass a n (min i k)) := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases hi : i < k
      · simpa only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hinc i hi
      · simp only [min_eq_right (le_of_not_gt hi),
          min_eq_right ((le_of_not_gt hi).trans (Nat.le_succ i)), le_refl]
    simpa only [min_eq_left hj, min_self] using hm hj
  · exact (antitoneOn_nat_Ici_of_succ_le hdec)
      (by change k ≤ k; exact le_rfl) (by change k ≤ j; exact hj) hj

open Classical in
private theorem binomialMass_at_mean {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {n k : ℕ} (hkn : k ≤ n) (hk : (k : ℝ) = a * n) :
    1 ≤ ((n : ℝ) + 1) * binomialMass a n k := by
  have hsum : (∑ j ∈ Finset.range (n+1), binomialMass a n j) = 1 := by
    calc
      _ = (a + (1-a)) ^ n := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        unfold binomialMass
        ring
      _ = 1 := by rw [show a + (1-a) = 1 by ring, one_pow]
  calc
    1 = _ := hsum.symm
    _ ≤ ∑ _j ∈ Finset.range (n+1), binomialMass a n k :=
      Finset.sum_le_sum fun j _ => binomialMass_le_mean ha ha' hkn hk j
    _ = _ := by simp [nsmul_eq_mul]

open Classical in
private theorem bernoulliMass_at_mean {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {n k : ℕ} (hkn : k ≤ n) (hk : (k : ℝ) = a * n) :
    a ^ k * (1-a) ^ (n-k) = (2 : ℝ) ^ (-(binaryEntropy a) * n) := by
  simp only [← Real.rpow_natCast a, ← Real.rpow_natCast (1-a), Nat.cast_sub hkn]
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos (sub_pos.mpr ha'),
    Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  congr 1
  rw [hk]
  unfold binaryEntropy binaryCrossEntropy
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hl]

open Classical in
private theorem eventually_large_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) + 1 < (2 : ℝ) ^ (δ * n) := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : 0 < Real.log 2 * δ / 2 := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hsmall),
    eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := two_pos.trans_le hnR
  have hb : Real.log (n : ℝ) < (Real.log 2 * δ / 2) * n := (div_lt_iff₀ hn0).mp hn
  have hlog : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul two_pos.ne' hn0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 := Real.log_le_log two_pos hnR
  apply (Real.lt_rpow_iff_log_lt (by positivity) two_pos).2
  linarith

open Classical in
/-- At a rational frequency, some positive block length has more than 2^(sn)
words of that exact type for every s below the entropy (DLLM 5.5). -/
theorem exists_large_frequencyType (a : ℚ) (ha : 0 < (a : ℝ)) (ha' : (a : ℝ) < 1)
    {s : ℝ} (hs : s < binaryEntropy (a : ℝ)) :
    ∃ n k : ℕ, 0 < n ∧ (k : ℝ) = (a : ℝ) * n ∧
      (2 : ℝ) ^ (s * n) < ((frequencyType n k).card : ℝ) := by
  have haq : 0 < a := by exact_mod_cast ha
  have hden : 0 < a.den := a.den_pos
  have hnum : 0 ≤ a.num := (Rat.num_pos.mpr haq).le
  have hratio : (a.num.toNat : ℝ) = (a : ℝ) * a.den := by
    have hdiv : (a.num : ℝ) / (a.den : ℝ) = (a : ℝ) := by exact_mod_cast a.num_div_den
    have he : (a.num.toNat : ℝ) = (a.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
    rw [he]
    exact ((eq_div_iff (by exact_mod_cast hden.ne')).mp hdiv.symm).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_large_power (sub_pos.mpr hs))
  let m := max N 1
  let n := a.den * m
  let k := a.num.toNat * m
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hn : 0 < n := Nat.mul_pos hden hm
  have hNn : N ≤ n := (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ hden)
  have hk : (k : ℝ) = (a : ℝ) * n := by
    simp only [k, n, Nat.cast_mul, hratio, mul_assoc]
  have hkn : k ≤ n := by
    exact_mod_cast (hk.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg n) ha'.le))
  have h := binomialMass_at_mean ha ha' hkn hk
  have hh := bernoulliMass_at_mean ha ha' hkn hk
  have hmass : binomialMass (a : ℝ) n k = (n.choose k : ℝ) *
      (2 : ℝ) ^ (-(binaryEntropy (a : ℝ)) * n) := by
    unfold binomialMass
    rw [mul_assoc, hh]
  rw [hmass] at h
  have hpow : (0 : ℝ) < 2 ^ (-(binaryEntropy (a : ℝ)) * n) :=
    Real.rpow_pos_of_pos two_pos _
  refine ⟨n, k, hn, hk, ?_⟩
  rw [frequencyType_card]
  apply lt_of_mul_lt_mul_right _ hpow.le
  rw [← Real.rpow_add two_pos, show s * (n : ℝ) + -binaryEntropy (a : ℝ) * n =
    -((binaryEntropy (a : ℝ)-s)*n) by ring, Real.rpow_neg two_pos.le]
  have hlarge := hN n hNn
  rw [inv_eq_one_div]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ ((binaryEntropy (a : ℝ)-s)*n))).2
  rw [mul_comm]
  calc
    1 ≤ _ := h
    _ < (2 : ℝ) ^ ((binaryEntropy (a : ℝ)-s)*n) *
        ((n.choose k : ℝ) * (2 : ℝ) ^ (-(binaryEntropy (a : ℝ)) * n)) := by
      apply mul_lt_mul_of_pos_right hlarge
      exact mul_pos (by exact_mod_cast Nat.choose_pos hkn) hpow


end Agafonov.FSD
