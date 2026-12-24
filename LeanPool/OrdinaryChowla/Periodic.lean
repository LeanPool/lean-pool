/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.Data.Nat.Periodic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Periodic weights in ordinary Chowla correlations

We use disjoint translates of a finite pattern. Shift Chowla gives asymptotic
orthogonality of the products on those translates. Choosing the separation
to be a multiple of the period keeps the weight unchanged.
-/

@[expose] public section
open Filter Finset
open scoped Topology BigOperators

namespace Chowla

namespace PeriodicAux

/-- The unweighted product read at a positive index. -/
noncomputable def word (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ h ∈ s, L (n + h)

lemma abs_word (s : Finset ℕ) {n : ℕ} (hn : 0 < n) : |word s n| = 1 := by
  rw [word, abs_prod]
  refine prod_eq_one fun h _ ↦ ?_
  simp [L, ArithmeticFunction.liouville_apply (show n + h ≠ 0 by omega), abs_pow]

lemma mean_sum (K N : ℕ) (f : ℕ → ℕ → ℝ) :
    mean N (fun n => ∑ i ∈ range K, f i n) = ∑ i ∈ range K, mean N (f i) := by
  unfold mean
  rw [sum_comm, sum_div]

/-- Fixed displacements change a bounded ordinary mean by two short end sums. -/
lemma shift_error (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, 0 < n → |f n| ≤ C) (a : ℕ) :
    Tendsto (fun N => mean N (fun n => f (n + a)) - mean N f) atTop (𝓝 0) := by
  let F (n : ℕ) := f (n + 1)
  have bound (b : ℕ) : |∑ i ∈ range a, F (b + i)| ≤ (a : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_card_nsmul (range a) (fun i => |F (b + i)|) C
      (fun i _ => hf _ (Nat.succ_pos _))
    simpa only [card_range, nsmul_eq_mul] using h
  refine squeeze_zero_norm (fun N ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat ((a : ℝ) * C + (a : ℝ) * C))
  have h := sum_range_add F a N
  rw [Nat.add_comm a N, sum_range_add F N a] at h
  have heq :
      (∑ i ∈ range N, f (i + 1 + a)) - (∑ i ∈ range N, f (i + 1)) =
      (∑ i ∈ range a, F (N + i)) - (∑ i ∈ range a, F (0 + i)) := by
    have hshift : (∑ i ∈ range N, f (i + 1 + a)) = ∑ i ∈ range N, F (a + i) := by
      refine sum_congr rfl (fun i _ => ?_)
      exact congrArg f (by omega : i + 1 + a = a + i + 1)
    rw [hshift]
    simp only [zero_add]
    change (∑ i ∈ range N, F (a + i)) - (∑ i ∈ range N, F i) = _
    linarith only [h]
  rw [Real.norm_eq_abs, mean, mean, ← sub_div, heq, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (bound N) (bound 0)))
    (Nat.cast_nonneg _)

/-- A gap larger than the pattern gives disjoint copies. -/
lemma separate (s : Finset ℕ) (D : ℕ) (hD : s.sup id < D) {i j : ℕ} (hij : i < j) :
    Disjoint (s.image (fun h => i * D + h)) (s.image (fun h => j * D + h)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, he⟩ := mem_image.mp hy
  have haD : a < D := lt_of_le_of_lt (le_sup (f := id) ha) hD
  have hmul := Nat.mul_le_mul_right D hij
  rw [Nat.succ_mul] at hmul
  omega

lemma shifted_word (s : Finset ℕ) (a n : ℕ) :
    word (s.image (fun h => a + h)) n = word s (n + a) := by
  unfold word
  rw [prod_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  simp only [Nat.add_assoc]

/-- The two-copy limit is the identity matrix. -/
lemma pair_limit (hc : ShiftChowla) (s : Finset ℕ) (hs : s.Nonempty)
    (D : ℕ) (hD : s.sup id < D) (i j : ℕ) :
    Tendsto (fun N => mean N (fun n => word s (n + i * D) * word s (n + j * D)))
      atTop (𝓝 (if i = j then 1 else 0)) := by
  split_ifs with h
  · subst j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hone (x : ℕ) :
        word s (x + 1 + i * D) * word s (x + 1 + i * D) = 1 := by
      rw [← sq, ← sq_abs, abs_word s (by omega), one_pow]
    simp [mean, hone, hN.ne']
  · let t (k : ℕ) := s.image (fun a => k * D + a)
    have hdisj : Disjoint (t i) (t j) := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact separate s D hD hlt
      · exact (separate s D hD hgt).symm
    have hne : (t i ∪ t j).Nonempty :=
      (hs.image (fun a => i * D + a)).mono subset_union_left
    have heq (n : ℕ) : word (t i ∪ t j) n = word s (n + i * D) * word s (n + j * D) := by
      rw [← shifted_word s (i * D), ← shifted_word s (j * D)]
      exact prod_union hdisj
    refine (hc _ hne).congr' (Eventually.of_forall fun N => ?_)
    exact congrArg (mean N) (funext heq)

lemma energy_limit (hc : ShiftChowla) (s : Finset ℕ) (hs : s.Nonempty)
    (D : ℕ) (hD : s.sup id < D) (K : ℕ) :
    Tendsto (fun N => mean N (fun n => (∑ i ∈ range K, word s (n + i * D)) ^ 2))
      atTop (𝓝 (K : ℝ)) := by
  have hp := tendsto_finsetSum (range K) fun i _ =>
    tendsto_finsetSum (range K) fun j _ => pair_limit hc s hs D hD i j
  have hsum : (∑ i ∈ range K, ∑ j ∈ range K, if i = j then (1 : ℝ) else 0) = K := by
    calc
      _ = ∑ _i ∈ range K, (1 : ℝ) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_ite_eq, ite_eq_left hi]
      _ = _ := by simp
  rw [hsum] at hp
  refine hp.congr' (Eventually.of_forall fun N => ?_)
  simp only [sq, sum_mul_sum, mean_sum]

lemma mean_cs (c g : ℕ → ℝ) (C : ℝ) (hc : ∀ n, |c n| ≤ C) (N : ℕ) (hN : 0 < N) :
    (mean N (fun n => c n * g n)) ^ 2 ≤ C ^ 2 * mean N (fun n => g n ^ 2) := by
  have h := expect_mul_sq_le_sq_mul_sq (range N) (fun i => c (i + 1)) (fun i => g (i + 1))
  have hc' : (𝔼 i ∈ range N, c (i + 1) ^ 2) ≤ C ^ 2 := by
    refine expect_le (nonempty_range_iff.mpr hN.ne') fun i _ => ?_
    exact sq_le_sq.mpr ((hc _).trans (le_abs_self _))
  have hg : 0 ≤ (𝔼 i ∈ range N, g (i + 1) ^ 2) :=
    expect_nonneg fun _ _ => sq_nonneg _
  simpa only [mean, expect_eq_sum_div_card, card_range] using
    h.trans (mul_le_mul_of_nonneg_right hc' hg)

/-- Averaging over multiples of the period gives the original weighted
mean times the number of copies, up to a vanishing boundary error. -/
lemma translated_mean (s : Finset ℕ) (c : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |c n| ≤ C)
    (D : ℕ) (hp : Function.Periodic c D) (K : ℕ) :
    Tendsto (fun N =>
      mean N (fun n => c n * ∑ i ∈ range K, word s (n + i * D)) -
        (K : ℝ) * mean N (fun n => c n * word s n)) atTop (𝓝 0) := by
  let f (n : ℕ) := c n * word s n
  have hbound (n : ℕ) (hn : 0 < n) : |f n| ≤ C := by
    simpa only [f, abs_mul, abs_word s hn, mul_one] using hC n
  have hlim := tendsto_finsetSum (range K) fun i _ => shift_error f C hbound (i * D)
  simp only [sum_const_zero] at hlim
  have heq (i n : ℕ) : f (n + i * D) = c n * word s (n + i * D) := by
    unfold f
    rw [show c (n + i * D) = c n by simpa only [Nat.cast_id] using hp.nat_mul i n]
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  simp only [heq, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum, mean_sum]
  rfl

end PeriodicAux

open PeriodicAux

/-- Ordinary Chowla for finite sets of shifts implies the same cancellation
against any fixed real periodic function of the starting point. -/
theorem mean_shift_mul_periodic (hc : ShiftChowla) (s : Finset ℕ) (hs : s.Nonempty)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hp : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n * ∏ h ∈ s, L (n + h))) atTop (𝓝 0) := by
  let C := ∑ i ∈ range d, |c i|
  have hC (n : ℕ) : |c n| ≤ C := by
    rw [← hp.map_mod_nat n]
    exact single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt n hd))
  let D := (s.sup id + 1) * d
  have hD : s.sup id < D := by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hd)
  have hpD : Function.Periodic c D := by
    simpa only [D, Nat.cast_id] using hp.nat_mul (s.sup id + 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (C ^ 2 / δ ^ 2)
  have hKpos : 0 < (K : ℝ) :=
    lt_of_le_of_lt (div_nonneg (sq_nonneg _) (sq_nonneg _)) hK
  have hsmall : C ^ 2 * (K : ℝ) < (K * δ) ^ 2 := by
    calc
      _ < ((K : ℝ) * δ ^ 2) * K :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp hK) hKpos
      _ = _ := by ring
  let G (n : ℕ) := ∑ i ∈ range K, word s (n + i * D)
  let A (N : ℕ) := mean N (fun n => c n * word s n)
  let B (N : ℕ) := mean N (fun n => c n * G n)
  have he : Tendsto (fun N => C ^ 2 * mean N (fun n => G n ^ 2)) atTop (𝓝 (C ^ 2 * K)) :=
    (energy_limit hc s hs D hD K).const_mul (C ^ 2)
  have hb : Tendsto (fun N => B N - K * A N) atTop (𝓝 0) :=
    translated_mean s c C hC D hpD K
  have hpos := mul_pos hKpos hδ
  filter_upwards [eventually_gt_atTop (0 : ℕ), he.eventually_lt_const hsmall,
      (Metric.tendsto_nhds.mp hb) _ hpos] with N hN hn hdiff
  have hB : |B N| < K * δ := by
    have hsq : (B N) ^ 2 < (K * δ) ^ 2 := lt_of_le_of_lt (mean_cs c G C hC N hN) hn
    simpa only [abs_of_pos hpos] using sq_lt_sq.mp hsq
  rw [Real.dist_eq, sub_zero] at hdiff ⊢
  change |A N| < ε
  apply (mul_lt_mul_iff_right₀ hKpos).mp
  nth_rw 1 [← abs_of_pos hKpos]
  rw [← abs_mul]
  calc
    _ ≤ |B N| + |B N - K * A N| := by
      simpa only [sub_sub_cancel] using abs_sub (B N) (B N - K * A N)
    _ < K * δ + K * δ := add_lt_add hB hdiff
    _ = (K : ℝ) * ε := by
      unfold δ
      ring

end Chowla
