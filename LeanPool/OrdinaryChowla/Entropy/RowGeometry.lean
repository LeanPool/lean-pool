/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.PairLaw
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-! # Arithmetic overlap of prime rows on a finite block -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Counting

variable {N d q r : ℕ}

/-- A residue class in the first `N` integers meets at most `N / d + 1` blocks. -/
lemma class_card_le (s : Finset (Fin N))
    (h : ∀ x ∈ s, ∀ y ∈ s, x.val ≡ y.val [MOD d]) : s.card * d ≤ N + d := by
  have hc : s.card ≤ (range (N / d + 1)).card := by
    refine card_le_card_of_injOn (fun x => x.val / d) ?_ ?_
    · exact fun x _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))
    intro x hx y hy hxy
    apply Fin.ext
    change x.val / d = y.val / d at hxy
    have hm : x.val % d = y.val % d := h x hx y hy
    exact (Nat.mod_add_div x.val d).symm.trans (by rw [hm, hxy, Nat.mod_add_div])
  rw [card_range] at hc
  refine (Nat.mul_le_mul_right d hc).trans ?_
  rw [add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self N d) _

lemma class_mean_le (hN : 0 < N) (s : Fin N → Prop) [DecidablePred s]
    (h : ∀ x, s x → ∀ y, s y → x.val ≡ y.val [MOD d]) :
    avg (uniformLaw (Fin N)) (fun x => if s x then (d : ℝ) else 0) ≤
      1 + (d : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc := class_card_le (d := d) (univ.filter s) fun x hx y hy =>
    h x (mem_filter.mp hx).2 y (mem_filter.mp hy).2
  simp only [avg, uniformLaw, Fintype.card_fin, ← mul_sum, ← sum_filter,
    sum_const, nsmul_eq_mul]
  rw [inv_mul_eq_div, div_le_iff₀ hN', add_mul, one_mul, div_mul_cancel₀ _ hN'.ne']
  exact_mod_cast hc

/-- The normalized indicator of the residue class `b`. -/
def spike (b : Fin q) (x : Fin N) : ℝ :=
  if x.val % q = b.val then (q : ℝ) else 0

lemma spike_nonneg (b : Fin q) (x : Fin N) : 0 ≤ spike b x := by
  unfold spike
  split <;> positivity

lemma uniform_spike (hq : 0 < q) (x : Fin N) :
    avg (uniformLaw (Fin q)) (fun b => spike b x) = 1 := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have he (b : Fin q) : x.val % q = b.val ↔ t = b := by
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp [avg, spike, he, uniformLaw, mul_ite, hq']

lemma spike_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (b : Fin q) :
    avg (uniformLaw (Fin N)) (spike b) ≤ 3 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (q : ℝ) / N ≤ 2 := (div_le_iff₀ hN').mpr (by exact_mod_cast hq)
  refine (class_mean_le (d := q) hN (fun x => x.val % q = b.val)
    (fun _ hx _ hy => hx.trans hy.symm)).trans ?_
  linarith

/-- Normalized overlap of two specified residues. -/
def overlap (N : ℕ) (b : Fin q) (c : Fin r) : ℝ :=
  avg (uniformLaw (Fin N)) (fun x => spike b x * spike c x)

lemma overlap_comm (N : ℕ) (b : Fin q) (c : Fin r) : overlap N b c = overlap N c b :=
  avg_congr fun _ => mul_comm ..

lemma overlap_nonneg (N : ℕ) (b : Fin q) (c : Fin r) : 0 ≤ overlap N b c :=
  avg_nonneg uniformLaw_nonneg fun x => mul_nonneg (spike_nonneg b x) (spike_nonneg c x)

lemma overlap_mean_le (hN : 0 < N) (hq : q ≤ 2 * N) (hr : 0 < r) (b : Fin q) :
    avg (uniformLaw (Fin r)) (overlap N b) ≤ 3 := by
  unfold overlap
  rw [avg_swap]
  simp only [mul_avg, uniform_spike hr, mul_one]
  exact spike_mean_le hN hq b

lemma overlap_le (hN : 0 < N) (hcop : Nat.Coprime q r) (b : Fin q) (c : Fin r) :
    overlap N b c ≤ 1 + (q * r : ℝ) / N := by
  have he : ∀ x : Fin N, spike b x * spike c x =
      if x.val % q = b.val ∧ x.val % r = c.val then ((q * r : ℕ) : ℝ) else 0 := by
    intro x
    by_cases hb : x.val % q = b.val <;> by_cases hc : x.val % r = c.val <;> simp [spike, hb, hc]
  unfold overlap
  simp_rw [he]
  rw [← Nat.cast_mul]
  exact class_mean_le hN _ fun x hx y hy => (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

end Counting

/-- Pairwise coprime moduli up to `2P` on a block of length `N ≥ P`. -/
structure Geometry {I : Type*} (N P : ℕ) (q : I → ℕ) : Prop where
  hN : 0 < N
  hPN : P ≤ N
  hq : ∀ i, 0 < q i
  hqP : ∀ i, q i ≤ 2 * P
  hcop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)

/-- Cap on the off-diagonal overlap. -/
def overlapCap (N P : ℕ) : ℝ := 1 + 4 * (P : ℝ) ^ 2 / N

lemma one_le_overlapCap (N P : ℕ) : 1 ≤ overlapCap N P :=
  le_add_of_nonneg_right (by positivity)

variable {I : Type*} {N P : ℕ} {q : I → ℕ}

lemma Geometry.of_primes (hP : 2 ≤ P) (hPN : P ≤ N) (hq : ∀ i, (q i).Prime)
    (hqP : ∀ i, q i < 2 * P) (hinj : Function.Injective q) : Geometry N P q := by
  refine ⟨by omega, hPN, fun i => (hq i).pos, fun i => (hqP i).le, ?_⟩
  intro i j hij
  exact (hq i).coprime_iff_not_dvd.mpr fun h =>
    hij (hinj ((Nat.prime_dvd_prime_iff_eq (hq i) (hq j)).mp h))

lemma Geometry.small (h : Geometry N P q) (i : I) : q i ≤ 2 * N :=
  (h.hqP i).trans (Nat.mul_le_mul_left _ h.hPN)

variable [DecidableEq I]

/-- Off-diagonal overlap, set to zero on coincident indices. -/
def rowOverlap (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) : ℝ :=
  if i = j then 0 else overlap N b c

lemma rowOverlap_diag (N : ℕ) (q : I → ℕ) (i : I) (b c : Fin (q i)) :
    rowOverlap N q i i b c = 0 := by simp [rowOverlap]

lemma rowOverlap_symm (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c = rowOverlap N q j i c b := by
  unfold rowOverlap
  by_cases h : i = j
  · simp [h]
  simp [h, Ne.symm h, overlap_comm N b c]

lemma rowOverlap_nonneg (N : ℕ) (q : I → ℕ) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    0 ≤ rowOverlap N q i j b c := ite_nonneg le_rfl (overlap_nonneg ..)

lemma Geometry.bound (h : Geometry N P q) (i j : I) (b : Fin (q i)) (c : Fin (q j)) :
    rowOverlap N q i j b c ≤ overlapCap N P := by
  unfold rowOverlap
  split
  · exact zero_le_one.trans (one_le_overlapCap N P)
  rename_i hij
  refine (overlap_le h.hN (h.hcop i j hij) b c).trans ?_
  unfold overlapCap
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have hu : (q i : ℝ) * q j ≤ 2 * (P : ℝ) * (2 * P) := by
    exact_mod_cast Nat.mul_le_mul (h.hqP i) (h.hqP j)
  linarith

lemma Geometry.mean (h : Geometry N P q) (i j : I) (b : Fin (q i)) :
    avg (uniformLaw (Fin (q j))) (rowOverlap N q i j b) ≤ 3 := by
  refine le_trans ?_ (overlap_mean_le h.hN (h.small i) (h.hq j) b)
  refine avg_mono uniformLaw_nonneg fun c => ?_
  unfold rowOverlap
  split
  · exact overlap_nonneg ..
  exact le_rfl

end Chowla.Entropy.Row
