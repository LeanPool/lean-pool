/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Euler's counts of partitions: into `m` parts, into `m` distinct parts, into powers of two

In *De partitione numerorum* (E191) Euler counts the partitions of `n` by the number of
partitions into parts at most `m`, which he writes `n^(m)`. This file proves, for partitions
in Mathlib's sense:

* the number of partitions of `n` into exactly `m` parts is the number of partitions of `n - m`
  into parts at most `m` (`Nat.Partition.card_filter_card_parts_eq`, E191 § 27);
* the number of partitions of `n` into `m` distinct parts is the number of partitions of
  `n - m (m + 1) / 2` into parts at most `m` (`Nat.Partition.card_filter_card_parts_eq_and_nodup`,
  E191 §§ 18–19);
* the binary partitions, partitions into powers of two, satisfy `b(2n + 1) = b(2n)` and
  `b(2n + 2) = b(2n + 1) + b(n + 1)` (`Nat.Partition.card_binaryPartitions_two_mul_add_one`,
  `Nat.Partition.card_binaryPartitions_two_mul_add_two`, E191 § 50);
* `(1 - x)(1 - x²)(1 - x⁴)⋯(1 - x^(2^(K-1)))` is `∑ (-1)^s(m) xᵐ` over `m < 2^K`, where `s(m)` is
  the number of ones in the binary expansion of `m` (`Finset.prod_range_one_sub_pow_two_pow`,
  E191 § 52), in any commutative ring.

The two counts by parts are proved together, by induction, from Euler's recurrence
`p(n, ≤ m + 1) = p(n, ≤ m) + p(n - m - 1, ≤ m + 1)` (`Nat.Partition.card_restricted_le_add_one`,
E191 §§ 30–33): a partition has a part `1` or not; the part is taken away, or one is taken from
every part. No conjugation of partitions is used.

The recurrence and the count by exactly `m` parts are supporting results. Both also follow from
Tau Ceti: the recurrence from `Nat.Partition.card_filter_sup_eq_add_card_restricted` and
`Nat.Partition.card_restricted_le_count`, the count by exactly `m` parts from these and the
conjugation of partitions, `Nat.Partition.card_filter_card_parts_eq_card_filter_sup_eq`. The
count by distinct parts, the binary partitions and the product are not found in Mathlib, Tau
Ceti or the pool. The sequence `(-1)^s(m)` is the Thue–Morse sequence, Tau Ceti's
`TauCeti.thueMorse` read in `ℤ`.

Adapted from EulerArchivesProofs, module `E191`.

## References

* L. Euler, *De partitione numerorum* (E191), Novi Commentarii academiae scientiarum
  Petropolitanae 3 (1750/51, printed 1753), 125–169, §§ 18–19, 27, 30–33, 50, 52.
-/

@[expose] public section

open Finset

namespace Nat.Partition

private theorem card_filter_mem_parts {P : ℕ → Prop} [DecidablePred P] {n a : ℕ} (hP : P a)
    (h1 : 1 ≤ a) (ha : a ≤ n) :
    #((restricted n P).filter (a ∈ ·.parts)) = #(restricted (n - a) P) := by
  refine card_bij' (fun p hp => partitionWithPartEquiv h1 ha ⟨p, (mem_filter.1 hp).2⟩)
    (fun q _ => ((partitionWithPartEquiv h1 ha).symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [restricted, mem_filter, mem_univ, true_and] at hp ⊢
    intro i hi
    rw [partitionWithPartEquiv_apply_parts] at hi
    exact hp.1 i (Multiset.mem_of_mem_erase hi)
  · intro q hq
    simp only [restricted, mem_filter, mem_univ, true_and] at hq ⊢
    rw [partitionWithPartEquiv_symm_apply_parts]
    refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
    rcases Multiset.mem_cons.1 hi with h | h
    · exact h ▸ hP
    · exact hq i h
  · intro p hp
    simp
  · intro q hq
    simp

/-- Euler's `n^(m)`: the number of partitions of `n` into parts at most `m`. -/
private def upTo (n m : ℕ) : ℕ := #(restricted n (· ≤ m))

private theorem upTo_zero (n : ℕ) : upTo n 0 = if n = 0 then 1 else 0 := by
  unfold upTo
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext p
    simp only [restricted, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _ i hi
      have := Nat.Partition.le_of_mem_parts hi
      omega
  · rw [Finset.card_eq_zero, restricted, filter_eq_empty_iff]
    intro p _ hp
    have hne : p.parts ≠ 0 := by
      intro h0
      have := p.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have := p.parts_pos hi
    have := hp i hi
    omega

private theorem upTo_add_one (n m : ℕ) :
    upTo n (m + 1) = upTo n m + if m + 1 ≤ n then upTo (n - (m + 1)) (m + 1) else 0 := by
  unfold upTo
  rw [← card_filter_add_card_filter_not (s := restricted n (· ≤ m + 1))
    (fun p : n.Partition => m + 1 ∈ p.parts), add_comm]
  congr 1
  · congr 1
    ext p
    simp only [restricted, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩ i hi
      have := h i hi
      have : i ≠ m + 1 := fun e => h' (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · exact card_filter_mem_parts (P := (· ≤ m + 1)) le_rfl (by omega) hn
    · rw [Finset.card_eq_zero, filter_eq_empty_iff]
      intro p _ hp
      have := Nat.Partition.le_of_mem_parts hp
      omega

/-- The partitions of `n` into `m` parts, unequal if `b`. -/
private def cuts (b : Bool) (n m : ℕ) : Finset n.Partition :=
  univ.filter fun p => Multiset.card p.parts = m ∧ (b = true → p.parts.Nodup)

private theorem card_le_of_mem {n : ℕ} (p : n.Partition) : Multiset.card p.parts ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx => p.parts_pos hx
  rw [p.parts_sum, smul_eq_mul, mul_one] at h
  exact h

private theorem cuts_eq_zero {b : Bool} {n m : ℕ} (h : n < m) : #(cuts b n m) = 0 := by
  rw [Finset.card_eq_zero, cuts, filter_eq_empty_iff]
  intro p _ hp
  have := card_le_of_mem p
  omega

private theorem cuts_zero_right (b : Bool) (n : ℕ) : #(cuts b n 0) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext p
    simp only [cuts, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · rintro rfl
      simp
  · rw [Finset.card_eq_zero, cuts, filter_eq_empty_iff]
    intro p _ hp
    have h0 := Multiset.card_eq_zero.1 hp.1
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega

/-- Take one from each part: the partitions of `n` into `m` parts none of which is `1` are those
of `n − m` into `m` parts. -/
private theorem card_shift (b : Bool) {n m : ℕ} (hm : m ≤ n) :
    #((cuts b n m).filter (1 ∉ ·.parts)) = #(cuts b (n - m) m) := by
  have key : ∀ (p : n.Partition), p ∈ (cuts b n m).filter (1 ∉ ·.parts) →
      ∀ i ∈ p.parts, 2 ≤ i := by
    intro p hp i hi
    have := p.parts_pos hi
    have : i ≠ 1 := fun e => (mem_filter.1 hp).2 (e ▸ hi)
    omega
  refine card_bij'
    (fun p hp => ⟨p.parts.map (· - 1), ?_, ?_⟩)
    (fun q hq => ⟨q.parts.map (· + 1), ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := key p hp j hj
    omega
  · have hm' : p.parts.map (fun i => i - 1 + 1) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun i hi => by have := p.parts_pos hi; simp; omega
    have h2 := congrArg Multiset.sum hm'
    rw [Multiset.sum_map_add, p.parts_sum] at h2
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
    have hc := (mem_filter.1 (mem_filter.1 hp).1).2.1
    omega
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
    omega
  · rw [Multiset.sum_map_add]
    simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one, q.parts_sum]
    have hc := (mem_filter.1 hq).2.1
    omega
  · intro p hp
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    simp only [cuts, mem_filter, mem_univ, true_and, Multiset.card_map]
    refine ⟨hp'.2.1, fun hb => (hp'.2.2 hb).map_on fun x hx y hy hxy => ?_⟩
    have := key p hp x hx
    have := key p hp y hy
    omega
  · intro q hq
    have hq' := mem_filter.1 hq
    simp only [cuts, mem_filter, mem_univ, true_and, Multiset.card_map]
    refine ⟨⟨hq'.2.1, fun hb => (hq'.2.2 hb).map (add_left_injective 1)⟩, fun h => ?_⟩
    obtain ⟨j, hj, hj1⟩ := Multiset.mem_map.1 h
    have := q.parts_pos hj
    omega
  · intro p hp
    apply Nat.Partition.ext
    simp only [Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id p.parts]
    exact Multiset.map_congr rfl fun i hi => by have := p.parts_pos hi; simp; omega
  · intro q hq
    apply Nat.Partition.ext
    simp [Multiset.map_map]

/-- Take away a part `1`: what is left is a partition of `n − 1` into `m − 1` parts, without a
part `1` if the parts are unequal. -/
private theorem card_remove_one (b : Bool) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    #((cuts b n m).filter (1 ∈ ·.parts)) =
      #((cuts b (n - 1) (m - 1)).filter fun q => b = true → 1 ∉ q.parts) := by
  refine card_bij' (fun p hp => partitionWithPartEquiv le_rfl hn ⟨p, (mem_filter.1 hp).2⟩)
    (fun q _ => ((partitionWithPartEquiv le_rfl hn).symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    have h1 := (mem_filter.1 hp).2
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    simp only [cuts, mem_filter, mem_univ, true_and, partitionWithPartEquiv_apply_parts]
    refine ⟨⟨by rw [Multiset.card_erase_of_mem h1, hp'.2.1]; rfl,
      fun hb => (hp'.2.2 hb).erase 1⟩, fun hb => (hp'.2.2 hb).notMem_erase⟩
  · intro q hq
    have hq' := mem_filter.1 hq
    have hq'' := mem_filter.1 hq'.1
    simp only [cuts, mem_filter, mem_univ, true_and, partitionWithPartEquiv_symm_apply_parts]
    refine ⟨⟨by rw [Multiset.card_cons, hq''.2.1]; omega,
      fun hb => Multiset.nodup_cons.2 ⟨hq'.2 hb, hq''.2.2 hb⟩⟩, Multiset.mem_cons_self _ _⟩
  · intro p hp
    simp
  · intro q hq
    simp

private theorem card_split (b : Bool) (n m : ℕ) :
    #(cuts b n m) = #((cuts b n m).filter (1 ∈ ·.parts)) +
      #((cuts b n m).filter (1 ∉ ·.parts)) :=
  (card_filter_add_card_filter_not _).symm

private theorem card_cuts_false (n m : ℕ) :
    #(cuts false n m) = if m ≤ n then upTo (n - m) m else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cuts_zero_right, upTo_zero]
      simp
    rcases lt_or_ge n m with h | h
    · rw [cuts_eq_zero h]
      simp only [show ¬ m ≤ n by omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [card_split, card_remove_one false (by omega) hm,
      filter_true_of_mem (fun _ _ h => absurd h (by simp)), card_shift false h,
      ih _ (by omega), ih _ (by omega), Nat.add_sub_cancel]
    simp only [h, show k ≤ n - 1 by omega, ↓reduceIte]
    conv_rhs => rw [upTo_add_one]
    rw [show n - 1 - k = n - (k + 1) by omega]

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

private theorem le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k _ => rw [tri_succ]; omega

private theorem card_cuts_true (n m : ℕ) :
    #(cuts true n m) = if tri m ≤ n then upTo (n - tri m) m else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cuts_zero_right, upTo_zero]
      simp [tri]
    rcases lt_or_ge n m with h | h
    · rw [cuts_eq_zero h]
      simp only [show ¬ tri m ≤ n by have := le_tri m; omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hf : ((cuts true (n - 1) (k + 1 - 1)).filter fun q => true = true → 1 ∉ q.parts) =
        (cuts true (n - 1) k).filter (1 ∉ ·.parts) := by
      simp
    rw [card_split, card_remove_one true (by omega) hm, hf, card_shift true (by omega),
      card_shift true h, ih _ (by omega), ih _ (by omega), tri_succ]
    by_cases ht : tri k + (k + 1) ≤ n
    · simp only [ht, show tri k ≤ n - 1 - k by omega, ↓reduceIte]
      conv_rhs => rw [upTo_add_one]
      rw [show n - 1 - k - tri k = n - (tri k + (k + 1)) by omega]
      congr 1
      by_cases h2 : tri k + (k + 1) ≤ n - (k + 1)
      · simp only [h2, show k + 1 ≤ n - (tri k + (k + 1)) by omega, ↓reduceIte]
        congr 1
        omega
      · simp only [h2, show ¬ k + 1 ≤ n - (tri k + (k + 1)) by omega, ↓reduceIte]
    · simp only [ht, show ¬ tri k ≤ n - 1 - k by omega,
        show ¬ tri k + (k + 1) ≤ n - (k + 1) by omega, ↓reduceIte]

/-- **Euler's recurrence** (E191, §§ 30–33): `p(n, ≤ m + 1) = p(n, ≤ m) + p(n - m - 1, ≤ m + 1)`,
the second term being `0` when `n < m + 1`. -/
theorem card_restricted_le_add_one (n m : ℕ) :
    #(restricted n (· ≤ m + 1)) = #(restricted n (· ≤ m)) +
      if m + 1 ≤ n then #(restricted (n - (m + 1)) (· ≤ m + 1)) else 0 :=
  upTo_add_one n m

/-- **Partitions into `m` parts** (E191, § 27): the partitions of `n` into exactly `m` parts are
as many as the partitions of `n - m` into parts at most `m`, and there are none if `n < m`. -/
theorem card_filter_card_parts_eq (n m : ℕ) :
    #{p : n.Partition | Multiset.card p.parts = m} =
      if m ≤ n then #(restricted (n - m) (· ≤ m)) else 0 := by
  refine Eq.trans ?_ (card_cuts_false n m)
  congr 1
  ext p
  simp [cuts]

/-- **Partitions into `m` distinct parts** (E191, §§ 18–19): the partitions of `n` into exactly
`m` distinct parts are as many as the partitions of `n - m (m + 1) / 2` into parts at most `m`,
and there are none if `n < m (m + 1) / 2`. -/
theorem card_filter_card_parts_eq_and_nodup (n m : ℕ) :
    #{p : n.Partition | Multiset.card p.parts = m ∧ p.parts.Nodup} =
      if m * (m + 1) / 2 ≤ n then #(restricted (n - m * (m + 1) / 2) (· ≤ m)) else 0 := by
  refine Eq.trans ?_ (card_cuts_true n m)
  congr 1

/-- A power of two: `1, 2, 4, 8, …`. -/
private def IsPow2 (i : ℕ) : Prop := 2 ^ Nat.log 2 i = i

private instance : DecidablePred IsPow2 :=
  fun i => inferInstanceAs (Decidable (2 ^ Nat.log 2 i = i))

private theorem isPow2_iff {i : ℕ} : IsPow2 i ↔ ∃ e, i = 2 ^ e := by
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨e, rfl⟩
    unfold IsPow2
    rw [Nat.log_pow (by norm_num)]


private theorem even_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ restricted n IsPow2)
    (h1 : 1 ∉ p.parts) {i : ℕ} (hi : i ∈ p.parts) : ∃ j, i = 2 * j ∧ IsPow2 j := by
  simp only [restricted, mem_filter, mem_univ, true_and] at hp
  obtain ⟨e, he⟩ := isPow2_iff.1 (hp i hi)
  rcases e with _ | e
  · exact absurd (he ▸ hi) (by simpa using h1)
  · exact ⟨2 ^ e, by rw [he, pow_succ, mul_comm], isPow2_iff.2 ⟨e, rfl⟩⟩

/-- The binary partitions of `2k` without a part `1`, halved, are those of `k`. -/
private theorem card_halve (k : ℕ) :
    #((restricted (2 * k) IsPow2).filter (1 ∉ ·.parts)) = #(restricted k IsPow2) := by
  refine card_bij'
    (fun p hp => ⟨p.parts.map (· / 2), ?_, ?_⟩)
    (fun q _ => ⟨q.parts.map (2 * ·), ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    obtain ⟨l, rfl, hl⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hj
    have := p.parts_pos hj
    omega
  · have hm : p.parts.map (fun i => 2 * (i / 2)) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl fun i hi => ?_
      obtain ⟨l, rfl, _⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hi
      simp
    have h2 := congrArg Multiset.sum hm
    rw [Multiset.sum_map_mul_left, p.parts_sum] at h2
    omega
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := q.parts_pos hj
    omega
  · rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]
  · intro p hp
    simp only [restricted, mem_filter, mem_univ, true_and]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    obtain ⟨l, rfl, hl⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hj
    simpa using hl
  · intro q hq
    simp only [restricted, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      obtain ⟨e, rfl⟩ := isPow2_iff.1 (hq j hj)
      exact isPow2_iff.2 ⟨e + 1, by rw [pow_succ, mul_comm]⟩
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 h
      omega
  · intro p hp
    apply Nat.Partition.ext
    simp only [Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id p.parts]
    refine Multiset.map_congr rfl fun i hi => ?_
    obtain ⟨l, rfl, _⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hi
    simp
  · intro q hq
    apply Nat.Partition.ext
    simp [Multiset.map_map]


private theorem card_binary_split {N : ℕ} (hN : 1 ≤ N) :
    #(restricted N IsPow2) =
      #(restricted (N - 1) IsPow2) + #((restricted N IsPow2).filter (1 ∉ ·.parts)) := by
  rw [← card_filter_add_card_filter_not (s := restricted N IsPow2) (fun p => 1 ∈ p.parts),
    card_filter_mem_parts (by decide) le_rfl hN]

private theorem no_one_odd (n : ℕ) :
    #((restricted (2 * n + 1) IsPow2).filter (1 ∉ ·.parts)) = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  intro p hp h1
  have : 2 ∣ p.parts.sum := Multiset.dvd_sum fun i hi => by
    obtain ⟨j, rfl, _⟩ := even_of_mem hp h1 hi
    exact dvd_mul_right 2 j
  rw [p.parts_sum] at this
  omega

private theorem card_binary_zero : #(restricted 0 IsPow2) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨default, ?_⟩
  ext p
  simp only [restricted, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim _ _
  · intro _ i hi
    have := Nat.Partition.le_of_mem_parts hi
    have := p.parts_pos hi
    omega

/-- The **binary partitions** of `n`: its partitions into powers of two `1, 2, 4, 8, …`. -/
def binaryPartitions (n : ℕ) : Finset n.Partition := restricted n fun i => 2 ^ Nat.log 2 i = i

/-- **Binary partitions of an odd number** (E191, § 50): `2n + 1` has as many binary partitions
as `2n`. -/
theorem card_binaryPartitions_two_mul_add_one (n : ℕ) :
    #(binaryPartitions (2 * n + 1)) = #(binaryPartitions (2 * n)) := by
  change #(restricted _ IsPow2) = #(restricted _ IsPow2)
  rw [card_binary_split (by omega), no_one_odd, Nat.add_sub_cancel, add_zero]

/-- **Binary partitions of an even number** (E191, § 50): `b(2n + 2) = b(2n + 1) + b(n + 1)`. -/
theorem card_binaryPartitions_two_mul_add_two (n : ℕ) :
    #(binaryPartitions (2 * n + 2)) =
      #(binaryPartitions (2 * n + 1)) + #(binaryPartitions (n + 1)) := by
  change #(restricted _ IsPow2) = #(restricted _ IsPow2) + #(restricted _ IsPow2)
  rw [card_binary_split (by omega), show 2 * n + 2 = 2 * (n + 1) by ring, card_halve]
  rfl

end Nat.Partition

namespace Finset

private def sgn (m : ℕ) : ℤ := (-1) ^ (Nat.digits 2 m).sum

/-- the sign of `x^(2n)` is that of `xⁿ`. -/
private theorem sgn_two_mul (n : ℕ) : sgn (2 * n) = sgn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold sgn
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_div_cancel_left n two_pos]

/-- the sign of `x^(2n+1)` is opposite to that of `x^(2n)`. -/
private theorem sgn_two_mul_add_one (n : ℕ) : sgn (2 * n + 1) = -sgn (2 * n) := by
  rw [sgn_two_mul]
  unfold sgn
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons, pow_add]
  ring

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ m ∈ range (2 * N), f m = ∑ n ∈ range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- `(1 − x)(1 − xx)(1 − x⁴)⋯(1 − x^(2^(K−1))) = ∑ sgn m · xᵐ`, `m < 2^K`. -/
private theorem prod_sgn {R : Type*} [CommRing R] (K : ℕ) (x : R) :
    ∏ k ∈ range K, (1 - x ^ 2 ^ k) = ∑ m ∈ range (2 ^ K), (sgn m : R) * x ^ m := by
  induction K generalizing x with
  | zero => simp [sgn]
  | succ K ih =>
    have e : ∏ k ∈ range K, (1 - x ^ 2 ^ (k + 1)) = ∏ k ∈ range K, (1 - (x ^ 2) ^ 2 ^ k) :=
      prod_congr rfl fun k _ => by rw [pow_succ, mul_comm, pow_mul]
    rw [prod_range_succ', e, ih, Nat.pow_succ, Nat.mul_comm (2 ^ K) 2, sum_range_two_mul,
      sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [sgn_two_mul_add_one, sgn_two_mul]
    push_cast
    ring

/-- **The Thue–Morse product** (E191, §§ 51–52): in a commutative ring,
`(1 - x)(1 - x²)(1 - x⁴)⋯(1 - x^(2^(K-1))) = ∑_{m < 2^K} (-1)^s(m) xᵐ`, where `s(m)` is the sum of
the binary digits of `m`. -/
theorem prod_range_one_sub_pow_two_pow {R : Type*} [CommRing R] (K : ℕ) (x : R) :
    ∏ k ∈ range K, (1 - x ^ 2 ^ k) = ∑ m ∈ range (2 ^ K), (-1) ^ (Nat.digits 2 m).sum * x ^ m := by
  rw [prod_sgn]
  refine sum_congr rfl fun m _ => ?_
  simp [sgn]

end Finset
