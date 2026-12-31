/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Grouping derangements by their cycle lengths

The enumeration needs only to cover every type. For a nonnegative bound,
extra terms can only increase the result.
-/

public section

namespace Lieb.Tableau
namespace Machine

open Equiv Finset

variable {l r t : ℕ} {q : List ℕ}

/-- Nondecreasing lists of exactly `t` parts at least `r` and total size `l`.
The first part cannot exceed the average of the remaining list including
that part. -/
@[expose] def enumerate : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, l, _ => if l = 0 then [[]] else []
  | 1, l, r => if r ≤ l then [[l]] else []
  | t+2, l, r =>
    (List.range (l/(t+2)+1-r)).flatMap fun j =>
      (enumerate (t+1) (l-(r+j)) (r+j)).map (List.cons (r+j))

theorem size_le_sum (hr : ∀ a ∈ q, r ≤ a) : r*q.length ≤ q.sum := by
  induction q with
  | nil => simp
  | cons m q ih =>
    rw [List.length_cons, List.sum_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (hr m (List.mem_cons_self ..))
      (ih (fun _ ha => hr _ (List.mem_cons_of_mem _ ha)))

theorem mem_enumerate (h : q.sum = l) (hs : q.Pairwise (· ≤ ·)) (hr : ∀ a ∈ q, r ≤ a)
    (ht : q.length = t) : q ∈ enumerate t l r := by
  induction t generalizing q r l with
  | zero =>
    have hq := List.length_eq_zero_iff.mp ht
    subst q
    simp [enumerate, ← h]
  | succ t ih =>
    cases q with
    | nil => simp at ht
    | cons m q =>
      rw [List.sum_cons] at h
      rw [List.length_cons, Nat.succ.injEq] at ht
      have hm := hr m (List.mem_cons_self ..)
      obtain ⟨hb,hs'⟩ := List.pairwise_cons.mp hs
      cases t with
      | zero =>
        have hq := List.length_eq_zero_iff.mp ht
        subst q
        simp [enumerate, ← h, hm]
      | succ t =>
        have hle : m ≤ l/(t+2) := by
          rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_succ]
          have hw := size_le_sum hb
          rw [ht] at hw
          omega
        rw [enumerate]
        refine List.mem_flatMap.mpr ⟨m-r, List.mem_range.mpr (by omega), ?_⟩
        rw [Nat.add_sub_of_le hm]
        exact List.mem_map.mpr ⟨q, ih (by omega) hs' hb ht, rfl⟩

/-- For the second moment all cycle counts are used. -/
@[expose] def types (l k : ℕ) :=
  if k = 0 then (List.range (l/2+1)).flatMap (fun j => enumerate j l 2) else enumerate k l 2

/-- The cycle-length and multiplicity divisor for a partition of the support. -/
@[expose] def divisor (q : List ℕ) : ℕ :=
  q.prod * (q.dedup.map fun a => (q.count a).factorial).prod

theorem class_size (hq : q.sum = l) (hb : ∀ a ∈ q, 2 ≤ a) :
    #{σ : Perm (Fin l) | σ.cycleType = (q : Multiset ℕ)} * divisor q = l.factorial := by
  have h := Perm.card_of_cycleType_mul_eq (Fin l) (q : Multiset ℕ)
  have he : (q : Multiset ℕ).toFinset = q.dedup.toFinset := by ext; simp
  rw [Fintype.card_fin, Multiset.sum_coe, hq, ite_eq_left ⟨le_rfl, hb⟩, Nat.sub_self,
    Nat.factorial_zero, one_mul, Multiset.prod_coe, he,
    List.prod_toFinset _ (List.nodup_dedup _)] at h
  simpa only [Multiset.coe_count, divisor] using h

theorem divisor_pos (hb : ∀ a ∈ q, 2 ≤ a) : 0 < divisor q := by
  have h := class_size rfl hb
  exact Nat.pos_of_mul_pos_left (h.symm ▸ Nat.factorial_pos q.sum)

private theorem data_type (σ : Perm (Fin l)) (h : ∀ x, σ x ≠ x) :
    σ.cycleType.sort.sum = l ∧ ∀ a ∈ σ.cycleType.sort, 2 ≤ a := by
  have hs : σ.supportFinset = univ := by
    ext x
    exact ⟨fun _ => mem_univ x, fun _ => Perm.mem_supportFinset_iff.mpr (h x)⟩
  constructor
  · rw [← Multiset.sum_coe, Multiset.sort_eq, Perm.sum_cycleType, hs, card_univ, Fintype.card_fin]
  · intro a ha
    exact Perm.two_le_of_mem_cycleType (σ := σ) (by simpa using ha)

theorem type_mem (σ : Perm (Fin l)) (h : ∀ x, σ x ≠ x) {k : ℕ}
    (hk : k = 0 ∨ σ.cycleType.card = k) : σ.cycleType.sort ∈ types l k := by
  obtain ⟨he, hb⟩ := data_type σ h
  rw [types]
  split
  · have hlen := size_le_sum hb
    refine List.mem_flatMap.mpr ⟨σ.cycleType.sort.length, List.mem_range.mpr (by omega), ?_⟩
    exact mem_enumerate he (Multiset.pairwise_sort ..) hb rfl
  · next hne =>
    exact mem_enumerate he (Multiset.pairwise_sort ..) hb (by simpa using hk.resolve_left hne)

private theorem sum_types_le (l k : ℕ) (cost : List ℕ → ℝ) (hn : ∀ q, 0 ≤ cost q) :
    ∑ q ∈ (types l k).toFinset, cost q ≤ ((types l k).map cost).sum := by
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup _)]
  apply ((List.dedup_sublist _).map cost).sum_le_sum
  rintro _ he
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp he
  exact hn _

/-- Group a weighted sum over any injectively indexed family of derangements.
The hypothesis on `cost` includes the reciprocal cycle divisor. -/
theorem group_sum {α : Type} (s : Finset α) (f : α → Perm (Fin l))
    (hf : Function.Injective f) (hd : ∀ i ∈ s, ∀ x, f i x ≠ x)
    (k : ℕ) (hk : ∀ i ∈ s, k = 0 ∨ (f i).cycleType.card = k)
    (w : α → ℝ) (cost : List ℕ → ℝ) (hn : ∀ q, 0 ≤ cost q)
    (hw : ∀ i ∈ s, ∀ q : List ℕ, q.sum = l → (∀ a ∈ q, 2 ≤ a) →
      (f i).cycleType = (q : Multiset ℕ) → w i ≤ divisor q * cost q) :
    (∑ i ∈ s, w i) / l.factorial ≤ ((types l k).map cost).sum := by
  let g := fun i => (f i).cycleType.sort
  have ht : ∀ i ∈ s, g i ∈ (types l k).toFinset := fun i hi =>
    List.mem_toFinset.mpr (type_mem (f i) (hd i hi) (hk i hi))
  rw [← sum_fiberwise_of_maps_to ht, sum_div]
  refine le_trans ?_ (sum_types_le l k cost hn)
  apply sum_le_sum
  intro q _
  let u := s.filter fun i => g i = q
  by_cases h : u.Nonempty
  · obtain ⟨j, hj⟩ := h
    obtain ⟨hj', he⟩ := mem_filter.mp hj
    have hq := data_type (f j) (hd j hj')
    change g j = q at he
    change (g j).sum = _ ∧ ∀ a ∈ g j, _ at hq
    rw [he] at hq
    have htype : ∀ i ∈ u, (f i).cycleType = (q : Multiset ℕ) := by
      intro i hi
      rw [← (mem_filter.mp hi).2]
      exact (Multiset.sort_eq _ _).symm
    have hcard : #u * divisor q ≤ l.factorial := by
      rw [← class_size hq.1 hq.2]
      exact Nat.mul_le_mul_right _ (card_le_card_of_injOn f
        (fun i hi => mem_filter.mpr ⟨mem_univ _, htype i hi⟩) hf.injOn)
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos l)]
    refine (sum_le_card_nsmul u w (divisor q * cost q)
      (fun i hi => hw i (mem_filter.mp hi).1 q hq.1 hq.2 (htype i hi))).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm (cost q)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hn q)
  · change (∑ i ∈ u, w i) / _ ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, zero_div]
    exact hn q

end Machine

end Lieb.Tableau
