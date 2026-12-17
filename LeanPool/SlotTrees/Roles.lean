/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Bins
public import LeanPool.SlotTrees.Ranks

/-!
# Encoding and counting all integral packings

The base size is 48G, capacity 144G. Relative to the base the three
roles carry 4G, 6G and -10G, plus the small digits s', ℓ', -e'.
A bounded number r of extra items is ignored in the lower bound.
-/
@[expose] public section

namespace SlotTree
open Bins Finset
noncomputable section

open scoped Classical in
/-- The three disjoint label types, together with the labels of the padding items. -/
abbrev Items (k r : ℕ) := (Fin k ⊕ Fin k ⊕ Fin k) ⊕ Fin r

variable {k r G q b : ℕ} (P : ThreeLists k)

open scoped Classical in
/-- A positive scale dominating three times every coordinate in the source lists. -/
def Strong (G : ℕ) := 0 < G ∧ ∀ i,
    3 * P.start i < G ∧ 3 * P.duration i < G ∧ 3 * P.finish i < G

open scoped Classical in
theorem scale : ∃ G, Strong P G := by
  let f := fun i => 3 * (P.start i + P.duration i + P.finish i)
  refine ⟨(∑ i, f i) + 1, Nat.succ_pos _, ?_⟩
  intro i
  have := single_le_sum (f := f) (by intros; omega) (mem_univ i)
  unfold f at *
  omega

open scoped Classical in
/-- The integer weights that encode the three roles and the padding items. -/
def weights (G r : ℕ) : Items k r → ℕ :=
  Sum.elim (Sum.elim (fun i => 52 * G + P.start i)
    (Sum.elim (fun i => 54 * G + P.duration i) (fun i => 38 * G - P.finish i)))
    (fun _ => 48 * G)

variable {P}

open scoped Classical in
theorem size_range (h : Strong P G) : TwoThree (144 * G) (weights P G r) := by
  have := h.1
  rintro ((i|i|i)|i) <;> simp only [weights, Sum.elim_inl, Sum.elim_inr]
  all_goals first | omega | (have := h.2 i; omega)

open scoped Classical in
theorem one_each (h : Strong P G) (i j m : Fin k) :
    (52 * G + P.start i) + (54 * G + P.duration j) + (38 * G - P.finish m) ≤ 144 * G ↔
      P.start i + P.duration j ≤ P.finish m := by
  have := h.2 m
  omega

namespace Roles

open scoped Classical in
/-- The labels of one role assigned to the specified bin. -/
def group (f : Fin k → Fin b) (u : Fin b) := univ.filter (fun i => f i = u)

open scoped Classical in
theorem tally (f : Fin k → Fin b) : ∑ u, (group f u).card = k := by
  simp only [group, card_filter]
  rw [sum_comm]
  simp

open scoped Classical in
/-- The bins containing exactly one item from each of the three lists. -/
def good (x y z : Fin k → Fin b) := univ.filter fun u =>
  (group x u).card = 1 ∧ (group y u).card = 1 ∧ (group z u).card = 1

open scoped Classical in
/-- The weight in a bin contributed by the three ordinary roles. -/
def cost (P : ThreeLists k) (G : ℕ) (x y z : Fin k → Fin b) (u : Fin b) :=
  (∑ i ∈ group x u, (52 * G + P.start i)) +
  (∑ i ∈ group y u, (54 * G + P.duration i)) +
  (∑ i ∈ group z u, (38 * G - P.finish i))

open scoped Classical in
private theorem lower (s : Finset (Fin k)) (f : Fin k → ℕ) (d : ℕ)
    (h : ∀ i, d * G ≤ f i) : d * s.card * G ≤ ∑ i ∈ s, f i := by
  have hh := sum_le_sum (s := s) (fun i _ => h i)
  rw [sum_const, smul_eq_mul] at hh
  exact le_trans (le_of_eq (by ring)) hh

open scoped Classical in
/-- Only bins with one item of each role can earn a score above 8. -/
theorem score (h : Strong P G) (x y z : Fin k → Fin b)
    (fits : ∀ u, cost P G x y z u ≤ 144 * G) :
    9 * k ≤ 8 * b + (good x y z).card := by
  have per (u : Fin b) :
      3 * (group x u).card + 4 * (group y u).card + 2 * (group z u).card ≤
        8 + if u ∈ good x y z then 1 else 0 := by
    have hu := fits u
    unfold cost at hu
    have A := lower (G := G) (group x u) (fun i => 52 * G + P.start i) 52 (by intros; omega)
    have B := lower (G := G) (group y u) (fun i => 54 * G + P.duration i) 54 (by intros; omega)
    have C := lower (G := G) (group z u) (fun i => 38 * G - P.finish i) 37
      (fun i => by have := h.2 i; omega)
    have num := (Nat.add_le_add (Nat.add_le_add A B) C).trans hu
    rw [← Nat.add_mul, ← Nat.add_mul] at num
    have cap := Nat.le_of_mul_le_mul_right num h.1
    simp only [good, mem_filter, mem_univ, true_and]
    have tri : (group x u).card + (group y u).card + (group z u).card ≤ 3 := by omega
    by_cases h2 : (group y u).card ≥ 2
    · have h0 : (group x u).card + (group z u).card = 0 := by omega
      omega
    · by_cases h3 : (group x u).card ≥ 2
      · have : (group y u).card = 0 := by omega
        have : (group x u).card ≤ 2 := by omega
        omega
      · split <;> omega
  have hs := sum_le_sum (s := univ) (fun u _ => per u)
  have hits : (∑ u : Fin b, if u ∈ good x y z then 1 else (0 : ℕ)) = (good x y z).card := by
    rw [← sum_filter]
    simp
  simp only [sum_add_distrib, ← mul_sum, tally, hits, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  omega

open scoped Classical in
theorem extract (f : Fin k → Fin b) (s : Finset (Fin b))
    (hf : ∀ u ∈ s, (group f u).card = 1) :
    ∃ e : Fin s.card ↪ Fin k, ∀ i, group f ((s.orderIsoOfFin rfl) i) = {e i} := by
  let a := s.orderIsoOfFin rfl
  choose e he using fun i => card_eq_one.mp (hf (a i) (a i).property)
  have link (i) : f (e i) = (a i).val :=
    (mem_filter.mp (show e i ∈ group f (a i) by simp [he])).2
  exact ⟨⟨e, fun i j h => a.injective (Subtype.ext
    ((link i).symm.trans ((congrArg f h).trans (link j))))⟩, he⟩

open scoped Classical in
theorem charge (h : Strong P G) (D : P.deficit q) (x y z : Fin k → Fin b)
    (fits : ∀ u, cost P G x y z u ≤ 144 * G) : 8 * k + q ≤ 8 * b := by
  let s := good x y z
  obtain ⟨e, he⟩ := extract x s fun _ hu => (mem_filter.mp hu).2.1
  obtain ⟨f, hf⟩ := extract y s fun _ hu => (mem_filter.mp hu).2.2.1
  obtain ⟨g, hg⟩ := extract z s fun _ hu => (mem_filter.mp hu).2.2.2
  have hd : s.card + q ≤ k := by
    refine D _ ⟨e, f, g, ?_⟩
    intro i
    have := fits ((s.orderIsoOfFin rfl) i)
    unfold cost at this
    rw [he, hf, hg, sum_singleton, sum_singleton, sum_singleton] at this
    exact (one_each h _ _ _).mp this
  have hsc := score h x y z fits
  unfold s at hd
  omega

end Roles

open scoped Classical in
theorem integral_lower (h : Strong P G) (D : P.deficit q)
    (hb : Packs (144 * G) (weights P G r) b) : 8 * k + q ≤ 8 * b := by
  obtain ⟨f, hf⟩ := hb
  apply Roles.charge h D (fun i => f (.inl (.inl i)))
    (fun i => f (.inl (.inr (.inl i)))) (fun i => f (.inl (.inr (.inr i))))
  intro u
  have hu := hf u
  simp only [Fintype.sum_sum_type, weights, Sum.elim_inl, Sum.elim_inr] at hu
  simp only [Roles.cost, Roles.group, sum_filter]
  rw [Nat.add_assoc]
  have aux (a b c d : ℕ) (u : a + (b + c) + d ≤ 144 * G) : a + (b + c) ≤ 144 * G := by omega
  convert aux _ _ _ _ hu using 1
  congr 2
  all_goals first | (funext i; split_ifs <;> rfl) | (congr 2; funext i; split_ifs <;> rfl)

end
end SlotTree
