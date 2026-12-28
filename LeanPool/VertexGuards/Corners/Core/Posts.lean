/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-! # Counting along a fan

Pure counting; no triangle occurs in this file. There are `m` places in a row. Some of them (the set
`I`) are *posts*, every other place has a class. Neighboring places that are no posts have the same
class, every class has at least two pairs (post, neighbor in the class), and there are at least as
many classes as posts. Then everything is forced: the places between two consecutive posts form one
class, and the places before the first post and after the last one form one more.

In the paper the places are the triangles in the fan of a vertex, the posts are the plain triangles
with this apex, the stretches between them are the intervals, and the classes are the components
that are left when the posts are taken out. The count is used for Proposition 5.3(b),
Corollary 5.4, and Proposition 5.6(b). -/

@[expose] public section

namespace VertexGuards

open Finset

/-- `j` is the next post after `i`, going round: after the last post comes the first one -/
def Nxt (I : Finset ℕ) (i j : ℕ) : Prop :=
  i ∈ I ∧ j ∈ I ∧
    ((i < j ∧ ∀ l ∈ I, l ≤ i ∨ j ≤ l) ∨ ((∀ l ∈ I, l ≤ i) ∧ ∀ l ∈ I, j ≤ l))

theorem exists_first_post {I : Finset ℕ} (hne : I.Nonempty) : ∃ j ∈ I, ∀ l ∈ I, j ≤ l :=
  I.exists_min_image id hne

theorem exists_last_post {I : Finset ℕ} (hne : I.Nonempty) : ∃ j ∈ I, ∀ l ∈ I, l ≤ j :=
  I.exists_max_image id hne

/-- the first post to the right of the place `i` -/
theorem exists_right {I : Finset ℕ} {i a : ℕ} (ha : a ∈ I) (hia : i < a) :
    ∃ j ∈ I, i < j ∧ ∀ l ∈ I, l ≤ i ∨ j ≤ l := by
  obtain ⟨j, hj, hm⟩ := exists_first_post (I := I.filter fun l => i < l)
    ⟨a, mem_filter.2 ⟨ha, hia⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  refine ⟨j, h1, h2, fun l hl => ?_⟩
  by_cases c : l ≤ i
  · exact Or.inl c
  · exact Or.inr (hm l (mem_filter.2 ⟨hl, by omega⟩))

/-- the last post to the left of the place `j` -/
theorem exists_left {I : Finset ℕ} {j a : ℕ} (ha : a ∈ I) (haj : a < j) :
    ∃ i ∈ I, i < j ∧ ∀ l ∈ I, l ≤ i ∨ j ≤ l := by
  obtain ⟨i, hi, hm⟩ := exists_last_post (I := I.filter fun l => l < j)
    ⟨a, mem_filter.2 ⟨ha, haj⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  refine ⟨i, h1, h2, fun l hl => ?_⟩
  by_cases c : j ≤ l
  · exact Or.inr c
  · exact Or.inl (hm l (mem_filter.2 ⟨hl, by omega⟩))

theorem exists_nxt {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) : ∃ j, Nxt I i j := by
  by_cases c : ∃ a ∈ I, i < a
  · obtain ⟨a, ha, hia⟩ := c
    obtain ⟨j, hj, h⟩ := exists_right ha hia
    exact ⟨j, hi, hj, Or.inl h⟩
  · obtain ⟨j, hj, h⟩ := exists_first_post ⟨i, hi⟩
    refine ⟨j, hi, hj, Or.inr ⟨fun l hl => ?_, h⟩⟩
    by_contra hc
    exact c ⟨l, hl, by omega⟩

theorem exists_prv {I : Finset ℕ} {j : ℕ} (hj : j ∈ I) : ∃ i, Nxt I i j := by
  by_cases c : ∃ a ∈ I, a < j
  · obtain ⟨a, ha, haj⟩ := c
    obtain ⟨i, hi, h⟩ := exists_left ha haj
    exact ⟨i, hi, hj, Or.inl h⟩
  · obtain ⟨i, hi, h⟩ := exists_last_post ⟨j, hj⟩
    refine ⟨i, hi, hj, Or.inr ⟨h, fun l hl => ?_⟩⟩
    by_contra hc
    exact c ⟨l, hl, by omega⟩

/-- the pairs (post, neighboring place that is no post) -/
def brd (m : ℕ) (I : Finset ℕ) : Finset (ℕ × ℕ) :=
  (I ×ˢ (range m \ I)).filter fun p => p.2 = p.1 + 1 ∨ p.1 = p.2 + 1

theorem mem_brd {m : ℕ} {I : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ brd m I ↔ a ∈ I ∧ b < m ∧ b ∉ I ∧ (b = a + 1 ∨ a = b + 1) := by
  simp only [brd, mem_filter, mem_product, mem_sdiff, mem_range]
  tauto

variable {α : Type*} [DecidableEq α]

/-- All numbers are equal: there are as many classes as posts, every class has exactly two pairs,
and both neighbors of every post are places without a post. -/
theorem posts_eq {m : ℕ} {I : Finset ℕ} (cl : ℕ → α)
    (two : ∀ i < m, i ∉ I → 2 ≤ ((brd m I).filter fun p => cl p.2 = cl i).card)
    (cnt : I.card ≤ ((range m \ I).image cl).card) :
    ((range m \ I).image cl).card = I.card ∧
      (∀ i < m, i ∉ I → ((brd m I).filter fun p => cl p.2 = cl i).card = 2) ∧
      ∀ a ∈ I, (a, a + 1) ∈ brd m I ∧ (a, a - 1) ∈ brd m I := by
  have h1 : (brd m I).card = ∑ a ∈ I, ((brd m I).filter fun p => p.1 = a).card :=
    card_eq_sum_card_fiberwise fun p hp => (mem_brd.1 (show (p.1, p.2) ∈ brd m I from hp)).1
  have h2 : (brd m I).card =
      ∑ c ∈ (range m \ I).image cl, ((brd m I).filter fun p => cl p.2 = c).card :=
    card_eq_sum_card_fiberwise fun p hp => by
      obtain ⟨_, h3, h4, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from hp)
      exact mem_coe.2 (mem_image_of_mem cl (mem_sdiff.2 ⟨mem_range.2 h3, h4⟩))
  have h3 : ∀ a ∈ I, ((brd m I).filter fun p => p.1 = a) ⊆ {(a, a + 1), (a, a - 1)} := by
    rintro a - ⟨x, y⟩ hp
    obtain ⟨h4, h5⟩ := mem_filter.1 hp
    obtain ⟨_, _, _, h6⟩ := mem_brd.1 h4
    have h7 : x = a := h5
    rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    omega
  have h4 : ∀ a ∈ I, ((brd m I).filter fun p => p.1 = a).card ≤ 2 := fun a ha =>
    (card_le_card (h3 a ha)).trans card_le_two
  have h5 : ∀ c ∈ (range m \ I).image cl, 2 ≤ ((brd m I).filter fun p => cl p.2 = c).card := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
    obtain ⟨h6, h7⟩ := mem_sdiff.1 hi
    exact two i (mem_range.1 h6) h7
  have h6 : (brd m I).card ≤ ∑ _a ∈ I, 2 := h1 ▸ sum_le_sum h4
  have h7 : ∑ _c ∈ (range m \ I).image cl, 2 ≤ (brd m I).card := h2 ▸ sum_le_sum h5
  rw [sum_const_nat fun _ _ => rfl] at h6 h7
  have e1 : ∑ a ∈ I, ((brd m I).filter fun p => p.1 = a).card = ∑ _a ∈ I, 2 := by
    rw [← h1, sum_const_nat fun _ _ => rfl]
    omega
  have e2 : ∑ _c ∈ (range m \ I).image cl, 2 =
      ∑ c ∈ (range m \ I).image cl, ((brd m I).filter fun p => cl p.2 = c).card := by
    rw [← h2, sum_const_nat fun _ _ => rfl]
    omega
  refine ⟨by omega, fun i hi hn => ?_, fun a ha => ?_⟩
  · exact ((sum_eq_sum_iff_of_le h5).1 e2 (cl i)
      (mem_image_of_mem cl (mem_sdiff.2 ⟨mem_range.2 hi, hn⟩))).symm
  · have h8 : ((brd m I).filter fun p => p.1 = a).card = 2 :=
      (sum_eq_sum_iff_of_le h4).1 e1 a ha
    have h9 : ((brd m I).filter fun p => p.1 = a) = {(a, a + 1), (a, a - 1)} :=
      eq_of_subset_of_card_le (h3 a ha) (h8 ▸ card_le_two)
    constructor
    · exact (mem_filter.1 (h9 ▸ mem_insert_self _ _)).1
    · exact (mem_filter.1 (h9 ▸ mem_insert_of_mem (mem_singleton_self _))).1

omit [DecidableEq α] in
/-- a stretch without posts has one class -/
theorem posts_stretch {m : ℕ} {I : Finset ℕ} {cl : ℕ → α}
    (adj : ∀ i, i ∉ I → i + 1 ∉ I → i + 1 < m → cl i = cl (i + 1)) {a : ℕ} :
    ∀ n, a + n < m → (∀ l, a ≤ l → l ≤ a + n → l ∉ I) → cl a = cl (a + n) := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h1 h2
    rw [ih (by omega) fun l h3 h4 => h2 l h3 (by omega)]
    exact adj (a + n) (h2 _ (by omega) (by omega)) (h2 _ (by omega) (by omega)) h1

/-- **The count.** There are as many classes as posts. Every post has two neighbors, and these are
no posts. The class after a post is the class before the next one (going round), and it has no other
pairs than these two. Every place that is no post has the class of the place after some post. -/
theorem posts {m : ℕ} {I : Finset ℕ} (cl : ℕ → α)
    (adj : ∀ i, i ∉ I → i + 1 ∉ I → i + 1 < m → cl i = cl (i + 1))
    (two : ∀ i < m, i ∉ I → 2 ≤ ((brd m I).filter fun p => cl p.2 = cl i).card)
    (cnt : I.card ≤ ((range m \ I).image cl).card) :
    ((range m \ I).image cl).card = I.card ∧
    (∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I) ∧
    (∀ i j, Nxt I i j → cl (i + 1) = cl (j - 1) ∧
      ∀ a b, (a, b) ∈ brd m I → cl b = cl (i + 1) → (a, b) = (i, i + 1) ∨ (a, b) = (j, j - 1)) ∧
    ∀ i < m, i ∉ I → ∃ a ∈ I, cl i = cl (a + 1) := by
  obtain ⟨h1, h2, h3⟩ := posts_eq cl two cnt
  have h4 : ∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I := by
    intro i hi
    obtain ⟨h4, h5⟩ := h3 i hi
    obtain ⟨_, a1, a2, _⟩ := mem_brd.1 h4
    obtain ⟨_, _, b2, b3⟩ := mem_brd.1 h5
    exact ⟨by omega, a1, a2, b2⟩
  -- two different pairs of one class are all its pairs
  have h5 : ∀ p q : ℕ × ℕ, p ∈ brd m I → q ∈ brd m I → p ≠ q → cl p.2 = cl q.2 →
      ∀ x ∈ brd m I, cl x.2 = cl p.2 → x = p ∨ x = q := by
    intro p q hp hq hpq e x hx ex
    obtain ⟨_, a1, a2, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from hp)
    have e1 : ({p, q} : Finset (ℕ × ℕ)) = (brd m I).filter fun x => cl x.2 = cl p.2 := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases mem_insert.1 hy with e2 | e2
        · exact mem_filter.2 ⟨e2 ▸ hp, e2 ▸ rfl⟩
        · rw [mem_singleton] at e2
          exact mem_filter.2 ⟨e2 ▸ hq, e2 ▸ e.symm⟩
      · rw [h2 _ a1 a2, card_pair hpq]
    have e2 : x ∈ ({p, q} : Finset (ℕ × ℕ)) := e1 ▸ mem_filter.2 ⟨hx, ex⟩
    simpa using e2
  -- the inner stretches
  have h6 : ∀ i j, i ∈ I → j ∈ I → i < j → (∀ l ∈ I, l ≤ i ∨ j ≤ l) → cl (i + 1) = cl (j - 1) := by
    intro i j hi hj hij hl
    have a1 := h4 i hi
    have a2 := h4 j hj
    have a3 : i + 1 ≠ j := fun e => a1.2.2.1 (e ▸ hj)
    have a4 := posts_stretch adj (a := i + 1) (j - 1 - (i + 1)) (by omega) fun l b1 b2 b3 => by
      have := hl l b3
      omega
    rwa [show i + 1 + (j - 1 - (i + 1)) = j - 1 by omega] at a4
  have h7 : ∀ i j, i ∈ I → j ∈ I → i < j → (∀ l ∈ I, l ≤ i ∨ j ≤ l) →
      ∀ x ∈ brd m I, cl x.2 = cl (i + 1) → x = (i, i + 1) ∨ x = (j, j - 1) := by
    intro i j hi hj hij hl
    refine h5 (i, i + 1) (j, j - 1) (h3 i hi).1 (h3 j hj).2 ?_ (h6 i j hi hj hij hl)
    intro e
    have := (Prod.mk.injEq _ _ _ _ ▸ e : i = j ∧ i + 1 = j - 1).1
    omega
  -- the outer one
  have h8 : ∀ i j, i ∈ I → j ∈ I → (∀ l ∈ I, l ≤ i) → (∀ l ∈ I, j ≤ l) →
      cl (i + 1) = cl (j - 1) := by
    intro i j hi hj hl hf
    by_contra hc
    have a1 := h4 i hi
    have a2 := h4 j hj
    have b1 : 1 < ((brd m I).filter fun p => cl p.2 = cl (j - 1)).card := by
      rw [h2 (j - 1) (by omega) a2.2.2.2]; decide
    obtain ⟨⟨a, b⟩, hx, hne⟩ := exists_mem_ne b1 (j, j - 1)
    obtain ⟨b2, b3⟩ := mem_filter.1 hx
    have b3 : cl b = cl (j - 1) := b3
    obtain ⟨c1, c2, c3, c4⟩ := mem_brd.1 b2
    have hne : ¬ (a = j ∧ b = j - 1) := fun e => hne (by rw [e.1, e.2])
    rcases c4 with c4 | c4
    · have d1 : a ≠ i := fun e => hc (by rw [← b3, c4, e])
      have d2 := hl a c1
      obtain ⟨a', e1, e2, e3⟩ := exists_right hi (show a < i by omega)
      have e4 := h7 a a' c1 e1 e2 e3 (j, j - 1) (h3 j hj).2 (by rw [← c4]; exact b3.symm)
      rw [Prod.mk.injEq, Prod.mk.injEq] at e4
      have := hf a c1
      omega
    · have d1 : a ≠ j := fun e => hne ⟨e, by omega⟩
      have d2 := hf a c1
      obtain ⟨a', e1, e2, e3⟩ := exists_left hj (show j < a by omega)
      have e5 := h6 a' a e1 c1 e2 e3
      have e4 := h7 a' a e1 c1 e2 e3 (j, j - 1) (h3 j hj).2
        (by rw [e5, show a - 1 = b by omega]; exact b3.symm)
      rw [Prod.mk.injEq, Prod.mk.injEq] at e4
      omega
  have h9 : ∀ i j, Nxt I i j → cl (i + 1) = cl (j - 1) := by
    rintro i j ⟨hi, hj, ⟨h, hl⟩ | ⟨hl, hf⟩⟩
    · exact h6 i j hi hj h hl
    · exact h8 i j hi hj hl hf
  refine ⟨h1, h4, fun i j hn => ⟨h9 i j hn, fun a b hab e => ?_⟩, fun i hi hn => ?_⟩
  · refine h5 (i, i + 1) (j, j - 1) (h3 i hn.1).1 (h3 j hn.2.1).2 ?_ (h9 i j hn) (a, b) hab e
    rw [Ne, Prod.mk.injEq]
    omega
  · have a1 : 0 < ((brd m I).filter fun p => cl p.2 = cl i).card := by
      have := two i hi hn
      omega
    obtain ⟨⟨a, b⟩, hx⟩ := card_pos.1 a1
    obtain ⟨b2, b3⟩ := mem_filter.1 hx
    have b3 : cl b = cl i := b3
    obtain ⟨c1, c2, c3, c4⟩ := mem_brd.1 b2
    rcases c4 with c4 | c4
    · exact ⟨a, c1, by rw [← b3, c4]⟩
    · obtain ⟨a', ha⟩ := exists_prv c1
      exact ⟨a', ha.1, by rw [h9 a' a ha, ← b3, show a - 1 = b by omega]⟩

omit [DecidableEq α] in
/-- the classes after two different posts are different -/
theorem posts_inj {m : ℕ} {I : Finset ℕ} {cl : ℕ → α}
    (h2 : ∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I)
    (h3 : ∀ i j, Nxt I i j → cl (i + 1) = cl (j - 1) ∧
      ∀ a b, (a, b) ∈ brd m I → cl b = cl (i + 1) → (a, b) = (i, i + 1) ∨ (a, b) = (j, j - 1))
    {i i' : ℕ} (hi : i ∈ I) (hi' : i' ∈ I) (e : cl (i + 1) = cl (i' + 1)) : i = i' := by
  obtain ⟨j, hj⟩ := exists_nxt hi
  have a1 := h2 i' hi'
  have a2 := (h3 i j hj).2 i' (i' + 1) (mem_brd.2 ⟨hi', a1.2.1, a1.2.2.1, Or.inl rfl⟩) e.symm
  rw [Prod.mk.injEq, Prod.mk.injEq] at a2
  omega

/-- the place `l` lies between the post `i` and the next post `j`, going round -/
def InW (i j l : ℕ) : Prop := (i < j ∧ i < l ∧ l < j) ∨ (j ≤ i ∧ (l < j ∨ i < l))

theorem Nxt.unique {I : Finset ℕ} {i j j' : ℕ} (h : Nxt I i j) (h' : Nxt I i j') : j = j' := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨_, b2, b3⟩ := h'
  rcases a3 with ⟨a3, a4⟩ | ⟨a3, a4⟩ <;> rcases b3 with ⟨b3, b4⟩ | ⟨b3, b4⟩
  · have := a4 j' b2
    have := b4 j a2
    omega
  · have := b3 j a2
    omega
  · have := a3 j' b2
    omega
  · have := a4 j' b2
    have := b4 j a2
    omega

/-- every place that is no post lies between two consecutive posts, going round -/
theorem exists_window {I : Finset ℕ} (hne : I.Nonempty) {l : ℕ} (hl : l ∉ I) :
    ∃ i j, Nxt I i j ∧ InW i j l := by
  have hp : ∀ p ∈ I, p ≠ l := fun p hp e => hl (e ▸ hp)
  obtain ⟨u, hu, hu'⟩ := exists_first_post hne
  obtain ⟨w, hw, hw'⟩ := exists_last_post hne
  have huw := hu' w hw
  by_cases c1 : ∃ a ∈ I, a < l
  · obtain ⟨a, ha, hal⟩ := c1
    obtain ⟨i, hi, h1, h2⟩ := exists_left ha hal
    by_cases c2 : ∃ b ∈ I, l < b
    · obtain ⟨b, hb, hlb⟩ := c2
      obtain ⟨j, hj, h3, h4⟩ := exists_right hb hlb
      refine ⟨i, j, ⟨hi, hj, Or.inl ⟨by omega, fun p q => ?_⟩⟩, Or.inl ⟨by omega, h1, h3⟩⟩
      have := h2 p q
      have := h4 p q
      have := hp p q
      omega
    · refine ⟨w, u, ⟨hw, hu, Or.inr ⟨hw', hu'⟩⟩, Or.inr ⟨huw, Or.inr ?_⟩⟩
      have := hp w hw
      by_contra hc
      exact c2 ⟨w, hw, by omega⟩
  · refine ⟨w, u, ⟨hw, hu, Or.inr ⟨hw', hu'⟩⟩, Or.inr ⟨huw, Or.inl ?_⟩⟩
    have := hp u hu
    by_contra hc
    exact c1 ⟨u, hu, by omega⟩

omit [DecidableEq α] in
/-- the places in the class after the post `i` are exactly those between `i` and the next post -/
theorem posts_window {m : ℕ} {I : Finset ℕ} {cl : ℕ → α}
    (adj : ∀ i, i ∉ I → i + 1 ∉ I → i + 1 < m → cl i = cl (i + 1))
    (h2 : ∀ i ∈ I, 0 < i ∧ i + 1 < m ∧ i + 1 ∉ I ∧ i - 1 ∉ I)
    (h3 : ∀ i j, Nxt I i j → cl (i + 1) = cl (j - 1) ∧
      ∀ a b, (a, b) ∈ brd m I → cl b = cl (i + 1) → (a, b) = (i, i + 1) ∨ (a, b) = (j, j - 1))
    {i j l : ℕ} (hn : Nxt I i j) (hl : l < m) (hlI : l ∉ I) :
    cl l = cl (i + 1) ↔ InW i j l := by
  have key : ∀ i j, Nxt I i j → InW i j l → cl l = cl (i + 1) := by
    rintro i j hn hw
    have a1 := h2 i hn.1
    have a2 := h2 j hn.2.1
    have a3 : ∀ p ∈ I, (i < j ∧ (p ≤ i ∨ j ≤ p)) ∨ (j ≤ i ∧ p ≤ i ∧ j ≤ p) := by
      intro p hp
      rcases hn.2.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨b1, b2 p hp⟩
      · exact Or.inr ⟨b1 j hn.2.1, b1 p hp, b2 p hp⟩
    rcases hw with ⟨w1, w2, w3⟩ | ⟨w1, w2 | w2⟩
    · have b1 := posts_stretch adj (a := i + 1) (l - (i + 1)) (by omega) fun p b1 b2 b3 => by
        have := a3 p b3
        omega
      rw [show i + 1 + (l - (i + 1)) = l by omega] at b1
      exact b1.symm
    · have b1 := posts_stretch adj (a := l) (j - 1 - l) (by omega) fun p b1 b2 b3 => by
        have := a3 p b3
        omega
      rw [show l + (j - 1 - l) = j - 1 by omega] at b1
      rw [b1, (h3 i j hn).1]
    · have b1 := posts_stretch adj (a := i + 1) (l - (i + 1)) (by omega) fun p b1 b2 b3 => by
        have := a3 p b3
        omega
      rw [show i + 1 + (l - (i + 1)) = l by omega] at b1
      exact b1.symm
  refine ⟨fun e => ?_, key i j hn⟩
  obtain ⟨i', j', h4, h5⟩ := exists_window ⟨i, hn.1⟩ hlI
  have h6 : i = i' := posts_inj h2 h3 hn.1 h4.1 (e.symm.trans (key i' j' h4 h5))
  subst h6
  rwa [hn.unique h4]

/-- If `F` is constant on the classes, it has at most as many values as there are classes; if it has
as many, it has different values on different classes. -/
theorem factor_card {ι β : Type*} [DecidableEq β] {P : Finset ι} {cl : ι → α} {F : ι → β}
    (h : ∀ i ∈ P, ∀ j ∈ P, cl i = cl j → F i = F j) :
    (P.image F).card ≤ (P.image cl).card ∧
      ((P.image cl).card ≤ (P.image F).card → ∀ i ∈ P, ∀ j ∈ P, F i = F j → cl i = cl j) := by
  classical
  rcases P.eq_empty_or_nonempty with e | ⟨i0, h0⟩
  · subst e
    simp
  · have h1 : ∀ a, ∃ b, ∀ i ∈ P, cl i = a → F i = b := by
      intro a
      by_cases c : ∃ i ∈ P, cl i = a
      · obtain ⟨i, hi, hia⟩ := c
        exact ⟨F i, fun j hj e => h j hj i hi (e.trans hia.symm)⟩
      · exact ⟨F i0, fun j hj e => (c ⟨j, hj, e⟩).elim⟩
    choose φ hφ using h1
    have h2 : P.image F = (P.image cl).image φ := by
      rw [image_image]
      exact image_congr fun i hi => hφ _ i (mem_coe.1 hi) rfl
    rw [h2]
    refine ⟨card_image_le, fun h3 i hi j hj e => ?_⟩
    have h4 := card_image_iff.1 (le_antisymm card_image_le h3)
    refine h4 (mem_coe.2 (mem_image_of_mem cl hi)) (mem_coe.2 (mem_image_of_mem cl hj)) ?_
    rw [← hφ _ i hi rfl, ← hφ _ j hj rfl, e]

/-- a function that has the same value at each post and at the next one to its right is constant on
the posts -/
theorem posts_const {β : Type*} {I : Finset ℕ} (f : ℕ → β)
    (h : ∀ i j, Nxt I i j → i < j → f i = f j) : ∀ i ∈ I, ∀ j ∈ I, f i = f j := by
  have key : ∀ n i j, i ∈ I → j ∈ I → i ≤ j → j - i ≤ n → f i = f j := by
    intro n
    induction n with
    | zero => intro i j _ _ h1 h2; rw [show i = j by omega]
    | succ n ih =>
      intro i j hi hj h1 h2
      rcases h1.eq_or_lt with e | h3
      · rw [e]
      · obtain ⟨a, ha, h4, h5⟩ := exists_left hi h3
        have h6 := h5 i hi
        rw [ih i a hi ha (by omega) (by omega)]
        exact h a j ⟨ha, hj, Or.inl ⟨h4, h5⟩⟩ h4
  intro i hi j hj
  rcases le_total i j with h1 | h1
  · exact key _ i j hi hj h1 le_rfl
  · exact (key _ j i hj hi h1 le_rfl).symm

end VertexGuards
