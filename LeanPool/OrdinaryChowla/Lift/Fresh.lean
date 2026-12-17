/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Graph

/-! # Growth of states with coprime prime products -/

@[expose] public section

namespace Chowla.Lift

open Finset

variable {α : Type*} [DecidableEq α]
variable {E : Edges α} {P : Finset ℕ} {V : Finset α} {x y : α} {p q i : ℕ}

/-- A state reached in i steps records the endpoint and the products of the
first and second edge labels along the path. -/
structure Valid (V : Finset α) (i : ℕ) (u : State α) : Prop where
  vertex : u.1 ∈ V
  left_pos : 0 < u.2.1
  right_pos : 0 < u.2.2
  coprime : u.2.1.Coprime u.2.2
  left_size : u.2.1.primeFactors.card ≤ i
  right_size : u.2.2.primeFactors.card ≤ i

omit [DecidableEq α] in
theorem valid_initial (hx : x ∈ V) : Valid V 0 (x, 1, 1) := by
  constructor <;> simp [hx]

/-- Extensions with unequal labels avoiding the opposite accumulated prime factors. -/
def fresh (E : Edges α) (V : Finset α) (u : State α) : Finset (State α) :=
  (row E V u.1).filter fun z =>
    z.2.1 ∉ u.2.2.primeFactors ∧ z.2.2 ∉ u.2.1.primeFactors ∧ z.2.1 ≠ z.2.2

@[simp] theorem mem_fresh {u : State α} :
    (y, p, q) ∈ fresh E V u ↔ y ∈ V ∧ (p, q) ∈ E u.1 y ∧
      p ∉ u.2.2.primeFactors ∧ q ∉ u.2.1.primeFactors ∧ p ≠ q := by
  simp [fresh, and_assoc]

/-- Move to the next vertex and multiply each running label by its new factor. -/
def advance (u z : State α) : State α := (z.1, u.2.1 * z.2.1, u.2.2 * z.2.2)

theorem valid_advance (hE : Labelling E P) {u z : State α}
    (hu : Valid V i u) (hz : z ∈ fresh E V u) :
    Valid V (i + 1) (advance u z) := by
  obtain ⟨y, p, q⟩ := z
  obtain ⟨hy, he, hp, hq, hne⟩ := mem_fresh.mp hz
  obtain ⟨hp', hq'⟩ := hE.labels he
  have pp := hE.primes _ hp'
  have pq := hE.primes _ hq'
  have hpc : p.Coprime u.2.2 :=
    pp.coprime_iff_not_dvd.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨pp, h, hu.right_pos.ne'⟩)
  have hqc : q.Coprime u.2.1 :=
    pq.coprime_iff_not_dvd.mpr fun h => hq (Nat.mem_primeFactors.mpr ⟨pq, h, hu.left_pos.ne'⟩)
  refine ⟨hy, Nat.mul_pos hu.left_pos pp.pos, Nat.mul_pos hu.right_pos pq.pos,
    (hu.coprime.mul_right hqc.symm).mul_left (hpc.mul_right
      ((Nat.coprime_primes pp pq).mpr hne)), ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.left_pos.ne' pp.ne_zero, pp.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.left_size 1)
  · dsimp [advance]
    rw [Nat.primeFactors_mul hu.right_pos.ne' pq.ne_zero, pq.primeFactors]
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hu.right_size 1)

theorem fresh_card (hE : Labelling E P) {u : State α}
    (hu : Valid V i u) :
    (row E V u.1).card ≤ (fresh E V u).card + (i + i + 1) * P.card := by
  have hs : fresh E V u ⊆ row E V u.1 := filter_subset _ _
  have hc := hE.delete_cost V u.1 u.2.2.primeFactors u.2.1.primeFactors true
    (row E V u.1 \ fresh E V u) sdiff_subset (by
      intro z hz
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hz
      simpa [fresh, hr, Classical.or_iff_not_imp_left] using hn)
  rw [← card_sdiff_add_card_eq_card hs, Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.add_le_add hu.right_size hu.left_size) 1))

/-- We require only a power lower bound for the number of different states.
A last edge can be recovered from its two prime divisor labels. -/
def extensions (E : Edges α) (V : Finset α) (s : Finset (State α)) :=
  s.sigma fun u => fresh E V u

/-- A starting state paired with the data of one additional step. -/
abbrev Ext (α : Type*) := (_u : State α) × State α

/-- State obtained after performing the recorded extension. -/
def endState (u : Ext α) : State α := advance u.1 u.2

theorem size_fibre (hE : Labelling E P) {s : Finset (State α)}
    (hs : ∀ u ∈ s, Valid V i u) (t : State α)
    (ht : t ∈ (extensions E V s).image endState) :
    ((extensions E V s).filter (fun z => endState z = t)).card ≤ (i + 1) ^ 2 := by
  have ht' : Valid V (i + 1) t := by
    obtain ⟨⟨u, z⟩, h, rfl⟩ := mem_image.mp ht
    exact valid_advance hE (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2
  apply le_trans (b := (t.2.1.primeFactors ×ˢ t.2.2.primeFactors).card)
  · apply card_le_card_of_injOn (fun z : Ext α => z.2.2)
    · rintro ⟨u, y, p, q⟩ h
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      have he := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      obtain ⟨hp, hq⟩ := hE.labels he
      subst t
      exact mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hE.primes p hp, dvd_mul_left _ _, ht'.left_pos.ne'⟩,
         Nat.mem_primeFactors.mpr ⟨hE.primes q hq, dvd_mul_left _ _, ht'.right_pos.ne'⟩⟩
    · rintro ⟨⟨x, a, b⟩, y, p, q⟩ h ⟨⟨x', a', b'⟩, y', p', q'⟩ h' heq
      change (p, q) = (p', q') at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hm, ht⟩ := mem_filter.mp h
      obtain ⟨hm', ht''⟩ := mem_filter.mp h'
      have he : (p, q) ∈ E x y := (mem_fresh.mp (mem_sigma.mp hm).2).2.1
      have he' : (p, q) ∈ E x' y' := (mem_fresh.mp (mem_sigma.mp hm').2).2.1
      obtain ⟨hp, hq⟩ := hE.labels he
      have eq : (y, a * p, b * q) = (y', a' * p, b' * q) := ht.trans ht''.symm
      obtain ⟨rfl, hprod⟩ := Prod.mk.inj eq
      obtain ⟨ha, hb⟩ := Prod.mk.inj hprod
      have hxx := hE.source he he'
      have haa := Nat.eq_of_mul_eq_mul_right (hE.primes _ hp).pos ha
      have hbb := Nat.eq_of_mul_eq_mul_right (hE.primes _ hq).pos hb
      subst x' a' b'
      rfl
  · rw [card_product, sq]
    exact Nat.mul_le_mul ht'.left_size ht'.right_size

/-- The degree threshold suffices for a factor of N growth even after deleting
old labels and identifying all paths with the same endpoint and ratio. -/
def capacity (l N : ℕ) : ℕ := ((l + 1) ^ 2 + (l + l + 1)) * N

theorem grow (hE : Labelling E P) {l : ℕ}
    (hdeg : ∀ x ∈ V, capacity l P.card ≤ (row E V x).card)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V i u) (hi : i ≤ l) :
    s.card * P.card ≤ ((extensions E V s).image endState).card := by
  have lower : (i + 1) ^ 2 * (s.card * P.card) ≤ (extensions E V s).card := by
    rw [extensions, card_sigma, show (i + 1) ^ 2 * (s.card * P.card) =
      ∑ _u ∈ s, (i + 1) ^ 2 * P.card by simp; ring]
    refine sum_le_sum ?_
    intro u hu
    have vu := hs u hu
    have hm : capacity i P.card ≤ capacity l P.card := by unfold capacity; gcongr
    have hb := hm.trans ((hdeg _ vu.vertex).trans (fresh_card hE vu))
    rw [capacity, add_mul] at hb
    exact Nat.le_of_add_le_add_right hb
  have upper := card_le_mul_card_image (extensions E V s) ((i + 1) ^ 2) (size_fibre hE hs)
  exact Nat.le_of_mul_le_mul_left (lower.trans upper) (by positivity)

omit [DecidableEq α] in
theorem collision {l : ℕ} (hsize : V.card < P.card ^ l)
    {s : Finset (State α)} (hs : ∀ u ∈ s, Valid V l u) (hle : P.card ^ l ≤ s.card) :
    ∃ u ∈ s, ∃ v ∈ s, u.1 = v.1 ∧ u.2.1 * v.2.2 ≠ v.2.1 * u.2.2 := by
  obtain ⟨u, hu, v, hv, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := Prod.fst) (hsize.trans_le hle) (fun z hz => (hs z hz).vertex)
  refine ⟨u, hu, v, hv, he, ?_⟩
  intro eq
  have h1 := (hs u hu).coprime
  have h2 := (hs v hv).coprime
  have ha : u.2.1 = v.2.1 := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right u.2.1 v.2.2))
    (h2.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_right v.2.1 u.2.2))
  rw [ha] at eq
  have hb := Nat.eq_of_mul_eq_mul_left (hs v hv).left_pos eq
  exact hne (Prod.ext he (Prod.ext ha hb.symm))

end Chowla.Lift
