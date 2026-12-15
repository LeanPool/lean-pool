/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/
/- Modified by Lean Pool contributors for integration. -/
module

public import LeanPool.IndependentDominationCKKO.Reduction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Peeling a closed neighborhood

Counts vertices isolated by deleting a closed neighborhood and extends a witness from the remainder.
-/

@[expose] public section

namespace IndependentDominationCKKO.Proof

open Finset

variable {V : Type*}

/-- Active neighbors of a vertex that have exactly one active neighbor. -/
noncomputable def leaves (G : SimpleGraph V) (s : Finset V) (v : V) : Finset V :=
  by classical exact (neighbors G s v).filter (fun w => (neighbors G s w).card = 1)

@[simp] theorem mem_leaves {G : SimpleGraph V} {s : Finset V} {v w : V} :
    w ∈ leaves G s v ↔ w ∈ neighbors G s v ∧ (neighbors G s w).card = 1 := by
  classical simp [leaves]

/-- Each non-leaf of the active graph has a leaf attached to it. -/
def Supported (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, 1 < (neighbors G s x).card → (leaves G s x).Nonempty

theorem exists_supported_vertex {G : SimpleGraph V} {s : Finset V}
    (hs : s.Nonempty) (hn : ∀ x ∈ s, (neighbors G s x).Nonempty) (hl : Supported G s) :
    ∃ v ∈ s, (leaves G s v).Nonempty ∧ ∀ y ∈ s, (leaves G s y).card ≤ (leaves G s v).card := by
  obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun x => (leaves G s x).card) hs
  refine ⟨v, hv, card_pos.mp ?_, hmax⟩
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := hn x hx
  have hyS := (mem_neighbors.mp hy).1
  by_cases h : (neighbors G s y).card = 1
  · exact (card_pos.mpr ⟨y, mem_leaves.mpr ⟨hy, h⟩⟩).trans_le (hmax x hx)
  · have := card_pos.mpr (hn y hyS)
    exact (card_pos.mpr (hl y hyS (by omega))).trans_le (hmax y hyS)

/-- A small algebraic bound on the number of vertices charged to a single closed neighborhood.
Here d is its open degree, t is the number of its leaf neighbors and z counts new isolates. -/
theorem block_bound {D B d t z : ℕ} (ht : 1 ≤ t) (htd : t ≤ d) (hd : d ≤ D)
    (hz : z ≤ (d - t) * t) (hb : (D - t + 1) * (t + 1) ≤ B) :
    D * (d + 1 + z) ≤ B * d := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le htd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 1 + c + a - (1 + c) = a by omega] at hz
  rw [show 1 + c + a + b - (1 + c) = a + b by omega] at hb
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hz _)
    _ ≤ _ := by
      show (1 + c + a + b) * (1 + c + a + 1 + a * (1 + c)) ≤
        ((a + b + 1) * (1 + c + 1)) * (1 + c + a)
      nlinarith only [Nat.zero_le (b * c * c), Nat.zero_le (b * c)]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

private theorem multiple_neighbors {G : SimpleGraph V} {s : Finset V} {x v z : V}
    (hv : v ∈ s) (hz : z ∈ s) (hvz : v ≠ z) (hxv : G.Adj x v) (hxz : G.Adj x z) :
    (neighbors G s x).card ≠ 1 := by
  intro h
  exact hvz (card_le_one.mp h.le v (mem_neighbors.mpr ⟨hv, hxv⟩) z (mem_neighbors.mpr ⟨hz, hxz⟩))

/-- With v chosen to maximize its number of leaf neighbors, charge each new isolate
to the non-leaf neighbor of v to which it was attached. -/
private theorem isolated_count {G : SimpleGraph V} {s U Z : Finset V} {v : V} (hv : v ∈ s)
    (hn : ∀ x ∈ s, (neighbors G s x).Nonempty) (hl : Supported G s)
    (hmax : ∀ y ∈ s, (leaves G s y).card ≤ (leaves G s v).card)
    (hU : ∀ x, x ∈ U ↔ x ∈ s ∧ x ≠ v ∧ ¬ G.Adj v x)
    (hZ : ∀ x, x ∈ Z ↔ x ∈ U ∧ ¬ (neighbors G U x).Nonempty) :
    Z.card ≤ ((neighbors G s v).card - (leaves G s v).card) * (leaves G s v).card := by
  classical
  let C := neighbors G s v \ leaves G s v
  have sub : Z ⊆ C.biUnion (leaves G s) := by
    intro z hz
    obtain ⟨hzU, hiso⟩ := (hZ z).mp hz
    obtain ⟨hzS, hzv, hnvz⟩ := (hU z).mp hzU
    have cover : ∀ y ∈ neighbors G s z, y ∈ C := by
      intro y hy
      obtain ⟨hys, hzy⟩ := mem_neighbors.mp hy
      have hyv : y ≠ v := fun e => hnvz (e ▸ hzy.symm)
      have hvy : G.Adj v y := by
        by_contra h
        exact hiso ⟨y, mem_neighbors.mpr ⟨(hU y).mpr ⟨hys, hyv, h⟩, hzy⟩⟩
      refine mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨hys, hvy⟩, ?_⟩
      exact fun h => multiple_neighbors hv hzS hzv.symm hvy.symm hzy.symm ((mem_leaves.mp h).2)
    have hleaf : (neighbors G s z).card = 1 := by
      by_contra h
      have := card_pos.mpr (hn z hzS)
      obtain ⟨a, ha⟩ := hl z hzS (by omega)
      obtain ⟨haz, ha1⟩ := mem_leaves.mp ha
      have haC := mem_sdiff.mp (cover a haz)
      exact haC.2 (mem_leaves.mpr ⟨haC.1, ha1⟩)
    obtain ⟨y, hy⟩ := hn z hzS
    exact mem_biUnion.mpr ⟨y, cover y hy, mem_leaves.mpr
      ⟨mem_neighbors.mpr ⟨hzS, (mem_neighbors.mp hy).2.symm⟩, hleaf⟩⟩
  have hC := card_biUnion_le_card_mul C (leaves G s) (leaves G s v).card
    (fun y hy => hmax y (mem_neighbors.mp (mem_sdiff.mp hy).1).1)
  have hsub : leaves G s v ⊆ neighbors G s v := fun _ h => (mem_leaves.mp h).1
  simpa [C, card_sdiff_of_subset hsub] using (card_le_card sub).trans hC

/-- Remove a closed neighborhood and all isolates it creates. The recursive witness extends
by the center and these isolates. The displayed inequality pays for the extension. -/
theorem peel {G : SimpleGraph V} {s : Finset V} {D B : ℕ} (hs : s.Nonempty)
    (hn : ∀ x ∈ s, (neighbors G s x).Nonempty)
    (hdegree : ∀ x ∈ s, (neighbors G s x).card ≤ D)
    (hl : Supported G s) (hB : ∀ t ≤ D, (D - t + 1) * (t + 1) ≤ B) :
    ∃ T ⊆ s, T.card < s.card ∧ (∀ x ∈ T, (neighbors G T x).Nonempty) ∧
      ∀ I, Witness G T I → D * T.card + B * I.card ≤ B * T.card →
        ∃ J, Witness G s J ∧ D * s.card + B * J.card ≤ B * s.card := by
  classical
  obtain ⟨v, hv, ht, hmax⟩ := exists_supported_vertex hs hn hl
  let N := neighbors G s v
  let U := s \ insert v N
  let Z := U.filter (fun x => ¬ (neighbors G U x).Nonempty)
  let T := U \ Z
  have hU : ∀ x, x ∈ U ↔ x ∈ s ∧ x ≠ v ∧ ¬ G.Adj v x := by
    intro x
    simp [U, N]
    tauto
  have hZ : ∀ x, x ∈ Z ↔ x ∈ U ∧ ¬ (neighbors G U x).Nonempty := by simp [Z]
  have hTU : T ⊆ U := sdiff_subset
  have hUS : U ⊆ s := sdiff_subset
  have hTS := hTU.trans hUS
  have hcard : T.card + Z.card + (N.card + 1) = s.card := by
    have hclosed : insert v N ⊆ s := insert_subset hv (fun _ h => (mem_neighbors.mp h).1)
    have hself : v ∉ N := fun h => (mem_neighbors.mp h).2.ne rfl
    rw [show T.card + Z.card = U.card from card_sdiff_add_card_eq_card (filter_subset ..),
      ← card_insert_of_notMem hself]
    exact card_sdiff_add_card_eq_card hclosed
  refine ⟨T, hTS, by omega, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxU, hxZ⟩ := mem_sdiff.mp hx
    by_contra he
    apply hxZ
    refine (hZ x).mpr ⟨hxU, ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨hyU, hxy⟩ := mem_neighbors.mp hy
    have hyZ : y ∉ Z := fun h => ((hZ y).mp h).2 ⟨x, mem_neighbors.mpr ⟨hxU, hxy.symm⟩⟩
    exact he ⟨y, mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨hyU, hyZ⟩, hxy⟩⟩
  · intro I hi hsize
    let J := insert v (Z ∪ I)
    have hZU : Z ⊆ U := filter_subset ..
    have hIU := hi.sub.trans hTU
    have hunion : Z ∪ I ⊆ U := union_subset hZU hIU
    have hfree : ∀ z ∈ Z, ∀ y ∈ U, ¬ G.Adj z y := by
      intro z hz y hy hzy
      exact ((hZ z).mp hz).2 ⟨y, mem_neighbors.mpr ⟨hy, hzy⟩⟩
    refine ⟨J, ⟨insert_subset hv (hunion.trans hUS), ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact hxy.ne rfl
      · exact ((hU _).mp (hunion hy')).2.2 hxy
      · exact ((hU _).mp (hunion hx')).2.2 hxy.symm
      · rcases mem_union.mp hx' with hxZ | hxI
        · exact hfree _ hxZ _ (hunion hy') hxy
        rcases mem_union.mp hy' with hyZ | hyI
        · exact hfree _ hyZ _ (hIU hxI) hxy.symm
        · exact hi.independent _ hxI _ hyI hxy
    · intro x hx
      by_cases hxv : x = v
      · exact Or.inl (mem_insert.mpr (.inl hxv))
      by_cases hvx : G.Adj v x
      · exact Or.inr ⟨v, mem_insert_self .., hvx.symm⟩
      have hxU := (hU x).mpr ⟨hx, hxv, hvx⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inl (mem_insert_of_mem (mem_union_left _ hxZ))
      rcases hi.dominates x (mem_sdiff.mpr ⟨hxU, hxZ⟩) with hxI | ⟨y, hy, hxy⟩
      · exact Or.inl (mem_insert_of_mem (mem_union_right _ hxI))
      · exact Or.inr ⟨y, mem_insert_of_mem (mem_union_right _ hy), hxy⟩
    · have hz := isolated_count hv hn hl hmax hU hZ
      have htd : (leaves G s v).card ≤ N.card := card_le_card fun _ h => (mem_leaves.mp h).1
      have hd := hdegree v hv
      have hb := block_bound (card_pos.mpr ht) htd hd hz (hB _ (htd.trans hd))
      have hj : J.card ≤ Z.card + I.card + 1 :=
        (card_insert_le ..).trans (Nat.add_le_add_right (card_union_le Z I) 1)
      have hj' := Nat.mul_le_mul_left B hj
      rw [← hcard]
      dsimp only [N] at *
      simp only [Nat.mul_add, Nat.mul_one] at hb hj' ⊢
      omega

end IndependentDominationCKKO.Proof
