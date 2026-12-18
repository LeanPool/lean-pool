/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Euler
public import LeanPool.WhiteheadAsphericity.IdentitySystem.MarkedOps

/-! A marked annulus realizes either orientation of a single colored row.
The vertices, bands, faces and components are counted by explicit orbit
representatives. The potential at the marker is the identity. -/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid

variable {G : Type*} [Group G] {m : ℕ}

namespace Annulus
variable {I : Type}

private abbrev Darts (I : Type) := (I ⊕ I) ⊕ Unit
private abbrev inside (x : I) : Darts I := .inl (.inl x)
private abbrev outside (x : I) : Darts I := .inl (.inr x)
private abbrev mark : Darts I := .inr ()

private def pair : Equiv.Perm (Darts I) :=
  (Equiv.sumComm I I).sumCongr (1 : Equiv.Perm Unit)

variable [DecidableEq I] (p : Equiv.Perm I) (a : I)

private def turn : Equiv.Perm (Darts I) :=
  Equiv.swap (outside a) mark * ((p.symm.sumCongr p).sumCongr (1 : Equiv.Perm Unit))

private theorem turn_mark : turn p a mark = outside a := by
  simp [turn, mark]

private theorem turn_inside (j : I) : turn p a (inside j) = inside (p.symm j) := by
  simp [turn, inside, outside, mark, Equiv.swap_apply_def]

private theorem turn_outside (j : I) : turn p a (outside j) =
    if p j = a then mark else outside (p j) := by
  simp [turn, outside, mark, Equiv.swap_apply_def]

private theorem circle (t : List I) (hn : (a :: t).Nodup)
    (hc : ((a :: t) ++ [a]).IsChain (fun i j => p i = j)) :
    (mark :: ((a :: t).map outside ++ [mark])).IsChain (fun i j => turn p a i = j) := by
  refine List.isChain_cons_cons.mpr ⟨turn_mark p a, ?_⟩
  suffices ∀ (x : I) (l : List I), a ∉ l →
      (x :: (l ++ [a])).IsChain (fun i j => p i = j) →
      (outside x :: (l.map outside ++ [mark])).IsChain (fun i j => turn p a i = j) from
    this a t (List.nodup_cons.mp hn).1 hc
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ h
    have hx : p x = a := by simpa using h
    simp [turn_outside, hx]
  | cons y l ih =>
    intro h hxy
    obtain ⟨hy, ht⟩ := List.isChain_cons_cons.mp hxy
    have hne : y ≠ a := fun e => h (by simp [e])
    refine List.isChain_cons_cons.mpr ⟨?_, ih y (fun he => h (List.mem_cons_of_mem _ he)) ht⟩
    simp [turn_outside, hy, hne]

omit [DecidableEq I] in
private theorem along (q : Equiv.Perm (Darts I)) (f : I → Darts I)
    (step : ∀ i, orbit q (f (p i)) (f i))
    (t : List I) (hc : (a :: t).IsChain (fun i j => p i = j))
    (j : I) (hj : j ∈ a :: t) : orbit q (f j) (f a) := by
  induction t generalizing a with
  | nil =>
    have : j = a := by simpa using hj
    rw [this]
  | cons k t ih =>
    obtain ⟨e, ht⟩ := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hj with rfl | h
    · exact (orbit q).refl _
    · exact (orbit q).trans' (ih k ht h) (e ▸ step a)

omit [DecidableEq I] in
private theorem band_count : Nat.card (Quotient (orbit (pair (I := I)))) =
    Nat.card (I ⊕ Unit) := by
  let f : Darts I → I ⊕ Unit := Sum.elim (Sum.elim Sum.inl Sum.inl) Sum.inr
  let s : I ⊕ Unit → Darts I := Sum.elim inside Sum.inr
  refine Nat.card_congr (orbitEquiv _ f s ?_ ?_ ?_)
  · rintro ((j|j)|j) <;> rfl
  · rintro (j|j) <;> rfl
  · rintro ((j|j)|j)
    · exact (orbit pair).refl _
    · exact Relation.EqvGen.rel _ _ rfl
    · exact (orbit pair).refl _

private theorem face_count : Nat.card (Quotient (orbit (turn p a * pair))) = Nat.card I := by
  let f : Darts I → I := Sum.elim (Sum.elim id p.symm) (fun _ => p.symm a)
  let q := turn p a * pair
  have ho (j : I) : orbit q (outside j) (inside (p.symm j)) :=
    Relation.EqvGen.rel _ _ (turn_inside p a j)
  refine Nat.card_congr (orbitEquiv q f inside ?_ (fun _ => rfl) ?_)
  · rintro ((j|j)|_)
    · change f (turn p a (outside j)) = j
      rw [turn_outside]
      split
      · next h => change p.symm a = j; rw [← h, p.symm_apply_apply]
      · exact p.symm_apply_apply j
    · change f (turn p a (inside j)) = p.symm j
      rw [turn_inside]
      rfl
    · change f (turn p a mark) = p.symm a
      rw [turn_mark]
      rfl
  · rintro ((j|j)|_)
    · exact (orbit q).refl _
    · exact ho j
    · exact (orbit q).trans' (Relation.EqvGen.rel _ _ (turn_mark p a)) (ho a)

private theorem planar [Finite I] (t : List I)
    (hc : (a :: t).IsChain (fun i j => p i = j)) (he : ∀ i, i ∈ a :: t) :
    Nat.card (Quotient (orbit (turn p a))) + Nat.card (Quotient (orbit (pair (I := I)))) +
      Nat.card (Quotient (orbit (turn p a * pair))) =
        Nat.card (Darts I) + 2 * Nat.card (Quotient (orbit (turn p a) ⊔ orbit pair)) := by
  let := Fintype.ofFinite I
  let q := turn p a
  have hi (j : I) : orbit q (inside j) (inside a) := by
    refine along p a q inside ?_ t hc j (he j)
    intro k
    apply Relation.EqvGen.rel
    rw [show q = turn p a from rfl, turn_inside, p.symm_apply_apply]
  have hm : orbit q mark (outside a) := Relation.EqvGen.rel _ _ (turn_mark p a)
  have ho (j : I) : orbit q (outside j) (outside a) := by
    refine along p a q outside ?_ t hc j (he j)
    intro k
    apply (orbit q).symm'
    by_cases h : p k = a
    · rw [h]
      exact (orbit q).trans' (Relation.EqvGen.rel _ _ (by
        change turn p a (outside k) = mark
        simp [turn_outside, h])) hm
    · apply Relation.EqvGen.rel
      change turn p a (outside k) = outside (p k)
      simp [turn_outside, h]
  have hv : Nat.card (Quotient (orbit q)) = Nat.card Bool := by
    let f : Darts I → Bool := Sum.elim (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => true)
    let s (b : Bool) := if b then outside a else inside a
    refine Nat.card_congr (orbitEquiv q f s ?_ ?_ ?_)
    · rintro ((j|j)|_)
      · change f (turn p a (inside j)) = false
        rw [turn_inside]
        rfl
      · change f (turn p a (outside j)) = true
        rw [turn_outside]
        split <;> rfl
      · change f (turn p a mark) = true
        rw [turn_mark]
        rfl
    · rintro (_|_) <;> rfl
    · rintro ((j|j)|_)
      · exact hi j
      · exact ho j
      · exact hm
  have hcomp : Nat.card (Quotient (orbit q ⊔ orbit pair)) = 1 := by
    let S := orbit q ⊔ orbit pair
    have l : orbit q ≤ S := le_sup_left
    have r : orbit pair ≤ S := le_sup_right
    have hx : ∀ d, S d (outside a) := by
      rintro ((j|j)|_)
      · exact S.trans' (l (hi j)) (r (Relation.EqvGen.rel _ _ rfl))
      · exact l (ho j)
      · exact l hm
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ mark⟩⟩
    intro x y
    exact Quotient.inductionOn₂ x y fun u v =>
      Quotient.sound (S.trans' (hx u) (S.symm' (hx v)))
  unfold q at hv hcomp
  rw [hv, hcomp, band_count, face_count]
  simp [Darts, Nat.card_eq_fintype_card]
  omega

private theorem realize (rows : Fin m → Row G m) (i : Fin m)
    (ρ : Equiv.Perm (rows i).Pos) (ε : ℤ)
    (s : (rows i).Pos → ℤ) (u v : (rows i).Pos → G)
    (hε : ε = 1 ∨ ε = -1)
    (hp : ∀ j, ρ.symm j = if ε = 1 then (rows i).next j else (rows i).prev j)
    (hs : ∀ j, -s j = ε * (rows i).sign j)
    (hv : ∀ j, v j * (u (ρ.symm j))⁻¹ = if ε = 1 then
      (rows i).coeff j else ((rows i).coeff ((rows i).prev j))⁻¹)
    (l : List (rows i).Pos) (x : (rows i).Pos) (t : List (rows i).Pos)
    (hl : l = x :: t) (hn : l.Nodup) (he : ∀ j, j ∈ l)
    (hc : (l ++ [x]).IsChain (fun j k => ρ j = k)) :
    Realized rows (l.map fun j => (Coprod.inl (v j))⁻¹ *
      (Coprod.inr (FreeGroup.of ((rows i).color j)) : Word G m) ^ s j *
      Coprod.inl (u j)).prod := by
  subst l
  let w : Darts (rows i).Pos → G := Sum.elim (Sum.elim u v) (fun _ => 1)
  let r : Ribbon G m (Darts (rows i).Pos) := {
    σ := turn ρ x
    θ := pair
    color := Sum.elim (Sum.elim (rows i).color (rows i).color) (fun _ => (rows i).color x)
    sign := Sum.elim (Sum.elim (fun j => -s j) s) (fun _ => 0)
    coeff := fun d => w (pair d) * (w (turn ρ x d))⁻¹
    involutive := by rintro ((j|j)|j) <;> rfl
    sameColor := by rintro ((j|j)|j) <;> rfl
    opposite := by rintro ((j|j)|j) <;> simp [pair] }
  let A : DiskAtlas rows Unit r := {
    row := fun _ => i
    orient := fun _ => ε
    polarity := fun _ => hε
    disk := ⟨fun z => inside z.2, by
      rintro ⟨⟨⟩,j⟩ ⟨⟨⟩,k⟩ e
      have h := Sum.inl.inj (Sum.inl.inj e)
      cases h
      rfl⟩
    next := by
      intro _ j
      exact (turn_inside ρ x j).trans (congrArg inside (hp j))
    color := fun _ _ => rfl
    sign := fun _ j => hs j
    corner := by
      intro _ j
      change v j * (w (turn ρ x (inside j)))⁻¹ = _
      rw [turn_inside]
      exact hv j }
  let M : MarkedDiagram rows (Darts (rows i).Pos) Unit := {
    ribbon := r
    atlas := A
    marker := mark
    outer := (x :: t).map outside
    fixed := rfl
    nodup := by
      refine List.nodup_cons.mpr ⟨by simp [List.mem_map, mark, outside], hn.map ?_⟩
      exact fun _ _ e => Sum.inr.inj (Sum.inl.inj e)
    circle := circle ρ x t hn hc
    unit := by
      intro d hd
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
      change s j = 1 ∨ s j = -1
      have h := hs j
      rcases hε with h' | h' <;> rcases (rows i).unit j with h'' | h'' <;>
        simp only [h', h'', one_mul, neg_one_mul] at h <;> omega
    disjoint := by
      rintro ⟨_, j⟩
      change inside j ∉ mark :: (x :: t).map outside
      simp [List.mem_map, inside, outside, mark]
    cover := by
      rintro ((j|j)|_)
      · exact Or.inl ⟨⟨(), j⟩, rfl⟩
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, he j, rfl⟩)))
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
    planar := planar ρ x t (List.isChain_append.mp hc).1 he
    potential := w
    corners := fun _ => rfl }
  refine ⟨_, _, inferInstance, inferInstance, M, List.cons_ne_nil _ _, ?_⟩
  rw [M.value_transport]
  change Coprod.inl (1 : G) * r.transport w ((x :: t).map outside) *
    (Coprod.inl (1 : G))⁻¹ = _
  rw [map_one, inv_one, one_mul, mul_one]
  unfold Ribbon.transport
  rw [List.map_map]
  rfl

private def cycle (r : Row G m) : Equiv.Perm r.Pos where
  toFun := r.next
  invFun := r.prev
  left_inv := by
    intro j
    induction j using Fin.lastCases <;> simp [Row.next, Row.prev]
  right_inv := by
    intro j
    induction j using Fin.cases <;> simp [Row.next, Row.prev]

omit [Group G] in
private theorem chain (r : Row G m) :
    (List.finRange (r.n + 1)).IsChain (fun j k => cycle r j = k) := by
  apply List.isChain_iff_getElem.mpr
  intro j hj
  simp only [List.length_finRange] at hj
  let i : Fin r.n := ⟨j, by omega⟩
  have h₁ : (List.finRange (r.n + 1))[j] = i.castSucc := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  have h₂ : (List.finRange (r.n + 1))[j+1] = i.succ := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  rw [h₁, h₂]
  simp [cycle, Row.next]

omit [Group G] in
private theorem forward (r : Row G m) :
    (List.finRange (r.n + 1) ++ [0]).IsChain (fun j k => cycle r j = k) := by
  refine List.isChain_append.mpr ⟨chain r, List.isChain_singleton _, ?_⟩
  simp [List.finRange_succ_last, cycle, Row.next]

omit [Group G] in
private theorem backward (r : Row G m) :
    ((List.finRange (r.n + 1)).reverse ++ [Fin.last r.n]).IsChain
      (fun j k => (cycle r).symm j = k) := by
  refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr ?_, List.isChain_singleton _, ?_⟩
  · exact (chain r).imp (fun _ _ h => (cycle r).symm_apply_eq.mpr h.symm)
  · simp [List.finRange_succ, cycle, Row.prev]

end Annulus

open Annulus

/-- Read the outer circle in the given order, with a negative disk inside. -/
theorem Realized.row_pos (rows : Fin m → Row G m) (i : Fin m) :
    Realized rows (rows i).word := by
  have h := realize rows i (cycle (rows i)) (-1) (rows i).sign (rows i).coeff (fun _ => 1)
    (Or.inr rfl) (by intro j; simp [cycle]) (by intro j; simp)
    (by intro j; simp [cycle]) (List.finRange ((rows i).n + 1)) 0 _
    List.finRange_succ (List.nodup_finRange _) (by simp) (forward (rows i))
  simpa only [Row.word, readList, map_one, inv_one, one_mul] using h

/-- Reading in reverse order puts each inverse coefficient before its letter. -/
theorem Realized.row_neg (rows : Fin m → Row G m) (i : Fin m) :
    Realized rows (rows i).word⁻¹ := by
  have h := realize rows i (cycle (rows i)).symm 1 (fun j => -(rows i).sign j)
    (fun _ => 1) (rows i).coeff (Or.inl rfl) (by intro j; simp [cycle])
    (by intro j; simp) (by intro j; simp) (List.finRange ((rows i).n + 1)).reverse
    (Fin.last (rows i).n) ((List.finRange (rows i).n).map Fin.castSucc).reverse
    (by rw [List.finRange_succ_last]; simp) (by simp [List.nodup_finRange])
    (by simp) (backward (rows i))
  unfold Row.word readList
  rw [List.prod_inv_reverse, List.map_map]
  simpa only [List.map_reverse, Function.comp_def, map_one, mul_one, zpow_neg,
    mul_inv_rev] using h

end IdentitySystem.Diagrams
