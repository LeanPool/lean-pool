/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Basic

/-!
# Extending an independent pair outside M

For an independent M, both endpoints of a complement edge may be
augmented by every vertex of M missed by them. The no-triple part of
alphaTwo ensures that the resulting independent set dominates all
vertices outside M. The counting lemmas use a complete enumeration
without repetitions.
-/

@[expose] public section
namespace MaxInd

variable {V : Type}

/-- The complement on the vertices outside M, extended by isolated points. -/
def compEdge (A : V → V → Prop) (M : V → Prop) (x y : V) : Prop :=
  ¬ M x ∧ ¬ M y ∧ x ≠ y ∧ ¬ A x y

/-- Vertices of M adjacent to neither endpoint. -/
def miss (A : V → V → Prop) (M : V → Prop) (x y z : V) : Prop :=
  M z ∧ ¬ A z x ∧ ¬ A z y

/-- The two endpoints and all vertices of M that they miss. -/
def pairSet (A : V → V → Prop) (M : V → Prop) (x y z : V) : Prop :=
  (z = x ∨ z = y) ∨ miss A M x y z

variable {A : V → V → Prop} {M : V → Prop}

theorem compEdge_symm (hs : ∀ x y, A x y → A y x) :
    ∀ x y, compEdge A M x y → compEdge A M y x := by
  intro x y h
  obtain ⟨hx, hy, hne, hxy⟩ := h
  exact ⟨hy, hx, fun hyx => hne hyx.symm, fun ha => hxy (hs y x ha)⟩

theorem compEdge_irrefl (A : V → V → Prop) (M : V → Prop) (x : V) :
    ¬ compEdge A M x x := by
  intro h
  exact h.2.2.1 rfl

theorem compEdge_exists (hα : alphaTwo A (fun x => ¬ M x)) :
    ∃ x y, compEdge A M x y :=
  hα.1

theorem compEdge_triangleFree (hα : alphaTwo A (fun x => ¬ M x)) :
    ∀ x y z, compEdge A M x y → compEdge A M y z → ¬ compEdge A M x z := by
  intro x y z hxy hyz hxz
  obtain ⟨hx, hy, hneXY, nXY⟩ := hxy
  obtain ⟨_, hz, hneYZ, nYZ⟩ := hyz
  obtain ⟨_, _, hneXZ, nXZ⟩ := hxz
  rcases hα.2 x y z hx hy hz hneXY hneYZ hneXZ with e | e | e
  · exact nXY e
  · exact nYZ e
  · exact nXZ e

theorem compEdge_no_common (hα : alphaTwo A (fun x => ¬ M x)) :
    ∀ x y z, compEdge A M x y → compEdge A M x z → ¬ compEdge A M y z :=
  fun x y z hxy hxz hyz => compEdge_triangleFree hα x y z hxy hyz hxz

theorem sz_pairPoints (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {x y : V} (hne : x ≠ y) : sz L (fun z => z = x ∨ z = y) = 2 := by
  have h := sz_or L (fun z => z = x) (fun z => z = y)
    (fun _ hx hy => hne (hx.symm.trans hy))
  rw [sz_singleton L hn hc x, sz_singleton L hn hc y] at h
  exact h

theorem alphaTwo_sz (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {B : V → Prop} (hα : alphaTwo A B) : 2 ≤ sz L B := by
  obtain ⟨x, y, hx, hy, hne, _⟩ := hα.1
  have h : sz L (fun z => z = x ∨ z = y) ≤ sz L B := by
    apply sz_mono
    intro z hz
    rcases hz with h | h
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
  rw [sz_pairPoints L hn hc hne] at h
  exact h

theorem sz_ge_one_of_exists (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hm : ∃ x, M x) : 1 ≤ sz L M := by
  obtain ⟨x, hx⟩ := hm
  exact sz_pos L hn hc (P := M) (a := x) hx

theorem pairSet_maximal (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hm : independent A M) (hα : alphaTwo A (fun x => ¬ M x))
    {x y : V} (h : compEdge A M x y) : maximalIndependent A (pairSet A M x y) := by
  obtain ⟨hx, hy, hne, hxy⟩ := h
  constructor
  · intro u v hu hv
    rcases hu with (ux | uy) | um
    · subst u
      rcases hv with (vx | vy) | vm
      · subst v
        exact hi x
      · subst v
        exact hxy
      · exact fun e => vm.2.1 (hs x v e)
    · subst u
      rcases hv with (vx | vy) | vm
      · subst v
        exact fun e => hxy (hs y x e)
      · subst v
        exact hi y
      · exact fun e => vm.2.2 (hs y v e)
    · rcases hv with (vx | vy) | vm
      · subst v
        exact um.2.1
      · subst v
        exact um.2.2
      · exact hm u v um.1 vm.1
  · intro z hz
    by_cases hzx : A z x
    · exact ⟨x, Or.inl (Or.inl rfl), hzx⟩
    by_cases hzy : A z y
    · exact ⟨y, Or.inl (Or.inr rfl), hzy⟩
    have hnz : ¬ M z := fun hzm => hz (Or.inr ⟨hzm, hzx, hzy⟩)
    have hxz : x ≠ z := fun he => hz (Or.inl (Or.inl he.symm))
    have hyz : y ≠ z := fun he => hz (Or.inl (Or.inr he.symm))
    rcases hα.2 x y z hx hy hnz hne hyz hxz with e | e | e
    · exact (hxy e).elim
    · exact (hzy (hs y z e)).elim
    · exact (hzx (hs x z e)).elim

theorem pairSet_size (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {x y : V} (h : compEdge A M x y) :
    sz L (pairSet A M x y) = 2 + sz L (miss A M x y) := by
  obtain ⟨hx, hy, hne, _⟩ := h
  have hd : ∀ z, (z = x ∨ z = y) → ¬ miss A M x y z := by
    intro z hz hm
    rcases hz with hzx | hzy
    · subst z
      exact hx hm.1
    · subst z
      exact hy hm.1
  have heq := sz_or L (fun z => z = x ∨ z = y) (miss A M x y) hd
  rw [sz_pairPoints L hn hc hne] at heq
  exact heq

/-- A complement edge extends to a maximal independent set of the stated size. -/
theorem compEdge_maximal (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hm : independent A M) (hα : alphaTwo A (fun x => ¬ M x))
    {x y : V} (h : compEdge A M x y) :
    ∃ S, maximalIndependent A S ∧ sz L S ≤ 2 + sz L (miss A M x y) :=
  ⟨pairSet A M x y, pairSet_maximal hs hi hm hα h,
    Nat.le_of_eq (pairSet_size L hn hc h)⟩

end MaxInd
