/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.Basic

@[expose] public section
namespace TotalDominationError.WOW281

variable {V W : Type}

/-- Every vertex needs a neighbor in S, including the vertices of S. -/
def totalDominating (A : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ x, ∃ y, S y ∧ A x y

/-- The minimum size of a total dominating set, counted using L, is attained at k. -/
def hasTotalDomination (L : List V) (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ S, totalDominating A S ∧ sz L S = k) ∧
  (∀ S, totalDominating A S → k ≤ sz L S)

/-- A matching lists one orientation of each of its edges. -/
def endpoints (E : List (V × V)) : List V :=
  E.flatMap (fun e => [e.1, e.2])

/-- Every listed pair is an edge of A and no vertex occurs twice among the endpoints. -/
def matching (A : V → V → Prop) (E : List (V × V)) : Prop :=
  (∀ e ∈ E, A e.1 e.2) ∧ (endpoints E).Nodup

/-- A matching of k edges exists and every matching has at most k edges. -/
def hasMatchingNumber (A : V → V → Prop) (k : Nat) : Prop :=
  (∃ E, matching A E ∧ E.length = k) ∧
  (∀ E, matching A E → E.length ≤ k)

/-- The loopless complement. -/
def complAdj (A : V → V → Prop) (v x : V) : Prop :=
  v ≠ x ∧ ¬ A v x

/-- S is independent in the complement induced on the open
complement-neighborhood of v. The ambient list still counts S. -/
def localIndependent (A : V → V → Prop) (v : V) (S : V → Prop) : Prop :=
  (∀ x, S x → complAdj A v x) ∧ independent (complAdj A) S

/-- In the complement, the open neighborhood of v has independence number k as counted by L. -/
def hasLocalAlpha (L : List V) (A : V → V → Prop) (v : V) (k : Nat) : Prop :=
  (∃ S, localIndependent A v S ∧ sz L S = k) ∧
  (∀ S, localIndependent A v S → sz L S ≤ k)

/-- Both the minimum local independence number and its frequency.
The function records attained maxima at every vertex. -/
def hasMinFrequency (L : List V) (A : V → V → Prop) (ell f : Nat) : Prop :=
  ∃ val : V → Nat, (∀ v, hasLocalAlpha L A v (val v)) ∧
    (∃ v, val v = ell) ∧ (∀ v, ell ≤ val v) ∧
    sz L (fun v => val v = ell) = f

theorem sizeOfList (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (T : List V) (ht : T.Nodup) :
    sz L (fun x => x ∈ T) = T.length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp ht
    have hd : ∀ x, x = a → ¬ x ∈ T := by
      intro x hx
      subst x
      exact ha
    calc
      _ = sz L (fun x => x = a ∨ x ∈ T) := sz_congr L (fun _ => List.mem_cons)
      _ = sz L (fun x => x = a) + sz L (fun x => x ∈ T) :=
        sz_or L (fun x => x = a) (fun x => x ∈ T) hd
      _ = _ := by rw [sz_singleton L hn hc, ih ht, List.length_cons, Nat.add_comm]

theorem matchingOrderBound (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {A : V → V → Prop} (E : List (V × V)) (h : matching A E) :
    2 * E.length ≤ L.length := by
  have hlen : ∀ F : List (V × V), (endpoints F).length = 2 * F.length := by
    intro F
    induction F with
    | nil => rfl
    | cons e F ih =>
      change (e.1 :: e.2 :: endpoints F).length = 2 * (e :: F).length
      rw [List.length_cons, List.length_cons, ih, List.length_cons]
      omega
  have hsize := sz_le_length L (fun x => x ∈ endpoints E)
  rw [sizeOfList L hn hc (endpoints E) h.2, hlen] at hsize
  exact hsize

/-- An independent set in the complement meets a color class of
the original graph at most once. -/
theorem onePerColor (L : List V) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    {A : V → V → Prop} (col : V → W)
    (hp : ∀ x y, A x y → col x ≠ col y)
    {S : V → Prop} (hi : independent (complAdj A) S) (i : W) :
    sz L (fun x => S x ∧ col x = i) ≤ 1 := by
  by_cases he : ∃ x, S x ∧ col x = i
  · obtain ⟨x, hx, hxcol⟩ := he
    have hsub : ∀ y, S y ∧ col y = i → y = x := by
      intro y hy
      apply Classical.byContradiction
      intro hne
      exact hi y x hy.1 hx ⟨hne, fun e => hp y x e (hy.2.trans hxcol.symm)⟩
    have h := sz_mono L (P := fun y => S y ∧ col y = i) (Q := fun y => y = x) hsub
    rw [sz_singleton L hn hc] at h
    exact h
  · have h := sz_mono L (P := fun x => S x ∧ col x = i) (Q := fun _ => False)
      (fun x hx => he ⟨x, hx⟩)
    rw [sz_empty] at h
    exact Nat.le_trans h (by decide)

end TotalDominationError.WOW281
