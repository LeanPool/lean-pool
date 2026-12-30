/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Sharp

/-!
# The 45-vertex witness

There is one point per cell of a three-by-three square. Each of the
two cliques contains six copies of each of the three labels. The first
clique misses the row of its label and the second misses the column.
We count only the nine kinds of point neighborhoods and the six kinds
of closed clique neighborhoods. No search over vertex subsets is used.
-/

namespace MaxInd
namespace FortyFive

/-- Row, column and omission labels of the three-by-three square. -/
public abbrev K := Fin 3
/-- Six distinct copies share each label on each side. -/
public abbrev C := Fin 6

/-- A point of the square or a labelled copy on one of the two sides. -/
public inductive Vertex where
  | grid (i j : K)
  | side (b : Bool) (a : K) (k : C)
  deriving DecidableEq

/-- Enumerate the eighteen vertices on side b, grouped by label. -/
@[expose] public def sides (b : Bool) : List Vertex :=
  (List.finRange 3).flatMap (fun a => (List.finRange 6).map (.side b a))

/-- List the nine points, then the vertices of the two cliques. -/
@[expose] public def vertices : List Vertex :=
  ((List.finRange 3).flatMap (fun i => (List.finRange 3).map (.grid i)) ++
    sides false) ++ sides true

/-- Select the nine points of the square. -/
@[expose] public def isPoint : Vertex → Prop
  | .grid .. => True
  | .side .. => False

/-- Join distinct vertices on each side and omit the specified row or column of points. -/
@[expose] public def adj : Vertex → Vertex → Prop
  | .grid .., .grid .. => False
  | .grid i j, .side b a _ => (if b then j else i) ≠ a
  | .side b a _, .grid i j => (if b then j else i) ≠ a
  | .side b a k, .side c d l => b = c ∧ ¬ (a = d ∧ k = l)

public theorem enum_nodup : vertices.Nodup := by decide

public theorem enum_cover : ∀ x, x ∈ vertices := by
  intro x
  have memSide : ∀ b a k, Vertex.side b a k ∈ sides b := by
    intro b a k
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
      List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
  unfold vertices
  cases x with
  | grid i j =>
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  | side b a k =>
    cases b
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (memSide false a k))))
    · exact List.mem_append.mpr (.inr (memSide true a k))

public theorem enum_length : vertices.length = 45 := by decide

public theorem adj_symm : ∀ x y, adj x y → adj y x := by
  intro x y h
  cases x <;> cases y
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1.symm, fun e => h.2 ⟨e.1.symm, e.2.symm⟩⟩

public theorem adj_irrefl : ∀ x, ¬ adj x x := by
  intro x
  cases x <;> simp [adj]

private theorem three (i : K) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi : i.val < 3 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases h with h | h | h
  · exact .inl (Fin.ext h)
  · exact .inr (.inl (Fin.ext h))
  · exact .inr (.inr (Fin.ext h))

private theorem avoid (i j : K) : ∃ a : K, a ≠ i ∧ a ≠ j := by
  rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl
  all_goals first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- Every side vertex has a grid neighbor. Any two grid vertices have
a common neighbor in the first clique. -/
public theorem is_connected : connected adj := by
  intro x y
  have seed : ∃ i j, Reach adj x (.grid i j) := by
    cases x with
    | grid i j => exact ⟨i, j, Reach.refl⟩
    | side b a k =>
      obtain ⟨r, hr, _⟩ := avoid a a
      exact ⟨r, r, Reach.step Reach.refl (by simp [adj, hr])⟩
  obtain ⟨i, j, h⟩ := seed
  have allPoints : ∀ u v, Reach adj x (.grid u v) := by
    intro u v
    obtain ⟨r, hri, hru⟩ := avoid i u
    have h₁ : Reach adj x (.side false r 0) :=
      Reach.step h (show i ≠ r from fun e => hri e.symm)
    exact Reach.step h₁ (show u ≠ r from fun e => hru e.symm)
  cases y with
  | grid u v => exact allPoints u v
  | side b a k =>
    obtain ⟨r, hr, _⟩ := avoid a a
    exact Reach.step (allPoints r r) (by simp [adj, hr])

private def count (f : Vertex → Bool) : Nat :=
  (vertices.map (fun y => if f y then 1 else 0)).sum

private theorem count_eq (P : Vertex → Prop) (f : Vertex → Bool)
    (h : ∀ y, P y ↔ f y = true) : sz vertices P = count f := by
  change tot vertices (fun y => gate (P y) 1) =
    tot vertices (fun y => if f y then 1 else 0)
  apply tot_congr
  intro y
  by_cases hf : f y = true
  · have hp := (h y).2 hf
    simp [gate, hp, hf]
  · have hp : ¬ P y := fun e => hf ((h y).1 e)
    simp [gate, hp, hf]

private def fromPoint (i j : K) : Vertex → Bool
  | .grid .. => false
  | .side b a _ => decide ((if b then j else i) ≠ a)

private def closedSide (b : Bool) (a : K) : Vertex → Bool
  | .grid i j => decide ((if b then j else i) ≠ a)
  | .side c .. => decide (b = c)

public theorem grid_degree (i j : K) : sz vertices (adj (.grid i j)) = 24 := by
  have h := count_eq (adj (.grid i j)) (fromPoint i j)
    (by intro y; cases y <;> simp [adj, fromPoint])
  rw [h]
  rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;> decide

private theorem closed_degree (b : Bool) (a : K) (k : C) :
    sz vertices (fun y => adj (.side b a k) y ∨ y = .side b a k) = 24 := by
  have h : ∀ y, (adj (.side b a k) y ∨ y = .side b a k) ↔ closedSide b a y = true := by
    intro y
    cases y with
    | grid i j => simp [adj, closedSide]
    | side c d l =>
      by_cases hbc : b = c
      · subst c
        by_cases he : a = d ∧ k = l
        · obtain ⟨rfl, rfl⟩ := he
          simp [adj, closedSide]
        · have hedge : adj (.side b a k) (.side b d l) := ⟨rfl, he⟩
          simp [hedge, closedSide]
      · have hcb : c ≠ b := fun e => hbc e.symm
        simp [adj, closedSide, hbc, hcb]
  rw [count_eq _ _ h]
  cases b <;> rcases three a with rfl | rfl | rfl <;> decide

public theorem side_degree (b : Bool) (a : K) (k : C) :
    sz vertices (adj (.side b a k)) = 23 := by
  have h := closed_degree b a k
  have hd : ∀ y, adj (.side b a k) y → ¬ y = .side b a k := by
    intro y hy he
    subst y
    exact adj_irrefl _ hy
  rw [sz_or _ _ _ hd, sz_singleton vertices enum_nodup enum_cover] at h
  omega

public theorem max_is_point : maxSet vertices adj = isPoint := by
  apply funext
  intro x
  apply propext
  cases x with
  | grid i j =>
    constructor
    · exact fun _ => True.intro
    · intro _ y
      cases y <;> simp [grid_degree, side_degree]
  | side b a k =>
    constructor
    · intro h
      have hn := h (.grid 0 0)
      rw [grid_degree, side_degree] at hn
      omega
    · exact fun h => False.elim h

public theorem independent_points : independent adj (maxSet vertices adj) := by
  rw [max_is_point]
  intro x y
  cases x <;> cases y <;> simp [isPoint, adj]

public theorem two_outside : alphaTwo adj (fun x => ¬ maxSet vertices adj x) := by
  rw [max_is_point]
  constructor
  · exact ⟨.side false 0 0, .side true 0 0, by simp [isPoint, adj]⟩
  · intro x y z hx hy hz hxy hyz hxz
    have edge : ∀ (b c : Bool) (a d : K) (k l : C), b = c →
        Vertex.side b a k ≠ .side c d l → adj (.side b a k) (.side c d l) := by
      intro b c a d k l hbc hne
      refine ⟨hbc, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hne (by rw [hbc])
    cases x with
    | grid i j => exact (hx True.intro).elim
    | side b a k =>
      cases y with
      | grid i j => exact (hy True.intro).elim
      | side c d l =>
        cases z with
        | grid i j => exact (hz True.intro).elim
        | side e f p =>
          have h : b = c ∨ c = e ∨ b = e := by
            cases b <;> cases c <;> cases e <;> decide
          rcases h with h | h | h
          · exact .inl (edge b c a d k l h hxy)
          · exact .inr (.inl (edge c e d f l p h hyz))
          · exact .inr (.inr (edge b e a f k p h hxz))

/-- An independent pair, allowing repetition, always misses a third
point. The missing point for opposite sides is the row-column intersection. -/
private theorem thirdPoint (x y : Vertex) (hxy : ¬ adj x y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ ¬ adj z x ∧ ¬ adj z y := by
  cases x with
  | grid i j =>
    cases y with
    | grid u v =>
      obtain ⟨r, hri, hru⟩ := avoid i u
      exact ⟨.grid r 0, by simp [adj, hri, hru]⟩
    | side b a k =>
      cases b
      · obtain ⟨r, hr, _⟩ := avoid j j
        exact ⟨.grid a r, by simp [adj, hr]⟩
      · obtain ⟨r, hr, _⟩ := avoid i i
        exact ⟨.grid r a, by simp [adj, hr]⟩
  | side b a k =>
    cases y with
    | grid i j =>
      cases b
      · obtain ⟨r, hr, _⟩ := avoid j j
        exact ⟨.grid a r, by simp [adj, hr]⟩
      · obtain ⟨r, hr, _⟩ := avoid i i
        exact ⟨.grid r a, by simp [adj, hr]⟩
    | side c d l =>
      by_cases he : b = c
      · have had : a = d := by
          by_cases ha : a = d
          · exact ha
          · exact (hxy ⟨he, fun e => ha e.1⟩).elim
        subst d
        exact ⟨.grid a a, by simp [adj]⟩
      · cases b <;> cases c
        · exact (he rfl).elim
        · exact ⟨.grid a d, by simp [adj]⟩
        · exact ⟨.grid d a, by simp [adj]⟩
        · exact (he rfl).elim

public theorem lower (S : Vertex → Prop) (h : maximalIndependent adj S) :
    3 ≤ sz vertices S := by
  have extend : ∀ x y, S x → S y → ∃ z, S z ∧ z ≠ x ∧ z ≠ y := by
    intro x y hx hy
    obtain ⟨z, hzx, hzy, nx, ny⟩ := thirdPoint x y (h.1 x y hx hy)
    by_cases hz : S z
    · exact ⟨z, hz, hzx, hzy⟩
    obtain ⟨w, hw, he⟩ := h.2 z hz
    exact ⟨w, hw, fun e => nx (e ▸ he), fun e => ny (e ▸ he)⟩
  have seed : ∃ x, S x := by
    by_cases hx : S (.grid 0 0)
    · exact ⟨_, hx⟩
    obtain ⟨x, hx, _⟩ := h.2 _ hx
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := seed
  obtain ⟨y, hy, hyx, _⟩ := extend x x hx hx
  obtain ⟨z, hz, hzx, hzy⟩ := extend x y hx hy
  have hd : ∀ v, (v = x ∨ v = y) → ¬ v = z := by
    intro v hv he
    subst v
    exact hv.elim hzx hzy
  have hsz : sz vertices (fun v => (v = x ∨ v = y) ∨ v = z) ≤ sz vertices S := by
    apply sz_mono
    intro v hv
    rcases hv with (he | he) | he
    · exact he.symm ▸ hx
    · exact he.symm ▸ hy
    · exact he.symm ▸ hz
  rw [sz_or _ _ _ hd, sz_pairPoints vertices enum_nodup enum_cover (Ne.symm hyx),
    sz_singleton vertices enum_nodup enum_cover z] at hsz
  exact hsz

public theorem attained : hasIndependentDomination vertices adj 3 := by
  obtain ⟨S, hS, hs⟩ := independentDomination vertices adj enum_nodup enum_cover
    adj_symm adj_irrefl independent_points two_outside
  have hl := lower S hS
  rw [enum_length] at hs
  exact ⟨⟨S, hS, by omega⟩, lower⟩

end FortyFive

open FortyFive in
public theorem fortyFiveWitness :
    ∃ (V : Type) (L : List V) (A : V → V → Prop),
      L.Nodup ∧ (∀ x, x ∈ L) ∧ L.length = 45 ∧
      (∀ x y, A x y → A y x) ∧ (∀ x, ¬ A x x) ∧ connected A ∧
      independent A (maxSet L A) ∧ alphaTwo A (fun x => ¬ maxSet L A x) ∧
      hasIndependentDomination L A 3 :=
  ⟨Vertex, vertices, adj, enum_nodup, enum_cover, enum_length,
    adj_symm, adj_irrefl, is_connected, independent_points, two_outside, attained⟩

end MaxInd
