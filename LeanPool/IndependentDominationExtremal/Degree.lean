/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.IndependentDominationExtremal.Basic
public import LeanPool.IndependentDominationExtremal.Pair
public import LeanPool.IndependentDominationExtremal.Mantel

/-!
# A lower bound on the ordered edge count outside the maximum-degree set

The vertices of M have all their neighbors outside M. Hence the sum of
the numbers of M-neighbors of the other vertices is |M| times Δ. For
each of these other vertices, the strict degree inequality pays for the
one copy of the vertex itself in the enumeration of its non-neighbors.
-/

namespace MaxInd

variable {V : Type}

/-- No neighbor of a vertex of an independent set belongs to that set. -/
public theorem maxNeighborsOutside (A : V → V → Prop) (M : V → Prop)
    (hi : independent A M) (u : V) (hu : M u) :
    ∀ x, A u x → ¬ M x :=
  fun x hux hx => hi u x hu hx hux

/-- A vertex in M witnesses that the number of outside vertices is at least Δ. -/
public theorem maxDegree_le_outside (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hi : independent A M)
    (hd : ∀ x, M x → sz L (A x) = Δ) (u : V) (hu : M u) :
    Δ ≤ sz L (fun x => ¬ M x) := by
  rw [← hd u hu]
  exact sz_mono L (maxNeighborsOutside A M hi u hu)

/-- Every vertex of M misses exactly the same number of outside vertices. -/
public theorem missedOutside_card (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hi : independent A M)
    (hd : ∀ x, M x → sz L (A x) = Δ) (u : V) (hu : M u) :
    sz L (fun x => ¬ M x ∧ ¬ A u x) = sz L (fun x => ¬ M x) - Δ := by
  have hp := sz_split L (fun x => ¬ M x) (A u)
  have he : sz L (fun x => ¬ M x ∧ A u x) = sz L (A u) := by
    apply sz_congr
    intro x
    exact ⟨fun h => h.2, fun h => ⟨maxNeighborsOutside A M hi u hu x h, h⟩⟩
  rw [he, hd u hu] at hp
  omega

/-- Count edges across the cut by switching the order of summation. -/
private theorem crossDegreeSum (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hs : ∀ x y, A x y → A y x)
    (hi : independent A M) (hd : ∀ x, M x → sz L (A x) = Δ) :
    tot L (fun x => gate (¬ M x) (sz L (fun y => A x y ∧ M y))) =
      sz L M * Δ := by
  calc
    _ = tot L (fun x => tot L (fun y =>
        gate (¬ M x) (gate (A x y ∧ M y) 1))) := by
      apply tot_congr
      intro x
      exact (tot_gate_const L (¬ M x) (fun y => gate (A x y ∧ M y) 1)).symm
    _ = tot L (fun y => tot L (fun x =>
        gate (¬ M x) (gate (A x y ∧ M y) 1))) :=
      tot_swap L L (fun x y => gate (¬ M x) (gate (A x y ∧ M y) 1))
    _ = tot L (fun y => gate (M y) (sz L (A y))) := by
      apply tot_congr
      intro y
      unfold sz
      rw [← tot_gate_const]
      apply tot_congr
      intro x
      have he : (¬ M x ∧ A x y ∧ M y) ↔ (M y ∧ A y x) := by
        constructor
        · intro h
          exact ⟨h.2.2, hs x y h.2.1⟩
        · intro h
          exact ⟨maxNeighborsOutside A M hi y h.1 x h.2, hs y x h.2, h.1⟩
      rw [← gate_and, ← gate_and, propext he]
    _ = tot L (fun y => gate (M y) Δ) := by
      apply tot_congr
      intro y
      by_cases hy : M y
      · rw [hd y hy]
      · simp only [gate_no hy]
    _ = sz L M * Δ := tot_gate L M Δ

/-- At an outside vertex, count its neighbors in M and in the outside
part separately. The non-neighbors in that part consist of the vertex
itself and its neighbors for the complement relation. -/
private theorem outsideDegreePointwise (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hlo : ∀ x, ¬ A x x) (hΔ : Δ ≤ sz L (fun y => ¬ M y))
    (x : V) (hx : ¬ M x) (hlt : sz L (A x) < Δ) :
    (sz L (fun y => ¬ M y) - Δ) + sz L (fun y => A x y ∧ M y) ≤
      sz L (fun y => ¬ M y ∧ compEdge A M x y) := by
  have hdeg := sz_split L (A x) M
  have hb := sz_split L (fun y => ¬ M y) (A x)
  have hflip : sz L (fun y => ¬ M y ∧ A x y) =
      sz L (fun y => A x y ∧ ¬ M y) := by
    apply sz_congr
    intro y
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [hflip] at hb
  have hp := sz_split L (fun y => ¬ M y ∧ ¬ A x y) (fun y => y = x)
  have hself : sz L (fun y => (¬ M y ∧ ¬ A x y) ∧ y = x) = 1 := by
    rw [← sz_singleton L hn hc x]
    apply sz_congr
    intro y
    constructor
    · exact fun h => h.2
    · intro h
      subst y
      exact ⟨⟨hx, hlo x⟩, rfl⟩
  have hrest : sz L (fun y => (¬ M y ∧ ¬ A x y) ∧ ¬ y = x) =
      sz L (fun y => ¬ M y ∧ compEdge A M x y) := by
    apply sz_congr
    intro y
    constructor
    · intro h
      exact ⟨h.1.1, hx, h.1.1, fun e => h.2 e.symm, h.1.2⟩
    · intro h
      exact ⟨⟨h.1, h.2.2.2.2⟩, fun e => h.2.2.2.1 e.symm⟩
  rw [hself, hrest] at hp
  omega

/-- The complement on the outside part has at least
`r * (r - Δ) + |M| * Δ` ordered edges. -/
public theorem degreeLower (L : List V) (A : V → V → Prop)
    (M : V → Prop) (Δ : Nat) (hn : L.Nodup) (hc : ∀ x, x ∈ L)
    (hs : ∀ x y, A x y → A y x) (hlo : ∀ x, ¬ A x x)
    (hi : independent A M) (hd : ∀ x, M x → sz L (A x) = Δ)
    (hlt : ∀ x, ¬ M x → sz L (A x) < Δ)
    (hΔ : Δ ≤ sz L (fun x => ¬ M x)) :
    let B := fun x => ¬ M x
    let r := sz L B
    r * (r - Δ) + sz L M * Δ ≤ arcs L (compEdge A M) B := by
  dsimp only
  rw [← tot_gate L (fun x => ¬ M x) (sz L (fun x => ¬ M x) - Δ),
    ← crossDegreeSum L A M Δ hs hi hd, ← tot_add]
  unfold arcs
  apply tot_mono
  intro x
  rw [← gate_add]
  by_cases hx : ¬ M x
  · rw [gate_yes hx, gate_yes hx]
    exact outsideDegreePointwise L A M Δ hn hc hlo hΔ x hx (hlt x hx)
  · simp only [gate_no hx, Nat.le_refl]

end MaxInd
