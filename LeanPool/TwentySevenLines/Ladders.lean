/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.Basic

/-!
# No band of three squares; prisms and cubes

A *band of three squares* (a ladder with three square cells) in the intersection graph of the
twenty-seven lines would be eight lines `v 0, …, v 7`, the lines `v 0, v 1, v 2, v 3` and
`v 4, v 5, v 6, v 7` forming two paths, joined by the rungs `{v i, v (i + 4)}`, with no other
intersection. There is none; hence the intersection graph has no induced prism over a pentagon or
a hexagon, while it has induced cubes (prisms over a square).

## Main results

* `not_exists_ladder`: no eight lines (distinct or not) meet exactly as the vertices of the
  ladder `ladder`;
* `not_exists_prism`: no induced prism over a pentagon or a hexagon;
* `exists_cube`: an induced cube.

## Implementation notes

The automorphisms are transitive on the lines (`gIso`), so the first line may be taken to be
`a₀`; from there the kernel runs a depth-first search (`noLadderFrom`), pruned at each step by the
intersections already fixed.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

open Function

/-- The ladder with three square cells: the paths `0, 1, 2, 3` and `4, 5, 6, 7`, and the rungs
`{i, i + 4}`. -/
def ladder (i j : Fin 8) : Bool :=
  (i.val / 4 == j.val / 4 && (i.val % 4 + 1 == j.val % 4 || j.val % 4 + 1 == i.val % 4)) ||
    (i.val % 4 == j.val % 4 && i.val != j.val)

/-- The depth-first search for a ladder starting from the line `a`, in the order
`v 0 = a, v 4, v 1, v 5, v 2, v 6, v 3, v 7`; `true` when there is none. -/
def noLadderFrom (a : Fin 27) : Bool :=
  (List.finRange 27).all fun b => !meetB a b ||
  (List.finRange 27).all fun x1 => !(meetB a x1 && !meetB b x1) ||
  (List.finRange 27).all fun x5 => !(meetB b x5 && meetB x1 x5 && !meetB a x5) ||
  (List.finRange 27).all fun x2 =>
    !(meetB x1 x2 && !meetB a x2 && !meetB b x2 && !meetB x5 x2) ||
  (List.finRange 27).all fun x6 =>
    !(meetB x5 x6 && meetB x2 x6 && !meetB a x6 && !meetB b x6 && !meetB x1 x6) ||
  (List.finRange 27).all fun x3 =>
    !(meetB x2 x3 && !meetB a x3 && !meetB b x3 && !meetB x1 x3 && !meetB x5 x3 &&
      !meetB x6 x3) ||
  (List.finRange 27).all fun x7 =>
    !(meetB x6 x7 && meetB x3 x7 && !meetB a x7 && !meetB b x7 && !meetB x1 x7 &&
      !meetB x5 x7 && !meetB x2 x7)

theorem noLadderFrom_zero : noLadderFrom 0 = true := by
  decide +kernel

theorem all_finRange {f : Fin 27 → Bool} (h : (List.finRange 27).all f = true) (x : Fin 27) :
    f x = true :=
  List.all_eq_true.1 h x (List.mem_finRange x)

theorem or_of_not {p q : Bool} (h : (!p || q) = true) (hp : p = true) : q = true := by
  rw [hp] at h
  exact h

theorem ladder_core (a : Fin 27) (ha : noLadderFrom a = true) : ∀ b, meetB a b = true →
    ∀ x1, (meetB a x1 && !meetB b x1) = true →
    ∀ x5, (meetB b x5 && meetB x1 x5 && !meetB a x5) = true →
    ∀ x2, (meetB x1 x2 && !meetB a x2 && !meetB b x2 && !meetB x5 x2) = true →
    ∀ x6, (meetB x5 x6 && meetB x2 x6 && !meetB a x6 && !meetB b x6 && !meetB x1 x6) = true →
    ∀ x3, (meetB x2 x3 && !meetB a x3 && !meetB b x3 && !meetB x1 x3 && !meetB x5 x3 &&
      !meetB x6 x3) = true →
    ∀ x7, (meetB x6 x7 && meetB x3 x7 && !meetB a x7 && !meetB b x7 && !meetB x1 x7 &&
      !meetB x5 x7 && !meetB x2 x7) = true → False := by
  intro b hb x1 h1 x5 h5 x2 h2 x6 h6 x3 h3 x7 h7
  have s1 := or_of_not (all_finRange ha b) hb
  have s2 := or_of_not (all_finRange s1 x1) h1
  have s5 := or_of_not (all_finRange s2 x5) h5
  have s3 := or_of_not (all_finRange s5 x2) h2
  have s6 := or_of_not (all_finRange s3 x6) h6
  have s4 := or_of_not (all_finRange s6 x3) h3
  have s7 := all_finRange s4 x7
  rw [h7] at s7
  exact Bool.noConfusion s7

theorem gIso_symm_self (l : Fin 27) : (gIso l).symm l = 0 :=
  (gIso l).symm_apply_eq.2 (g_zero l).symm

/-- **No band of three squares.** No eight lines (distinct or not) meet exactly as the vertices of
the ladder with three square cells. -/
theorem not_exists_ladder :
    ¬ ∃ v : Fin 8 → Fin 27, ∀ i j, meetGraph.Adj (v i) (v j) ↔ ladder i j = true := by
  rintro ⟨v, hv⟩
  set h := (gIso (v 0)).symm
  set w : Fin 8 → Fin 27 := fun i => h (v i) with hw_def
  have hw : ∀ i j, meetGraph.Adj (w i) (w j) ↔ ladder i j = true := fun i j => by
    rw [hw_def, h.map_adj_iff]
    exact hv i j
  have A : ∀ i j, ladder i j = true → meetB (w i) (w j) = true := fun i j hl =>
    (adj_iff _ _).1 ((hw i j).2 hl)
  have N : ∀ i j, ladder i j = false → meetB (w i) (w j) = false := fun i j hl =>
    Bool.eq_false_iff.2 fun e' => by
      have := (hw i j).1 ((adj_iff _ _).2 e')
      rw [hl] at this
      exact Bool.noConfusion this
  have h0 : w 0 = 0 := gIso_symm_self (v 0)
  exact ladder_core (w 0) (h0 ▸ noLadderFrom_zero) (w 4) (A 0 4 rfl) (w 1)
    (by rw [A 0 1 rfl, N 4 1 rfl]; rfl) (w 5)
    (by rw [A 4 5 rfl, A 1 5 rfl, N 0 5 rfl]; rfl) (w 2)
    (by rw [A 1 2 rfl, N 0 2 rfl, N 4 2 rfl, N 5 2 rfl]; rfl) (w 6)
    (by rw [A 5 6 rfl, A 2 6 rfl, N 0 6 rfl, N 4 6 rfl, N 1 6 rfl]; rfl) (w 3)
    (by rw [A 2 3 rfl, N 0 3 rfl, N 4 3 rfl, N 1 3 rfl, N 5 3 rfl, N 6 3 rfl]; rfl) (w 7)
    (by rw [A 6 7 rfl, A 3 7 rfl, N 0 7 rfl, N 4 7 rfl, N 1 7 rfl, N 5 7 rfl, N 2 7 rfl]; rfl)

/-- The prism over the `n`-gon: two `n`-cycles joined by the rungs `{(0, i), (1, i)}`. -/
def prism (n : ℕ) [NeZero n] (p q : Fin 2 × Fin n) : Bool :=
  (p.1 == q.1 && (p.2 + 1 == q.2 || q.2 + 1 == p.2)) || (p.1 != q.1 && p.2 == q.2)

/-- Three consecutive square cells of the prism over the `n`-gon. -/
def ladderInPrism (n : ℕ) [NeZero n] (i : Fin 8) : Fin 2 × Fin n :=
  (Fin.ofNat 2 (i.val / 4), Fin.ofNat n (i.val % 4))

theorem prism_ladder_five :
    ∀ i j, prism 5 (ladderInPrism 5 i) (ladderInPrism 5 j) = ladder i j := by
  decide

theorem prism_ladder_six :
    ∀ i j, prism 6 (ladderInPrism 6 i) (ladderInPrism 6 j) = ladder i j := by
  decide

/-- **No pentagonal or hexagonal prism.** No lines indexed by the vertices of the prism over a
pentagon or over a hexagon meet exactly as these vertices. -/
theorem not_exists_prism : (¬ ∃ v : Fin 2 × Fin 5 → Fin 27,
      ∀ p q, meetGraph.Adj (v p) (v q) ↔ prism 5 p q = true) ∧
    ¬ ∃ v : Fin 2 × Fin 6 → Fin 27, ∀ p q, meetGraph.Adj (v p) (v q) ↔ prism 6 p q = true := by
  refine ⟨fun ⟨v, hv⟩ => not_exists_ladder ⟨v ∘ ladderInPrism 5, fun i j => ?_⟩,
    fun ⟨v, hv⟩ => not_exists_ladder ⟨v ∘ ladderInPrism 6, fun i j => ?_⟩⟩
  · rw [comp_apply, comp_apply, hv, prism_ladder_five]
  · rw [comp_apply, comp_apply, hv, prism_ladder_six]

/-- The cube: the vertices `Fin 8` read as three bits, adjacent when they differ in one bit. -/
def cube (i j : Fin 8) : Bool := [1, 2, 4].contains (i.val ^^^ j.val)

/-- **Cubes.** Eight distinct lines meet exactly as the vertices of a cube. -/
theorem exists_cube : ∃ v : Fin 8 → Fin 27, Injective v ∧
    ∀ i j, meetGraph.Adj (v i) (v j) ↔ cube i j = true := by
  refine ⟨![0, 7, 8, 3, 9, 2, 1, 6], by decide, fun i j => ?_⟩
  rw [adj_iff]
  revert i j
  decide +kernel

end LeanPool.TwentySevenLines
