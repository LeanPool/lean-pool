/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation

/-!
# The intersection graph of the twenty-seven lines

A smooth cubic surface `S ⊂ ℙ³` is the blow-up of `ℙ²` at six points in general position, and its
twenty-seven lines are the six exceptional curves `aᵢ`, the strict transforms `bᵢ` of the six
conics through five of the points (`bᵢ` misses the `i`-th point), and the strict transforms `cᵢⱼ`
of the fifteen lines through two of the points. From the intersection numbers on the blow-up,

* the `aᵢ` are pairwise skew, and so are the `bᵢ`;
* `aᵢ` meets `bⱼ` if and only if `i ≠ j`;
* `aᵢ` and `bᵢ` meet `cⱼₖ` if and only if `i ∈ {j, k}`;
* `cᵢⱼ` meets `cₖₗ` if and only if `{i, j} ∩ {k, l} = ∅`.

This combinatorial structure, the intersection graph of the lines (the complement of the
Schläfli graph), is all that is used here. The lines are `Fin 27`: `aᵢ = i`, `bᵢ = 6 + i` for
`0 ≤ i < 6`, and `cᵢⱼ = 12 + k` for the `k`-th pair `i < j` in lexicographic order.

## Main results

* `meetGraph`: the graph on `Fin 27`, two lines adjacent when they meet;
* `degree_eq`: every line meets ten others; `card_skewPairs`: there are `216` pairs of skew lines;
* `exists_iso_of_skew`: the automorphisms of the graph are transitive on ordered pairs of skew
  lines;
* `orbit_ordered`: the stabiliser of an ordered skew pair `(l, m)` has six orbits on the lines:
  `{l}`, `{m}`, the lines meeting both, those meeting only `l`, those meeting only `m`, and those
  meeting neither.

## Implementation notes

Finite statements are checked by the kernel (`decide +kernel`) on a bit table of the adjacency
(`meetB`, with `meetB_eq`). The automorphisms are given by explicit tables, found by a program
and checked by the kernel: `gTab` sends `a₀` to every line, `hTab` fixes `a₀` and sends `a₁` to
every line skew to `a₀`, and `tTab` fixes `a₀`, `a₁` and moves a representative of each of the
six orbits of `orbit_ordered` to every line of the orbit.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-! ## The model -/

/-- The fifteen pairs `i < j` of `{0, …, 5}`, in lexicographic order. -/
def pairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

/-- The pair `(i, j)` of the line `cᵢⱼ`. -/
def pairOf (v : Fin 27) : ℕ × ℕ := pairs.getD (v.val - 12) (0, 0)

/-- Do two of the twenty-seven lines meet? -/
def meets (u v : Fin 27) : Bool :=
  if u.val < 12 ∧ v.val < 12 then
    (u.val < 6 ∧ 6 ≤ v.val ∧ u.val + 6 ≠ v.val) || (v.val < 6 ∧ 6 ≤ u.val ∧ v.val + 6 ≠ u.val)
  else if u.val < 12 then (pairOf v).1 = u.val % 6 || (pairOf v).2 = u.val % 6
  else if v.val < 12 then (pairOf u).1 = v.val % 6 || (pairOf u).2 = v.val % 6
  else (pairOf u).1 ≠ (pairOf v).1 ∧ (pairOf u).1 ≠ (pairOf v).2 ∧
    (pairOf u).2 ≠ (pairOf v).1 ∧ (pairOf u).2 ≠ (pairOf v).2

/-- The intersection graph of the twenty-seven lines: two lines are adjacent when they meet. -/
def meetGraph : SimpleGraph (Fin 27) where
  Adj u v := meets u v = true
  symm := ⟨fun u v h =>
    ((show ∀ u v : Fin 27, meets u v = meets v u by decide +kernel) u v).symm.trans h⟩
  loopless := ⟨fun u h => by
    rw [(show ∀ u : Fin 27, meets u u = false by decide +kernel) u] at h
    exact Bool.false_ne_true h⟩

instance : DecidableRel meetGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (meets u v = true))

/-! ## An adjacency table -/

/-- The adjacency table of the 27 lines: bit `27 u + v` is set iff `u` and `v` meet. -/
def meetTable : ℕ :=
  0x99f0c0255d140933618219b24885554520cc986160e8a2542c925 * 2 ^ 512 +
    0x3068a2b80e0c316e086156c08a336809278e00a2fe000c3d22003f52200bd922 * 2 ^ 256 +
    0x1b8e2203b03c207a007c0fb4883e05488bc06489b80388bb000f0fa0001ff80

/-- Adjacency in the 27-line graph, read off the bit table `meetTable`. -/
def meetB (u v : Fin 27) : Bool := meetTable.testBit (27 * u.val + v.val)

theorem meetB_eq : ∀ u v : Fin 27, meetB u v = meets u v := by decide +kernel

theorem adj_iff (u v : Fin 27) : meetGraph.Adj u v ↔ meetB u v = true := by
  rw [meetB_eq]
  rfl

/-- Every line meets exactly ten others. -/
theorem degree_eq (v : Fin 27) : (Finset.univ.filter (meetGraph.Adj v)).card = 10 := by
  revert v
  decide +kernel

theorem skew_iff {l m : Fin 27} : meetGraphᶜ.Adj l m ↔ l ≠ m ∧ meetB l m = false := by
  simp [adj_iff]

/-- There are `216` pairs of skew lines: every line is skew to sixteen others. -/
theorem card_skewPairs : meetGraphᶜ.edgeFinset.card = 216 := by
  have h : ∀ v, meetGraphᶜ.degree v = 16 := fun v => by
    rw [SimpleGraph.degree_compl, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, degree_eq]
    rfl
  have := meetGraphᶜ.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-! ## Automorphisms given by tables -/

/-- The graph automorphism given by an injective map preserving the adjacency table. -/
noncomputable def isoOf (f : Fin 27 → Fin 27) (hf : Function.Injective f)
    (h : ∀ u v, meetB (f u) (f v) = meetB u v) : meetGraph ≃g meetGraph where
  toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.ofBijective_apply, adj_iff, h]

theorem iso_trans_apply (f g : meetGraph ≃g meetGraph) (a : Fin 27) :
    (f.trans g) a = g (f a) := rfl

theorem compl_map (f : meetGraph ≃g meetGraph) {a b : Fin 27} (h : meetGraphᶜ.Adj a b) :
    meetGraphᶜ.Adj (f a) (f b) := by
  simpa [SimpleGraph.compl_adj, f.injective.ne_iff, f.map_adj_iff] using h

/-- Row `k` of a table, as a map of the 27 lines. -/
def row (T : List (List ℕ)) (k : ℕ) (u : Fin 27) : Fin 27 :=
  ⟨(T.getD k []).getD u 0 % 27, Nat.mod_lt _ (by decide)⟩

/-- Row `k`: an automorphism sending `a₀` to line `k` (found by a program). -/
def gTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 17,
      18, 19, 20, 13, 14, 15, 16, 21, 22, 23, 24, 25, 26],
    [2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11, 13, 17,
      21, 22, 23, 12, 14, 15, 16, 18, 19, 20, 24, 25, 26],
    [3, 0, 1, 2, 4, 5, 9, 6, 7, 8, 10, 11, 14, 18,
      21, 24, 25, 12, 13, 15, 16, 17, 19, 20, 22, 23, 26],
    [4, 0, 1, 2, 3, 5, 10, 6, 7, 8, 9, 11, 15, 19,
      22, 24, 26, 12, 13, 14, 16, 17, 18, 20, 21, 23, 25],
    [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10, 16, 20,
      23, 25, 26, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24],
    [6, 0, 17, 18, 19, 20, 7, 1, 13, 14, 15, 16, 12, 2,
      3, 4, 5, 8, 9, 10, 11, 26, 25, 24, 23, 22, 21],
    [7, 1, 13, 14, 15, 16, 6, 0, 17, 18, 19, 20, 12, 2,
      3, 4, 5, 8, 9, 10, 11, 26, 25, 24, 23, 22, 21],
    [8, 2, 12, 14, 15, 16, 6, 0, 17, 21, 22, 23, 13, 1,
      3, 4, 5, 7, 9, 10, 11, 26, 25, 24, 20, 19, 18],
    [9, 3, 12, 13, 15, 16, 6, 0, 18, 21, 24, 25, 14, 1,
      2, 4, 5, 7, 8, 10, 11, 26, 23, 22, 20, 19, 17],
    [10, 4, 12, 13, 14, 16, 6, 0, 19, 22, 24, 26, 15, 1,
      2, 3, 5, 7, 8, 9, 11, 25, 23, 21, 20, 18, 17],
    [11, 5, 12, 13, 14, 15, 6, 0, 20, 23, 25, 26, 16, 1,
      2, 3, 4, 7, 8, 9, 10, 24, 22, 21, 19, 18, 17],
    [12, 2, 3, 4, 16, 20, 11, 24, 22, 21, 7, 6, 23, 25,
      26, 0, 1, 10, 9, 17, 13, 8, 18, 14, 19, 15, 5],
    [13, 1, 3, 4, 16, 23, 11, 24, 19, 18, 8, 6, 20, 25,
      26, 0, 2, 10, 9, 17, 12, 7, 21, 14, 22, 15, 5],
    [14, 1, 2, 4, 16, 25, 11, 22, 19, 17, 9, 6, 20, 23,
      26, 0, 3, 10, 8, 18, 12, 7, 21, 13, 24, 15, 5],
    [15, 1, 2, 3, 16, 26, 11, 21, 18, 17, 10, 6, 20, 23,
      25, 0, 4, 9, 8, 19, 12, 7, 22, 13, 24, 14, 5],
    [16, 1, 2, 3, 15, 26, 10, 21, 18, 17, 11, 6, 19, 22,
      24, 0, 5, 9, 8, 20, 12, 7, 23, 13, 25, 14, 4],
    [17, 0, 3, 4, 20, 23, 11, 24, 15, 14, 8, 7, 16, 25,
      26, 1, 2, 10, 9, 13, 12, 6, 21, 18, 22, 19, 5],
    [18, 0, 2, 4, 20, 25, 11, 22, 15, 13, 9, 7, 16, 23,
      26, 1, 3, 10, 8, 14, 12, 6, 21, 17, 24, 19, 5],
    [19, 0, 2, 3, 20, 26, 11, 21, 14, 13, 10, 7, 16, 23,
      25, 1, 4, 9, 8, 15, 12, 6, 22, 17, 24, 18, 5],
    [20, 0, 2, 3, 19, 26, 10, 21, 14, 13, 11, 7, 15, 22,
      24, 1, 5, 9, 8, 16, 12, 6, 23, 17, 25, 18, 4],
    [21, 0, 1, 4, 23, 25, 11, 19, 15, 12, 9, 8, 16, 20,
      26, 2, 3, 10, 7, 14, 13, 6, 18, 17, 24, 22, 5],
    [22, 0, 1, 3, 23, 26, 11, 18, 14, 12, 10, 8, 16, 20,
      25, 2, 4, 9, 7, 15, 13, 6, 19, 17, 24, 21, 5],
    [23, 0, 1, 3, 22, 26, 10, 18, 14, 12, 11, 8, 15, 19,
      24, 2, 5, 9, 7, 16, 13, 6, 20, 17, 25, 21, 4],
    [24, 0, 1, 2, 25, 26, 11, 17, 13, 12, 10, 9, 16, 20,
      23, 3, 4, 8, 7, 15, 14, 6, 19, 18, 22, 21, 5],
    [25, 0, 1, 2, 24, 26, 10, 17, 13, 12, 11, 9, 15, 19,
      22, 3, 5, 8, 7, 16, 14, 6, 20, 18, 23, 21, 4],
    [26, 0, 1, 2, 24, 25, 9, 17, 13, 12, 11, 10, 14, 18,
      21, 4, 5, 8, 7, 16, 15, 6, 20, 19, 23, 22, 3]]

/-- Row `k`: an automorphism fixing `a₀` and sending `a₁` to `k`, for `k` skew to `a₀`
(the identity otherwise). -/
def hTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10, 11, 13, 12,
      14, 15, 16, 17, 21, 22, 23, 18, 19, 20, 24, 25, 26],
    [0, 3, 1, 2, 4, 5, 6, 9, 7, 8, 10, 11, 14, 12,
      13, 15, 16, 18, 21, 24, 25, 17, 19, 20, 22, 23, 26],
    [0, 4, 1, 2, 3, 5, 6, 10, 7, 8, 9, 11, 15, 12,
      13, 14, 16, 19, 22, 24, 26, 17, 18, 20, 21, 23, 25],
    [0, 5, 1, 2, 3, 4, 6, 11, 7, 8, 9, 10, 16, 12,
      13, 14, 15, 20, 23, 25, 26, 17, 18, 19, 21, 22, 24],
    [0, 6, 17, 18, 19, 20, 1, 7, 13, 14, 15, 16, 12, 8,
      9, 10, 11, 2, 3, 4, 5, 26, 25, 24, 23, 22, 21],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 17, 3, 4, 20, 23, 24, 11, 15, 14, 8, 7, 16, 10,
      9, 13, 12, 25, 26, 1, 2, 6, 21, 18, 22, 19, 5],
    [0, 18, 2, 4, 20, 25, 22, 11, 15, 13, 9, 7, 16, 10,
      8, 14, 12, 23, 26, 1, 3, 6, 21, 17, 24, 19, 5],
    [0, 19, 2, 3, 20, 26, 21, 11, 14, 13, 10, 7, 16, 9,
      8, 15, 12, 23, 25, 1, 4, 6, 22, 17, 24, 18, 5],
    [0, 20, 2, 3, 19, 26, 21, 10, 14, 13, 11, 7, 15, 9,
      8, 16, 12, 22, 24, 1, 5, 6, 23, 17, 25, 18, 4],
    [0, 21, 1, 4, 23, 25, 19, 11, 15, 12, 9, 8, 16, 10,
      7, 14, 13, 20, 26, 2, 3, 6, 18, 17, 24, 22, 5],
    [0, 22, 1, 3, 23, 26, 18, 11, 14, 12, 10, 8, 16, 9,
      7, 15, 13, 20, 25, 2, 4, 6, 19, 17, 24, 21, 5],
    [0, 23, 1, 3, 22, 26, 18, 10, 14, 12, 11, 8, 15, 9,
      7, 16, 13, 19, 24, 2, 5, 6, 20, 17, 25, 21, 4],
    [0, 24, 1, 2, 25, 26, 17, 11, 13, 12, 10, 9, 16, 8,
      7, 15, 14, 20, 23, 3, 4, 6, 19, 18, 22, 21, 5],
    [0, 25, 1, 2, 24, 26, 17, 10, 13, 12, 11, 9, 15, 8,
      7, 16, 14, 19, 22, 3, 5, 6, 20, 18, 23, 21, 4],
    [0, 26, 1, 2, 24, 25, 17, 9, 13, 12, 11, 10, 14, 8,
      7, 16, 15, 18, 21, 4, 5, 6, 20, 19, 23, 22, 3]]

/-- Row `k`: an automorphism fixing `a₀`, `a₁` and sending the representative `rep k` of the
type of `k` to `k`. -/
def tTab : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10, 11, 12, 14,
      13, 15, 16, 18, 17, 19, 20, 21, 24, 25, 22, 23, 26],
    [0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9, 11, 12, 15,
      13, 14, 16, 19, 17, 18, 20, 22, 24, 26, 21, 23, 25],
    [0, 1, 5, 2, 3, 4, 6, 7, 11, 8, 9, 10, 12, 16,
      13, 14, 15, 20, 17, 18, 19, 23, 25, 26, 21, 22, 24],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
      14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26],
    [0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10, 11, 12, 14,
      13, 15, 16, 18, 17, 19, 20, 21, 24, 25, 22, 23, 26],
    [0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9, 11, 12, 15,
      13, 14, 16, 19, 17, 18, 20, 22, 24, 26, 21, 23, 25],
    [0, 1, 5, 2, 3, 4, 6, 7, 11, 8, 9, 10, 12, 16,
      13, 14, 15, 20, 17, 18, 19, 23, 25, 26, 21, 22, 24],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 3, 22, 23, 26, 18, 14, 12, 11, 10, 8, 9, 7,
      16, 15, 13, 6, 20, 19, 17, 25, 24, 21, 2, 4, 5],
    [0, 1, 4, 21, 23, 25, 19, 15, 12, 11, 9, 8, 10, 7,
      16, 14, 13, 6, 20, 18, 17, 26, 24, 22, 2, 3, 5],
    [0, 1, 5, 21, 22, 24, 20, 16, 12, 10, 9, 8, 11, 7,
      15, 14, 13, 6, 19, 18, 17, 26, 25, 23, 2, 3, 4],
    [0, 1, 2, 24, 25, 26, 17, 13, 12, 11, 10, 9, 8, 7,
      16, 15, 14, 6, 20, 19, 18, 23, 22, 21, 3, 4, 5],
    [0, 1, 3, 22, 23, 26, 18, 14, 12, 11, 10, 8, 9, 7,
      16, 15, 13, 6, 20, 19, 17, 25, 24, 21, 2, 4, 5],
    [0, 1, 4, 21, 23, 25, 19, 15, 12, 11, 9, 8, 10, 7,
      16, 14, 13, 6, 20, 18, 17, 26, 24, 22, 2, 3, 5],
    [0, 1, 5, 21, 22, 24, 20, 16, 12, 10, 9, 8, 11, 7,
      15, 14, 13, 6, 19, 18, 17, 26, 25, 23, 2, 3, 4],
    [0, 1, 21, 4, 23, 25, 19, 15, 11, 12, 9, 8, 10, 16,
      7, 14, 13, 20, 6, 18, 17, 26, 2, 3, 24, 22, 5],
    [0, 1, 22, 3, 23, 26, 18, 14, 11, 12, 10, 8, 9, 16,
      7, 15, 13, 20, 6, 19, 17, 25, 2, 4, 24, 21, 5],
    [0, 1, 23, 3, 22, 26, 18, 14, 10, 12, 11, 8, 9, 15,
      7, 16, 13, 19, 6, 20, 17, 24, 2, 5, 25, 21, 4],
    [0, 1, 24, 2, 25, 26, 17, 13, 11, 12, 10, 9, 8, 16,
      7, 15, 14, 20, 6, 19, 18, 23, 3, 4, 22, 21, 5],
    [0, 1, 25, 2, 24, 26, 17, 13, 10, 12, 11, 9, 8, 15,
      7, 16, 14, 19, 6, 20, 18, 22, 3, 5, 23, 21, 4],
    [0, 1, 26, 2, 24, 25, 17, 13, 9, 12, 11, 10, 8, 14,
      7, 16, 15, 18, 6, 20, 19, 21, 4, 5, 23, 22, 3]]

theorem gTab_ok : ∀ k u v : Fin 27, meetB (row gTab k u) (row gTab k v) = meetB u v ∧
    (row gTab k u = row gTab k v → u = v) := by decide +kernel

theorem hTab_ok : ∀ k u v : Fin 27, meetB (row hTab k u) (row hTab k v) = meetB u v ∧
    (row hTab k u = row hTab k v → u = v) := by decide +kernel

theorem tTab_ok : ∀ k u v : Fin 27, meetB (row tTab k u) (row tTab k v) = meetB u v ∧
    (row tTab k u = row tTab k v → u = v) := by decide +kernel

/-- The automorphism of row `k` of a checked table. -/
noncomputable def tabIso (T : List (List ℕ))
    (hT : ∀ k u v : Fin 27, meetB (row T k u) (row T k v) = meetB u v ∧
      (row T k u = row T k v → u = v)) (k : Fin 27) : meetGraph ≃g meetGraph :=
  isoOf (row T k) (fun u v e => (hT k u v).2 e) fun u v => (hT k u v).1

/-- `gIso k` sends `a₀` to `k`. -/
noncomputable def gIso (k : Fin 27) : meetGraph ≃g meetGraph := tabIso gTab gTab_ok k

/-- `hIso k` fixes `a₀` and sends `a₁` to `k`, for `k` skew to `a₀`. -/
noncomputable def hIso (k : Fin 27) : meetGraph ≃g meetGraph := tabIso hTab hTab_ok k

/-- `tIso k` fixes `a₀` and `a₁` and sends the representative of the orbit of `k` to `k`. -/
noncomputable def tIso (k : Fin 27) : meetGraph ≃g meetGraph := tabIso tTab tTab_ok k

theorem g_zero : ∀ k : Fin 27, row gTab k 0 = k := by decide +kernel

theorem h_zero_one : ∀ k : Fin 27, k ≠ 0 → meetB 0 k = false →
    row hTab k 0 = 0 ∧ row hTab k 1 = k := by
  decide +kernel

/-! ## Transitivity on ordered skew pairs and the orbits of a stabiliser -/

/-- **The automorphisms are transitive on ordered pairs of skew lines.** -/
theorem exists_iso_of_skew {l m : Fin 27} (hlm : meetGraphᶜ.Adj l m) :
    ∃ f : meetGraph ≃g meetGraph, f 0 = l ∧ f 1 = m := by
  set k := (gIso l).symm m
  have hk : meetGraphᶜ.Adj 0 k := by
    have := compl_map (gIso l).symm hlm
    rwa [show (gIso l).symm l = 0 from (gIso l).symm_apply_eq.2 (g_zero l).symm] at this
  obtain ⟨h0, h1⟩ := h_zero_one k (fun e => (skew_iff.1 hk).1 e.symm) (skew_iff.1 hk).2
  refine ⟨(hIso k).trans (gIso l), ?_, ?_⟩
  · change row gTab l (row hTab k 0) = l
    rw [h0, g_zero]
  · change (gIso l) (row hTab k 1) = m
    rw [h1]
    exact (gIso l).apply_symm_apply m

/-- The signature of a line `v` with respect to `(l, m)`: is it `l`, is it `m`, does it meet
`l`, does it meet `m`. -/
def sig (l m v : Fin 27) : Bool × Bool × Bool × Bool := (v == l, v == m, meetB v l, meetB v m)

/-- The six orbit types: `l`; `m`; meeting both; meeting `l` only; meeting `m` only; meeting
neither. -/
def orbitType (s : Bool × Bool × Bool × Bool) : Fin 6 :=
  match s with
  | (true, _, _, _) => 0
  | (false, true, _, _) => 1
  | (false, false, true, true) => 2
  | (false, false, true, false) => 3
  | (false, false, false, true) => 4
  | (false, false, false, false) => 5

/-- The orbit type of `v` for the ordered pair `(l, m)`. -/
def cls (l m v : Fin 27) : Fin 6 := orbitType (sig l m v)

theorem sig_map (f : meetGraph ≃g meetGraph) (l m v : Fin 27) :
    sig (f l) (f m) (f v) = sig l m v := by
  have e : ∀ a b, meetB (f a) (f b) = meetB a b := fun a b => by
    rw [Bool.eq_iff_iff, ← adj_iff, ← adj_iff, f.map_rel_iff]
  have e' : ∀ a b, (f a == f b) = (a == b) := fun a b =>
    Bool.eq_iff_iff.2 (by simp [f.injective.eq_iff])
  simp only [sig, e, e']

/-- Representatives of the six types for `(a₀, a₁)`: `a₀, a₁, b₂, b₁, b₀, a₂`. -/
def rep (v : Fin 27) : Fin 27 := ![0, 1, 8, 7, 6, 2] (cls 0 1 v)

theorem t_ok : ∀ v : Fin 27, row tTab v 0 = 0 ∧ row tTab v 1 = 1 ∧ row tTab v (rep v) = v := by
  decide +kernel

/-- The orbits of the stabiliser of `(a₀, a₁)`. -/
theorem orbit_base (u v : Fin 27) (e : cls 0 1 u = cls 0 1 v) :
    ∃ f : meetGraph ≃g meetGraph, f 0 = 0 ∧ f 1 = 1 ∧ f u = v := by
  have hs : ∀ (w : Fin 27) x, tIso w x = row tTab w x := fun _ _ => rfl
  have inv : ∀ (w : Fin 27) x y, row tTab w y = x → (tIso w).symm x = y := fun w _ _ h =>
    (tIso w).symm_apply_eq.2 h.symm
  refine ⟨(tIso u).symm.trans (tIso v), ?_, ?_, ?_⟩ <;> rw [iso_trans_apply, hs]
  · rw [inv u 0 0 (t_ok u).1]
    exact (t_ok v).1
  · rw [inv u 1 1 (t_ok u).2.1]
    exact (t_ok v).2.1
  · rw [inv u u (rep u) (t_ok u).2.2, show rep u = rep v by simp [rep, e]]
    exact (t_ok v).2.2

/-- **The orbits of the stabiliser of an ordered skew pair.** For skew lines `l, m`, two lines
lie in one orbit of the automorphisms fixing `l` and `m` if and only if they have the same type:
`l`; `m`; meeting both; meeting `l` only; meeting `m` only; meeting neither. -/
theorem orbit_ordered {l m : Fin 27} (hlm : meetGraphᶜ.Adj l m) (u v : Fin 27) :
    (∃ f : meetGraph ≃g meetGraph, f l = l ∧ f m = m ∧ f u = v) ↔ cls l m u = cls l m v := by
  constructor
  · rintro ⟨f, hl, hm, rfl⟩
    rw [cls, ← sig_map f, hl, hm]
    rfl
  · intro e
    obtain ⟨k, hk0, hk1⟩ := exists_iso_of_skew hlm
    have e' : cls 0 1 (k.symm u) = cls 0 1 (k.symm v) := by
      simp only [cls] at e ⊢
      rwa [← sig_map k, ← sig_map k 0, hk0, hk1, k.apply_symm_apply, k.apply_symm_apply]
    obtain ⟨f, f0, f1, fu⟩ := orbit_base _ _ e'
    refine ⟨(k.symm.trans f).trans k, ?_, ?_, ?_⟩ <;> simp only [iso_trans_apply]
    · rw [← hk0, k.symm_apply_apply, f0]
    · rw [← hk1, k.symm_apply_apply, f1]
    · rw [fu, k.apply_symm_apply]

/-- The six orbits of the stabiliser of an ordered skew pair have `1, 1, 5, 5, 5, 10` lines. -/
theorem orbit_sizes : ∀ l m : Fin 27, l ≠ m → meetB l m = false →
    (List.finRange 6).map (fun i => ((List.finRange 27).filter fun v => cls l m v == i).length) =
      [1, 1, 5, 5, 5, 10] := by
  decide +kernel

end LeanPool.TwentySevenLines
