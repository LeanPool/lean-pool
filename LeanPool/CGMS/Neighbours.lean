/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Basic.Real.Basic
public import LeanPool.FiniteRamsey.RamseyNumber
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Combinatorics
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Books, edge counts and densities

This file sets up the basic combinatorial vocabulary of the proof of the Campos–Griffiths–Morris–
Sahasrabudhe theorem. Everything is phrased for simple graphs on an arbitrary (finite) vertex
type `V`:
`AllEdgesBetween` says that all edges between two vertex sets are present, `IsBook` is the notion
of a *book* (a clique `S` together with a set `T` all of whose vertices are joined to all of `S`),
and `edgeCard` and `genDensity` count the edges, and measure the density, between two finite
vertex sets.

The second half of the file treats the density of a whole graph: `graphDensity`, the identity
expressing the average of `genDensity C U Uᶜ` over the `k`-element subsets `U`, and the
consequence `existsDensityEdgeDensity` that some `k`-element set has cross-density at least the
density of the whole graph. This is what allows the vertex set to be split into the two parts
`X0` and `Y0` at the start of the book algorithm.

This file translates part of the Isabelle theories `Book.thy` (lines 12–60) and `Neighbours.thy`
(lines 15–642) from L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.BookBasis`: the parameter `p0Min` threading through the whole book algorithm.
* `CGMS.AllEdgesBetween`: all edges between two vertex sets are present in a graph.
* `CGMS.IsBook`: the predicate `S` and `T` form a book.
* `CGMS.exists_coloring_of_lt_ramseyNumber`: a colouring witnessing `n < ramseyNumber ![k, l]`.
* `CGMS.edgeCard`, `CGMS.genDensity`: the number and density of edges between two finite sets.
* `CGMS.genDensity_le_genDensity_sdiff`: removing a below-average-degree set raises the density.
* `CGMS.graphDensity`: the edge density of a whole graph.
* `CGMS.existsDensityEdgeDensity`: some `k`-set has cross-density at least `graphDensity`.
* `CGMS.graphDensity_add_graphDensity_compl`: `graphDensity C + graphDensity Cᶜ = 1`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The book-algorithm basis

Lean counterpart of Isabelle's `Book_Basis` locale (`Book.thy` lines 12–60), and of the
foundational clique/Ramsey-number lemmas it opens with.
-/

section BookBasis

namespace CGMS

open SimpleGraph

/-- **The density parameter of the book algorithm**: a lower bound `p0Min ∈ (0, 1)` on the
initial red density, threaded through every step of the algorithm. Lean counterpart of Isabelle's
`P0_min` locale (`Book.thy` lines 16–18). -/
structure BookBasis where
  /-- The minimum initial red density. -/
  p0Min : ℝ
  p0Min_pos : 0 < p0Min
  p0Min_lt_one : p0Min < 1

variable {V : Type*} (G : SimpleGraph V)

/-- All edges between two vertex sets are present in `G`. The Lean-idiomatic
counterpart of Isabelle's `all_edges_betw_un X Y ⊆ E`
(`Neighbours.thy` lines 15–16): rather than materializing an edge set, this is
stated directly as a pairwise-adjacency condition. -/
@[expose] def AllEdgesBetween (X Y : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → G.Adj x y

variable {G}

/-- **`AllEdgesBetween` is symmetric**: if all edges from `X` to `Y` are present, so are all
edges from `Y` to `X`. -/
theorem AllEdgesBetween.symm {X Y : Set V} (h : AllEdgesBetween G X Y) :
    AllEdgesBetween G Y X :=
  fun y hy x hx hxy => (h x hx y hy hxy.symm).symm

/-- **`AllEdgesBetween` is symmetric**, as an equivalence. -/
theorem allEdgesBetween_comm {X Y : Set V} : AllEdgesBetween G X Y ↔ AllEdgesBetween G Y X :=
  ⟨AllEdgesBetween.symm, AllEdgesBetween.symm⟩

/-- **`AllEdgesBetween` is antitone in its second argument**: shrinking
the target set can only make the "all cross edges present" condition
easier to satisfy. A building block for the book algorithm's invariant-preservation lemmas,
where a step shrinks `X`/`Y` and the state invariant's `AllEdgesBetween` conjuncts need to
transfer along. -/
theorem AllEdgesBetween.mono_right {X Y Y' : Set V} (h : AllEdgesBetween G X Y)
    (hY : Y' ⊆ Y) : AllEdgesBetween G X Y' :=
  fun x hx y hy hxy => h x hx y (hY hy) hxy

/-- **`AllEdgesBetween` is antitone in its first argument.** -/
theorem AllEdgesBetween.mono_left {X X' Y : Set V} (h : AllEdgesBetween G X Y)
    (hX : X' ⊆ X) : AllEdgesBetween G X' Y :=
  fun x hx y hy hxy => h x (hX hx) y hy hxy

/-- **Two cliques with all cross edges present form a clique.** Lean counterpart of Isabelle's
`clique_Un` (`Book.thy` lines 37–40), without its side conditions `A ⊆ V`, `B ⊆ V`: a
`SimpleGraph V` already ranges over the vertex type `V`. -/
theorem isClique_union {A B : Set V}
    (hA : G.IsClique A) (hB : G.IsClique B) (hAB : AllEdgesBetween G A B) :
    G.IsClique (A ∪ B) := by
  rw [SimpleGraph.isClique_iff] at hA hB ⊢
  rintro x (hx | hx) y (hy | hy) hxy
  · exact hA hx hy hxy
  · exact hAB x hx y hy hxy
  · exact (hAB y hy x hx hxy.symm).symm
  · exact hB hx hy hxy

/-- **A vertex all of whose cross edges to a clique are present extends the
clique.** The `AllEdgesBetween`-phrased counterpart of Isabelle's
`clique_insert` (`Book.thy` lines 42–46). Mathlib already has this fact in a
different (and for most purposes more convenient) phrasing as
`SimpleGraph.IsClique.insert`; this restates it in the `AllEdgesBetween`
vocabulary used throughout this file, as an immediate corollary of
`isClique_union` with `A = {x}`. -/
theorem isClique_insert {x : V} {A : Set V}
    (hA : G.IsClique A) (hxA : AllEdgesBetween G {x} A) :
    G.IsClique (insert x A) := by
  simpa [Set.singleton_union] using isClique_union (isClique_singleton x) hA hxA

/-- **Extracting a counterexample colouring below the Ramsey number.** Lean
counterpart of Isabelle's `less_RN_Red_Blue` (`Book.thy` lines 48–60): if
`n < ramseyNumber ![k, l]`, there is a red/blue colouring of the complete graph on
`n` vertices with no red `k`-clique and no blue `l`-clique. Directly unfolds
`not_ramseyProperty_iff_lt_ramseyNumber` rather than reproving the fact from scratch. -/
theorem exists_coloring_of_lt_ramseyNumber {n k l : Nat} (h : n < ramseyNumber ![k, l]) :
    ∃ C : TwoColoring (Fin n), ¬ HasRedClique C k ∧ ¬ HasBlueClique C l := by
  have hnp : ¬ RamseyProperty n k l := not_ramseyProperty_iff_lt_ramseyNumber.2 h
  unfold RamseyProperty at hnp
  push Not at hnp
  obtain ⟨C, hCred, hCblue⟩ := hnp
  exact ⟨C, fun ⟨s, hs⟩ => hCred s hs, fun ⟨s, hs⟩ => hCblue s hs⟩

end CGMS

end BookBasis

/-!
### Books, cliques, and edge density

Lean counterpart of the "book"/"density" infrastructure from Isabelle's `Neighbours.thy`: the
`book` predicate, `size_clique`, and the edge-counting functions `edge_card` and `gen_density`
that the whole red/blue-step recursion is built from.
-/

section Neighbours

namespace CGMS

open SimpleGraph

variable {V : Type*} (C G : SimpleGraph V) [DecidableRel C.Adj] [DecidableRel G.Adj]

/-- **A book**: `S` is a clique disjoint from `T`, with every vertex of `S`
adjacent to every other vertex of `S ∪ T`. Lean counterpart of Isabelle's
`book` (`Neighbours.thy` lines 122–126: *"a graph on vertex set `S ∪ T` that
contains all edges incident to `S`"*). -/
@[expose] def IsBook (S T : Set (V)) : Prop :=
  Disjoint S T ∧ AllEdgesBetween G S (S ∪ T)

/-- **A `p`-element clique.** Lean counterpart of Isabelle's `size_clique`
(`Neighbours.thy` lines 130–131). This is exactly mathlib's own
`SimpleGraph.IsNClique`, restated under the Isabelle name for parity with
the Isabelle source; no new content, `size_clique` and `IsNClique` coincide
by definition (`isNClique_iff : G.IsNClique n s ↔ G.IsClique s ∧ #s = n`, and
every `s : Finset V` is automatically `⊆ V` since `V = V` here). -/
abbrev SizeClique (p : Nat) (K : Finset V) : Prop :=
  G.IsNClique p K

/-- **The number of `C`-edges between two (disjoint) finite vertex sets.**
Lean counterpart of Isabelle's `edge_card` (`Neighbours.thy` line 139),
`edge_card C X Y := card (C ∩ all_edges_betw_un X Y)`. Defined here as a sum
of neighbour-counts rather than by materializing an edge set; this coincides
with Isabelle's set-based count exactly when `X` and `Y` are disjoint (the
hypothesis every use of `edge_card` in the source carries), since then no
ordered pair `(x, y) ∈ X ×ˢ Y` can be counted from "both directions". -/
@[expose] def edgeCard (X Y : Finset V) : Nat :=
  ∑ x ∈ X, (Y.filter (C.Adj x)).card

/-- **The `C`-density between two finite vertex sets.** Lean counterpart of
Isabelle's `gen_density` (`Neighbours.thy` line 141). -/
@[expose] noncomputable def genDensity (X Y : Finset V) : ℝ :=
  (edgeCard C X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- **`edgeCard` with empty first argument is `0`.** -/
@[simp] theorem edgeCard_empty_left (Y : Finset V) : edgeCard C ∅ Y = 0 := by
  simp [edgeCard]

/-- **`edgeCard` with empty second argument is `0`.** -/
@[simp] theorem edgeCard_empty_right (X : Finset V) : edgeCard C X ∅ = 0 := by
  simp [edgeCard]

/-- **Commutativity of `edgeCard`.** Lean counterpart of Isabelle's
`edge_card_commute` (`Neighbours.thy` lines 146–147) — a double-counting
argument: summing `C`-adjacency indicators over `X ×ˢ Y` gives the same total
either order. -/
theorem edgeCard_comm (X Y : Finset V) : edgeCard C X Y = edgeCard C Y X := by
  simp only [edgeCard, Finset.card_filter]
  rw [Finset.sum_comm]
  congr 1; ext y; congr 1; ext x
  simp [C.adj_comm]

/-- **`edgeCard` is bounded by the product of the set sizes.** Lean
counterpart of Isabelle's `edge_card_le` (`Neighbours.thy` lines 149–157). -/
theorem edgeCard_le (X Y : Finset V) : edgeCard C X Y ≤ X.card * Y.card := by
  calc edgeCard C X Y = ∑ x ∈ X, (Y.filter (C.Adj x)).card := rfl
    _ ≤ ∑ _x ∈ X, Y.card := Finset.sum_le_sum fun x _ => Finset.card_filter_le Y (C.Adj x)
    _ = X.card * Y.card := by rw [Finset.sum_const, smul_eq_mul]

/-- **`edgeCard` is monotone in its first argument.** Lean counterpart of
Isabelle's `edge_card_mono` (`Neighbours.thy` lines 182–190). -/
theorem edgeCard_mono_left {X X' : Finset V} (h : X ⊆ X') (Y : Finset V) :
    edgeCard C X Y ≤ edgeCard C X' Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Nat.zero_le _

/-- **`edgeCard` is monotone in its second argument.** Via `edgeCard_comm` and
`edgeCard_mono_left`; corresponds to the same source lemma applied on the
other side. -/
theorem edgeCard_mono_right (X : Finset V) {Y Y' : Finset V} (h : Y ⊆ Y') :
    edgeCard C X Y ≤ edgeCard C X Y' := by
  rw [edgeCard_comm C X Y, edgeCard_comm C X Y']
  exact edgeCard_mono_left C h X

/-- **`edgeCard` is additive over a disjoint union on the first argument.**
Lean counterpart of Isabelle's `edge_card_Un` (`Neighbours.thy` lines
159–170); unlike the source, no side condition on `Z` is needed here, since
`edgeCard` is defined by summing over the first argument (disjointness of `X`
and `Y` — the union's two pieces — is what matters, not disjointness from the
second argument `Z`). -/
theorem edgeCard_union_left [DecidableEq V] {X Y : Finset V} (h : Disjoint X Y) (Z : Finset V) :
    edgeCard C (X ∪ Y) Z = edgeCard C X Z + edgeCard C Y Z := by
  simp only [edgeCard]
  rw [Finset.sum_union h]

/-- **`edgeCard` restricted to a subset, subtractively.** Lean counterpart of
Isabelle's `edge_card_diff` (`Neighbours.thy` lines 172–180); derived directly
from `edgeCard_union_left` rather than reproved from scratch. Unlike the
source, no `Disjoint X Z` hypothesis is needed — that hypothesis is only used
there because `edge_card`'s underlying definition (a materialized edge-set
intersection) needs it to make sense of the *outer* argument `Z`; here
`edgeCard` sums over the first argument alone, so only `Y ⊆ X` matters. -/
theorem edgeCard_sdiff_left [DecidableEq V] {X Y : Finset V} (h : Y ⊆ X) (Z : Finset V) :
    edgeCard C (X \ Y) Z = edgeCard C X Z - edgeCard C Y Z := by
  have hunion : (X \ Y) ∪ Y = X := Finset.sdiff_union_of_subset h
  have hsum := edgeCard_union_left C (Finset.sdiff_disjoint (s := Y) (t := X)) Z
  rw [hunion] at hsum
  omega

/-- **`edgeCard` as a sum over its second argument.** Lean counterpart of
Isabelle's `edge_card_eq_sum_Neighbours` (`Neighbours.thy` lines 192–228),
immediate here from the definition of `edgeCard` plus `edgeCard_comm`, since
`edgeCard` is *defined* as this same sum over its first argument. -/
theorem edgeCard_eq_sum_neighbours (X Y : Finset V) :
    edgeCard C X Y = ∑ y ∈ Y, (X.filter (C.Adj y)).card :=
  edgeCard_comm C X Y

/-- **`genDensity` with empty first argument is `0`.** -/
@[simp] theorem genDensity_empty_left (Y : Finset V) : genDensity C ∅ Y = 0 := by
  simp [genDensity]

/-- **`genDensity` with empty second argument is `0`.** -/
@[simp] theorem genDensity_empty_right (X : Finset V) : genDensity C X ∅ = 0 := by
  simp [genDensity]

/-- **Commutativity of `genDensity`.** Lean counterpart of Isabelle's
`gen_density_commute` (`Neighbours.thy` lines 279–280). -/
theorem genDensity_comm (X Y : Finset V) : genDensity C X Y = genDensity C Y X := by
  unfold genDensity
  rw [edgeCard_comm C X Y, mul_comm (X.card : ℝ)]

/-- **`genDensity` is nonnegative.** Lean counterpart of Isabelle's
`gen_density_ge0` (`Neighbours.thy` line 282). -/
theorem genDensity_nonneg (X Y : Finset V) : 0 ≤ genDensity C X Y := by
  unfold genDensity
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **`genDensity` is at most `1`.** Lean counterpart of Isabelle's
`gen_density_le1` (`Neighbours.thy` lines 299–302). -/
theorem genDensity_le_one (X Y : Finset V) : genDensity C X Y ≤ 1 := by
  unfold genDensity
  rcases eq_or_ne X.card 0 with hX | hX
  · simp [hX]
  rcases eq_or_ne Y.card 0 with hY | hY
  · simp [hY]
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY
  rw [div_le_one (mul_pos hXpos hYpos)]
  exact_mod_cast edgeCard_le C X Y

/-- **`edgeCard` is positive when a `C`-edge exists between the sets.** A
building block for `genDensity_pos` below. -/
theorem edgeCard_pos {X Y : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) (hxy : C.Adj x y) :
    0 < edgeCard C X Y := by
  unfold edgeCard
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, hx, ?_⟩
  exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hxy⟩⟩

/-- **`genDensity` is positive when a `C`-edge exists between the sets.**
Lean counterpart of Isabelle's `gen_density_gt0` (`Neighbours.thy` lines
285–297). -/
theorem genDensity_pos {X Y : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) (hxy : C.Adj x y) :
    0 < genDensity C X Y := by
  unfold genDensity
  have hXpos : 0 < X.card := Finset.card_pos.2 ⟨x, hx⟩
  have hYpos : 0 < Y.card := Finset.card_pos.2 ⟨y, hy⟩
  apply div_pos
  · exact_mod_cast edgeCard_pos C hx hy hxy
  · have : 0 < X.card * Y.card := Nat.mul_pos hXpos hYpos
    exact_mod_cast this

/-- **A positive `genDensity` forces a positive `edgeCard`, and hence both
sets nonempty.** The converse direction to `genDensity_pos`: if
`edgeCard C X Y = 0` then `genDensity C X Y = 0` by definition, so a positive
density rules that out. A building block for the corollaries `CGMS.Book.p0_pos` and
`CGMS.Book.card_X0_pos` (Isabelle's `Red_edges_nonzero`/`card_XY0`). -/
theorem edgeCard_pos_of_genDensity_pos {X Y : Finset V} (h : 0 < genDensity C X Y) :
    0 < edgeCard C X Y := by
  rcases Nat.eq_zero_or_pos (edgeCard C X Y) with he | he
  · exfalso
    unfold genDensity at h
    rw [he] at h
    simp at h
  · exact he

/-- **`edgeCard` and its complement's `edgeCard` exactly partition all pairs**
between two disjoint finite vertex sets. A building block for
`genDensity_add_genDensity_compl` below. -/
theorem edgeCard_add_edgeCard_compl [DecidableEq V] {X Y : Finset V} (h : Disjoint X Y) :
    edgeCard C X Y + edgeCard Cᶜ X Y = X.card * Y.card := by
  unfold edgeCard
  rw [← Finset.sum_add_distrib,
    show X.card * Y.card = ∑ _x ∈ X, Y.card by rw [Finset.sum_const, smul_eq_mul]]
  apply Finset.sum_congr rfl
  intro x hx
  have hxY : x ∉ Y := Finset.disjoint_left.1 h hx
  have hfilter : Y.filter (Cᶜ.Adj x) = Y.filter (fun y => ¬ C.Adj x y) := by
    apply Finset.filter_congr
    intro y hy
    have hxy : x ≠ y := fun heq => hxY (heq ▸ hy)
    simp [SimpleGraph.compl_adj, hxy]
  rw [hfilter]
  exact Finset.card_filter_add_card_filter_not (C.Adj x) (s := Y)

/-- **`genDensity` and its complement's `genDensity` sum to exactly `1`**
(when nonempty) — a sharper, disjointness-hypothesis form of Isabelle's `≤`
statements `gen_density_le_1_minus` and (combined with `genDensity_pos`)
`gen_density_lt1` (`Neighbours.thy` lines 304–329): with `X`, `Y` disjoint,
every pair of vertices is either a `C`-edge or a `Cᶜ`-edge, never both, so the
densities partition exactly rather than merely bounding one another. -/
theorem genDensity_add_genDensity_compl [DecidableEq V] {X Y : Finset V} (h : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    genDensity C X Y + genDensity Cᶜ X Y = 1 := by
  unfold genDensity
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hY
  have hne : (X.card : ℝ) * (Y.card : ℝ) ≠ 0 := mul_ne_zero hXpos.ne' hYpos.ne'
  rw [← add_div,
    show (edgeCard C X Y : ℝ) + edgeCard Cᶜ X Y = (X.card : ℝ) * (Y.card : ℝ) by
      exact_mod_cast edgeCard_add_edgeCard_compl C h]
  exact div_self hne

/-- **`genDensity` is strictly less than `1` when a `Cᶜ`-edge exists.** Lean
counterpart of Isabelle's `gen_density_lt1` (`Neighbours.thy` lines 318–329). -/
theorem genDensity_lt_one {X Y : Finset V} (h : Disjoint X Y) {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) (hxy : Cᶜ.Adj x y) :
    genDensity C X Y < 1 := by
  classical
  have hsum := genDensity_add_genDensity_compl C h ⟨x, hx⟩ ⟨y, hy⟩
  have hpos := genDensity_pos Cᶜ hx hy hxy
  linarith

/-- **Comparing `genDensity` against a subset reduces to comparing raw
`edgeCard`-per-vertex ratios.** Lean counterpart of Isabelle's
`gen_density_le_iff` (`Neighbours.thy` lines 331–335). -/
theorem genDensity_le_iff {X Y Z : Finset V} (hYX : Y ⊆ X) (hY : Y.Nonempty) :
    genDensity C X Z ≤ genDensity C Y Z ↔
      (edgeCard C X Z : ℝ) / X.card ≤ (edgeCard C Y Z : ℝ) / Y.card := by
  have hX : X.Nonempty := hY.mono hYX
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hX
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hY
  rcases eq_or_ne Z.card 0 with hZ | hZ
  · have hZe : Z = ∅ := Finset.card_eq_zero.mp hZ
    simp [genDensity, hZe]
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hZ
  unfold genDensity
  rw [← div_div, ← div_div]
  exact div_le_div_iff_of_pos_right hZpos

/-- **Removing a below-average-density subset increases the density of the
remainder.** Lean counterpart of Isabelle's `gen_density_below_avg_ge`
(`Neighbours.thy` lines 337–358), quoted there from "page 17" of the CGMS
paper: *"Removing vertices whose degree is less than the average can only
increase the density from the remaining set."* -/
theorem genDensity_le_genDensity_sdiff [DecidableEq V] {X Y Z : Finset V} (hYX : Y ⊂ X)
    (h : genDensity C Y Z ≤ genDensity C X Z) :
    genDensity C X Z ≤ genDensity C (X \ Y) Z := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · simp
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp [genDensity]
  have hcard : Y.card + (X \ Y).card = X.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hYX.subset]
  have hedge : edgeCard C Y Z + edgeCard C (X \ Y) Z = edgeCard C X Z := by
    rw [← edgeCard_union_left C Finset.disjoint_sdiff Z,
      Finset.union_sdiff_of_subset hYX.subset]
  have hq : 0 < (X \ Y).card := by have := Finset.card_lt_card hYX; omega
  have hp : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have hq' : (0 : ℝ) < (X \ Y).card := by exact_mod_cast hq
  have hz : (0 : ℝ) < Z.card := by exact_mod_cast hZne.card_pos
  have hcard' : (Y.card : ℝ) + (X \ Y).card = X.card := by exact_mod_cast hcard
  have hedge' : (edgeCard C Y Z : ℝ) + edgeCard C (X \ Y) Z = edgeCard C X Z := by
    exact_mod_cast hedge
  unfold genDensity at h ⊢
  rw [← hcard', ← hedge'] at h ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h ⊢
  nlinarith [h]

end CGMS

end Neighbours

/-!
### `graph_density`, `exists_density_edge_density`

Lean counterpart of Isabelle's `graph_density`/`exists_density_edge_density`
(`Neighbours.thy` lines 453, 494–642): the whole-graph edge density, and the fact that some
`k`-element vertex subset achieves a cross-density at least as large as the whole graph's —
needed by `to_Book` to split the vertex set into `X0`/`Y0`.
-/

section GraphDensity

namespace CGMS

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]

/-- **`graph_density`**: the whole-graph `C`-edge density, `card(C.edgeFinset)
/ (n choose 2)`. Lean counterpart of Isabelle's `graph_density`
(`Neighbours.thy` line 453). -/
@[expose] noncomputable def graphDensity : ℝ :=
  (C.edgeFinset.card : ℝ) / ((Fintype.card V).choose 2 : ℝ)

omit [DecidableEq V] in
/-- **`edgeCard C univ univ = 2 · card(C.edgeFinset)`**: the handshake
identity, specialised to `edgeCard`. -/
theorem edgeCard_univ_univ :
    edgeCard C Finset.univ Finset.univ = 2 * C.edgeFinset.card := by
  classical
  unfold edgeCard
  have heq : ∀ x : V, Finset.univ.filter (C.Adj x) = C.neighborFinset x := by
    intro x; ext y; simp [SimpleGraph.mem_neighborFinset]
  simp_rw [heq]
  exact C.sum_degrees_eq_twice_card_edges


/-- **The crossing-count identity**: summing `edgeCard C U Uᶜ` over all
`k`-element subsets `U` equals `(n-2).choose(k-1) · (2 · card(C.edgeFinset))`
— each `C`-edge crosses exactly `2·(n-2).choose(k-1)` of the `k`-subsets
(once per orientation). -/
theorem sum_edgeCard_powersetCard {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∑ U ∈ Finset.univ.powersetCard k, edgeCard C U Uᶜ =
      (Fintype.card V - 2).choose (k - 1) * (2 * C.edgeFinset.card) := by
  classical
  have hstep1 : ∀ U : Finset V, edgeCard C U Uᶜ =
      ∑ x : V, ∑ y : V, (if x ∈ U ∧ y ∈ Uᶜ ∧ C.Adj x y then (1 : ℕ) else 0) := by
    intro U
    unfold edgeCard
    have hinner : ∀ x : V, (Uᶜ.filter (C.Adj x)).card =
        ∑ y : V, (if y ∈ Uᶜ ∧ C.Adj x y then (1 : ℕ) else 0) := by
      intro x
      rw [Finset.card_filter]
      have hUc : Uᶜ = Finset.univ.filter (· ∈ Uᶜ) := by ext z; simp
      conv_lhs => rw [hUc]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ Uᶜ <;> simp [hy]
    simp_rw [hinner]
    have hUeq : U = Finset.univ.filter (· ∈ U) := by ext z; simp
    nth_rewrite 1 [hUeq]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ U <;> simp [hx]
  have hswap : ∑ U ∈ Finset.univ.powersetCard k, edgeCard C U Uᶜ =
      ∑ x : V, ∑ y : V, ∑ U ∈ Finset.univ.powersetCard k,
        (if x ∈ U ∧ y ∈ Uᶜ ∧ C.Adj x y then (1 : ℕ) else 0) := by
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    congr 1
    ext x
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ x y : V, ∑ U ∈ Finset.univ.powersetCard k,
      (if x ∈ U ∧ y ∈ Uᶜ ∧ C.Adj x y then (1 : ℕ) else 0) =
      if C.Adj x y then (Fintype.card V - 2).choose (k - 1) else 0 := by
    intro x y
    by_cases hxy : C.Adj x y
    · simp only [hxy, and_true, ite_true]
      have hne : x ≠ y := C.ne_of_adj hxy
      have hcard := card_powersetCard_mem_not_mem hne hk2 hkn
      rw [← hcard, ← Finset.card_filter]
      congr 1
      apply Finset.filter_congr
      intro U _
      simp [Finset.mem_compl]
    · simp [hxy]
  simp_rw [hinner]
  have hfactor : ∀ x y : V, (if C.Adj x y then (Fintype.card V - 2).choose (k - 1) else 0) =
      (Fintype.card V - 2).choose (k - 1) * (if C.Adj x y then (1 : ℕ) else 0) := by
    intro x y; by_cases hxy : C.Adj x y <;> simp [hxy]
  simp_rw [hfactor, ← Finset.mul_sum]
  congr 1
  rw [← edgeCard_univ_univ C]
  unfold edgeCard
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]


/-- **The `k = 1` case of the average identity**: `Σ_{x∈V} genDensity C {x}
{x}ᶜ = n · graphDensity C`. Isabelle's `density_eq_average_partition`
handles this case separately too (`Neighbours.thy` lines 511–517, via
`sum_nsets_one`), since the double-counting route below (`sum_
edgeCard_powersetCard`) needs `2 ≤ k` — at `k = 1` the "both `x`
and `y` in `U`" count that its proof subtracts is identically `0`, not the
nat-truncated `(n-2).choose(-1) = (n-2).choose 0 = 1` the general formula
would spuriously give. Proved directly instead, via the handshake lemma. -/
theorem sum_genDensity_powersetCard_eq_one (hn2 : 2 ≤ Fintype.card V) :
    ∑ U ∈ Finset.univ.powersetCard 1, genDensity C U Uᶜ =
      ((Fintype.card V).choose 1 : ℝ) * graphDensity C := by
  classical
  have hstep : ∑ U ∈ Finset.univ.powersetCard 1, genDensity C U Uᶜ =
      ∑ x : V, genDensity C {x} ({x} : Finset V)ᶜ := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    rfl
  rw [hstep]
  have hgd : ∀ x : V, genDensity C {x} ({x} : Finset V)ᶜ =
      (C.degree x : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    intro x
    unfold genDensity edgeCard
    have hfilter : (({x} : Finset V)ᶜ.filter (C.Adj x)) = C.neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun hxy => (C.ne_of_adj h) hxy.symm, h⟩
    simp only [Finset.sum_singleton, Finset.card_singleton]
    rw [hfilter, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl,
      Finset.card_singleton]
    rw [Nat.cast_pred (by omega)]
    ring
  simp_rw [hgd]
  rw [← Finset.sum_div]
  have hdeg : ∑ x : V, (C.degree x : ℝ) = 2 * (C.edgeFinset.card : ℝ) := by
    exact_mod_cast C.sum_degrees_eq_twice_card_edges
  rw [hdeg]
  unfold graphDensity
  rw [Nat.choose_one_right]
  have h3 := Nat.add_one_mul_choose_eq (Fintype.card V - 1) 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card V), Nat.choose_one_right] at h3
  have h3castR : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      ((Fintype.card V).choose 2 : ℝ) * 2 := by
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast h3
  have hn1ne : ((Fintype.card V : ℝ) - 1) ≠ 0 :=
    (sub_pos.2 (by exact_mod_cast (by omega : 1 < Fintype.card V))).ne'
  have hchoose2ne : ((Fintype.card V).choose 2 : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne'
  rw [mul_div_assoc', div_eq_div_iff hn1ne hchoose2ne]
  linear_combination (-(C.edgeFinset.card : ℝ)) * h3castR

/-- **The average identity**: `Σ_{U∈[V]^k} genDensity C U Uᶜ = (n.choose k)
· graphDensity C`. Lean counterpart of Isabelle's `density_eq_average_
partition` (`Neighbours.thy` lines 494–627), translated via the direct route
described in the docstring of this section for `k ≥ 2`, and the handshake-lemma route
above for `k = 1` — matching Isabelle's own case split, and giving the full
`1 ≤ k` range `exists_density_edge_density` actually needs (`0 < k` there). -/
theorem sum_genDensity_powersetCard_eq {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    ∑ U ∈ Finset.univ.powersetCard k, genDensity C U Uᶜ =
      ((Fintype.card V).choose k : ℝ) * graphDensity C := by
  classical
  by_cases hk : k = 1
  · subst hk
    exact sum_genDensity_powersetCard_eq_one C (by omega)
  have hk2 : 2 ≤ k := by omega
  have hsum := sum_edgeCard_powersetCard C hk2 hkn.le
  have hcard_id := choose_mul_eq_two_mul_choose_two_mul (Fintype.card V) k hk2 hkn.le
  have hgd : ∀ U ∈ Finset.univ.powersetCard k, genDensity C U Uᶜ =
      (edgeCard C U Uᶜ : ℝ) / ((k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) := by
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    unfold genDensity
    rw [Finset.card_compl, hU.2]
  rw [Finset.sum_congr rfl hgd]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hsumR : ((∑ U ∈ Finset.univ.powersetCard k, edgeCard C U Uᶜ : ℕ) : ℝ) =
      ∑ U ∈ Finset.univ.powersetCard k, (edgeCard C U Uᶜ : ℝ) := by push_cast; rfl
  rw [← hsumR, hsum]
  unfold graphDensity
  have hknepos : 0 < Fintype.card V - k := by omega
  have hchoose2ne : ((Fintype.card V).choose 2 : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne'
  have hcastR : (((Fintype.card V).choose k * (k * (Fintype.card V - k)) : ℕ) : ℝ) =
      ((2 * (Fintype.card V - 2).choose (k - 1) * (Fintype.card V).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hcard_id
  push_cast at hcastR
  rw [← div_eq_mul_inv, mul_div_assoc']
  have hBpos : (0 : ℝ) < (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hknepos)
  rw [div_eq_div_iff hBpos.ne' hchoose2ne]
  push_cast
  linear_combination (-(C.edgeFinset.card : ℝ)) * hcastR

/-- **`existsDensityEdgeDensity`**: some `k`-element vertex subset achieves
a cross-density at least as large as the whole graph's. Lean counterpart of
Isabelle's `exists_density_edge_density` (`Neighbours.thy` lines 628–642),
which needs only `0 < k` (here `1 ≤ k`), not `2 ≤ k` — matching Isabelle
exactly, since `to_Book`'s call site (`k := gorder div 2`) is only
guaranteed `gorder ≥ 2`, which can give `k = 1`. -/
theorem existsDensityEdgeDensity {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card V) :
    ∃ U : Finset V, U.card = k ∧ graphDensity C ≤ genDensity C U Uᶜ := by
  classical
  by_contra hcon
  push Not at hcon
  have hlt : ∀ U ∈ Finset.univ.powersetCard k, genDensity C U Uᶜ < graphDensity C := by
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    exact hcon U hU.2
  have hne : (Finset.univ.powersetCard k : Finset (Finset V)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hkn.le
  have hsumlt : ∑ U ∈ Finset.univ.powersetCard k, genDensity C U Uᶜ <
      ∑ _U ∈ Finset.univ.powersetCard k, graphDensity C :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  rw [sum_genDensity_powersetCard_eq C hk1 hkn, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, nsmul_eq_mul] at hsumlt
  exact lt_irrefl _ hsumlt

end CGMS

end GraphDensity

/-!
### `graphDensity` and its complement

A small standalone fact needed by the density/maximality argument of `Far_9_1`
(`Far_From_Diagonal.thy` line ~1465, the `§` step inside the proof of the final theorem of that
theory): `graphDensity C + graphDensity Cᶜ = 1`, whenever `n ≥ 2`. Isabelle gets this for free
from `Red`/`Blue`'s own construction as a set partition of `E`; here it is derived
directly as a general `SimpleGraph` fact instead,
via the complete-graph edge count (`Fintype.card` `choose 2`) split across
a graph and its complement.
-/

section GraphDensityCompl

namespace CGMS

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (C : SimpleGraph V) [DecidableRel C.Adj]


/-- **`graphDensity C + graphDensity Cᶜ = 1`**, whenever `n ≥ 2` (so
`n.choose 2 ≠ 0`). Lean counterpart of the `§` step inside `Far_9_1`
(`Far_From_Diagonal.thy` line ~1465). -/
theorem graphDensity_add_graphDensity_compl (hn2 : 2 ≤ Fintype.card V) :
    graphDensity C + graphDensity Cᶜ = 1 := by
  unfold graphDensity
  rw [← add_div]
  have heq : (C.edgeFinset.card : ℝ) + (Cᶜ.edgeFinset.card : ℝ) =
      ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast card_edgeFinset_add_compl C
  rw [heq]
  have hpos : (0 : ℝ) < ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  exact div_self hpos.ne'

end CGMS

end GraphDensityCompl

/-!
### `graphDensity` congruence across propositionally-equal graphs

A small general helper: `graphDensity` agrees across two `SimpleGraph`s on
the same vertex type that are merely *propositionally* equal (e.g. via a graph-level `Eq`
arising from restricting or pulling back a colouring), each carrying its own `[DecidableRel]`
instance.
-/

section GraphDensityCongr

namespace CGMS

open SimpleGraph

/-- **`graphDensity` congruence.** `graphDensity` agrees across two
propositionally-equal `SimpleGraph`s on the same vertex type, regardless of
which `[DecidableRel]` instance each carries. -/
theorem graphDensity_congr {V : Type*} [Fintype V] {C D : SimpleGraph V}
    [DecidableRel C.Adj] [DecidableRel D.Adj] (h : C = D) :
    graphDensity C = graphDensity D := by
  subst h
  congr!

end CGMS

end GraphDensityCongr
