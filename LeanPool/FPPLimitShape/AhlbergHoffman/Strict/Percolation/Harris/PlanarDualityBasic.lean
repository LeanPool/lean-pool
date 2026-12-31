/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Leder, Scott Armstrong, Ahmed Bou-Rabee
-/

/-
Adapted from
https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation
file percolation/Percolation/Literature/PlanarDuality.lean, used under the Apache License 2.0.
Ported to Lean modules and namespace `AhlbergHoffman.Strict.Percolation`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sym
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.Crossings

/-!
# Planar duality for rectangle crossings of `ℤ²`: proof of `lrCrossingXorDualTBCrossing`

This file proves the planar duality lemma for bond
percolation on the square lattice stated as
`AhlbergHoffman.Strict.Percolation.lrCrossingXorDualTBCrossing` in `Crossings.lean`: for every
lattice configuration
`ω ⊆ E(ℤ²)`, **exactly one** of "`[0, m] × [0, n]` has an open left-right crossing" and "the dual
rectangle `[½, m - ½] × [-½, n + ½]` has a dual-open top-bottom crossing" holds
(Bollobás–Riordan, *Percolation* (2006), Ch. 3, Lemma 1; Grimmett, *Percolation* (1999), §11.2;
Kesten, *Percolation theory for mathematicians* (1982), §2.2 and Prop. 2.2). In print this is
"obvious from a picture" and proved either through the Jordan curve theorem or, as in
Bollobás–Riordan, by an interface-following (exploration) argument. We give a self-contained
combinatorial proof on `ℤ²`, in two halves.

* **Not both** (a discrete Jordan-curve argument by winding numbers). For a lattice walk `P` and
  a lattice point `u` let `W(P, u)` be the signed number of vertical steps of `P` crossing the
  horizontal half-line from `u + (½, ½)` to the right (`walkWinding`). Moving `u` across an edge not
  used by `P` does not change `W` (`walkWinding_eq_walkWinding_right`,
`walkWinding_eq_walkWinding_up`: a flow
  conservation identity), so `W(P, ·)` is constant along lattice walks avoiding `P`
  (`walkWinding_eq_of_walk`) and along walks of faces never separated by an edge of `P`
  (`walkWinding_eq_of_faceWalk`). For a left-right crossing `P` of a rectangle, extended beyond the
  right side and then downwards, `W = 0` at the top and `W = -1` below the bottom; hence every
  top-bottom crossing of the rectangle meets `P` (`exists_mem_support_of_crossing`, the lemma
  "a horizontal and a vertical crossing of a rectangle meet" used in every RSW gluing argument),
  and every top-bottom face walk of the dual rectangle is separated somewhere by an edge of `P`
  (`exists_dart_sepEdge_mem_edges`); since the dual edge joining two adjacent faces is exactly
  the dual of the primal edge separating them (`dualEdge_sepEdge`), an open `P` and a dual-open
  face walk cannot coexist.
* **At least one** (a parity/handshake argument replacing interface following). Colour a vertex
  of the rectangle when it is joined to the left side by an open path of the rectangle. If no
  right-side vertex is coloured, consider the graph on the faces of the dual rectangle in which
  two adjacent faces are joined when the primal edge between them lies in the rectangle and has
  endpoints of different colours (`bichromaticGraph`). Interior faces have even degree (a
  4-cycle has an even number of colour changes), a top face has odd degree iff the top-row edge
  below it is bichromatic, and the number of colour changes along the top row (coloured at the
  left end, uncoloured at the right end) is odd; by the handshake lemma
  (`SimpleGraph.even_card_odd_degree_vertices`) applied to the part of this graph reachable from
  the top faces, some bottom face is joined to a top face (`exists_topReach_dualBottomSide`).
  A bichromatic edge is closed, so its dual edge is dual-open (`mem_dualConfig_of_bichromatic`),
  and the face path is a dual-open top-bottom crossing.

Besides `lrCrossing_xor_dualTBCrossing_holds` the file provides the bridge between the event `{x ↔ y
in S}` and lattice walks (`exists_walk_of_mem_openConnIn`, `mem_openConnIn_of_walk`), the locality
(finite dependence) and measurability of crossing events of finite regions, and the proof
`crossingProb_add_real_dualTBCrossing_holds` of `P_p(LR) + P_p(TB*) = 1`.

Mathlib declarations: `SimpleGraph.Walk` (`support`, `darts`, `edges`, `append`, `transfer`,
`Walk.induce`, `takeUntil`), `SimpleGraph.even_card_odd_degree_vertices`, `Finset.sym2`,
`MeasureTheory.measureReal_union_add_inter`. Mathlib has no planar duality for lattices and no
discrete Jordan curve theorem.

## References
* B. Bollobás, O. Riordan, *Percolation*, CUP (2006), Ch. 3, Lemma 1
[BollobasRiordanPercolation2006].
* G. Grimmett, *Percolation*, 2nd ed., Springer (1999), §11.2 [GrimmettPercolation1999].
* H. Kesten, *Percolation theory for mathematicians*, Birkhäuser (1982), §2.2 [KestenPTM1982].
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Percolation

open SimpleGraph Finset MeasureTheory

noncomputable section

/-! ### Coordinates on `ℤ²` -/

/-- Points of `ℤ²` are equal iff both coordinates agree. [folklore] -/
theorem _root_.AhlbergHoffman.Strict.Percolation.LatticeModels.Site.eq_iff_two {x y :
  LatticeModels.Site 2} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · intro h; funext i; fin_cases i
    · exact h.1
    · exact h.2

/-- Coordinates of `e₀`. [folklore] -/
@[simp] theorem single_zero_apply_zero : (Pi.single 0 1 : LatticeModels.Site 2) 0 = 1 := rfl
/-- Coordinates of `e₀`. [folklore] -/
@[simp] theorem single_zero_apply_one : (Pi.single 0 1 : LatticeModels.Site 2) 1 = 0 := rfl
/-- Coordinates of `e₁`. [folklore] -/
@[simp] theorem single_one_apply_zero : (Pi.single 1 1 : LatticeModels.Site 2) 0 = 0 := rfl
/-- Coordinates of `e₁`. [folklore] -/
@[simp] theorem single_one_apply_one : (Pi.single 1 1 : LatticeModels.Site 2) 1 = 1 := rfl

/-- The four kinds of unit steps `x → y` in `ℤ²`, in coordinates. [folklore] -/
inductive StepKind (x y : LatticeModels.Site 2) : Prop
  | right (h0 : y 0 = x 0 + 1) (h1 : y 1 = x 1) : StepKind x y
  | left (h0 : x 0 = y 0 + 1) (h1 : y 1 = x 1) : StepKind x y
  | up (h1 : y 1 = x 1 + 1) (h0 : y 0 = x 0) : StepKind x y
  | down (h1 : x 1 = y 1 + 1) (h0 : y 0 = x 0) : StepKind x y

/-- Adjacency in `ℤ²` in coordinates: the four unit steps. [folklore] -/
theorem stepKind_of_adj {x y : LatticeModels.Site 2} (h : (LatticeModels.zdGraph 2).Adj x y) :
  StepKind x y := by
  rw [LatticeModels.zdGraph_adj_iff, Fin.exists_fin_two] at h
  simp only [LatticeModels.Site.eq_iff_two, Pi.add_apply, single_zero_apply_zero,
    single_zero_apply_one,
    single_one_apply_zero, single_one_apply_one, add_zero] at h
  rcases h with (⟨h0, h1⟩ | ⟨h0, h1⟩) | (⟨h0, h1⟩ | ⟨h0, h1⟩)
  · exact .right h0 h1
  · exact .left h0 h1.symm
  · exact .up h1 h0
  · exact .down h1 h0.symm

/-- The four unit steps are adjacencies of `ℤ²`. [folklore] -/
theorem adj_of_stepKind {x y : LatticeModels.Site 2} (h : StepKind x y) :
  (LatticeModels.zdGraph 2).Adj x y := by
  rw [LatticeModels.zdGraph_adj_iff, Fin.exists_fin_two]
  simp only [LatticeModels.Site.eq_iff_two, Pi.add_apply, single_zero_apply_zero,
    single_zero_apply_one,
    single_one_apply_zero, single_one_apply_one, add_zero]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩ <;> omega

/-- Adjacency in `ℤ²` in coordinates, as a disjunction. [folklore] -/
theorem zdGraph_two_adj_iff (x y : LatticeModels.Site 2) :
    (LatticeModels.zdGraph 2).Adj x y ↔
      (y 0 = x 0 + 1 ∧ y 1 = x 1) ∨ (x 0 = y 0 + 1 ∧ y 1 = x 1) ∨
      (y 1 = x 1 + 1 ∧ y 0 = x 0) ∨ (x 1 = y 1 + 1 ∧ y 0 = x 0) := by
  constructor
  · intro h
    rcases stepKind_of_adj h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h0⟩))
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩)
    · exact adj_of_stepKind (.right h0 h1)
    · exact adj_of_stepKind (.left h0 h1)
    · exact adj_of_stepKind (.up h1 h0)
    · exact adj_of_stepKind (.down h1 h0)

/-! ### Open paths as lattice walks -/

section Bridge

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of the open graph are open: `E(openGraph ω) ⊆ ω`. [folklore] -/
theorem edgeSet_openGraph_subset (ω : BondConfig V) : (openGraph ω).edgeSet ⊆ ω := by
  intro e he
  rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
  exact he.1

/-- A walk of `G` inside `S` all of whose edges are open witnesses `{x ↔ y in S}`.
(Grimmett 1999, §1.3, open paths.) [folklore] -/
theorem mem_openConnIn_of_walk {ω : BondConfig V} {S : Set V} {x y : V} (p : G.Walk x y)
    (hS : ∀ z ∈ p.support, z ∈ S) (hω : ∀ e ∈ p.edges, e ∈ ω) : ω ∈ openConnIn S x y := by
  have hp : ∀ e ∈ p.edges, e ∈ (openGraph ω).edgeSet := fun e he => by
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hω e he, SimpleGraph.not_isDiag_of_mem_edgeSet _ (p.edges_subset_edgeSet he)⟩
  have hq : ∀ z ∈ (p.transfer (openGraph ω) hp).support, z ∈ S := by
    rw [Walk.support_transfer]; exact hS
  exact ⟨hS x p.start_mem_support, hS y p.end_mem_support,
    ⟨(p.transfer (openGraph ω) hp).induce S hq⟩⟩

/-- Conversely, for a lattice configuration `ω ⊆ E(G)`, the event `{x ↔ y in S}` is witnessed by
a walk of `G` inside `S` with open edges. (Grimmett 1999, §1.3.) [folklore] -/
theorem exists_walk_of_mem_openConnIn {ω : BondConfig V} (hω : ω ⊆ G.edgeSet) {S : Set V}
    {x y : V} (h : ω ∈ openConnIn S x y) :
    ∃ p : G.Walk x y, (∀ z ∈ p.support, z ∈ S) ∧ ∀ e ∈ p.edges, e ∈ ω := by
  obtain ⟨hx, hy, ⟨q⟩⟩ := h
  set P₁ : (openGraph ω).Walk x y :=
    q.map (SimpleGraph.Embedding.induce S).toHom with hP₁
  have hq' : ∀ e ∈ P₁.edges, e ∈ G.edgeSet :=
    fun e he => hω (edgeSet_openGraph_subset ω (Walk.edges_subset_edgeSet _ he))
  have hsupp : P₁.support = q.support.map Subtype.val :=
    Walk.support_map _ _
  refine ⟨P₁.transfer G hq', ?_, ?_⟩
  · intro z hz
    rw [Walk.support_transfer, hsupp] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact w.property
  · intro e he
    rw [Walk.edges_transfer] at he
    exact edgeSet_openGraph_subset ω (Walk.edges_subset_edgeSet _ he)

/-- `{x ↔ y in S}` is symmetric in `x`, `y`. [folklore] -/
theorem openConnIn_comm (S : Set V) (x y : V) :
    (openConnIn S x y : Set (BondConfig V)) = openConnIn S y x := by
  ext ω
  constructor <;> rintro ⟨hx, hy, h⟩ <;> exact ⟨hy, hx, h.symm⟩

/-- `{x ↔ y in S}` is transitive. [folklore] -/
theorem PlanarDuality.openConnIn_trans {ω : BondConfig V} {S : Set V} {x y z : V} (hxy : ω ∈
  openConnIn S x y)
    (hyz : ω ∈ openConnIn S y z) : ω ∈ openConnIn S x z := by
  obtain ⟨hx, _, h⟩ := hxy
  obtain ⟨_, hz, h'⟩ := hyz
  exact ⟨hx, hz, h.trans h'⟩

/-- `{x ↔ x in S}` holds iff `x ∈ S`. [folklore] -/
theorem openConnIn_refl {ω : BondConfig V} {S : Set V} {x : V} (hx : x ∈ S) :
    ω ∈ openConnIn S x x :=
  ⟨hx, hx, Reachable.refl _⟩

/-- An open edge inside `S` joins its endpoints in `S`. [folklore] -/
theorem openConnIn_of_adj {ω : BondConfig V} {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (he : s(x, y) ∈ ω) (hne : x ≠ y) : ω ∈ openConnIn S x y := by
  refine ⟨hx, hy, Adj.reachable ?_⟩
  simp [openGraph_adj, he, hne]

/-- If `u` lies on an open walk inside `S` from `x`, then `{x ↔ u in S}`. [folklore] -/
theorem mem_openConnIn_of_mem_support {ω : BondConfig V} {S : Set V} {x y u : V}
    (p : G.Walk x y) (hS : ∀ z ∈ p.support, z ∈ S) (hω : ∀ e ∈ p.edges, e ∈ ω)
    (hu : u ∈ p.support) : ω ∈ openConnIn S x u := by
  classical
  exact mem_openConnIn_of_walk (p.takeUntil u hu)
    (fun z hz => hS z (p.support_takeUntil_subset_support hu hz))
    (fun e he => hω e (p.edges_takeUntil_subset_edges hu he))

end Bridge

/-! ### Locality and measurability of crossing events -/

section Locality

variable {V : Type*}

/-- `{x ↔ y in S}` for a finite `S` depends only on the pairs of vertices of `S`.
(Grimmett 1999, §2.2, cylinder events.) [folklore] -/
theorem PlanarDuality.determinedBy_openConnIn (S : Finset V) (x y : V) :
    DeterminedBy (openConnIn (↑S : Set V) x y : Set (BondConfig V)) ↑S.sym2 := by
  rw [determinedBy_iff]
  intro ω ω' h
  have key : (openGraph ω).induce (↑S : Set V) = (openGraph ω').induce ↑S := by
    ext u v
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, openGraph_adj]
    have hmem : s(u.val, v.val) ∈ (↑S.sym2 : Set (Sym2 V)) :=
      Finset.mem_coe.2 (Finset.mem_sym2_iff.2 fun a ha => by
        rcases Sym2.mem_iff.1 ha with rfl | rfl
        · exact u.property
        · exact v.property)
    have hiff : s(u.val, v.val) ∈ ω ↔ s(u.val, v.val) ∈ ω' :=
      ⟨fun h1 => ((Set.ext_iff.1 h _).1 ⟨h1, hmem⟩).1, fun h1 => ((Set.ext_iff.1 h _).2 ⟨h1,
        hmem⟩).1⟩
    rw [hiff]
  simp only [openConnIn, Set.mem_ofPred_eq, key]

/-- Open crossing events of a finite region `S` depend only on the pairs of vertices of `S`.
(Grimmett 1999, §2.2.) [folklore] -/
theorem PlanarDuality.determinedBy_openCrossing (S : Finset V) (A B : Set V) :
    DeterminedBy (openCrossing (↑S : Set V) A B : Set (BondConfig V)) ↑S.sym2 := by
  rw [determinedBy_iff]
  intro ω ω' h
  simp only [mem_openCrossing_iff]
  refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => ?_
  exact (determinedBy_iff _ _).1 (PlanarDuality.determinedBy_openConnIn S x y) ω ω' h

/-- Open crossing events of finite regions are local events. (Grimmett 1999, §2.2.) [folklore] -/
theorem isLocalEvent_openCrossing (S : Finset V) (A B : Set V) :
    IsLocalEvent (openCrossing (↑S : Set V) A B : Set (BondConfig V)) :=
  ⟨S.sym2, PlanarDuality.determinedBy_openCrossing S A B⟩

/-- Open crossing events of finite regions are measurable. (Grimmett 1999, §2.2.) [folklore] -/
theorem measurableSet_openCrossing (S : Finset V) (A B : Set V) :
    MeasurableSet (openCrossing (↑S : Set V) A B : Set (BondConfig V)) :=
  (PlanarDuality.determinedBy_openCrossing S A B).measurableSet_of_finset

end Locality

/-- Left-right crossing events of rectangles are local. (Grimmett 1999, §2.2.) [folklore] -/
theorem isLocalEvent_lrCrossing (m n : ℕ) : IsLocalEvent (lrCrossing m n) :=
  isLocalEvent_openCrossing _ _ _

/-- `dualConfig` is measurable. (Grimmett 1999, §11.2.) [folklore] -/
theorem measurable_dualConfig : Measurable dualConfig := by
  refine measurable_set_iff.2 fun e => ?_
  simp only [dualConfig_eq, Set.mem_ofPred_eq]
  exact Measurable.and measurable_const (measurable_set_notMem _)

/-- Dual top-bottom crossing events are measurable. (Grimmett 1999, §11.2.) [folklore] -/
theorem measurableSet_dualTBCrossing (m n : ℕ) : MeasurableSet (dualTBCrossing m n) :=
  measurable_dualConfig (measurableSet_openCrossing _ _ _)

/-! ### The winding number of a lattice walk -/

/-- Indicator of the up-step `(t, u₁) → (t, u₁ + 1)` with `t ≥ u₀ + 1`. [folklore] -/
def upStep (u x y : LatticeModels.Site 2) : ℤ :=
  if y 0 = x 0 ∧ y 1 = x 1 + 1 ∧ x 1 = u 1 ∧ u 0 + 1 ≤ x 0 then 1 else 0

/-- Signed indicator of a vertical unit step `x → y` between heights `u₁` and `u₁ + 1` strictly
to the right of `u`: `+1` for the up-step `(t, u₁) → (t, u₁ + 1)`, `-1` for the down-step
`(t, u₁ + 1) → (t, u₁)`, when `t ≥ u₀ + 1`; `0` otherwise. [folklore] -/
def stepWinding (u x y : LatticeModels.Site 2) : ℤ := upStep u x y - upStep u y x

/-- Horizontal steps do not wind. [folklore] -/
theorem stepWinding_right {u x y : LatticeModels.Site 2} (h0 : y 0 = x 0 + 1) : stepWinding u
  x y = 0 := by
  unfold stepWinding upStep; split_ifs <;> omega

/-- Horizontal steps do not wind. [folklore] -/
theorem stepWinding_left {u x y : LatticeModels.Site 2} (h0 : x 0 = y 0 + 1) : stepWinding u x
  y = 0 := by
  unfold stepWinding upStep; split_ifs <;> omega

/-- Winding of an up-step. [folklore] -/
theorem stepWinding_up {u x y : LatticeModels.Site 2} (h1 : y 1 = x 1 + 1) (h0 : y 0 = x 0) :
    stepWinding u x y = if x 1 = u 1 ∧ u 0 + 1 ≤ x 0 then 1 else 0 := by
  unfold stepWinding upStep; split_ifs <;> omega

/-- Winding of a down-step. [folklore] -/
theorem stepWinding_down {u x y : LatticeModels.Site 2} (h1 : x 1 = y 1 + 1) (h0 : y 0 = x 0) :
    stepWinding u x y = -(if y 1 = u 1 ∧ u 0 + 1 ≤ y 0 then 1 else 0) := by
  unfold stepWinding upStep; split_ifs <;> omega

/-- The winding number of the walk `p` around the point `u + (½, ½)`: the signed number of
vertical steps of `p` crossing the horizontal half-line from `u + (½, ½)` to the right
(a lattice version of the winding number of a closed curve; for walks that are not closed it
is the quantity whose jumps encode crossings, Kesten 1982, §2.2). [folklore] -/
def walkWinding {G : SimpleGraph (LatticeModels.Site 2)} {a b : LatticeModels.Site 2} (p :
  G.Walk a b) (u : LatticeModels.Site 2) : ℤ :=
  (p.darts.map fun d => stepWinding u d.fst d.snd).sum

section WindingBasic

variable {G : SimpleGraph (LatticeModels.Site 2)}

/-- Winding of the trivial walk. [folklore] -/
@[simp] theorem walkWinding_nil (a u : LatticeModels.Site 2) : walkWinding (Walk.nil : G.Walk
  a a) u = 0 := rfl

/-- Winding of a walk with a first step. [folklore] -/
@[simp] theorem walkWinding_cons {a b c : LatticeModels.Site 2} (h : G.Adj a b) (p : G.Walk b
  c) (u : LatticeModels.Site 2) :
    walkWinding (Walk.cons h p) u = stepWinding u a b + walkWinding p u := by
  simp [walkWinding]

/-- Winding is additive under concatenation. [folklore] -/
@[simp] theorem walkWinding_append {a b c : LatticeModels.Site 2} (p : G.Walk a b) (q : G.Walk
  b c) (u : LatticeModels.Site 2) :
    walkWinding (p.append q) u = walkWinding p u + walkWinding q u := by
  simp [walkWinding, Walk.darts_append]

end WindingBasic

/-! ### Flows through a set of vertices -/

section Flow

variable {V : Type*} {G : SimpleGraph V}

/-- Signed indicator that the step `x → y` leaves the set `S`. [folklore] -/
def flowOut (S : Set V) [DecidablePred (· ∈ S)] (x y : V) : ℤ :=
  (if x ∈ S ∧ y ∉ S then 1 else 0) - (if x ∉ S ∧ y ∈ S then 1 else 0)

/-- Conservation of flow: along any walk from `a` to `b`, the number of exits from `S` minus the
number of entries into `S` is `[a ∈ S] - [b ∈ S]`. [folklore] -/
theorem sum_flowOut (S : Set V) [DecidablePred (· ∈ S)] {a b : V} (p : G.Walk a b) :
    (p.darts.map fun d => flowOut S d.fst d.snd).sum =
      (if a ∈ S then 1 else 0) - (if b ∈ S then 1 else 0) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    unfold flowOut
    split_ifs <;> simp_all

end Flow

/-! ### How the winding number changes across an edge -/

/-- Signed indicator that the step `x → y` traverses the vertical edge `{u + e₀, u + e₀ + e₁}`
(the right side of the unit face with lower-left corner `u`) upwards. [folklore] -/
def vCross (u x y : LatticeModels.Site 2) : ℤ :=
  (if x 0 = u 0 + 1 ∧ x 1 = u 1 ∧ y 0 = u 0 + 1 ∧ y 1 = u 1 + 1 then 1 else 0) -
  (if y 0 = u 0 + 1 ∧ y 1 = u 1 ∧ x 0 = u 0 + 1 ∧ x 1 = u 1 + 1 then 1 else 0)

/-- Signed indicator that the step `x → y` traverses the horizontal edge `{u + e₁, u + e₀ + e₁}`
(the top side of the unit face with lower-left corner `u`) rightwards. [folklore] -/
def hCross (u x y : LatticeModels.Site 2) : ℤ :=
  (if x 0 = u 0 ∧ x 1 = u 1 + 1 ∧ y 0 = u 0 + 1 ∧ y 1 = u 1 + 1 then 1 else 0) -
  (if y 0 = u 0 ∧ y 1 = u 1 + 1 ∧ x 0 = u 0 + 1 ∧ x 1 = u 1 + 1 then 1 else 0)

/-- The half-line `{(t, u₁ + 1) | t ≥ u₀ + 1}` to the right of `u + e₁`. [folklore] -/
def rayAbove (u : LatticeModels.Site 2) : Set (LatticeModels.Site 2) := {z | z 1 = u 1 + 1 ∧ u
  0 + 1 ≤ z 0}

/-- Membership in `rayAbove u` is decidable. [folklore] -/
instance (u : LatticeModels.Site 2) : DecidablePred (· ∈ rayAbove u) := fun z => by
  unfold rayAbove; infer_instance

/-- Membership in `rayAbove`. [folklore] -/
@[simp] theorem mem_rayAbove {u z : LatticeModels.Site 2} : z ∈ rayAbove u ↔ z 1 = u 1 + 1 ∧ u
  0 + 1 ≤ z 0 :=
  Iff.rfl

/-- Moving the base point one step to the right changes the step winding of a lattice step by
the traversal of the vertical edge in between. [folklore] -/
theorem stepWinding_sub_stepWinding_right {u x y : LatticeModels.Site 2} (hxy : StepKind x y) :
    stepWinding u x y - stepWinding (u + Pi.single 0 1) x y = vCross u x y := by
  rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · rw [stepWinding_right h0, stepWinding_right h0]
    unfold vCross; split_ifs <;> omega
  · rw [stepWinding_left h0, stepWinding_left h0]
    unfold vCross; split_ifs <;> omega
  · rw [stepWinding_up h1 h0, stepWinding_up h1 h0]
    unfold vCross
    simp only [Pi.add_apply, single_zero_apply_zero, single_zero_apply_one, add_zero]
    split_ifs <;> omega
  · rw [stepWinding_down h1 h0, stepWinding_down h1 h0]
    unfold vCross
    simp only [Pi.add_apply, single_zero_apply_zero, single_zero_apply_one, add_zero]
    split_ifs <;> omega

/-- Moving the base point one step up changes the step winding of a lattice step by the flow
through the half-line `rayAbove u` and the traversal of the horizontal edge in between. [folklore]
-/
theorem stepWinding_sub_stepWinding_up {u x y : LatticeModels.Site 2} (hxy : StepKind x y) :
    stepWinding u x y - stepWinding (u + Pi.single 1 1) x y =
      -flowOut (rayAbove u) x y - hCross u x y := by
  rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · rw [stepWinding_right h0, stepWinding_right h0]
    unfold hCross flowOut
    simp only [mem_rayAbove]
    split_ifs <;> omega
  · rw [stepWinding_left h0, stepWinding_left h0]
    unfold hCross flowOut
    simp only [mem_rayAbove]
    split_ifs <;> omega
  · rw [stepWinding_up h1 h0, stepWinding_up h1 h0]
    unfold hCross flowOut
    simp only [Pi.add_apply, single_one_apply_zero, single_one_apply_one, add_zero, mem_rayAbove]
    split_ifs <;> omega
  · rw [stepWinding_down h1 h0, stepWinding_down h1 h0]
    unfold hCross flowOut
    simp only [Pi.add_apply, single_one_apply_zero, single_one_apply_one, add_zero, mem_rayAbove]
    split_ifs <;> omega

section Lattice

variable {a b : LatticeModels.Site 2}

/-- `vCross u` vanishes on steps other than the vertical edge `{u + e₀, u + e₀ + e₁}`. [folklore] -/
theorem vCross_eq_zero_of_ne {u x y : LatticeModels.Site 2}
    (h : s(x, y) ≠ s(u + Pi.single 0 1, u + Pi.single 0 1 + Pi.single 1 1)) : vCross u x y = 0 := by
  unfold vCross
  have key : ¬(x 0 = u 0 + 1 ∧ x 1 = u 1 ∧ y 0 = u 0 + 1 ∧ y 1 = u 1 + 1) ∧
      ¬(y 0 = u 0 + 1 ∧ y 1 = u 1 ∧ x 0 = u 0 + 1 ∧ x 1 = u 1 + 1) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      apply h
      congr 1 <;> simp [LatticeModels.Site.eq_iff_two, h1, h2, h3, h4]
    · rintro ⟨h1, h2, h3, h4⟩
      apply h
      rw [Sym2.eq_swap]
      congr 1 <;> simp [LatticeModels.Site.eq_iff_two, h1, h2, h3, h4]
  simp [key.1, key.2]

/-- `hCross u` vanishes on steps other than the horizontal edge `{u + e₁, u + e₁ + e₀}`. [folklore]
-/
theorem hCross_eq_zero_of_ne {u x y : LatticeModels.Site 2}
    (h : s(x, y) ≠ s(u + Pi.single 1 1, u + Pi.single 1 1 + Pi.single 0 1)) : hCross u x y = 0 := by
  unfold hCross
  have key : ¬(x 0 = u 0 ∧ x 1 = u 1 + 1 ∧ y 0 = u 0 + 1 ∧ y 1 = u 1 + 1) ∧
      ¬(y 0 = u 0 ∧ y 1 = u 1 + 1 ∧ x 0 = u 0 + 1 ∧ x 1 = u 1 + 1) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      apply h
      congr 1 <;> simp [LatticeModels.Site.eq_iff_two, h1, h2, h3, h4]
    · rintro ⟨h1, h2, h3, h4⟩
      apply h
      rw [Sym2.eq_swap]
      congr 1 <;> simp [LatticeModels.Site.eq_iff_two, h1, h2, h3, h4]
  simp [key.1, key.2]

/-- Across the vertical edge `{u + e₀, u + e₀ + e₁}`: the winding numbers of a lattice walk at `u`
and at `u + e₀` differ by the signed number of traversals of that edge. [folklore] -/
theorem walkWinding_sub_walkWinding_right (p : (LatticeModels.zdGraph 2).Walk a b) (u :
  LatticeModels.Site 2) :
    walkWinding p u - walkWinding p (u + Pi.single 0 1) =
      (p.darts.map fun d => vCross u d.fst d.snd).sum := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkWinding_cons, Walk.darts_cons, List.map_cons, List.sum_cons, ← ih,
      ← stepWinding_sub_stepWinding_right (stepKind_of_adj h)]
    ring

/-- Across the horizontal edge `{u + e₁, u + e₀ + e₁}`: the winding numbers of a lattice walk from
`a` to `b` at `u` and at `u + e₁` differ by the signed number of traversals of that edge and by
the boundary term `[a ∈ rayAbove u] - [b ∈ rayAbove u]` (flow conservation through the half-line
`rayAbove u`). [folklore] -/
theorem walkWinding_sub_walkWinding_up (p : (LatticeModels.zdGraph 2).Walk a b) (u :
  LatticeModels.Site 2) :
    walkWinding p u - walkWinding p (u + Pi.single 1 1) =
      -((if a ∈ rayAbove u then 1 else 0) - (if b ∈ rayAbove u then 1 else 0)) -
        (p.darts.map fun d => hCross u d.fst d.snd).sum := by
  rw [← sum_flowOut (rayAbove u) p]
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkWinding_cons, Walk.darts_cons, List.map_cons, List.sum_cons]
    have := stepWinding_sub_stepWinding_up (u := u) (stepKind_of_adj h)
    linarith

/-- If a lattice walk does not use the vertical edge `{u + e₀, u + e₀ + e₁}`, its winding numbers
at `u` and `u + e₀` agree. [folklore] -/
theorem walkWinding_eq_walkWinding_right {p : (LatticeModels.zdGraph 2).Walk a b} {u :
  LatticeModels.Site 2}
    (h : s(u + Pi.single 0 1, u + Pi.single 0 1 + Pi.single 1 1) ∉ p.edges) :
    walkWinding p u = walkWinding p (u + Pi.single 0 1) := by
  have hsum : (p.darts.map fun d => vCross u d.fst d.snd).sum = 0 := by
    refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    refine vCross_eq_zero_of_ne fun heq => h ?_
    rw [← heq]
    exact List.mem_map.2 ⟨d, hd, rfl⟩
  have := walkWinding_sub_walkWinding_right p u
  rw [hsum] at this
  linarith

/-- If a lattice walk from `a` to `b` does not use the horizontal edge `{u + e₁, u + e₀ + e₁}` and
its endpoints are off the half-line `rayAbove u`, its winding numbers at `u` and `u + e₁`
agree. [folklore] -/
theorem walkWinding_eq_walkWinding_up {p : (LatticeModels.zdGraph 2).Walk a b} {u :
  LatticeModels.Site 2}
    (h : s(u + Pi.single 1 1, u + Pi.single 1 1 + Pi.single 0 1) ∉ p.edges)
    (ha : a ∉ rayAbove u) (hb : b ∉ rayAbove u) :
    walkWinding p u = walkWinding p (u + Pi.single 1 1) := by
  have hsum : (p.darts.map fun d => hCross u d.fst d.snd).sum = 0 := by
    refine List.sum_eq_zero fun t ht => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    refine hCross_eq_zero_of_ne fun heq => h ?_
    rw [← heq]
    exact List.mem_map.2 ⟨d, hd, rfl⟩
  have := walkWinding_sub_walkWinding_up p u
  rw [hsum, ite_eq_right ha, ite_eq_right hb] at this
  linarith

/-- The winding number of a lattice walk is constant along lattice steps avoiding the walk (when
the endpoints of the walk are off the relevant half-lines). [folklore] -/
theorem walkWinding_eq_of_stepKind {p : (LatticeModels.zdGraph 2).Walk a b} {v v' :
  LatticeModels.Site 2} (hvv' : StepKind v v')
    (hv : v ∉ p.support) (hv' : v' ∉ p.support)
    (hav : a ∉ rayAbove v) (hbv : b ∉ rayAbove v) (hav' : a ∉ rayAbove v') (hbv' : b ∉
      rayAbove v') :
    walkWinding p v = walkWinding p v' := by
  have notEdge : ∀ {x y : LatticeModels.Site 2}, x ∉ p.support → s(x, y) ∉ p.edges :=
    fun hx he => hx (Walk.fst_mem_support_of_mem_edges p he)
  rcases hvv' with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h0⟩
  · have hv'eq : v' = v + Pi.single 0 1 := by
      simp [LatticeModels.Site.eq_iff_two, h0, h1]
    rw [hv'eq]
    exact walkWinding_eq_walkWinding_right (notEdge (by rwa [← hv'eq]))
  · have hveq : v = v' + Pi.single 0 1 := by
      simp [LatticeModels.Site.eq_iff_two, h0, h1]
    rw [hveq]
    exact (walkWinding_eq_walkWinding_right (notEdge (by rwa [← hveq]))).symm
  · have hv'eq : v' = v + Pi.single 1 1 := by
      simp [LatticeModels.Site.eq_iff_two, h0, h1]
    rw [hv'eq]
    exact walkWinding_eq_walkWinding_up (notEdge (by rwa [← hv'eq])) hav hbv
  · have hveq : v = v' + Pi.single 1 1 := by
      simp [LatticeModels.Site.eq_iff_two, h0, h1]
    rw [hveq]
    exact (walkWinding_eq_walkWinding_up (notEdge (by rwa [← hveq])) hav' hbv').symm

/-- **Constancy along avoiding walks.** If a lattice walk `q` avoids the vertices of the lattice
walk `p` (and the endpoints of `p` are off the half-lines `rayAbove z`, `z ∈ q`), then `p` winds
equally around the two ends of `q`. (Kesten 1982, §2.2, discrete Jordan curve arguments.)
[folklore] -/
theorem walkWinding_eq_of_walk (p : (LatticeModels.zdGraph 2).Walk a b) {c d :
  LatticeModels.Site 2} (q : (LatticeModels.zdGraph 2).Walk c d)
    (hq : ∀ z ∈ q.support, z ∉ p.support)
    (ha : ∀ z ∈ q.support, a ∉ rayAbove z) (hb : ∀ z ∈ q.support, b ∉ rayAbove z) :
    walkWinding p c = walkWinding p d := by
  induction q with
  | nil => rfl
  | cons h q ih =>
    rename_i x y z
    have hx : x ∈ (Walk.cons h q).support := by simp
    have hy : y ∈ (Walk.cons h q).support := by simp
    have htail : ∀ w ∈ q.support, w ∈ (Walk.cons h q).support := fun w hw => by simp [hw]
    rw [walkWinding_eq_of_stepKind (stepKind_of_adj h) (hq x hx) (hq y hy) (ha x hx) (hb x hx)
      (ha y hy) (hb y hy)]
    exact ih (fun w hw => hq w (htail w hw)) (fun w hw => ha w (htail w hw))
      (fun w hw => hb w (htail w hw))

end Lattice

end

end AhlbergHoffman.Strict.Percolation
