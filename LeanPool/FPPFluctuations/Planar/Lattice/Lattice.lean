/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Circular.ZMod
public import Mathlib.Order.SuccPred.Int

/-!
# The square lattice `ℤ²`

The nearest-neighbour graph on `ℤ × ℤ`, with coordinate adjacency, the counterclockwise order
of the four unit directions, and a first-entry lemma for walks.

Ported from nitromannitol/FPP-Geodesics@9e730be: AhlbergHoffman/Infra/Planar/Lattice.lean
-/

@[expose] public section

namespace FPPFluctuations.Planar

/-- The nearest-neighbour graph of `ℤ²`, as the box product of two copies of the Hasse
graph of `ℤ`. -/
def squareLattice : SimpleGraph (ℤ × ℤ) := SimpleGraph.hasse ℤ □ SimpleGraph.hasse ℤ

/-- Adjacency in coordinates: one coordinate agrees and the other differs by one. -/
theorem squareLattice_adj_iff {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔
      (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
        (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := by
  simp only [squareLattice, SimpleGraph.boxProd_adj, SimpleGraph.hasse_adj,
    Order.covBy_iff_add_one_eq]
  omega

theorem squareLattice_adj {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔ |x.1 - y.1| + |x.2 - y.2| = 1 := by
  rw [squareLattice_adj_iff]
  rcases le_total 0 (x.1 - y.1) with h1 | h1 <;>
    [rw [abs_of_nonneg h1]; rw [abs_of_nonpos h1]] <;>
    rcases le_total 0 (x.2 - y.2) with h2 | h2 <;>
    [rw [abs_of_nonneg h2]; rw [abs_of_nonpos h2]; rw [abs_of_nonneg h2];
      rw [abs_of_nonpos h2]] <;> omega

/-! ### Directions -/

/-- Index of a unit vector in counterclockwise order: east `0`, north `1`, west `2`, south `3`.
Every other vector also gets `3`; the theorems only evaluate `dirIndex` at differences of
adjacent vertices (adjacency hypotheses in `squareLattice`). -/
def dirIndex (d : ℤ × ℤ) : Fin 4 :=
  if d = (1, 0) then 0 else if d = (0, 1) then 1 else if d = (-1, 0) then 2 else 3

/-- The unit vector with a given counterclockwise index. -/
def unitVec : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- For unit vectors: turning counterclockwise from `a`, one meets `b` strictly before `c`. -/
def CcwSBtw (a b c : ℤ × ℤ) : Prop := sbtw (dirIndex a) (dirIndex b) (dirIndex c)

instance instDecidableFinFourStrictBetween (a b c : Fin 4) : Decidable (sbtw a b c) :=
  decidable_of_iff _ (Fin.sbtw_iff (a := a) (b := b) (c := c)).symm

instance (a b c : ℤ × ℤ) : Decidable (CcwSBtw a b c) :=
  inferInstanceAs (Decidable (sbtw (dirIndex a) (dirIndex b) (dirIndex c)))

theorem dirIndex_unitVec (i : Fin 4) : dirIndex (unitVec i) = i := by
  fin_cases i <;> rfl

theorem unitVec_dirIndex_sub {x y : ℤ × ℤ} (h : squareLattice.Adj x y) :
    unitVec (dirIndex (y - x)) = y - x := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [squareLattice_adj_iff] at h
  simp only at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [dirIndex, unitVec, Prod.ext_iff]

theorem adj_iff_exists_unitVec {x y : ℤ × ℤ} :
    squareLattice.Adj x y ↔ ∃ i : Fin 4, y = x + unitVec i := by
  constructor
  · intro h
    exact ⟨dirIndex (y - x), by rw [unitVec_dirIndex_sub h]; exact (add_sub_cancel x y).symm⟩
  · rintro ⟨i, rfl⟩
    rw [squareLattice_adj_iff]
    fin_cases i <;> simp [unitVec] <;> omega

theorem eq_of_dirIndex_sub_eq {x y y' : ℤ × ℤ} (h : squareLattice.Adj x y)
    (h' : squareLattice.Adj x y') (he : dirIndex (y - x) = dirIndex (y' - x)) : y = y' := by
  have h1 := unitVec_dirIndex_sub h
  have h2 := unitVec_dirIndex_sub h'
  rw [he] at h1
  have : y - x = y' - x := h1.symm.trans h2
  simpa using this

/-! ### Connectivity -/

theorem squareLattice_connected : squareLattice.Connected := by
  rw [squareLattice, SimpleGraph.connected_boxProd]
  exact ⟨⟨SimpleGraph.preconnected_hasse_of_succOrder ℤ⟩,
    ⟨SimpleGraph.preconnected_hasse_of_succOrder ℤ⟩⟩

/-- A walk from outside a set to inside it has a last vertex outside before its first vertex
inside: a vertex `y ∉ S`, reached from the start by a walk avoiding `S`, adjacent to some
`b ∈ S`. -/
theorem exists_adj_mem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {z x : V}
    (p : G.Walk z x) (hz : z ∉ S) (hx : x ∈ S) :
    ∃ y b, y ∉ S ∧ b ∈ S ∧ G.Adj y b ∧ ∃ q : G.Walk z y, ∀ v ∈ q.support, v ∉ S := by
  induction p with
  | nil => exact absurd hx hz
  | @cons a b c h p ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, b, hz, hb, h, SimpleGraph.Walk.nil, by simpa using hz⟩
    · obtain ⟨y, b', hy, hb', hyb, q, hq⟩ := ih hb hx
      refine ⟨y, b', hy, hb', hyb, SimpleGraph.Walk.cons h q, ?_⟩
      intro v hv
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hz
      · exact hq v hv

end FPPFluctuations.Planar
