/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.AdmissibleFamily
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Tiled orders (Proposition 11.6)

aec.tex 4388 (Proposition 11.6): "Choose a fixed initial order carrying the whole enumeration of
M_0. For each active label t, choose a tile T_t, preceded by a buffer B_t, and concatenate these
finitely many pairs after the initial order, in any fixed order. Every tile and buffer is a dense
linear order without endpoints of size µ. In vertex s retain the initial order, all buffers, and
just the tiles with labels t ⊆ s."

- `SlotLabel σ`: the active labels, ordered by the fixed concatenation order `σ` ("in any fixed
  order").
- `TiledOrders J₀ σ`: a tile `T_t` and a buffer `B_t` for every active label `t`.
- `TiledOrders.Pos`: the concatenated order `J₀ + Σ_t (B_t + T_t)` (lexicographic).
- `TiledOrders.Vertex s`: the suborder `I_s` retained in vertex `s` (initial order, all buffers,
  the tiles with labels `t ⊆ s`), for every set of axes `s` (active or not).
- `TiledOrders.IsAt μ`: every tile and buffer is a dense linear order without endpoints of size µ.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- The active labels of `L`. -/
abbrev ActiveLabel {n : ℕ} (L : Set (Finset (Fin n))) : Type := {t : Finset (Fin n) // t ∈ L}

/-- The active labels ordered by a fixed concatenation order `σ` (aec.tex 4388 "concatenate these
finitely many pairs after the initial order, in any fixed order"). -/
def SlotLabel {n : ℕ} {L : Set (Finset (Fin n))} (_σ : ActiveLabel L ↪ ℕ) : Type := ActiveLabel L

instance {n : ℕ} {L : Set (Finset (Fin n))} (σ : ActiveLabel L ↪ ℕ) : LinearOrder (SlotLabel σ) :=
  LinearOrder.lift' (fun i : SlotLabel σ => σ i) σ.injective

/-- **Tiled orders** (Proposition 11.6, aec.tex 4388): over a fixed initial order `J₀`, a tile
`T_t` preceded by a buffer `B_t` for each active label `t`, concatenated in the fixed order `σ`. -/
structure TiledOrders (J₀ : Type u) {n : ℕ} {L : Set (Finset (Fin n))} (σ : ActiveLabel L ↪ ℕ)
    where
  /-- The order used for a tile at each slot label. -/
  tile : SlotLabel σ → Type u
  /-- The order used for the buffer at each slot label. -/
  buffer : SlotLabel σ → Type u
  /-- The linear order structure of each tile. -/
  tileOrder : ∀ i, LinearOrder (tile i)
  /-- The linear order structure of each buffer. -/
  bufferOrder : ∀ i, LinearOrder (buffer i)

namespace TiledOrders

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}

instance (d : TiledOrders J₀ σ) (i : SlotLabel σ) : LinearOrder (d.tile i) := d.tileOrder i
instance (d : TiledOrders J₀ σ) (i : SlotLabel σ) : LinearOrder (d.buffer i) := d.bufferOrder i

/-- The concatenated order `J₀ + Σ_t (B_t + T_t)`: each buffer precedes its tile, the pairs
follow the initial order in the fixed order `σ` (aec.tex 4388). -/
def Pos (d : TiledOrders J₀ σ) : Type u :=
  J₀ ⊕ₗ (Σₗ i : SlotLabel σ, (d.buffer i ⊕ₗ d.tile i))

instance (d : TiledOrders J₀ σ) : LinearOrder d.Pos := by unfold Pos; infer_instance

/-- A position of the initial order. -/
def Pos.init {d : TiledOrders J₀ σ} (j : J₀) : d.Pos := toLex (Sum.inl j)

/-- A position of the buffer `B_t`. -/
def Pos.buf {d : TiledOrders J₀ σ} (i : SlotLabel σ) (b : d.buffer i) : d.Pos :=
  toLex (Sum.inr (toLex ⟨i, toLex (Sum.inl b)⟩))

/-- A position of the tile `T_t`. -/
def Pos.til {d : TiledOrders J₀ σ} (i : SlotLabel σ) (x : d.tile i) : d.Pos :=
  toLex (Sum.inr (toLex ⟨i, toLex (Sum.inr x)⟩))

/-- The label of the tile containing a position (`none` for initial and buffer positions). -/
def tileOf (d : TiledOrders J₀ σ) (p : d.Pos) : Option (SlotLabel σ) :=
  Sum.elim (fun _ => none)
    (fun q : (Σₗ i : SlotLabel σ, (d.buffer i ⊕ₗ d.tile i)) =>
      Sum.elim (fun _ => none) (fun _ => some (ofLex q).1) (ofLex (ofLex q).2)) (ofLex p)

/-- The positions retained in vertex `s` (aec.tex 4388 "In vertex s retain the initial order, all
buffers, and just the tiles with labels t ⊆ s"). -/
def Retained (d : TiledOrders J₀ σ) (s : Finset (Fin n)) (p : d.Pos) : Prop :=
  ∀ i, d.tileOf p = some i → i.val ⊆ s

omit [LinearOrder J₀] in
theorem Retained.mono {d : TiledOrders J₀ σ} {s t : Finset (Fin n)} (h : s ⊆ t) {p : d.Pos}
    (hp : d.Retained s p) : d.Retained t p := fun i hi => (hp i hi).trans h

/-- The suborder `I_s` retained in vertex `s`. -/
def Vertex (d : TiledOrders J₀ σ) (s : Finset (Fin n)) : Type u := {p : d.Pos // d.Retained s p}

instance (d : TiledOrders J₀ σ) (s : Finset (Fin n)) : LinearOrder (d.Vertex s) := by
  unfold Vertex; infer_instance

instance (d : TiledOrders J₀ σ) [Nonempty J₀] (s : Finset (Fin n)) : Nonempty (d.Vertex s) :=
  ⟨⟨Pos.init (Classical.arbitrary J₀), fun i hi => by simp [tileOf, Pos.init] at hi⟩⟩

/-- The inclusion `I_s ⊆ I_t` for `s ⊆ t`. -/
def incl (d : TiledOrders J₀ σ) {s t : Finset (Fin n)} (h : s ⊆ t) : d.Vertex s ↪o d.Vertex t where
  toFun p := ⟨p.val, p.property.mono h⟩
  inj' p q hpq := Subtype.ext (by simpa using congrArg Subtype.val hpq)
  map_rel_iff' := Iff.rfl

/-- The initial order inside `I_s` (it is retained in every vertex). -/
def initIncl (d : TiledOrders J₀ σ) (s : Finset (Fin n)) : J₀ ↪o d.Vertex s where
  toFun j := ⟨Pos.init j, fun i hi => by simp [tileOf, Pos.init] at hi⟩
  inj' j k hjk := by
    have := congrArg (fun p : d.Vertex s => ofLex p.val) hjk
    simpa [Pos.init] using this
  map_rel_iff' := by
    intro j k
    change (toLex (Sum.inl j) : d.Pos) ≤ toLex (Sum.inl k) ↔ j ≤ k
    exact Sum.Lex.inl_le_inl_iff

/-- Every tile and buffer is a dense linear order without endpoints of size `μ`
(aec.tex 4388). -/
def IsAt (d : TiledOrders J₀ σ) (μ : Cardinal.{u}) : Prop :=
  (∀ i, DenselyOrdered (d.tile i) ∧ NoMinOrder (d.tile i) ∧ NoMaxOrder (d.tile i) ∧
    #(d.tile i) = μ) ∧
  ∀ i, DenselyOrdered (d.buffer i) ∧ NoMinOrder (d.buffer i) ∧ NoMaxOrder (d.buffer i) ∧
    #(d.buffer i) = μ

end TiledOrders

end
end AEC
