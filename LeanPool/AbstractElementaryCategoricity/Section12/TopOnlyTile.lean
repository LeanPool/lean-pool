/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledOrders
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Rationally tiled orders with a top-only tile

- result: Theorem 12.2 (Exact geometric boundary lifting), tiled presentations with a top-only tile
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:431-436
- step: definition: tiled orders whose tiles and buffers are H_i × ℚ with H_i a well-order of
  cardinality µ, and whose top-only tile has H_i of order type µ·µ.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems
  by tiled presentations. Choose each tile and buffer as $ H_{i} ×$ Q, where $ H_{i}$ is a
  well-order of cardinality µ. In the top-only tile choose $ H_{i}$ of order type µ . µ; its µ
  consecutive intervals of order type µ give pairwise disjoint convex substrips of cardinality µ.";
  4728 "J = J_0 + Σ_{i<m} (H_i × Q), with lexicographic order on each product."
- note: INTERPRETATION (Dec 15): the tiled orders are Proposition 11.6's `TiledOrders` (aec.tex
  4388); "H_i × Q" is the lexicographic product `Lex (H × ℚ)` (4728), realized by an order
  isomorphism; "order type µ·µ" is `Ordinal.type (· < ·) = µ.ord * µ.ord`; the top-only tile is the
  tile of the top label (an active label by hypothesis).
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

variable {J₀ : Type u} [LinearOrder J₀] {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}

/-- An order is **rationally tiled at `μ`**: it is `H × ℚ` (lexicographic) for a well-order `H` of
cardinality `μ` (aec.tex 4770). -/
def IsRationalTileAt (T : Type u) [LinearOrder T] (μ : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (_ : LinearOrder H) (_ : WellFoundedLT H), #H = μ ∧ Nonempty (T ≃o Lex (H × ℚ))

/-- Every tile and buffer is rationally tiled at `μ` (aec.tex 4770 "Choose each tile and buffer as
H_i × Q, where H_i is a well-order of cardinality µ"). -/
def TiledOrders.IsRationallyTiledAt (d : TiledOrders J₀ σ) (μ : Cardinal.{u}) : Prop :=
  ∀ i, IsRationalTileAt (d.tile i) μ ∧ IsRationalTileAt (d.buffer i) μ

/-- The slot of the top label. -/
def topSlot (σ : ActiveLabel L ↪ ℕ) (htop : (Finset.univ : Finset (Fin n)) ∈ L) : SlotLabel σ :=
  ⟨Finset.univ, htop⟩

/-- The **top-only tile** is `H × ℚ` with `H` of order type `μ·μ` (aec.tex 4770). -/
def TiledOrders.HasTopOnlyTile (d : TiledOrders J₀ σ) (htop : (Finset.univ : Finset (Fin n)) ∈ L)
    (μ : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (_ : LinearOrder H) (_ : WellFoundedLT H),
    Ordinal.type (α := H) (· < ·) = μ.ord * μ.ord ∧
      Nonempty (d.tile (topSlot σ htop) ≃o Lex (H × ℚ))

end
end AEC
