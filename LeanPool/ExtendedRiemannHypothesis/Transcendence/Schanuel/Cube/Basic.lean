/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Basic
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.PeriodRelations.Score.Sectors

/-! # Devices and squares for tensor cubes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor
open TensorPrice
open Filter Topology
open scoped BigOperators

variable {K S : Type} [Field K]

open scoped Classical in
/--
Coarse data for amplification. Boundary sites mapped to the plane,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure Outline (H : Price K Plane) where
  /-- Boundary index type of the outline. -/
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  /-- Planar position of each boundary index in the reference price. -/
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  /-- Neighborhood of admissible boundary prices. -/
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  /-- Reference cost of the scaffold. -/
  β : ℝ
  nonneg : 0 ≤ β
  /-- Constant in the scaffold budget bound. -/
  C : ℕ

attribute [instance] Outline.fintype Outline.nonempty

open scoped Classical in
/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a scaffold tensor.
-/
structure Device (K S B : Type) [Field K] where
  /-- Scale or number of cells in the device. -/
  N : ℕ
  /-- Multiplicity of the tiling of the device. -/
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  /-- Index type of the individual tiles in the device. -/
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  /-- Hidden index type complementing the boundary. -/
  X : Type
  [hidden : Fintype X]
  /-- Map the sites of a tile test to the hidden indices of the device. -/
  tile : Tile → S → X
  /-- Raw tensor imposing the device's scaffold. -/
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1

attribute [instance] Device.tiles Device.hidden

open scoped Classical in
/-- Place an object into the selected tile's hidden sites. -/
def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)

open scoped Classical in
/--
Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U.
-/
structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0

open scoped Classical in
/--
Square-style amplification ability for a price on the plane.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d

open scoped Classical in
/-- Existence of a square price and an associated tight conic profile over each embedded number
field. -/
def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj

end OAI.NumberTheory.Transcendence.Schanuel.Cube
