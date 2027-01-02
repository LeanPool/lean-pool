/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.Cube.Basic

/-! # Specification of the cube challenge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E]

open TensorPrice
open Topology
open scoped BigOperators

variable {K S : Type} [Field K]

open scoped Classical in
/--
Coarse data for amplification. Boundary sites mapped to the flat,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure Outline (H : Price K E) where
  /-- The finite nonempty index type of the outline. -/
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  /-- The family of points of `E` indexed by `B`. -/
  b : B → E
  unit : ∃ i j, dist (b i) (b j) = 1
  /-- A neighbourhood of the pullback of `H` along `b`. -/
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  /-- The nonnegative real parameter `β` of the outline. -/
  β : ℝ
  nonneg : 0 ≤ β
  /-- The natural number `C`, a budget for the scaffold size. -/
  C : ℕ

open scoped Classical in
attribute [instance] Outline.fintype Outline.nonempty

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
structure Good {H : Price K E} (w : Outline H) (s : S → E) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N : ℝ) * d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C : ℝ) * d.J * p.width f ∧
        ∀ i W, q (d.place i W) = 0

open scoped Classical in
/--
Square-style amplification ability for a price on the flat.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def Square (H : Price K E) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → E)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
