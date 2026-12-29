/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Gauge
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Adj
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Patch.Wash

/-! # Coordinate charts for local liftings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {r : LRes p q}

/-- Local coordinates on a chamber, with an upper bound on the algebra
in terms of colors. -/
structure Chart (b : Gauge r) (c : Set (Lifting r)) where
  /-- The type indexing the local coordinate functions of the chart. -/
  Index : Type
  /-- The type of color labels used by the chart's tone. -/
  Labels : Type
  finiteIndex : Finite Index
  finiteLabels : Finite Labels
  dim : Nat.card Labels = r.h0 + (if q = p then 3 else 0)
  /-- The tone assigning a mass and colors to the coordinate variables. -/
  tone : Wash.Tone Index Labels
  clear : q ≠ p → tone.Clear
  /-- The `i`-th coordinate function on liftings. -/
  coord : Index → Lifting r → QL p
  small {V} (hv : V ∈ c) (i) : ‖coord i V‖ < 1
  generation {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c)
      {R : Subalgebra ℤ_[p] (ι → QL p)} :
    EntriesIn R (b.slice ∘ z) ↔ ∀ i, coord i ∘ z ∈ R
  ties {ι : Type} [Finite ι] {z : ι → Lifting r} (hz : ∀ i, z i ∈ c) :
    Wash.Ties p tone (fun i => coord i ∘ z)

attribute [instance] Chart.finiteIndex Chart.finiteLabels

lemma Chart.ink {b : Gauge r} {c} (ch : Chart b c) {V : Lifting r}
    (hv : V ∈ c) (hs : V.Solid) (i) : IsInk (ch.coord i V) :=
  isInk_iff_unit.mpr ((ch.generation (z := fun _ : Unit => V) (fun _ => hv)).mp
    (b.entries_slice (solid_iff_unit.mp hs)) i)

/-- Local chart specification at p itself (AtP task). -/
class AtP : Prop where
  chart {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5) (r : LRes p p) :
    ∃ b : Gauge r, Nonempty (Chart b Set.univ)

end OAI.NumberTheory.RankCircuits.XL.Gal
