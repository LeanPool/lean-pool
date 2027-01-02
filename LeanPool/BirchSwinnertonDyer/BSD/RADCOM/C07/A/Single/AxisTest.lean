/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Single.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Rank.FMeet

/-!
# Two-axis directness test

The horizontal analogue of the directness test. Fixed widths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

variable {Λ L : Type*}

/-- Admissible depths for a two-axis directness test: nonnegative, `d < a`, with per-label and total
bounds. -/
structure AxisPack (a c d : ℝ) (s : Finset Λ) (y z : Λ → ℝ) : Prop where
  d_nonneg : 0 ≤ d
  d_lt : d < a
  y_nonneg : ∀ g ∈ s, 0 ≤ y g
  z_nonneg : ∀ g ∈ s, 0 ≤ z g
  small : ∀ g ∈ s, y g + z g ≤ harm (a-d) c
  total : ∑ g ∈ s, y g ≤ (a-d) + c

variable [Lattice L]

/-- The `fmeet` of `Y g d` over `s` with the joins `Y i (y i) ⊔ Z i (z i)`. -/
def axisTest (Y Z : Λ → ℝ → L) (g : Λ) (d : ℝ)
    (s : Finset Λ) (y z : Λ → ℝ) : L :=
  fmeet (Y g d) s (fun i => Y i (y i) ⊔ Z i (z i))

/-- The codimension of every admissible axis test equals the total rank times `d / a + ∑ (y i / a) *
(z i / c)`. -/
def AxisDirect (lo hi : L) (r : L → ℝ) (a c : ℝ) (Y Z : Λ → ℝ → L) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃s : Finset Λ⦄ ⦃y z : Λ → ℝ⦄, AxisPack a c d s y z →
    ∀ ⦃g : Λ⦄, g ∉ s →
      r hi - r (axisTest Y Z g d s y z) =
        (r hi - r lo) * (d / a + ∑ i ∈ s, y i / a * (z i / c))

end OAI.NumberTheory.BSD.RADCOM.Cones.Single
