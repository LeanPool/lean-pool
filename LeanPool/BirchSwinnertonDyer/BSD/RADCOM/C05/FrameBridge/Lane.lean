/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Perm.Charge

/-! # Weighted lanes and their moments -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Permutations and weights for the Gaussian Euler model. `centered`
selects the comparison model, not whether the raw lane means vanish. -/
structure LaneData (Λ : Type) (r : ℕ) where
  /-- The real weight of each lane. -/
  w : Λ → ℝ
  /-- The permutation of `Fin r` attached to each lane. -/
  π : Λ → Equiv.Perm (Fin r)
  /-- The flag selecting the centered comparison model. -/
  centered : Bool

namespace LaneData

variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)

local notation "Par" => (Fin r → ℝ) × (Fin r → ℝ)

/-- Weighted inner product. -/
def dot (x y : Λ → ℝ) : ℝ := ∑ i, d.w i * (x i * y i)

/-- Raw slopes. -/
def raw (z : Par) (i : Λ) : ℝ := PermCharge.slope (d.π i) z.1 z.2

/-- The `w`-weighted sum of `d.raw z`. -/
def mean (z : Par) : ℝ := ∑ i, d.w i * d.raw z i

/-- Comparison slopes. -/
def c (z : Par) (i : Λ) : ℝ :=
  if d.centered then d.raw z i - d.mean z else d.raw z i

/-- Half the sum of the `i`-th components of `d.c` at the two mixed pairs formed from `z` and `u`.
-/
def polar (z u : Par) (i : Λ) : ℝ :=
  (d.c (z.1, u.2) i + d.c (u.1, z.2) i) / 2

/-- Comparison Euler, with k = κ_i or 0. -/
def model (k : ℝ) (z u : Par) : ℝ :=
  d.dot (d.c z) (d.c u) - k * d.dot (d.polar z u) (d.polar z u)

/-- The sum of the fourth powers of all coordinates of the pair `z`. -/
def quart (z : Par) : ℝ := (∑ i, z.1 i ^ 4) + ∑ i, z.2 i ^ 4

/-- The pairing of `d.raw z` with itself. -/
def rawSq (z : Par) : ℝ := d.dot (d.raw z) (d.raw z)

/-- Scale for Euler error, bounded in expectation on Gaussian frames. -/
def errorScale (z u : Par) : ℝ :=
  (quart z + quart u) / r + d.rawSq (z.1, u.2) + d.rawSq (u.1, z.2)

/-- The formulas are used with probability weights. -/
structure Valid : Prop where
  pos : 0 < r
  nonneg (i) : 0 ≤ d.w i
  sum : ∑ i, d.w i = 1

end LaneData

end OAI.NumberTheory.BSD.RADCOM
