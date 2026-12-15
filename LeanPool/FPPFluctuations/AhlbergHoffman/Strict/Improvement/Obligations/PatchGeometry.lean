/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PatchGeometryAux

/-!
# Patch counts and displacements

Source: Part V, Sections 3.2 and 3.3. For a road geometry `g` and `K₀`, there are an integer `m ≥ 1`
(patches per period, `δ = 1/m`) and `q : ℕ+` such that for
every `n` divisible by `q` the patch displacements `z_A = (n/m) A`, `z_B = (n/m) B` are nonzero
lattice vectors and every
lattice point `v` with `|v|₁ ≤ K₀ |z_d|₁` (the `ℓ¹`-ball containing all vertices and inputs of the
first bounded-length
minimizer) lies, scaled by `1/n`, within `r = s/1000` in the frame norm of every nominal point `θ
z_d`, `θ ∈ [0, 1]`, of the
patch (Part V, Section 3.3: "`(K₀+1) K_lat δ max_d |d|₁ < r/2`"). Proof: `A`, `B` have rational
coordinates (`rational_basis`, `s ∈ ℚ`),
so `(n/m) A, (n/m) B ∈ ℤ²` when `q` is `m` times a common denominator and `q ∣ n`; `A, B ≠ 0` as the
frame is invertible;
`‖frame x‖ ≤ K_lat |x|₁` gives `‖frame ((1/n)(v - θ z_d))‖ ≤ K_lat (K₀ + 1) |A|₁ / m ≤ r` for `m`
large.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Choice of `m` and `q` so that the patches are lattice vectors and all patch data lie within the
tracking radius.
-/
theorem patch_geometry {μ : PlaneNorm} (f : FlatFace μ) (g : RoadGeometry f) (K₀ : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ q : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) →
      ∃ zA zB : ℤ × ℤ, zA ≠ 0 ∧ zB ≠ 0 ∧
        toPlane zA = ((n : ℝ) / m) • directionA g ∧ toPlane zB = ((n : ℝ) / m) • directionB g ∧
        (∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (zA.1.natAbs + zA.2.natAbs) →
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane zA))‖ ≤ (g.s : ℝ) / 1000) ∧
        (∀ v : ℤ × ℤ, v.1.natAbs + v.2.natAbs ≤ K₀ * (zB.1.natAbs + zB.2.natAbs) →
          ∀ θ ∈ Set.Icc (0 : ℝ) 1,
            ‖g.frame ((1 / (n : ℝ)) • (toPlane v - θ • toPlane zB))‖ ≤ (g.s : ℝ) / 1000) := by
  exact PatchGeometryAux.main g K₀

end AhlbergHoffman.Strict.Improvement
