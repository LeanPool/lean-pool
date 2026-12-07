/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126LocalCoefficientContinuation
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Full-matrix specialization of local coefficient continuation

Multiplication acts on the full matrix space. There is no assertion that a
compression of the representation is itself multiplicative, and there are no
projection or support assumptions on the two fixed matrices.
-/

@[expose] public section

open Filter Topology

namespace C126

/-- If a coefficient of a full finite-dimensional matrix representation vanishes
near the identity, it vanishes on the identity component. The hypotheses do not
require continuity of `U`, or projection/support conditions on `Pa` and `Pb`. -/
theorem matrix_block_eq_zero_on_identityComponent
    {K G C : Type*} [Field K] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Fintype C] [DecidableEq C]
    (U : G → Matrix C C K) (h1 : U 1 = 1)
    (hmul : ∀ g h, U (g * h) = U g * U h)
    (Pa Pb : Matrix C C K)
    (hlocal : ∀ᶠ g in 𝓝 (1 : G), Pa * U g * Pb = 0) :
    ∀ g ∈ connectedComponent (1 : G), Pa * U g * Pb = 0 := by
  let Urep : G →* Module.End K (Matrix C C K) :=
    { toFun := fun g => LinearMap.mulLeft K (U g)
      map_one' := by
        apply LinearMap.ext
        intro X
        simp only [h1, LinearMap.mulLeft_apply, Matrix.one_mul,
          one_apply_eq_self]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro X
        change U (g * h) * X = U g * (U h * X)
        rw [hmul, Matrix.mul_assoc] }
  have hz : ∀ᶠ g in 𝓝 (1 : G),
      (LinearMap.mulLeft K Pa) (Urep g Pb) = 0 := by
    filter_upwards [hlocal] with g hg
    change Pa * (U g * Pb) = 0
    simpa only [Matrix.mul_assoc] using hg
  have hcontinued := coefficient_eq_zero_on_identityComponent
    Urep Pb (LinearMap.mulLeft K Pa) hz
  intro g hg
  have hzero := hcontinued g hg
  change Pa * (U g * Pb) = 0 at hzero
  simpa only [Matrix.mul_assoc] using hzero


end C126
