/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace

/-!
# Smooth density in the zero-trace space

Every element of `W^{1,p}_0(D)`, `D` open, is a norm limit of graph classes of smooth tests
compactly supported in `D` (`PLaplace.Capacity.exists_smooth_approx_zero`). This is the
theorem `PLaplace.exists_tendsto_smoothTest`, stated with the extra hypothesis `1 < p`,
which is not used.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Capacity

/-- Every element of `W^{1,p}_0(D)`, `D` open, is a norm limit of graph classes of smooth tests
compactly supported in `D`. -/
theorem exists_smooth_approx_zero {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (D : TopologicalSpace.Opens (Fin n → ℝ)) (w : zeroTraceSubspace D p) :
    ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → zeroTraceSubspace D p),
      (∀ j, ContDiff ℝ ∞ (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ (D : Set (Fin n → ℝ)) ∧
        (z j : SobolevSpace D p).value =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ j ∧
        (fun x => WithLp.ofLp ((z j : SobolevSpace D p).grad x))
          =ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
            (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
      Tendsto z atTop (𝓝 w) := by
  -- `PLaplace.exists_tendsto_smoothTest` holds for every `1 ≤ p`.
  exact (fun _ => PLaplace.exists_tendsto_smoothTest D p w) hp

end PLaplace.Capacity

end
