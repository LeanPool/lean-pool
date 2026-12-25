/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module
public import LeanPool.C19FieldSectors.Stage2.PointSource

/-! ### Reusable weak-source response interface

The static source calculation differentiates the native two-layer energy and
the clock dent independently.  This structure packages those exact readouts
for downstream metric and motion work without identifying either coefficient
with an SI mass or an externally imposed force.
-/

@[expose] public section
namespace LeanEinstein.Stage2

noncomputable section
open BigOperators Filter Topology Stage1Native Stage1Native.SharedAction V37WeakSourceBalance

/-- Coefficient exposed by the measured weak-source response package. -/
def measuredSourceCoefficient : ℝ := 12 * D / χref

/-- Exact energy and clock derivative data for a finite weak-source readout. -/
structure MeasuredWeakSourceResponse (n : ℕ) where
  energyDerivative : ∀ i,
    HasDerivAt (fun s => nativeEnergy (history s n) (history s (n + 1)) i)
      (if i = 0 then measuredSourceCoefficient else 0) 0
  clockDerivative : ∀ i,
    HasDerivAt (fun s => relativeDent s n i) (c19SliceKernel i / χref) 0
  inverseDistanceLimit :
    Tendsto (fun i => latticeRadius i * deriv (fun s => relativeDent s n i) 0)
      cofinite (𝓝 (measuredSourceCoefficient / (4 * Real.pi * (12 * D))))

theorem measuredWeakSourceResponse (n : ℕ) : MeasuredWeakSourceResponse n := by
  obtain ⟨energy, clock, limit⟩ := measured_point_response n
  refine ⟨?_, clock, ?_⟩
  · intro i
    simpa [measuredSourceCoefficient] using energy i
  · simpa [measuredSourceCoefficient] using limit

end
end LeanEinstein.Stage2



