/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.Real

/-! The compact-convergence uniformity makes real-valued continuous maps into a Polish space
on locally compact, second-countable Hausdorff domains. -/

public section

open Filter
open scoped Topology Uniformity

namespace KPZDirectedLandscape.FieldProbability

/-- The compact-open space of real-valued paths on a locally compact second-countable
Hausdorff domain is Polish. -/
theorem polishSpace_continuousMap_real (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : PolishSpace C(X, ℝ) := by
  -- Combine the real entourages with a compact exhaustion of the domain.
  obtain ⟨_, hV⟩ := exists_antitone_basis (𝓤 ℝ)
  have hbasis := (CompactExhaustion.choice X).hasAntitoneBasis_compactConvergenceUniformity hV
  let : (𝓤 C(X, ℝ)).IsCountablyGenerated := hbasis.isCountablyGenerated
  -- Local compactness gives compact coherence, so compact convergence is complete.
  let : CompleteSpace C(X, ℝ) := ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace
  exact
    { toSecondCountableTopology := inferInstance
      toIsCompletelyMetrizableSpace :=
        TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable }

end KPZDirectedLandscape.FieldProbability
