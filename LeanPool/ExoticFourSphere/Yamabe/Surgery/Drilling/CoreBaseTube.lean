/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Localization.HybridGeometry
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Gluing
import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometryPullback
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Differential

/-! Compatibility of the left seam tube. -/

namespace ExoticFourSphere

open Yamabe.Manifolds
open scoped Yamabe.NormedInstances

open Yamabe.Localization
namespace Yamabe.Surgery.Drilling.CoreGeometry

venues A EA
venues B EB
venues X EX
venues Y EY
include EB

omit [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [Model B EB]
    [MeasurableSpace B] [T2Space B] [SecondCountableTopology B] [LocallyCompactSpace B]
    [BorelSpace B] [Unparameterized B] [RegularModel B ⊤] EB [FiniteDimensional ℝ EA]
      [MeasurableSpace A] [T2Space A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [BorelSpace A] [Unparameterized A]
    [FiniteDimensional ℝ EX] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ EY]
      [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y]
      [Unparameterized Y] in
public theorem matchesTube_left
    {g : Glue A B X Y}
    {bA : HybridGeometry A} {bX : HybridGeometry X} {bY : HybridGeometry (ℝ × Y)}
    (good : g.Regular)
    (ht : ∀ x ∈ g.tube.domain, bY.MatchesAt bX g.tube.embedding x)
    (hl : bA.Matches bX g.left) :
    ∀ x ∈ g.leftTube.domain,
      bY.MatchesUnderLinearMap bA x (g.leftTube x) (diffWithin g.leftTube.embedding
        g.leftTube.domain x) := by
  intro x hx
  apply (HybridGeometry.MatchesUnderLinearMap.cancel_right (hl (g.leftTube x))).mpr
  rw [good.diff_left_tube hx, g.left_emb hx]
  exact ht x (g.leftTube_dom.mp hx).1

end Yamabe.Surgery.Drilling.CoreGeometry

end ExoticFourSphere
