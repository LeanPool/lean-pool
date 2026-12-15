/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.GlueCornerData
import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.GlueCutData
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities

/-!
# Drilling: Glue Corner
-/

namespace ExoticFourSphere


namespace Yamabe.Surgery.Drilling

open Yamabe.Surgery.Drilling.CornerGluing

open Manifolds TorusCap

public theorem CornerChart.cornerSurgery_good
    {X : Type} [TopologicalSpace X] [Space X]
    {r : ℝ} {c : AmbientCapPoint → X} (ht : CornerChart r c) :
    (cornerSurgery r c).SurgeryConditions :=
  corner_good (fun p _ hv => ⟨_, tube_identities.invLA_cyl p hv⟩) ht

end Yamabe.Surgery.Drilling

end ExoticFourSphere
