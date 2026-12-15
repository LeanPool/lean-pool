/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.TaperSmooth
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Orientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.Algebra

/-!
# Drilling: Taper Orientation
-/

namespace ExoticFourSphere


namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.Manifolds Yamabe.TorusCap
open scoped Yamabe.NormedInstances

open Yamabe.Fredholm

public theorem solder_orientation :
    ∀ (R t : ℝ) (w : ℂ × CoreTorus), Solder.orient (solder R t) w = DiskBundle.orientation := by
  intro R t w
  apply (LinearOrientation.cmap (solder R t w)).symm_apply_eq.mpr
  have h : 0 < (profile R t ‖w.1‖).det (DiskBundle.radius w) := by
    rw [← coordinate_identities.det_coframeMap]
    exact solder_det_pos ..
  exact (radial_identities.pos _ _ h).2.symm

end Yamabe.Surgery.Drilling.Taper

end ExoticFourSphere
