/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollarIdentities
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinEquation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarEquations
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrdinaryEquation
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarStandardCoframeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.Gauss
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
import LeanPool.ExoticFourSphere.Yamabe.Monopole.Background
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic

/-! Cigar equation compatibility. -/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances

open Boundary.Collar

theorem equation_alpha (p : Slope) :
    (equation p).rotationConnection = Solder.leviCivita (1 : Bundle DiskBundle SO4) (coframe p)
      := by
  exact (curvature_identities.lc p).symm

theorem equation_ordinary (p : Slope) :
    equation p = Equation.ordinary 1 (coframe p) := by
  exact Equation.ext rfl (equation_alpha p) rfl

theorem fderiv_rx_equation (p : Slope) (x : DiskBundle) :
    fderiv ℝ ((equation p).prescription x) 0 = 0 := by
  rw [equation_rx, (Spinor.hasFDerivAt_moment _).fderiv, map_zero, smul_zero]

theorem good_equation (p : Slope) : (equation p).RegularBackground 1 := by
  rw [equation_ordinary]
  exact Equation.good_ordinary Bundle.regular_one (coframe_identities.good p)

theorem standard_on_collar (p : Slope) : StandardEquation (tube p) (framedTangentBundle p)
    (equation p) := by
  refine StandardCoframe.standardOnCollar ?_ (tube_identities.good p) (ok_P p) (good_equation p) ?_
  · intro z hz
    exact coframe_identities.pull_tube hz
  · change Equation.AgreesOn (equation p) (Equation.ordinary 1 (coframe p)) _
    rw [equation_ordinary]
    exact Equation.AgreesOn.refl ..

theorem rot_B (p : Slope) (t : TorusAngles) :
    (framedSpinBundle p t).rotationBundle = framedTangentBundle p := by
  exact push_B_rot p t

theorem collar_compatible {p : Slope} {t : TorusAngles} (h : DiagonalTorus.gauge t.diag ^ p.nat
  = GaugeGroup.z) :
    CollarCompatible (tube p) (framedSpinBundle p t) (equation p) := by
  refine ⟨tube_identities.good p, ok_B h, ?_, ?_⟩
  · rw [← FramedBundle.bundle_rotationBundle, rot_B]
    exact good_equation p
  · rw [rot_B]
    exact standard_on_collar p

end Yamabe.TorusCap.DiskBundle

end
end
end ExoticFourSphere
