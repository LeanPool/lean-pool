/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.CapReplacementDef
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometryPullback
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusOrientation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Orientation
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Identities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundleGeometry.Gauss

namespace OAI

/-! Standard cap/tube geometries. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances

open TorusCap

public theorem good_drumBase (p : Slope) : (drumBase p).Regular DiskBundle.orient :=
  HybridGeometry.good_ordinary _ (coframe_identities.metric p)

public theorem bound_drumBase (p : Slope) (B : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (drumBase p).Bound B C := by
  refine HybridGeometry.bound_ordinary B (coframe_identities.metric p) ?_
  intro x
  rw [curvature_identities.scalar]
  exact (neg_nonpos.mpr hC).trans (mul_nonneg (by norm_num) (coordinate_identities.gauss_nonneg ..))

public theorem regular_hexBase : hexBase.Regular (Orientation.real.prod threeTorusOrientation) :=
  HybridGeometry.good_ordinary _ Hexagonal.geometry.metric

public theorem bound_hexBase (B : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    hexBase.Bound B C := by
  refine HybridGeometry.bound_ordinary B Hexagonal.geometry.metric ?_
  intro x
  rw [Hexagonal.geometry.scalar]
  exact neg_nonpos.mpr hC

public theorem matches_tube_drumBase (p : Slope) (x : ℝ × Tor3)
    (hx : x ∈ (DiskBundle.tube p).domain) :
    hexBase.MatchesUnderLinearMap (drumBase p) x ((DiskBundle.tube p).embedding x)
      (diffWithin (DiskBundle.tube p).embedding (DiskBundle.tube p).domain x) :=
  ⟨(coframe_identities.metric_tube hx).symm, rfl,
    fun h => False.elim (lt_irrefl (0:ℝ) h)⟩

end Yamabe.Localization

end
end OAI
