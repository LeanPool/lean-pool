/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.AlgebraData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Gluing
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Covers
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SpaceLocalDiffeomorphism

/-!
# Torus Cap: Disk Bundle Tube Data
-/

namespace ExoticFourSphere

@[expose] public noncomputable section
namespace Yamabe.TorusCap

open Manifolds Set DiskBundle
open scoped Real

/-- The tube identities with `continuous_rd`. -/
structure TubeIdentities : Prop where
  la_val {n} {w} (hw : Inside w) : LocalDiffeomorphismAt n val w
  diff_loopA (t v) : diff CoreTorus.loopA t v = (v,0)
  diff_loopB (t v) : diff CoreTorus.loopB t v = (0,v)
  continuous_rd : Continuous radius
  sa_rd {n} {w} (hw : 0 < radius w) : SmoothAt n radius w
  sa_arg {n} {z} (hz : z ≠ 0) : SmoothAt n arg z

  sm_polar {n} : Smooth n polar
  invLA_polar {n} {z : ℝ × UnitAddCircle × CoreTorus} (hz : 0 < z.1) :
    LocalInverseAt n polar (fun w => (radius w, arg w.1, w.2)) z
  diff_polar (z v) : diff polar z v = polarTan z.1 z.2.1 v

  sm_cyl {n} (p) : Smooth n (markedPolar p)
  sa_uncyl {n} (p) {w} (hw : 0 < radius w) : SmoothAt n (uncyl p) w
  invLA_cyl {n} (p) {z : ℝ × Tor3} (hz : 0 < z.1) :
    LocalInverseAt n (markedPolar p) (uncyl p) z
  diff_cyl (p z v) : diff (markedPolar p) z v = markedPolarTan p z v

  so_ann {n} (p) : SmoothOn n (ann p) (Icc 0 1 ×ˢ univ)
  sm_revR {n} : Smooth n reverseRadius
  invLA_revR {n} (z) : LocalInverseAt n reverseRadius reverseRadius z
  diff_revR (z v) : diff reverseRadius z v = (-v.1,v.2)
  good (p) : (tube p).Regular
  covers (p) : (tube p).Covers
  diffWithin_tube {p z} (hz : z ∈ (tube p).domain) (v) :
    diffWithin (tube p) (tube p).domain z v = markedPolarTan p (reverseRadius z) (-v.1,v.2)

end Yamabe.TorusCap

end

end ExoticFourSphere
