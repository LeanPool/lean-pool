/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.ClosedEquations
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Spherical
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.ChernWeil
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
import LeanPool.ExoticFourSphere.Yamabe.Index.SphericalFormula

namespace OAI

/-! Index formula on a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false

namespace Yamabe.Index

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Fredholm Gauge

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

theorem sphere_index (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    (monopoleIndex q B : ℝ) = -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) :=
  ChargeFormula.sphere_index hs hB hq

theorem sphere_pair_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index : ℝ) =
      -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) :=
  ChargeFormula.sphere_pair_index (B := B) hs hq m

end Yamabe.Index

end

end OAI
