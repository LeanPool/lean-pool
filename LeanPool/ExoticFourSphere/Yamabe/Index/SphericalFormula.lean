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
import LeanPool.ExoticFourSphere.Yamabe.Index.GaugeIndex
import LeanPool.ExoticFourSphere.Yamabe.Index.SymbolCharges

namespace OAI

/-! Index formula on a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false

namespace Yamabe.Index.ChargeFormula

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Fredholm Gauge

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

theorem sphere_index (hs : DiffeomorphicSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    (monopoleIndex q B : ℝ) = -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  rw [index_bridge hB hq]
  exact (formula hs hB (fun x => hq.solder x (Set.mem_univ x))).1

theorem sphere_pair_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0).index : ℝ) =
      -10 - 2 * k (some 0) - 12 * k (some 1) + 4 * k (some 2) := by
  have hB : B.Regular ⊤ := Fact.out
  rw [pair_index_bridge hq m]
  exact (formula hs hB (fun x => hq.solder x (Set.mem_univ x))).1

end Yamabe.Index.ChargeFormula

end

end OAI
