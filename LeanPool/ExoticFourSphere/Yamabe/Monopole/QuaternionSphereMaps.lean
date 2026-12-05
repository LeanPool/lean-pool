/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.QuaternionBasic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Algebra
import LeanPool.ExoticFourSphere.Yamabe.Clutching.SimpleConnectivity

/-!
Maps into the quaternion sphere.
-/

namespace ExoticFourSphere

public section
namespace Yamabe.Monopole.Sp1

/-- Maps on S³ are homotopic to powers. -/
theorem hopf (f : C(Sp1, Sp1)) :
    ∃ n : ℤ, f.Homotopic (ContinuousMap.id Sp1 ^ n) :=
  Clutching.Hopf.hopf f

instance : SimplyConnectedSpace Sp1 :=
  Clutching.Hopf.simply

instance : LocallyPathConnectedSpace Sp1 :=
  Clutching.Hopf.locally

theorem torus_null (f : C(UnitAddCircle × UnitAddCircle, Sp1)) :
    f.Homotopic 1 :=
  Clutching.Hopf.torus_null f

theorem null_lowdim {X : Type*} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {i : X → E} (hi : Topology.IsClosedEmbedding i) (hd : Module.finrank ℝ E < 4)
    (f : C(X, Sp1)) : f.Homotopic 1 :=
  Clutching.Hopf.null_lowdim hi hd f

end Yamabe.Monopole.Sp1

end

end ExoticFourSphere
