/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LeanPool.ExoticFourSphere.Yamabe.Index.SquareCriterion
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothBumps
import LeanPool.ExoticFourSphere.Yamabe.Index.PositiveSign

namespace OAI

/-!
A gauge has positive sign under every sign character of the symbol symmetry group, assuming
the bundle admits frames away from individual points.
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Yamabe.NormedInstances

public theorem chi_gaugeAutomorphism_eq_one_of_frames
    {X : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [T1Space X] [Nontrivial X]
    {B : Bundle X SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hfr : ∀ x : X, ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ)
    (hu : B.Gauge B ⊤ u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 :=
  provide hfr hu χ

end Yamabe.Index.GaugeSign

end OAI
