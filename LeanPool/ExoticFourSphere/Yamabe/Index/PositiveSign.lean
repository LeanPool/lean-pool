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
import LeanPool.ExoticFourSphere.Yamabe.Index.FramedExtension
import LeanPool.ExoticFourSphere.Yamabe.Monopole.SpinGaugeAdjoint

namespace OAI

/-!
Provides the framed gauge positivity theorem.
-/

set_option autoImplicit false

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

private lemma fiberAdjointFormula : FiberAdjointFormula := by
  intro s g
  refine ⟨fun i v => ?_, fun v => SpinGaugeGroup.last_adGauge _ _⟩
  change GaugeAlgebra.pr i (SpinGaugeGroup.adGauge (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) v) = _
  rw [SpinGaugeGroup.adGauge_proj]
  change GaugeAlgebra.pr i (GaugeGroup.ad (GaugeGroup.proj g) v) = _
  rw [GaugeGroup.ad_proj, CoveringGaugeGroup.pr_ad]

theorem provide
    {X : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [T1Space X] [Nontrivial X]
    {B : Bundle X SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hfr : ∀ x : X, ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ)
    (hu : B.Gauge B ⊤ u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 := by
  obtain ⟨_, hp⟩ := positive_all hfr (fun _ _ _ => positive_framed fiberAdjointFormula) hu
  exact hp χ

end
end Yamabe.Index.GaugeSign

end OAI
