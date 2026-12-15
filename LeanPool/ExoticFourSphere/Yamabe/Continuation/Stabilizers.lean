/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.MatterSign
public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Spherical
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.Clutching.ChernWeil
import LeanPool.ExoticFourSphere.Yamabe.Continuation.FixedEquations
import LeanPool.ExoticFourSphere.Yamabe.Monopole.StabilizingTuples
import LeanPool.ExoticFourSphere.Yamabe.Gauge.SmoothGauges

/-!
# Continuation: Stabilizers
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole RoundSphere Clutching
open scoped Yamabe.NormedInstances


venue X (Rn 4)

variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {q : Equation X} {m
      : ℕ} [HighOrder m]
    (hs : DiffeomorphicSphere X) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m + 1)}
include hs hr hq hn

theorem stabAux (hx : x ∈ trilinearLocus B (m + 1))
    {g : SobolevGaugeGroup B (m + 2)} (hg : (configurationAction B (m + 1)).act g x = x) :
    g ∈ Set.range (gaugeCircle B (m + 2)) ∧
      (x ∈ freeLocus B (m + 1) → g = 1) := by
  have hraw : B.act B g.val (configuration x) = configuration x
    := by rw [← config_configurationAction_act, hg]
  obtain ⟨⟨z, hz⟩, hfree⟩ :=
    ResolventProbe.config_stabilizer hs Fact.out hr hq hn (sobolevConfig_config x) hx
      (g.hSm (k := 2) (by have := high_order m; omega)) g.rot hraw
  refine ⟨⟨z, ?_⟩, fun h => ?_⟩
  · apply SobolevGaugeGroup.ext; intro y
    rw [gaugeCircle_apply]
    exact congrFun hz.symm y
  · exact SobolevGaugeGroup.ext (congrFun (hfree h.2))

end Yamabe.Continuation.PerturbedEquations

end
end ExoticFourSphere

namespace ExoticFourSphere

public section

namespace Yamabe.Continuation.PerturbedEquations
open Yamabe Manifolds Gauge Sobolev Monopole RoundSphere Clutching
open scoped Yamabe.NormedInstances


venue X (Rn 4)

variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
    {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {q : Equation X} {m
      : ℕ} [HighOrder m]
    (hs : DiffeomorphicSphere X) (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (hn : ∀ i : Fin 3, charge q.solderForm.orient B.adjointGaugeBundle (some i) < 0)
    {x : ConfigurationSpace B (m + 1)}
include hs hr hq hn

theorem trilinearLocus_stab (hx : x ∈ trilinearLocus B (m + 1))
    {g : SobolevGaugeGroup B (m + 2)} (hg : (configurationAction B (m + 1)).act g x = x) :
    g ∈ Set.range (gaugeCircle B (m + 2)) :=
  (stabAux hs hr hq hn hx hg).1

theorem freeLocus_free (hx : x ∈ freeLocus B (m + 1)) : (configurationAction B (m + 1)).Free x :=
  fun _ hg => (stabAux hs hr hq hn hx.1 hg).2 hx

end Yamabe.Continuation.PerturbedEquations

end

end ExoticFourSphere
