/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Boundary
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarEquations
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ConfigurationAction
public import LeanPool.ExoticFourSphere.Yamabe.Boundary.CollarDerivatives
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.GaugeTube
import LeanPool.ExoticFourSphere.Yamabe.Gauge.SmoothGauges
import LeanPool.ExoticFourSphere.Yamabe.Monopole.Pullback
import LeanPool.ExoticFourSphere.Yamabe.Gauge.MatrixEstimates
import LeanPool.ExoticFourSphere.Yamabe.Boundary.JetPeriodization
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevEmbedding
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.GaugeDifferential
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Bracket
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Tube.Differential
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FiniteProducts

/-! Gauge equations in the normal direction. -/

namespace ExoticFourSphere

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Manifolds Monopole Gauge Sobolev
open scoped Yamabe.NormedInstances

sobModels X E
variable [HasBoundaryCharts X ⊤] [CompactSpace X]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} [Fact (B.bundle.Regular ⊤)]
  {q : Equation X} (h : CollarCompatible t B q)
  {m : ℕ} [HighOrder m]
include h

omit [HasBoundaryCharts X ⊤] in
lemma dn_gaugeLocal (g : SobolevGaugeGroup B.bundle (m + 1)) (x : ConfigurationSpace B.bundle m)
    {z} (hz : z ∈ t.domain) :
    let M := fun w => (SpinGaugeGroup.pos (gaugeLocal t B g w)).toContinuousLinearMap
    Boundary.dn t.side M z =
      (M z).comp (Spinor.gauge.dLie (configurationLocal t B (configuration x) z).normal) -
      (Spinor.gauge.dLie (configurationLocal t B (configuration ((configurationAction B.bundle
        m).act g x)) z).normal).comp (M z) := by
  have hg : B.bundle.SmoothBundleMap B.bundle 1 g.val := by
    simpa only [Nat.cast_one] using g.hSm (k := 1) (by have := high_order m; omega)
  dsimp only
  simp only [Boundary.dn, Boundary.diffWithin_slab_eq _ hz, configurationLocal,
    Function.comp_apply, pack_normal]
  rw [config_configurationAction_act, cutConfig_act h.tube h.bundle h.bundle hz (hg _), cutH_self]
  have hr (w) : SpinGaugeGroup.rot (gaugeLocal t B g.val w) = 1 := by
    rw [← cutH_self]
    exact cutH_rot rfl (g.rot _)
  exact diffWithin_matrix t.uniqueDiffOnLeaves_domain hz (smoothOn_gaugeLocal h.tube h.bundle
    hg) (fun w _ => hr w)
    (cutConfig t B (configuration x)) (1, 0)

omit [HasBoundaryCharts X ⊤] in
lemma n_variationLocal_velocity (ξ : B.bundle.gaugeAlgebraBundle.SobolevSections (m + 1))
    (x : ConfigurationSpace B.bundle m) {z} (hz : z ∈ t.domain) :
    (variationLocal t B ((configurationAction B.bundle m).velocity x ξ) z).normal =
    -Boundary.dn t.side (lieLocal t B ξ) z +
    Lie.ad GaugeGroup (lieLocal t B ξ z) (configurationLocal t B (configuration x) z).normal := by
  have good : B.bundle.gaugeAlgebraBundle.Regular ⊤ := h.bundle.regular_bundle.push
    SpinGaugeGroup.adGauge
  have hξ : B.bundle.gaugeAlgebraBundle.SmoothSection 1 ξ.val :=
    ξ.property.smoothSection good (by exact_mod_cast show 1+4 ≤ m+1 by have := high_order m; omega)
  have ad (u v) : Lie.ad GaugeGroup u v = Lie.ad AdjointGaugeGroup u v := by
    have e := AdjointGaugeGroup.proj.dLie_ad u v
    rw [AdjointGaugeGroup.dLie_proj] at e
    exact e
  rw [configurationAction_velocity, variationLocal_dact h.tube h.bundle hz (hξ _), Boundary.dn,
    Boundary.diffWithin_slab_eq _ hz,
    configurationLocal, Function.comp_apply, pack_normal, pack_normal, ad]
  exact Bundle.actionDerivativeWithin_A_one (lieLocal t B ξ) (cutConfig t B (configuration x))
    t.domain z (1, 0)

end Yamabe.TorusCap.Boundary.Collar

end
end
end ExoticFourSphere
