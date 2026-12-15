/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11NativeCompactReadout
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A finite time window has the continuous spatial representative given
by integrating the exact regularized heat values. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
theorem physical_heat_window_spatial_readback
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (S : ℝ≥0 → Op) (read : @ZeroHeatPathReadback N M ωx ωy w S)
    (a : ℝ≥0) (ha : 0 < (a : ℝ)) (l b : ℝ)
    (V U : ℝ → State) (p : ℝ → X → ℝ) (hV : IntegrableOn V (Ioc l b))
    (hSector : ∀ t ∈ Ioc l b, V t ∈ antisymmetricConfigurationSubmodule N M)
    (hU : ∀ t ∈ Ioc l b, U t = S a (V t))
    (hp : ∀ t ∈ Ioc l b, Continuous (p t) ∧ p t =ᵐ[volume] (U t : X → ℝ)) :
    (∀ x, IntegrableOn (fun t => p t x) (Ioc l b)) ∧
      Continuous (fun x => ∫ t in Ioc l b, p t x) ∧
      (fun x => ∫ t in Ioc l b, p t x) =ᵐ[volume] ((∫ t in Ioc l b, U t : State) : X → ℝ) := by
  let W := antisymmetricConfigurationSubmodule N M
  have hClosed : IsClosed (W : Set State) := by
    convert isClosed_antisymmetricSector (N := N) (M := M) using 1
    exact Set.ext fun u => mem_antisymmetricConfigurationSubmodule u
  let : CompleteSpace W := hClosed.completeSpace_coe
  let P : Op := W.starProjection
  let v := ∫ t in Ioc l b, V t
  have hVP : ∀ᵐ t ∂(volume.restrict (Ioc l b)), P (V t) = V t :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => W.starProjection_eq_self_iff.mpr
        (hSector t ht))
  have hv : v ∈ W := W.starProjection_eq_self_iff.mp (by
    change P (∫ t in Ioc l b, V t) = _
    rw [← P.integral_comp_comm hV]
    exact integral_congr_ae hVP)
  let q : X → ℝ := fun x => continuousConfigBrownianFeynmanKacValue (labeledPositions x) a
    (fun y => boundedCutoffPathTrap (N+M) ωx ωy y + (0 : ℝ) * pairPotential w y)
        (physicalLabeledL2 N M v)
  have hq : Continuous q ∧ q =ᵐ[volume] (S a v : X → ℝ) :=
    read v hv (physicalLabeledL2 N M v) (ae_eq_physicalLabeledL2 v) a ha
  have hread (x : X) : IntegrableOn (fun t => p t x) (Ioc l b) ∧
      (∫ t in Ioc l b, p t x) = q x := by
    let K : Set X := {x}
    have hK : IsCompact K := isCompact_singleton
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let k : K := ⟨x, rfl⟩
    obtain ⟨Q, hQ⟩ := @exists_zeroHeat_compact_readout N M ωx ωy w hw hKato S read a ha K hK
    let F := (ContinuousMap.evalCLM ℝ k).comp Q
    have heq : ∀ᵐ t ∂(volume.restrict (Ioc l b)), F (V t) = p t x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hQ (V t) (hSector t ht) (p t) (hp t ht).1 ((hU t ht) ▸ (hp t ht).2) k
    refine ⟨(F.integrable_comp hV).congr heq, ?_⟩
    calc
      _ = ∫ t in Ioc l b, F (V t) := integral_congr_ae (heq.mono fun _ ht => ht.symm)
      _ = F v := F.integral_comp_comm hV
      _ = q x := hQ v hv q hq.1 hq.2 k
  have hEq : (fun x => ∫ t in Ioc l b, p t x) = q := funext fun x => (hread x).2
  refine ⟨fun x => (hread x).1, by rw [hEq]; exact hq.1, ?_⟩
  have hIntegral : (∫ t in Ioc l b, U t) = S a v := by
    rw [← (S a).integral_comp_comm hV]
    exact setIntegral_congr_fun measurableSet_Ioc hU
  rw [hEq, hIntegral]
  exact hq.2

end C187.PassB
