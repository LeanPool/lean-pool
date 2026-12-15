/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11PhysicalShortTime
public import LeanPool.C187.C187LabeledCompactPath
public import LeanPool.C187.C187PhysicalGroundPath

/-! The checked continuous heat readback induces a bounded operator
to the compact restriction of its unique spatial representative. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "Op" => State →L[ℝ] State

attribute [local irreducible] continuousConfigBrownianFeynmanKacValue in
theorem exists_zeroHeat_compact_readout
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (heat : ℝ≥0 → Op) (hRead : @ZeroHeatPathReadback N M ωx ωy w heat)
    (a : ℝ≥0) (ha : 0 < (a : ℝ)) (K : Set X) (hK : IsCompact K) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ Q : State →L[ℝ] C(K, ℝ), ∀ (v : State),
      v ∈ antisymmetricConfigurationSubmodule N M →
      ∀ p : X → ℝ, Continuous p → p =ᵐ[volume] (heat a v : X → ℝ) →
      ∀ k : K, Q v k = p k.val := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let x (k : K) := labeledPositions k.val
  have hX : Continuous x := (continuous_labeledPositions (N := N)
      (M := M)).comp continuous_subtype_val
  obtain ⟨S, hS⟩ := exists_labeled_compact_heat_family x hX hw hKato
    (continuous_boundedCutoffPathTrap (N + M) ωx ωy)
    (boundedCutoffPathTrap_nonneg (N + M) ωx ωy) a ha
  let Q : State →L[ℝ] C(K, ℝ) := (S 0).comp (physicalLabeledL2 N M).toContinuousLinearMap
  refine ⟨Q, fun v hv p hp hAE k => ?_⟩
  have h := hRead v hv (physicalLabeledL2 N M v) (ae_eq_physicalLabeledL2 v) a ha
  have hEq := Measure.eq_of_ae_eq (h.2.trans hAE.symm) h.1 hp
  exact (hS 0 (physicalLabeledL2 N M v) k).trans (congrFun hEq k.val)

end C187.PassB
