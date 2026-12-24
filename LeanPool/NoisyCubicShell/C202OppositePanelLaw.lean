/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202RiskBinding
public import LeanPool.NoisyCubicShell.U1.CubicOppositePanelEmpiricalRisk
public import LeanPool.NoisyCubicShell.U1.CubicQuadrantRiskSingularity

/-! # Opposite Panel Law -/

public section

namespace C202

open Filter MeasureTheory U1.N5
open scoped Topology PadicInt

theorem oppositePanelDecisionRisk_eq_native (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) (D : PanelWord R → Bit) :
    oppositePanelDecisionRisk R u δ D =
      U1.OpenFace.bitRisk (punctureMass (PanelSites R) u hu hs δ) (D ∘ punctureData)
        (fun z => oppositePanelClean R z + z.1 (punctureOrigin _)) :=
  by
  classical
  unfold oppositePanelDecisionRisk U1.OpenFace.bitRisk U1.OpenFace.finiteEventMass
  refine sum_with_complete_carriers _ _ _ _ _ ?_
  intro z
  unfold panelLatentMass punctureMass
  rw [heat_eq_native u hu hs]
  split <;> split <;>
    first
    | rfl
    | contradiction

theorem oppositePanelRisk_eq_native (R : ℕ) (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (δ : ℝ) : oppositePanelRisk R u δ = oppositePanelPhysicalRisk R u hu hs δ :=
  by
  unfold oppositePanelRisk oppositePanelPhysicalRisk finiteBitMinimum
  exact
    congrArg (fun risk => sInf (Set.range risk))
      (funext (oppositePanelDecisionRisk_eq_native R u hu hs δ))

/-- The actual two opposite z-panels at fixed detector bias have one continuous
two-adic risk profile, whose normalized Haar pushforward is the singular weak limit
of the empirical laws. The same profile determines the minimizing germ. -/
theorem oppositePanelProfileLaw (u δ : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ f : ℤ_[2] → ℝ,
      let q := (1-magnetization u)/2
      let μ : ProbabilityMeasure ℝ := dyadicHaarProbability.map f
      Continuous f ∧
      (∀ a, f a ∈ Set.Icc q (1/2)) ∧ f 0 = q ∧ (∀ a ≠ 0, q < f a) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (a b : ℤ_[2]),
        PadicInt.toZModPow s a = PadicInt.toZModPow s b →
        |f a - f b| ≤ C / ((2 : ℝ)^s)^(k+1)) ∧
      Tendsto (fun R : ℕ => oppositePanelRisk R u δ - f (R : ℤ_[2])) atTop (𝓝 0) ∧
      Tendsto (radiusEmpiricalMeasure (fun R => oppositePanelRisk R u δ)) atTop (𝓝 μ) ∧
      (μ : Measure ℝ).support = Set.range f ∧ (Set.range f).Infinite ∧
      upperBoxDimension (Set.range f) = 0 ∧ volume (Set.range f) = 0 ∧
      (μ : Measure ℝ) ⟂ₘ (volume : Measure ℝ) ∧
      q ∈ (μ : Measure ℝ).support ∧ (μ : Measure ℝ) {q} = 0 ∧
      (∀ R : ℕ → ℕ, Tendsto R atTop atTop →
        (Tendsto (fun n => oppositePanelRisk (R n) u δ) atTop (𝓝 q) ↔
          Tendsto (fun n => (2 : ℕ)^multiplicity 2 (R n)) atTop atTop)) := by
  let f := quadrantPadicRisk u hu hs δ
  rw [magnetization_eq_native u hu hs]
  simp only [oppositePanelRisk_eq_native _ u hu hs]
  refine ⟨f, ?_⟩
  refine ⟨quadrantPadicRisk_continuous u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRisk_mem_Icc u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRisk_zero u hu hs δ hδ₀ hδ₁.le,
    fun _ ha => quadrantPadicRisk_strict_of_ne_zero u hu hs δ hδ₀ hδ₁ ha,
    quadrantPadicRisk_oscillation u hu hs δ hδ₀ hδ₁.le,
    oppositePanelPhysicalRisk_sub_padicRisk_tendsto_zero u hu hs δ hδ₀ hδ₁.le,
    oppositePanelPhysicalRisk_empirical_tendsto u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRiskLaw_support u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRisk_range_infinite u hu hs δ hδ₀ hδ₁,
    quadrantPadicRisk_upperBoxDimension u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRisk_range_volume_zero u hu hs δ hδ₀ hδ₁.le,
    quadrantPadicRisk_haar_map_mutuallySingular u hu hs δ hδ₀ hδ₁.le, ?_⟩
  exact ⟨(quadrantPadicRiskLaw_oneSpin_mem_support_and_null u hu hs δ hδ₀ hδ₁).1,
    (quadrantPadicRiskLaw_oneSpin_mem_support_and_null u hu hs δ hδ₀ hδ₁).2,
    fun _ hR => oppositePanelPhysicalRisk_tendsto_oneSpin_iff_twoPowerDivisor
      u hu hs δ hδ₀ hδ₁ hR⟩

end C202
