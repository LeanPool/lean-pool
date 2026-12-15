/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCutoffLimit
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! The native Brownian action depends only on the Lebesgue class of the potential. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

namespace C187.PassB

variable {L : ℕ}

local notation "X" => KatoConfiguration L
local notation "Ω" => BrownianConfigurationPaths L
local notation "μB" => configBrownianMeasure L
local notation "μX" => (volume : Measure X)

/-- At every fixed start and time, a spatial Lebesgue-null change in the
potential leaves the native time action unchanged almost surely. -/
theorem continuousConfigBrownianAction_congr_ae_potential
    (a : X) (T : ℝ) {V W : X → ℝ} (hVW : V =ᵐ[μX] W) :
    continuousConfigBrownianAction a T V =ᵐ[μB]
      continuousConfigBrownianAction a T W := by
  let bad : Set X := {x | V x ≠ W x}
  have hbad : μX bad = 0 := ae_iff.mp hVW
  obtain ⟨D, hcover, hD, hnull⟩ := exists_measurable_superset_of_null hbad
  let B (s : ℝ) (ω : Ω) := continuousConfigBrownian a s.toNNReal ω
  have hB : Measurable (fun p : ℝ × Ω => B p.1 p.2) :=
    (measurable_continuousConfigBrownian a).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hAvoid : ∀ᵐ x ∂μX, x ∈ Dᶜ := compl_mem_ae_iff.mpr hnull
  let timeMeasure := (volume : Measure ℝ).restrict (Ioc 0 T)
  have htime : ∀ᵐ s ∂timeMeasure, ∀ᵐ ω ∂μB, B s ω ∈ Dᶜ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (Ioc 0 T) from measurableSet_Ioc)] with s hs
    have hLaw := continuousConfigBrownian_hasDensity a hs.1
    have habs : (μB).map (continuousConfigBrownian a s.toNNReal) ≪ μX := by
      rw [hLaw.map_eq]
      exact withDensity_absolutelyContinuous _ _
    exact ae_of_ae_map hLaw.aemeasurable (habs.ae_le hAvoid)
  have hSet : MeasurableSet {p : ℝ × Ω | B p.1 p.2 ∈ Dᶜ} := hD.compl.preimage hB
  have hpath : ∀ᵐ ω ∂μB, ∀ᵐ s ∂timeMeasure, B s ω ∈ Dᶜ :=
    (Measure.ae_ae_comm (μ := timeMeasure) (ν := μB) hSet).mp htime
  have hIcc : timeMeasure = (volume : Measure ℝ).restrict (Icc 0 T) :=
    restrict_Ioc_eq_restrict_Icc
  rw [hIcc] at hpath
  filter_upwards [hpath] with ω hω
  change (∫ s in Icc 0 T, V (B s ω)) = ∫ s in Icc 0 T, W (B s ω)
  apply integral_congr_ae
  filter_upwards [hω] with s hs
  by_contra hne
  exact hs (hcover (show B s ω ∈ bad from hne))

/-- The literal weighted path expectation at every fixed start and time is
invariant under spatial Lebesgue-null changes to the potential. -/
theorem continuousConfigBrownianFeynmanKacValue_congr_ae_potential
    (a : X) (T : ℝ) {V W : X → ℝ} (hVW : V =ᵐ[μX] W) (F : X → ℝ) :
    continuousConfigBrownianFeynmanKacValue a T V F =
      continuousConfigBrownianFeynmanKacValue a T W F := by
  unfold continuousConfigBrownianFeynmanKacValue
  apply integral_congr_ae
  filter_upwards [continuousConfigBrownianAction_congr_ae_potential a T hVW] with ω hω
  rw [hω]

end C187.PassB
