/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The original submeasure entropy is the unnormalized logarithmic
integral, not Mathlib KL with its finite-measure mass defect. -/

@[expose] public section
namespace U12B197
open Set MeasureTheory Filter InformationTheory
open scoped ENNReal NNReal
noncomputable section


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Absolute continuity together with integrability of the log likelihood ratio under its
numerator law. -/
def finiteLLR (μ ν : Measure α) : Prop := μ≪ν ∧ Integrable (llr μ ν) μ

/-- The finite real value of the original D₀ expression. All
applications supply finiteLLR, so a divergent integral is never
identified with the zero convention of the real Bochner integral. -/
def logEntropy (μ ν : Measure α) : ℝ := ∫ z,llr μ ν z ∂μ

variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem log_entropy_kl (ok : finiteLLR μ ν) :
    logEntropy μ ν=(klDiv μ ν).toReal+μ.real univ-ν.real univ := by
  rw [toReal_klDiv ok.1 ok.2,logEntropy]
  ring

theorem entropy_restrict {A : Set α} (mA : MeasurableSet A)
    (ac : μ ≪ ν) :
    (μ.restrict A≪ν.restrict A) ∧
      llr (μ.restrict A) (ν.restrict A)=ᵐ[μ.restrict A] llr μ ν := by
  have eq : (ν.restrict A).withDensity (μ.rnDeriv ν)=μ.restrict A := by
    rw [←restrict_withDensity mA,Measure.withDensity_rnDeriv_eq μ ν ac]
  have a : μ.restrict A≪ν.restrict A := by
    rw [←eq]
    exact withDensity_absolutelyContinuous _ _
  have rn := Measure.rnDeriv_withDensity (ν.restrict A) (Measure.measurable_rnDeriv μ ν)
  rw [eq] at rn
  refine ⟨a,?_⟩
  filter_upwards [a rn] with z h
  unfold llr
  rw [h]

theorem restricted_finite {A : Set α} (mA : MeasurableSet A)
    (ok : finiteLLR μ ν) : finiteLLR (μ.restrict A) (ν.restrict A) := by
  have e := entropy_restrict mA ok.1
  exact ⟨e.1,(ok.2.mono_measure Measure.restrict_le_self).congr e.2.symm⟩

theorem d0_restrict_add_compl {A : Set α} (mA : MeasurableSet A) (ok : finiteLLR μ ν) :
    logEntropy (μ.restrict A) (ν.restrict A)+
      logEntropy (μ.restrict Aᶜ) (ν.restrict Aᶜ)=logEntropy μ ν := by
  unfold logEntropy
  rw [integral_congr_ae (entropy_restrict mA ok.1).2,
    integral_congr_ae (entropy_restrict mA.compl ok.1).2,integral_add_compl mA ok.2]

theorem discard_rejected {A : Set α} (mA : MeasurableSet A) (ok : finiteLLR μ ν)
    (rejected : ν Aᶜ ≤ μ Aᶜ) :
    logEntropy (μ.restrict A) (ν.restrict A)≤logEntropy μ ν := by
  have comp := restricted_finite mA.compl ok
  have mass : (ν.restrict Aᶜ).real univ≤(μ.restrict Aᶜ).real univ := by
    simp only [measureReal_def,Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) rejected
  have H := log_entropy_kl comp
  have pos : 0≤logEntropy (μ.restrict Aᶜ) (ν.restrict Aᶜ) := by
    rw [H]
    have g : 0≤(klDiv (μ.restrict Aᶜ) (ν.restrict Aᶜ)).toReal := ENNReal.toReal_nonneg
    linarith
  rw [←d0_restrict_add_compl mA ok]
  linarith

theorem log_entropy_map {f : α → β} (mf : Measurable f) (ok : finiteLLR μ ν) :
    finiteLLR (μ.map f) (ν.map f) ∧ logEntropy (μ.map f) (ν.map f)≤logEntropy μ ν := by
  have le := klDiv_map_le μ ν mf
  have fin := klDiv_ne_top ok.1 ok.2
  have n : finiteLLR (μ.map f) (ν.map f) :=
    klDiv_ne_top_iff.mp (ne_top_of_le_ne_top fin le)
  refine ⟨n,?_⟩
  have lr := ENNReal.toReal_mono fin le
  rw [log_entropy_kl n,log_entropy_kl ok]
  simp only [measureReal_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ,
    sub_le_sub_iff_right,add_le_add_iff_right]
  exact lr

theorem log_entropy_smul (a : ℝ≥0) (ok : finiteLLR μ ν) :
    finiteLLR (a • μ) (a • ν) ∧ logEntropy (a • μ) (a • ν)=(a:ℝ)*logEntropy μ ν := by
  have fin : klDiv (a • μ) (a • ν)≠∞ := by
    rw [klDiv_smul_same]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_ne_top ok.1 ok.2)
  have o : finiteLLR (a • μ) (a • ν) := klDiv_ne_top_iff.mp fin
  refine ⟨o,?_⟩
  rw [log_entropy_kl o,log_entropy_kl ok,toReal_klDiv_smul_same ok.1 ok.2]
  simp only [measureReal_nnreal_smul_apply]
  ring

/-- Keep a genuinely measurable event, project its data, and discard
the complementary event only when its unnormalized logarithmic
contribution is proved nonnegative from the mass inequality. -/
theorem restricted_projected_price {A : Set α} (mA : MeasurableSet A) {f : α → β}
    (mf : Measurable f) (ok : finiteLLR μ ν) (rejected : ν Aᶜ ≤ μ Aᶜ) :
    let F := (μ.restrict A).map f
    let H := (ν.restrict A).map f
    finiteLLR F H ∧ logEntropy F H≤logEntropy μ ν := by
  have a := log_entropy_map mf (restricted_finite mA ok)
  exact ⟨a.1,a.2.trans (discard_rejected mA ok rejected)⟩

end
end U12B197
