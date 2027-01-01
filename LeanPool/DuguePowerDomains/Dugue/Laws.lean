/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Classification

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-! # Probability-law statements, independent of any preselected logarithms -/

noncomputable section
open Set MeasureTheory
namespace Dugue

variable {d : ℕ}

/-- All signed exponents for which the joint power is the transform of a probability.
All logarithms are continuous and normalized at zero. -/
def jointPowers (μ : Fin d → ProbabilityMeasure ℝ) : Set (Fin d → ℝ) :=
  {t | ∃ L : Fin d → ℝ → ℂ, (∀ i, Continuous (L i)) ∧ (∀ i, L i 0 = 0) ∧
    (∀ i u, Complex.exp (L i u) = charFun (μ i : Measure ℝ) u) ∧
    ∃ ν : ProbabilityMeasure ℝ, ∀ u, charFun (ν : Measure ℝ) u =
      Complex.exp (∑ i, (t i : ℂ) * L i u)}

theorem jointPowers_eq (F : LogFamily d) : jointPowers F.law = F.signedDomain := by
  ext t
  constructor
  · rintro ⟨L, hc, hz, he, ν, hv⟩
    have h : L = F.logCF := funext fun i =>
      normalized_log_unique (hc i) (F.continuous_logCF i) ((hz i).trans (F.logCF_zero i).symm)
        (fun u => (he i u).trans (F.exp_logCF i u).symm)
    subst L
    exact ⟨ν, funext hv⟩
  · rintro ⟨ν, hv⟩
    exact ⟨F.logCF, F.continuous_logCF, F.logCF_zero, F.exp_logCF, ν, congrFun hv⟩

theorem joint_law_iff (S : Set (Fin d → ℝ)) :
    (∃ μ : Fin d → ProbabilityMeasure ℝ, (∀ i u, charFun (μ i : Measure ℝ) u ≠ 0) ∧
      jointPowers μ ∩ Ici 0 = S) ↔ Admissible S ∧ S ⊆ Ici 0 := by
  rw [← joint_iff]
  constructor
  · rintro ⟨μ, hn, he⟩
    obtain ⟨F, rfl⟩ := exists_logFamily μ hn
    rw [jointPowers_eq] at he
    exact ⟨F, he⟩
  · rintro ⟨F, rfl⟩
    exact ⟨F.law, F.nonvanishing, by rw [jointPowers_eq]; rfl⟩

theorem signed_law_iff (S : Set (Fin d → ℝ)) :
    (∃ μ : Fin d → ProbabilityMeasure ℝ,
      (∀ i u, ∃ x : ℝ, 0 < x ∧ charFun (μ i : Measure ℝ) u = x) ∧ jointPowers μ = S) ↔
      Admissible S ∧ lineality S ⊆ S := by
  rw [← signed_iff]
  constructor
  · rintro ⟨μ, hp, he⟩
    have hn (i : Fin d) (u : ℝ) : charFun (μ i : Measure ℝ) u ≠ 0 := by
      obtain ⟨x, hx, he⟩ := hp i u
      rw [he]
      exact Complex.ofReal_ne_zero.mpr hx.ne'
    obtain ⟨F, rfl⟩ := exists_logFamily μ hn
    rw [jointPowers_eq] at he
    exact ⟨F, hp, he⟩
  · rintro ⟨F, hf, rfl⟩
    exact ⟨F.law, hf, jointPowers_eq F⟩

end Dugue
