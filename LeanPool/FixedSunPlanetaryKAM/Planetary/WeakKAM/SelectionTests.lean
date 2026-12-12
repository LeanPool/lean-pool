/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.FiniteMeasure
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.FiniteMeasureExt
public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.SelectionRecord

/-! # Part 11a, selection: one cutoff family for every finite test

`finite_measure` chooses its cutoffs for one prefix length `ν`. The infinite selection needs a
single family `χ_j` serving every `ν` at once (`stepP:p11a:ps-H`). Cutoffs depend only on the
stage `j` (the set `K_j` and the scale `t_j`), so here they are chosen for all `j` from an
iteration whose every finite prefix is a retained chain, and the finite tests are then proved for
that fixed family: compactness, inclusion in the retained set, and the measure bound.
-/

@[expose] public noncomputable section
open Set Real MeasureTheory Filter Function
open scoped BigOperators Topology
namespace KAM.Planetary
open KAM KAM.Kepler
variable {n : ℕ}

/-- The cutoff specification of one stage, with the derivative bounds used by the estimates. -/
def SelectionCutoffSpec (d : SelectionData n) (a : SelectionSchedule n) (c : SelectionChain n)
    (χ : ℕ → SelectionR n → ℝ) : Prop :=
  ∀ j, SelectionCutoffAt d a c j (χ j)

/-- Cutoffs for every stage of a chain whose prefixes are all extension chains. -/
theorem selection_all_cutoffs (d : SelectionData n) (a : SelectionSchedule n)
    (c : SelectionChain n) (hc : ∀ ν, SelectionExtensionChain d a c ν)
    (ht : 0 < a.t₀) (ht1 : a.t₀ ≤ 1) (hτ : 0 ≤ a.τ) :
    ∃ χ : ℕ → SelectionR n → ℝ, SelectionCutoffSpec d a c χ := by
  have hcut : ∀ j, ∃ χ : SelectionR n → ℝ, SelectionCutoffAt d a c j χ :=
    fun j => selection_cutoff_at d a c j ((hc j).compact j le_rfl) ((hc j).nonempty j le_rfl)
      ht ht1 hτ
  choose χ hχ using hcut
  exact ⟨χ, hχ⟩

/-- `stepP:p11a:fm-close` at any admissible schedule with the selection constants: the stage
estimates of `selection_stage_close`, for a general schedule `a`. -/
theorem selection_stage_close_of_adm (d : SelectionData n) (a : SelectionSchedule n)
    (hA : SelectionAdmissibility d a) (ht1 : a.t₀ ≤ 1) (hs : 0 < a.s₀) (he0 : 0 < a.ε₀)
    (hμ : a.μ = d.μ) (hτ : a.τ = d.τ) (hγe : a.γ = selectionGamma d)
    (hstrip : a.strip = d.strip)
    (c : SelectionChain n) (hc : ∀ ν, SelectionExtensionChain d a c ν) (χ : ℕ → SelectionR n → ℝ)
    (hχ : SelectionCutoffSpec d a c χ) (j : ℕ) :
    ContDiffOn ℝ d.μ (selectionExtendedFrequency d c χ j) (selectionV d) ∧
      (∀ b ∈ c.K j, selectionExtendedFrequency d c χ j b =
        selectionRe (selectionFrequency d c j (selectionReal b))) ∧
      ∀ i ≤ d.μ, ∀ y ∈ selectionThick d.K d.ϑ,
        selectionDGVector i (selectionExtendedFrequency d c χ j - frequencyMap d.h) y ≤
          selectionThetaMax d :=
  selection_stage_close_prefix d a hA ht1 hs he0 hμ hτ hγe hstrip c j (hc j) χ
    (fun i _ => hχ i)

/-- Every stage of the fixed cutoff family is smooth near `K` and agrees with `Re ω_j` on `K_j`. -/
theorem selection_stage_all (d : SelectionData n) (ε : ℝ) (he : 0 ≤ ε)
    (hsmall : ε ≤ selectionAdmissible d) (c : SelectionChain n)
    (hc : ∀ ν, SelectionExtensionChain d (admParams d ε) c ν) (χ : ℕ → SelectionR n → ℝ)
    (hχ : SelectionCutoffSpec d (admParams d ε) c χ) (j : ℕ) :
    ContDiffOn ℝ d.μ (selectionExtendedFrequency d c χ j) (selectionV d) ∧
      (∀ b ∈ c.K j, selectionExtendedFrequency d c χ j b =
        selectionRe (selectionFrequency d c j (selectionReal b))) ∧
      ∀ i ≤ d.μ, ∀ y ∈ selectionThick d.K d.ϑ,
        selectionDGVector i (selectionExtendedFrequency d c χ j - frequencyMap d.h) y ≤
          selectionThetaMax d := by
  obtain ⟨hA, ht1, hs, he0⟩ := selection_adm_facts d ε he hsmall
  exact selection_stage_close_of_adm d _ hA ht1 hs he0 rfl rfl rfl rfl c hc χ hχ j

/-- The finite tests for a fixed cutoff family at a general admissible schedule with the selection
constants `γ = selectionGamma d`, `τ = d.τ`, `μ = d.μ`: compact, retained, and of large measure. -/
theorem selection_tests_of_adm (d : SelectionData n) (a : SelectionSchedule n)
    (hA : SelectionAdmissibility d a) (ht1 : a.t₀ ≤ 1) (hs : 0 < a.s₀) (he0 : 0 < a.ε₀)
    (hμ : a.μ = d.μ) (hτ : a.τ = d.τ) (hγ : a.γ = selectionGamma d)
    (hstrip : a.strip = d.strip) (c : SelectionChain n)
    (hc : ∀ ν, SelectionFiniteChain d a c ν) (χ : ℕ → SelectionR n → ℝ)
    (hχ : SelectionCutoffSpec d a c χ) (ν : ℕ) :
    IsCompact (selectionFiniteTests d a c χ ν) ∧
      selectionFiniteTests d a c χ ν ⊆ selectionRetained a d c ν ∧
      volume d.K - ENNReal.ofReal d.loss ≤ volume (selectionFiniteTests d a c χ ν) :=
  selection_finite_tests_of_stages d a c ν (hc ν) hA.cutoff_ge hγ hτ χ
    (fun j _ => selection_stage_close_of_adm d a hA ht1 hs he0 hμ hτ hγ hstrip c
      (fun i => (hc i).toSelectionExtensionChain) χ hχ j)

/-- The finite tests for the fixed cutoff family: compact, retained, and of large measure. -/
theorem selection_tests_of_cutoffs (d : SelectionData n) (ε : ℝ) (he : 0 ≤ ε)
    (hsmall : ε ≤ selectionAdmissible d) (c : SelectionChain n)
    (hc : ∀ ν, SelectionFiniteChain d (admParams d ε) c ν) (χ : ℕ → SelectionR n → ℝ)
    (hχ : SelectionCutoffSpec d (admParams d ε) c χ) (ν : ℕ) :
    IsCompact (selectionFiniteTests d (admParams d ε) c χ ν) ∧
      selectionFiniteTests d (admParams d ε) c χ ν ⊆ selectionRetained (admParams d ε) d c ν ∧
      volume d.K - ENNReal.ofReal d.loss ≤
        volume (selectionFiniteTests d (admParams d ε) c χ ν) := by
  obtain ⟨hA, ht1, hs, he0⟩ := selection_adm_facts d ε he hsmall
  exact selection_tests_of_adm d _ hA ht1 hs he0 rfl rfl rfl rfl c hc χ hχ ν

end KAM.Planetary

end
