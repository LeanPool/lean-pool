/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessGirsanovPoissonStopping

/-!
# Girsanov's theorem for the Poisson process at unbounded stopping times

Let `P` be the Poisson process with finite mark intensity `ν` on the canonical space and `Pʸ`
the law with compensator `φ(t, z) dt ν(dz)` for a bounded random predictable factor
`ε ≤ yₙ ≤ C`, `0 < ε`, `C < ∞`. `MarkedPointProcessGirsanovPoissonStopping` proves
`Pʸ(F) = ∫_F L_τ dP` for `F ∈ 𝓕_τ` and a bounded stopping time `τ`. This file removes the
boundedness: for an arbitrary stopping time `τ` (possibly infinite) and `F ∈ 𝓕_τ` with
`F ⊆ {τ < ∞}`, `Pʸ(F) = ∫_F L_τ dP`. The proof localises by the bounded stopping times
`τ ∧ n`: `F ∩ {τ ≤ n} ∈ 𝓕_{τ ∧ n}`, `L_{τ ∧ n} = L_τ` there, and both sides are continuous
along the increasing union `F = ⋃ₙ F ∩ {τ ≤ n}`.

## Main results

* `measure_eq_setLIntegral_of_isStoppingTime`: an abstract localisation lemma, from bounded
  stopping times to stopping times on `{τ < ∞}`.
* `girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_subset`: **Girsanov's theorem at a
  stopping time**, `Pʸ(F) = ∫_F L_τ dP` for `F ∈ 𝓕_τ`, `F ⊆ {τ < ∞}`.
* `mppLaw_girsanovKernel_poissonMPPKernel_inter_ne_top_eq_setLIntegral`: the same for
  `F ∩ {τ < ∞}` with an arbitrary `F ∈ 𝓕_τ`.

## References

* J. Jacod, *Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 31 (1975),
  235–253, doi:10.1007/BF00536010.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.MarkedPointProcess

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}
  {y : ∀ n, (Fin (n + 1) → ℝ≥0∞ × E) × (ℝ≥0∞ × E) → ℝ≥0∞} {ε C : ℝ≥0∞}

/-- **Localisation of a density identity at stopping times.** Let `𝓕` be a filtration indexed by
`ℝ≥0`, `ρ, μ` measures and `L : ℝ≥0∞ → Ω → ℝ≥0∞`. If `ρ(F) = ∫_F L_σ dμ` for every bounded stopping
time `σ` and every `F ∈ 𝓕_σ`, then the same holds for every stopping time `τ` and every
`F ∈ 𝓕_τ` with `F ⊆ {τ < ∞}`. -/
theorem measure_eq_setLIntegral_of_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {ρ μ : Measure Ω} {L : ℝ≥0∞ → Ω → ℝ≥0∞}
    (h : ∀ σ : Ω → WithTop ℝ≥0, ∀ hσ : IsStoppingTime 𝓕 σ, ∀ K : ℝ≥0, (∀ ω, σ ω ≤ K) →
      ∀ F, MeasurableSet[hσ.measurableSpace] F → ρ F = ∫⁻ ω in F, L (σ ω) ω ∂μ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {F : Set Ω}
    (hF : MeasurableSet[hτ.measurableSpace] F) (hFτ : F ⊆ {ω | τ ω ≠ ⊤}) :
    ρ F = ∫⁻ ω in F, L (τ ω) ω ∂μ := by
  set G : ℕ → Set Ω := fun n => F ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hmono : Monotone G := fun m n hmn =>
    inter_subset_inter_right _ fun ω (h : τ ω ≤ _) =>
      h.trans (WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn))
  have hU : F = ⋃ n, G n := by
    ext ω
    refine ⟨fun h => ?_, fun h => (mem_iUnion.1 h).elim fun _ h => h.1⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hFτ h)
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.2 ⟨n, h, show τ ω ≤ _ by rw [← ht]; exact WithTop.coe_le_coe.2 hn⟩
  have key : ∀ n : ℕ, ρ (G n) = ∫⁻ ω in G n, L (τ ω) ω ∂μ := by
    intro n
    have hGτ : MeasurableSet[hτ.measurableSpace] (G n) :=
      hF.inter (hτ.measurableSet_le' ((n : ℝ≥0)))
    have hG : MeasurableSet[(hτ.min_const ((n : ℝ≥0))).measurableSpace] (G n) :=
      (hτ.measurableSet_inter_le_const_iff F _).1 hGτ
    rw [h _ (hτ.min_const ((n : ℝ≥0))) (n : ℝ≥0) (fun ω => min_le_right _ _) _ hG]
    refine setLIntegral_congr_fun (hτ.measurableSpace_le _ hGτ) fun ω hω => ?_
    have : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = τ ω := min_eq_left hω.2
    simp only [this]
  rw [hU, hmono.measure_iUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  exact iSup_congr key

/-- **Girsanov's theorem for the Poisson process at a stopping time** (Jacod 1975, §5). Let `τ`
be a stopping time of the natural filtration, possibly infinite. For every `F ∈ 𝓕_τ` with
`F ⊆ {τ < ∞}`, `Pʸ(F) = ∫_F L_τ dP`, where `L_τ(ω) = poissonPredGirsanovDensityAt ν y (τ ω) ω`.
-/
theorem girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_subset
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {τ : (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) τ)
    {F : Set (ℕ → ℝ≥0∞ × E)} (hF : MeasurableSet[hτ.measurableSpace] F)
    (hFτ : F ⊆ {ω | τ ω ≠ ⊤}) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ F =
      ∫⁻ ω in F, poissonPredGirsanovDensityAt ν y (τ ω) ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) :=
  measure_eq_setLIntegral_of_isStoppingTime (L := poissonPredGirsanovDensityAt ν y)
    (fun _ hσ _ hK _ hF' => mppLaw_girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_le z₀ hy hε
      hC hyε hyC hσ hK hF') hτ hF hFτ

/-- **Girsanov's theorem at a stopping time, on `{τ < ∞}`.** For every stopping time `τ` and
every `F ∈ 𝓕_τ`, `Pʸ(F ∩ {τ < ∞}) = ∫_{F ∩ {τ < ∞}} L_τ dP`. -/
theorem mppLaw_girsanovKernel_poissonMPPKernel_inter_ne_top_eq_setLIntegral
    [IsFiniteMeasure ν] [MeasurableSingletonClass E] (z₀ : E) (hy : ∀ n, Measurable (y n))
    (hε : ε ≠ 0) (hC : C ≠ ⊤) (hyε : ∀ n p, ε ≤ y n p) (hyC : ∀ n p, y n p ≤ C)
    {μ₀ : Measure (ℝ≥0∞ × E)} [IsProbabilityMeasure μ₀] {τ : (ℕ → ℝ≥0∞ × E) → WithTop ℝ≥0}
    (hτ : IsStoppingTime (mppFiltrationNNReal (measurable_seqTime (E := E)) measurable_seqMark) τ)
    {F : Set (ℕ → ℝ≥0∞ × E)} (hF : MeasurableSet[hτ.measurableSpace] F) :
    letI := fun n => isMarkovKernel_girsanovKernel (poissonMPPKernel ν z₀ n) (hy n)
      fun x => girsanovAdmissible_poissonNextKernel z₀ hε hC (fun q => hyε n (x, q))
        (fun q => hyC n (x, q)) (x (Fin.last n)).1
    mppLaw (fun n => girsanovKernel (poissonMPPKernel ν z₀ n) (y n)) μ₀ (F ∩ {ω | τ ω ≠ ⊤}) =
      ∫⁻ ω in F ∩ {ω | τ ω ≠ ⊤}, poissonPredGirsanovDensityAt ν y (τ ω) ω
        ∂(mppLaw (poissonMPPKernel ν z₀) μ₀) :=
  girsanovKernel_poissonMPPKernel_eq_setLIntegral_of_subset z₀ hy hε hC hyε hyC hτ
    (hF.inter ((measurableSet_singleton ⊤).preimage hτ.measurable).compl) inter_subset_right

end ProbabilityTheory.MarkedPointProcess
