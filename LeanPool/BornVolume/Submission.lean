/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

module

public import LeanPool.BornVolume.Volume.BornFrequency
meta import LeanPoolLinters.Challenge

/-! # Born weights and uniform simplex laws -/

challenge_pair

open BornVolume Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The free coordinates of the Born vector have the uniform simplex law. -/
public theorem uniform_born_vector :
    ∀ {M : ℕ} (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ],
      (∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p ↦ U • p) μ = μ) →
      Measure.map (fun (p : CPN (M + 1)) (k : Fin M) ↦ momentMap p (Fin.castSucc k)) μ =
        (Nat.factorial M : ℝ≥0∞) • volume.restrict openSimplexFree :=
  BornVolume.born_vector_uniform_of_invariant

/-- The cell opposite a free-coordinate vertex has measure equal to its Born weight. -/
public theorem measure_of_vertex_cell :
    ∀ {M : ℕ} (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ],
      (∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p ↦ U • p) μ = μ) →
      ∀ (ψ : EuclideanSpace ℂ (Fin (M + 1))), ‖ψ‖ = 1 → ∀ i : Fin M,
        μ ((fun (p : CPN (M + 1)) (k : Fin M) ↦ momentMap p (Fin.castSucc k)) ⁻¹'
          (replaceMap (fun k ↦ ‖ψ (Fin.castSucc k)‖ ^ 2) i '' openSimplexFree)) =
          ENNReal.ofReal (‖ψ (Fin.castSucc i)‖ ^ 2) :=
  BornVolume.born_weight_eq_measure_cell

/-- The cell opposite the remaining vertex has measure equal to the last Born weight. -/
public theorem measure_of_apex_cell :
    ∀ {M : ℕ} (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ],
      (∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p ↦ U • p) μ = μ) →
      ∀ (ψ : EuclideanSpace ℂ (Fin (M + 1))), ‖ψ‖ = 1 →
        μ ((fun (p : CPN (M + 1)) (k : Fin M) ↦ momentMap p (Fin.castSucc k)) ⁻¹'
          ((fun x ↦ apexLin (fun k ↦ ‖ψ (Fin.castSucc k)‖ ^ 2) x
            + fun k ↦ ‖ψ (Fin.castSucc k)‖ ^ 2) '' openSimplexFree)) =
          ENNReal.ofReal (‖ψ (Fin.last M)‖ ^ 2) :=
  BornVolume.born_weight_eq_measure_apexCell

/-- The empirical frequencies of the cells converge almost surely to the Born weights. -/
public theorem sample_frequencies :
    ∀ {M : ℕ} (μ : Measure (CPN (M + 1))) [IsProbabilityMeasure μ],
      (∀ U : Matrix.unitaryGroup (Fin (M + 1)) ℂ, Measure.map (fun p ↦ U • p) μ = μ) →
      ∀ (ψ : EuclideanSpace ℂ (Fin (M + 1))), ‖ψ‖ = 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → CPN (M + 1)),
        (∀ n, Measurable (X n)) →
        (∀ n, Measure.map (X n) Pr = μ) →
        (Pairwise fun m n ↦ IndepFun (X m) (X n) Pr) →
        ∀ᵐ ω ∂Pr, ∀ i : Fin (M + 1),
          Tendsto
            (fun m : ℕ ↦
              (∑ k ∈ Finset.range m, Set.indicator (bornCell ψ i) (fun _ ↦ (1 : ℝ)) (X k ω))
                / (m : ℝ))
            atTop (nhds (‖ψ i‖ ^ 2)) :=
  BornVolume.born_frequencies_tendsto_born_weights
