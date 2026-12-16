/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExtractionAuxBasic
import Mathlib.Tactic

/-!
# Helper lemmas for `extraction`: the failure events and the choice of `D_n`

* `fail2_le`: the failure set of `E2` (`maxMarkedCells ≤ τ N / n³`) has world law at most `τ`, from
a bound `τ²` on the
  mean by Markov's inequality.
* `fail3_le`: the failure set of `E3` (`maxCutExcessTail ≤ t`) has world law at most `D`, from a
bound `R / t ≤ D`.
* `D_package`: the null sequence `D_n = √(C₁ κ_n) + 1/n` with the arithmetic of the tail bound of
`cutExcess_tailSum`
  at `u = λ n / (β + n^{9/10})`, uniformly over the values `1 ≤ β ≤ B n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}

/-- The failure set of `E2` has small world law. -/
theorem fail2_le (g : RoadGeometry f) (n : ℕ+) (CK A Nn : ℕ) (τ : ℝ) (hτ : 0 < τ) (hNn : 1 ≤ Nn)
    (hint : ∫⁻ ω, maxMarkedCells g n CK ω (A * Nn) ∂P ≤ ENNReal.ofReal (τ ^ 2 * (Nn : ℝ) / (n : ℝ)
      ^ 3))
    (U : PrivateField) (Λ : Type) :
    letI := worldMeasurableSpace U Λ
    worldLaw P U Λ {x : World U Λ | ¬ maxMarkedCells g n CK x.1 (A * Nn) ≤
      ENNReal.ofReal (τ * (Nn : ℝ) / (n : ℝ) ^ 3)} ≤ ENNReal.ofReal τ := by
  let := worldMeasurableSpace U Λ
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hN : (0 : ℝ) < Nn := by exact_mod_cast hNn
  have ht : 0 < τ * (Nn : ℝ) / (n : ℝ) ^ 3 := by positivity
  have hset : {x : World U Λ | ¬ maxMarkedCells g n CK x.1 (A * Nn) ≤
      ENNReal.ofReal (τ * (Nn : ℝ) / (n : ℝ) ^ 3)} =
      Prod.fst ⁻¹' {ω : Config | ENNReal.ofReal (τ * (Nn : ℝ) / (n : ℝ) ^ 3) < maxMarkedCells g n
        CK ω (A * Nn)} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, not_le]
  rw [hset]
  refine (worldLaw_fst_le U Λ _).trans ((markov_ofReal P (measurable_maxMarkedCells g n CK (A *
    Nn)) ht hint).trans ?_)
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

/-- The failure set of `E3` has small world law. -/
theorem fail3_le {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (ap : AccessParams) (u t R D :
  ℝ) (L : ℕ)
    (ht : 0 < t)
    (hint : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∫⁻ x, maxCutExcessTail π ap x u L ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal R)
    (hRt : R / t ≤ D) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    worldLaw P π.U (Bool × ℤ) {x : World π.U (Bool × ℤ) | ¬ maxCutExcessTail π ap x u L ≤
      ENNReal.ofReal t} ≤
      ENNReal.ofReal D := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hset : {x : World π.U (Bool × ℤ) | ¬ maxCutExcessTail π ap x u L ≤ ENNReal.ofReal t} =
      {x | ENNReal.ofReal t < maxCutExcessTail π ap x u L} := by
    ext x
    simp only [mem_ofPred_eq, not_le]
  rw [hset]
  exact (markov_ofReal _ (measurable_maxCutExcessTail π ap u L) ht hint).trans
    (ENNReal.ofReal_le_ofReal hRt)

/-- The null sequence `D_n` for `E3` and the arithmetic of the tail bound. -/
theorem D_package (B : ℕ+ → ℝ) (hB : Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0)) (CT lam :
  ℝ) (A₀ : ℕ)
    (hCT : 0 ≤ CT) (hlam : 0 < lam) :
    ∃ D : ℕ+ → ℝ, (∀ n, 0 < D n) ∧ Tendsto D atTop (𝓝 0) ∧ ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ β : ℝ, 1 ≤
      β → β ≤ B n →
      1 ≤ lam * (n : ℝ) / (β + (n : ℝ) ^ (9 / 10 : ℝ)) ∧ ∀ Nn : ℕ, 1 ≤ Nn →
        CT * (((A₀ * Nn : ℕ) : ℝ) + 1) * (lam * (n : ℝ) / (β + (n : ℝ) ^ (9 / 10 : ℝ))) ^ (1 - ((24
          : ℕ) : ℝ) / 2) /
          (D n * (Nn : ℝ) * β / (β + (n : ℝ) ^ (9 / 10 : ℝ))) ≤ D n := by
  let κ : ℕ+ → ℝ := fun n => 2 ^ 12 * ((B n / (n : ℝ)) ^ 11 + (n : ℝ) ^ (-(1 / 5 : ℝ)))
  let C₁ : ℝ := CT * ((A₀ : ℝ) + 1) / lam ^ 11
  have hC₁ : 0 ≤ C₁ := by positivity
  have hn := ExtractionCoarseAux.tendsto_pnat_real
  have h1' : Tendsto (fun n : ℕ+ => ((n : ℝ))⁻¹) atTop (𝓝 0) := hn.inv_tendsto_atTop
  have h1 : Tendsto (fun n : ℕ+ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact h1'
  have h5 : Tendsto (fun n : ℕ+ => (n : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hn
  have h10 : Tendsto (fun n : ℕ+ => (n : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hκ : Tendsto κ atTop (𝓝 0) := by
    have h11 : Tendsto (fun n : ℕ+ => (B n / (n : ℝ)) ^ 11) atTop (𝓝 ((0 : ℝ) ^ 11)) := hB.pow 11
    have := (h11.add h5).const_mul ((2 : ℝ) ^ 12)
    rw [show (2 : ℝ) ^ 12 * ((0 : ℝ) ^ 11 + 0) = 0 by norm_num] at this
    exact this
  have hsq : Tendsto (fun n : ℕ+ => Real.sqrt (C₁ * κ n)) atTop (𝓝 0) := by
    have hk' : Tendsto (fun n : ℕ+ => C₁ * κ n) atTop (𝓝 0) := by
      simpa using hκ.const_mul C₁
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hk'
    rw [Real.sqrt_zero] at h0
    exact h0
  refine ⟨fun n => Real.sqrt (C₁ * κ n) + 1 / (n : ℝ), fun n => ?_, by simpa using hsq.add h1, ?_⟩
  · have : 0 < 1 / (n : ℝ) := by positivity
    have := Real.sqrt_nonneg (C₁ * κ n)
    linarith
  have hev1 : ∀ᶠ n : ℕ+ in atTop, B n / (n : ℝ) ≤ lam / 2 :=
    hB.eventually (eventually_le_nhds (by linarith))
  have hev2 : ∀ᶠ n : ℕ+ in atTop, (n : ℝ) ^ (-(1 / 10 : ℝ)) ≤ lam / 2 :=
    h10.eventually (eventually_le_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
  refine ⟨N, fun n hnN β hβ hβB => ?_⟩
  obtain ⟨hB1, hB2⟩ := hN n hnN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hn0 : (0 : ℝ) < n := by linarith
  have hs0 : 0 < (n : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hs : (n : ℝ) ^ (9 / 10 : ℝ) = n * (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
    have := Real.rpow_add hn0 1 (-(1 / 10 : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]
    norm_num
  have hβ0 : 0 < β := by linarith
  refine ⟨?_, fun Nn hNn => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h1' : β ≤ lam / 2 * n := by
      have := (div_le_iff₀ hn0).1 hB1
      linarith
    have h2' : (n : ℝ) ^ (9 / 10 : ℝ) ≤ lam / 2 * n := by
      rw [hs]
      nlinarith
    linarith
  · have hDpos : 0 < Real.sqrt (C₁ * κ n) + 1 / (n : ℝ) := by
      have : 0 < 1 / (n : ℝ) := by positivity
      have := Real.sqrt_nonneg (C₁ * κ n)
      linarith
    refine ratio_le hCT hlam hn1 hβ hβB hNn hDpos ?_
    change C₁ * κ n ≤ (Real.sqrt (C₁ * κ n) + 1 / (n : ℝ)) ^ 2
    have h0 : 0 < 1 / (n : ℝ) := by positivity
    by_cases hx : 0 ≤ C₁ * κ n
    · have := Real.sq_sqrt hx
      have := Real.sqrt_nonneg (C₁ * κ n)
      nlinarith
    · rw [not_le] at hx
      have : Real.sqrt (C₁ * κ n) = 0 := Real.sqrt_eq_zero_of_nonpos hx.le
      rw [this]
      nlinarith

end AhlbergHoffman.Strict.Improvement.ExtractionAux
