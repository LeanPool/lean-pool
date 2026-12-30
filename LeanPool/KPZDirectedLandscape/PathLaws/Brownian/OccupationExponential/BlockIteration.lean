/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.BlockOccupation
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.ContinuousPaths

/-! The deterministic short-block iteration in [BI-4.2]. -/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Positive block length for the explicit constant in [BI-4.2]. -/
noncomputable def occupationBlockLength (α : ℝ≥0) : ℝ≥0 :=
  ⟨Real.pi / (1 + 4 * (α : ℝ) ^ 2), by positivity⟩

/-- Truncated deterministic block endpoints for [BI-4.2]. -/
noncomputable def occupationBlockEndpoint (T α : ℝ≥0) (k : ℕ) : Iic T :=
  ⟨min ((k : ℝ≥0) * occupationBlockLength α) T, min_le_right _ _⟩

private theorem blockEndpoint_mono (T α : ℝ≥0) : Monotone (occupationBlockEndpoint T α) := by
  intro k l hkl
  exact min_le_min_right T (mul_le_mul (by exact_mod_cast hkl) le_rfl (by positivity) (by
    positivity))

private theorem blockEndpoint_zero (T α : ℝ≥0) : occupationBlockEndpoint T α 0 = ⟨0,
    T.val_nonneg⟩ := by
  apply Subtype.ext
  dsimp only [occupationBlockEndpoint]
  rw [Nat.cast_zero, zero_mul, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)]

private theorem blockEndpoint_step_le (T α : ℝ≥0) (k : ℕ) :
    (occupationBlockEndpoint T α (k + 1)).val - (occupationBlockEndpoint T α k).val
      ≤ occupationBlockLength α := by
  apply (tsub_le_iff_right).mpr
  rw [add_comm (occupationBlockLength α) (occupationBlockEndpoint T α k).val]
  dsimp only [occupationBlockEndpoint]
  change min (((k + 1 : ℕ) : ℝ≥0) * occupationBlockLength α) T ≤
    min ((k : ℝ≥0) * occupationBlockLength α) T + occupationBlockLength α
  by_cases hk : (k : ℝ≥0) * occupationBlockLength α ≤ T
  · rw [min_eq_left hk]
    calc
      _ ≤ ((k + 1 : ℕ) : ℝ≥0) * occupationBlockLength α := min_le_left _ _
      _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · rw [min_eq_right (le_of_not_ge hk)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ occupationBlockLength α
      from bot_le))

private theorem small_of_le_blockLength (α δ : ℝ≥0) (hδ : δ ≤ occupationBlockLength α) :
    (α : ℝ) * Real.sqrt ((δ : ℝ) / Real.pi) ≤ 1 / 2 := by
  have hden : 0 < 1 + 4 * (α : ℝ) ^ 2 := by positivity
  have hδr : (δ : ℝ) ≤ Real.pi / (1 + 4 * (α : ℝ) ^ 2) := hδ
  have hx := (le_div_iff₀ hden).mp hδr
  have hs : ((α : ℝ) * Real.sqrt ((δ : ℝ) / Real.pi)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [show (α : ℝ) ^ 2 * ((δ : ℝ) / Real.pi) = ((α : ℝ) ^ 2 * δ) / Real.pi by ring]
    apply (div_le_iff₀ Real.pi_pos).mpr
    have hmul : 4 * (α : ℝ) ^ 2 * (δ : ℝ) ≤ Real.pi := by
      calc
        _ ≤ (δ : ℝ) + 4 * (α : ℝ) ^ 2 * (δ : ℝ) := le_add_of_nonneg_left δ.val_nonneg
        _ = (δ : ℝ) * (1 + 4 * (α : ℝ) ^ 2) := by ring
        _ ≤ _ := hx
    calc
      (α : ℝ) ^ 2 * (δ : ℝ) = (4 * (α : ℝ) ^ 2 * (δ : ℝ)) / 4 := by ring
      _ ≤ Real.pi / 4 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = _ := by ring
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hs

private theorem blockEndpoint_last (T α : ℝ≥0) :
    occupationBlockEndpoint T α ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊ = ⟨T, le_rfl⟩ := by
  let N := ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊
  have hp : (0 : ℝ) < occupationBlockLength α := by
    change (0 : ℝ) < Real.pi / (1 + 4 * (α : ℝ) ^ 2)
    positivity
  have hceil : (T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi ≤ (N : ℝ) := Nat.le_ceil _
  have hdiv : (T : ℝ) / occupationBlockLength α ≤ (N : ℝ) := by
    change (T : ℝ) / (Real.pi / (1 + 4 * (α : ℝ) ^ 2)) ≤ (N : ℝ)
    convert hceil using 1
    field_simp
  have hle : T ≤ (N : ℝ≥0) * occupationBlockLength α := by
    exact_mod_cast (div_le_iff₀ hp).mp hdiv
  apply Subtype.ext
  exact min_eq_right hle

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- Conditioning successively at the truncated block endpoints gives the
explicit power-of-two bound in [BI-4.2] on continuous paths. -/
theorem brownian_exponential_blocks_continuous
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (hc : ∀ ω, Continuous (fun u => B u ω))
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (α : ℝ≥0) :
    (∫⁻ ω, potentialOccupationExponential α V (fun u => d + B u ω 0) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T α) := by
  let := hB.probability
  let N := ⌈(T : ℝ) * (1 + 4 * (α : ℝ) ^ 2) / Real.pi⌉₊
  have hb (k : ℕ) : (∫⁻ ω, prefixExponential α V B d (occupationBlockEndpoint T α k) ω ∂P) ≤
      (2 : ℝ≥0∞) ^ k := by
    induction k with
    | zero =>
      rw [blockEndpoint_zero]
      simp only [prefixExponential_zero, lintegral_const, measure_univ, one_mul, pow_zero, le_refl]
    | succ k ih =>
      have hst := blockEndpoint_mono T α (Nat.le_succ k)
      have hs := small_of_le_blockLength α
        ((occupationBlockEndpoint T α (k + 1)).val - (occupationBlockEndpoint T α k).val)
        (blockEndpoint_step_le T α k)
      calc
        _ ≤ 2 * ∫⁻ ω, prefixExponential α V B d (occupationBlockEndpoint T α k) ω ∂P :=
          expected_prefixExponential_step hB hc V hV hmass d α _ _ hst hs
        _ ≤ 2 * (2 : ℝ≥0∞) ^ k := mul_le_mul le_rfl ih (by positivity) (by positivity)
        _ = _ := by rw [pow_succ, mul_comm]
  have hN := hb N
  rw [show occupationBlockEndpoint T α N = ⟨T, le_rfl⟩ from blockEndpoint_last T α] at hN
  have hcast : ENNReal.ofReal (occupationExponentialBound T α) = (2 : ℝ≥0∞) ^ N := by
    unfold occupationExponentialBound
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    change (ENNReal.ofReal (2 : ℝ)) ^ N = (2 : ℝ≥0∞) ^ N
    norm_num
  rw [hcast]
  exact hN

/-- Restricting to a measurable full event of continuous paths transfers
the deterministic block iteration to arbitrary Brownian realizations in
[BI-4.2]. -/
theorem brownian_exponential_blocks
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (α : ℝ≥0) :
    (∫⁻ ω, potentialOccupationExponential α V (fun u => d + B u ω 0) ∂P) ≤
      ENNReal.ofReal (occupationExponentialBound T α) := by
  obtain ⟨S, hfull, hS, hsub⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset hB.continuous
  obtain ⟨F, _, hmp, hgood⟩ := brownian_on_full_event hB S hS hfull
  have hc : ∀ ω : S, Continuous (fun u => B u ω) := fun ω => hsub ω.property
  have hb := brownian_exponential_blocks_continuous hgood hc V hV hmass d α
  exact (hmp.lintegral_comp_emb (MeasurableEmbedding.subtypeVal hS)
    (fun ω => potentialOccupationExponential α V (fun u => d + B u ω 0))).symm.trans_le hb

end PathLaws.OccupationExponential
