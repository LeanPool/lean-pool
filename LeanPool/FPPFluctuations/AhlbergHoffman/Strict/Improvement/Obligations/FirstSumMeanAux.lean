/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Block
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstSumMeanAuxBasic

/-!
# Helpers for `firstSum_mean`: the first sum of the comparison

Source: Part V, Section 9.4.

The translation `T` of the master world of `blockTranslation` with `Z_{i + b}(x) = Z_i(T x)` carries
the end
sums `K_{h₀ + b}(x) = K_{h₀}(T x)` (`endSum_translate`), hence the selected ends
`t_{m+1}(x) = t_m(T x) + b` (`selectedEnd_succ_translate`). With the measurability of the column
costs
(`crossingCost_abs_mean`) the abstract computation of `FirstSumMeanAuxBasic` applies to the capped
costs
`Y_i = w_M(Z_i)`: `firstSum_mean_of_translation`.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.FirstSumMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The clipped cost `w_M` is measurable. -/
theorem measurable_capClip (Q M : ℝ) : Measurable (capClip Q M) := by
  unfold capClip
  fun_prop

/-- The end sum `K_{h₀ + b}(x)` is `K_{h₀}(y)` when `Z_{i + b}(x) = Z_i(y)` for all `i`. -/
theorem endSum_translate (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (h₀ : ℤ) {x y : World π.U BlockLabel}
    (hxy : ∀ i, crossingCost π L φ (i + blockLength L) x = crossingCost π L φ i y) :
    endSum π L φ (h₀ + blockLength L) x = endSum π L φ h₀ y := by
  unfold endSum
  rw [show h₀ + blockLength L - blockR L = (h₀ - blockR L) + blockLength L by ring,
    show h₀ + blockLength L + blockR L = (h₀ + blockR L) + blockLength L by ring,
    ← Finset.map_add_right_Icc, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by simp only [addRightEmbedding_apply, hxy i]

/-- The selected end `t_{m+1}(x)` is `t_m(y) + b` when `Z_{i + b}(x) = Z_i(y)` for all `i`. -/
theorem selectedEnd_succ_translate (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) {x y : World π.U
  BlockLabel}
    (hxy : ∀ i, crossingCost π L φ (i + blockLength L) x = crossingCost π L φ i y) :
    selectedEnd π L φ (m + 1) x = selectedEnd π L φ m y + blockLength L := by
  have e1 : (m + 1) * blockLength L = m * blockLength L + blockLength L := by ring
  have e2 : m * blockLength L + blockShift L + blockLength L =
      (m * blockLength L + blockLength L) + blockShift L := by ring
  have h1 := endSum_translate π L φ (m * blockLength L) hxy
  have h2 := endSum_translate π L φ (m * blockLength L + blockShift L) hxy
  rw [e2] at h2
  unfold selectedEnd
  rw [e1, h1, h2]
  split_ifs <;> ring

/-- The end sums and the selected ends are measurable when the column costs are. -/
theorem measurable_selectedEnd (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
    [MeasurableSpace (World π.U BlockLabel)]
    (hmeas : ∀ j, Measurable (crossingCost π L φ j)) : Measurable (selectedEnd π L φ m) := by
  have hK : ∀ h₀, Measurable (endSum π L φ h₀) := fun h₀ =>
    Finset.measurable_sum _ fun i _ => (hmeas i).max measurable_const
  unfold selectedEnd
  exact Measurable.ite (measurableSet_le (hK _) (hK _)) measurable_const measurable_const

/-- The mean of the capped first sum over `[t_m, t_{m+1})` is `b` times the mean of one capped
crossing cost, given the
measurability of the column costs and the translations of `blockTranslation` (`k` columns,
  and one whole block). -/
theorem firstSum_mean_of_translation (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) {Q M : ℝ}
    (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hmeas : letI := worldMeasurableSpace π.U BlockLabel
      ∀ j : ℤ, Measurable (crossingCost π L φ j))
    (hT₁ : letI := worldMeasurableSpace π.U BlockLabel
      ∀ k : ℤ, ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ i : ℤ,
          crossingCost π L φ (i + k) x = crossingCost π L φ i (T x))
    (hT₂ : letI := worldMeasurableSpace π.U BlockLabel
      ∃ T : World π.U BlockLabel → World π.U BlockLabel,
        MeasurePreserving T (worldLaw P π.U BlockLabel) (worldLaw P π.U BlockLabel) ∧
        ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
          (∀ i : ℤ, crossingCost π L φ (i + 1 * blockLength L) x = crossingCost π L φ i (T x)) ∧
          ∀ (m : ℤ) (c : Fin 4), offerCost π L φ (m + 1) c x = offerCost π L φ m c (T x)) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∫ x, ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
        capClip Q M (crossingCost π L φ i x) ∂(worldLaw P π.U BlockLabel) =
      (blockLength L : ℝ) * ∫ x, capClip Q M (crossingCost π L φ 0 x) ∂(worldLaw P π.U BlockLabel)
      := by
  let := worldMeasurableSpace π.U BlockLabel
  let := π.U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have hprob : IsProbabilityMeasure (worldLaw P π.U BlockLabel) := by
    unfold worldLaw
    infer_instance
  have hQM : 0 ≤ Q * M := mul_nonneg hQ hM
  have hY : ∀ i, Measurable (fun x => capClip Q M (crossingCost π L φ i x)) := fun i =>
    (measurable_capClip Q M).comp (hmeas i)
  have hB : ∀ i x, |capClip Q M (crossingCost π L φ i x)| ≤ M + Q * M := by
    intro i x
    obtain ⟨h₁, h₂⟩ := capClip_mem_Icc hQ hM (crossingCost π L φ i x)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmean : ∀ i, ∫ x, capClip Q M (crossingCost π L φ i x) ∂(worldLaw P π.U BlockLabel) =
      ∫ x, capClip Q M (crossingCost π L φ 0 x) ∂(worldLaw P π.U BlockLabel) := by
    intro i
    obtain ⟨T, hT, hae⟩ := hT₁ i
    have hcongr : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), capClip Q M (crossingCost π L φ i x) =
        (fun y => capClip Q M (crossingCost π L φ 0 y)) (T x) := by
      filter_upwards [hae] with x hx
      simp only [← hx 0, zero_add]
    rw [integral_congr_ae hcongr]
    exact integral_comp_eq hT (hY 0).aestronglyMeasurable
  have hτ : ∀ m', Measurable (selectedEnd π L φ m') := fun m' => measurable_selectedEnd π L φ m'
    hmeas
  have hbs : 0 ≤ blockShift L := by unfold blockShift; positivity
  have hsb : blockShift L ≤ blockLength L := by unfold blockShift blockLength; omega
  have hτc : ∀ x, selectedEnd π L φ m x = m * blockLength L ∨
      selectedEnd π L φ m x = m * blockLength L + blockShift L := fun x => selectedEnd_mem π L φ m x
  have hτc' : ∀ x, selectedEnd π L φ (m + 1) x = m * blockLength L + blockLength L ∨
      selectedEnd π L φ (m + 1) x = m * blockLength L + blockLength L + blockShift L := by
    intro x
    have e : (m + 1) * blockLength L = m * blockLength L + blockLength L := by ring
    have := selectedEnd_mem π L φ (m + 1) x
    rwa [e] at this
  obtain ⟨T, hT, hae⟩ := hT₂
  have hrel : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), selectedEnd π L φ (m + 1) x =
      selectedEnd π L φ m (T x) + blockLength L ∧
      ∀ i, capClip Q M (crossingCost π L φ (i + blockLength L) x) =
        capClip Q M (crossingCost π L φ i (T x)) := by
    filter_upwards [hae] with x hx
    have hx' : ∀ i, crossingCost π L φ (i + blockLength L) x = crossingCost π L φ i (T x) := by
      intro i
      simpa using hx.1 i
    exact ⟨selectedEnd_succ_translate π L φ m hx', fun i => by rw [hx' i]⟩
  exact integral_firstSum_eq hY hB hmean hbs hsb (hτ m) (hτ (m + 1)) hτc hτc' hT hrel

end AhlbergHoffman.Strict.Improvement.FirstSumMeanAux
