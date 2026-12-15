/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockComparison
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockPriceIntegrableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.FirstSumMeanAux

/-! # Integration of the comparison at a single cutoff -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace AhlbergHoffman.Strict.Improvement.CutoffComparisonMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Finite selection of the two actual endpoints preserves integrability of a sum. -/
theorem selected_sum_integrable (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
    (Y : ℤ → World π.U BlockLabel → ℝ) :
    letI := worldMeasurableSpace π.U BlockLabel
    (∀ j, Measurable (crossingCost π L φ j)) →
    (∀ j, Measurable (Y j)) →
    (∀ j, Integrable (Y j) (worldLaw P π.U BlockLabel)) →
    Integrable (fun x => ∑ i ∈ Finset.Ico (selectedEnd π L φ m x)
      (selectedEnd π L φ (m + 1) x), Y i x) (worldLaw P π.U BlockLabel) := by
  let := worldMeasurableSpace π.U BlockLabel
  intro hZ hYm hYi
  have h := BlockPriceIntegrableAux.finite_select _
    (BlockPriceIntegrableAux.measurable_selectedPair π L φ m hZ)
    (fun c x => ∑ i ∈ Finset.Ico (pairEnds L m c).1 (pairEnds L m c).2, Y i x)
    (fun c => Finset.measurable_sum _ (fun i _ => hYm i))
    (fun c => integrable_finsetSum _ (fun i _ => hYi i))
  simpa only [pairEnds_selectedPair] using h.2

/-- Expectations of the comparison, enlarging only the nonnegative counting term. -/
theorem phase_comparison {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ)
    {Q M : ℝ} (hQ : 0 ≤ Q) (hM : 0 < M) :
    letI := worldMeasurableSpace π.U BlockLabel
    (∀ j, Measurable (crossingCost π L φ j)) →
    (∀ j, Integrable (crossingCost π L φ j) (worldLaw P π.U BlockLabel)) →
    Integrable (blockPrice π L φ m) (worldLaw P π.U BlockLabel) →
    let A := fun x => ∑ i ∈ Finset.Ico (selectedEnd π L φ m x)
      (selectedEnd π L φ (m + 1) x), capClip Q M (crossingCost π L φ i x)
    let H := fun x => if M < offerCost π L φ m (selectedPair π L φ m x) x then
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x),
        (if M < crossingCost π L φ i x then max (crossingCost π L φ i x) 0 else 0)
      else 0
    Integrable H (worldLaw P π.U BlockLabel) ∧
      (∫ x, blockPrice π L φ m x ∂(worldLaw P π.U BlockLabel)) ≤
        (∫ x, A x ∂(worldLaw P π.U BlockLabel)) +
        (∫ x, H x ∂(worldLaw P π.U BlockLabel)) +
        (1 + ((blockLength L : ℝ) + (blockShift L : ℝ)) * Q) * M *
          ∑ i ∈ Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L),
            (worldLaw P π.U BlockLabel {x | M < crossingCost π L φ i x}).toReal := by
  classical
  let := worldMeasurableSpace π.U BlockLabel
  let := π.U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (π.U.law j) := π.U.probability
  have : IsProbabilityMeasure (worldLaw P π.U BlockLabel) := by
    unfold worldLaw
    infer_instance
  intro hZm hZi hV A H
  let ν := worldLaw P π.U BlockLabel
  let S := Finset.Ico (m * blockLength L) ((m + 1) * blockLength L + blockShift L)
  let D := (1 + ((blockLength L : ℝ) + (blockShift L : ℝ)) * Q) * M
  let C := fun x => ∑ i ∈ S, (if M < crossingCost π L φ i x then (1 : ℝ) else 0)
  have hA : Integrable A ν := selected_sum_integrable π L φ m _ hZm
    (fun i => (FirstSumMeanAux.measurable_capClip Q M).comp (hZm i))
    (fun i => FirstSumMeanAux.integrable_of_bound
      ((FirstSumMeanAux.measurable_capClip Q M).comp (hZm i)) (C := M + Q * M) (fun x => by
        obtain ⟨hlo, hhi⟩ := capClip_mem_Icc hQ hM.le (crossingCost π L φ i x)
        have hQM := mul_nonneg hQ hM.le
        exact abs_le.mpr ⟨by linarith only [hlo, hM], by linarith only [hhi, hQM]⟩))
  have htailm : ∀ i, Measurable (fun x => if M < crossingCost π L φ i x then
      max (crossingCost π L φ i x) 0 else 0) := fun i =>
    Measurable.ite (measurableSet_lt (measurable_const : Measurable (fun _ : World π.U BlockLabel
      => M)) (hZm i))
      ((hZm i).max measurable_const) measurable_const
  have htaili : ∀ i, Integrable (fun x => if M < crossingCost π L φ i x then
      max (crossingCost π L φ i x) 0 else 0) ν := fun i => by
    apply ((hZi i).pos_part.indicator (measurableSet_lt (measurable_const : Measurable (fun _ :
      World π.U BlockLabel => M)) (hZm i))).congr
    filter_upwards [] with x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hH : Integrable H ν := by
    have h := BlockPriceIntegrableAux.finite_select _
      (BlockPriceIntegrableAux.measurable_selectedPair π L φ m hZm)
      (fun c x => if M < offerCost π L φ m c x then
        ∑ i ∈ Finset.Ico (pairEnds L m c).1 (pairEnds L m c).2,
          (if M < crossingCost π L φ i x then max (crossingCost π L φ i x) 0 else 0) else 0)
      (fun c => Measurable.ite
        (measurableSet_lt (measurable_const : Measurable (fun _ : World π.U BlockLabel =>
          M)) (OfferIndependenceAux.measurable_offerCost hPF π L φ m c))
        (Finset.measurable_sum _ (fun i _ => htailm i)) measurable_const)
      (fun c => by
        apply ((integrable_finsetSum (Finset.Ico (pairEnds L m c).1 (pairEnds L m c).2) (fun i _ =>
          htaili i)).indicator
          (measurableSet_lt (measurable_const : Measurable (fun _ : World π.U BlockLabel =>
            M)) (OfferIndependenceAux.measurable_offerCost hPF π L φ m c))).congr
        filter_upwards [] with x
        simp only [Set.indicator_apply, Set.mem_ofPred_eq])
    simpa only [pairEnds_selectedPair] using h.2
  have hci : ∀ i, Integrable (fun x => if M < crossingCost π L φ i x then (1 : ℝ) else 0) ν := by
    intro i
    apply ((integrable_const (1 : ℝ)).indicator (measurableSet_lt (measurable_const : Measurable
      (fun _ : World π.U BlockLabel => M)) (hZm i))).congr
    filter_upwards [] with x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hC : Integrable C ν := integrable_finsetSum _ (fun i _ => hci i)
  have hD : 0 ≤ D := by dsimp [D]; unfold blockLength blockShift; positivity
  have hpt : ∀ x, blockPrice π L φ m x ≤ A x + H x + D * C x := by
    intro x
    let I := Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x)
    have hs : I ⊆ S := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      rcases selectedEnd_mem π L φ m x with h | h <;>
        rcases selectedEnd_mem π L φ (m + 1) x with h' | h' <;>
          apply Finset.mem_Ico.mpr <;> dsimp [blockShift] at * <;> constructor <;> omega
    have hc : I.card ≤ (blockLength L + blockShift L).toNat := by
      apply (Finset.card_le_card hs).trans
      simp only [S, Int.card_Ico]
      have : (m + 1) * blockLength L + blockShift L - m * blockLength L =
        blockLength L + blockShift L := by ring
      rw [this]
    have hz : 0 ≤ blockLength L + blockShift L := by unfold blockLength blockShift; positivity
    have hcast : ((blockLength L + blockShift L).toNat : ℝ) =
        (blockLength L : ℝ) + (blockShift L : ℝ) := by
      have hi := Int.toNat_of_nonneg hz
      exact_mod_cast hi
    have h := blockComparison I (fun i => crossingCost π L φ i x)
      (offerCost π L φ m (selectedPair π L φ m x) x) Q M _ hc hQ hM
    rw [hcast] at h
    have hcount : (∑ i ∈ I, (if M < crossingCost π L φ i x then (1 : ℝ) else 0)) ≤ C x :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by
        intro i _ _
        split_ifs <;> positivity)
    exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcount hD))
  refine ⟨hH, ?_⟩
  have h := integral_mono hV ((hA.add hH).add (hC.const_mul D)) hpt
  change (∫ x, blockPrice π L φ m x ∂ν) ≤ ∫ x, A x + H x + D * C x ∂ν at h
  have headd : (∫ x, A x + H x + D * C x ∂ν) =
      (∫ x, A x ∂ν) + (∫ x, H x ∂ν) + D * ∫ x, C x ∂ν := by
    calc
      _ = (∫ x, A x + H x ∂ν) + ∫ x, D * C x ∂ν := integral_add (hA.add hH) (hC.const_mul D)
      _ = _ := by rw [integral_add hA hH, integral_const_mul]
  rw [headd] at h
  dsimp only [C] at h
  rw [integral_finsetSum _ (fun i _ => hci i)] at h
  have he : ∀ i, (∫ x, (if M < crossingCost π L φ i x then (1 : ℝ) else 0) ∂ν) =
      (ν {x | M < crossingCost π L φ i x}).toReal := by
    intro i
    calc
      _ = ∫ x, ({x | M < crossingCost π L φ i x} : Set _).indicator (fun _ => (1 : ℝ)) x ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      _ = _ := integral_indicator_one (μ := ν) (measurableSet_lt (measurable_const : Measurable
        (fun _ : World π.U BlockLabel => M)) (hZm i))
  simpa only [he] using h

/-- Convert the lower-integral estimate to the ordinary phase average. -/
theorem average_integral_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {q : ℕ} (hq : 0 < q) (H : ℕ → Ω → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ a ∈ Finset.range q, Integrable (H a) ν)
    (hn : ∀ a ∈ Finset.range q, ∀ x, 0 ≤ H a x)
    (hb : (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q,
      ∫⁻ x, ENNReal.ofReal (H a x) ∂ν ≤ ENNReal.ofReal C) :
    (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, ∫ x, H a x ∂ν ≤ C := by
  have hn' : ∀ a ∈ Finset.range q, 0 ≤ ∫ x, H a x ∂ν :=
    fun a ha => integral_nonneg (hn a ha)
  have he : ENNReal.ofReal ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, ∫ x, H a x ∂ν) =
      (q : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.range q, ∫⁻ x, ENNReal.ofReal (H a x) ∂ν := by
    rw [ENNReal.ofReal_mul (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hq), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg hn']
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    exact ofReal_integral_eq_lintegral_ofReal (hi a ha) (Filter.Eventually.of_forall (hn a ha))
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp (he.trans_le hb)

/-- Distribute the finite phase average and interchange its two finite sums. -/
theorem average_comparison {q : ℕ} {I : Finset ℤ} {V A H : ℕ → ℝ}
    {p : ℕ → ℤ → ℝ} {b C D : ℝ}
    (h : ∀ a ∈ Finset.range q, V a ≤ b * A a + H a + D * ∑ i ∈ I, p a i)
    (hH : (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, H a ≤ C) :
    (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, V a ≤
      b * ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, A a) + C +
        D * ∑ i ∈ I, (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, p a i := by
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (show 0 ≤ 1 / (q : ℝ) by positivity)
  have he : (1 / (q : ℝ)) * ∑ a ∈ Finset.range q,
      (b * A a + H a + D * ∑ i ∈ I, p a i) =
      b * ((1 / (q : ℝ)) * ∑ a ∈ Finset.range q, A a) +
        (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, H a +
        D * ∑ i ∈ I, (1 / (q : ℝ)) * ∑ a ∈ Finset.range q, p a i := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range q) (t := I)]
    ring
  rw [he] at hs
  exact hs.trans (add_le_add (add_le_add (le_refl _) hH) (le_refl _))

end AhlbergHoffman.Strict.Improvement.CutoffComparisonMeanAux
