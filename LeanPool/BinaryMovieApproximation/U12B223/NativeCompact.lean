/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.EndpointMixture
public import LeanPool.BinaryMovieApproximation.U12B220.ProxyPrice
public import LeanPool.BinaryMovieApproximation.U12B203.SelectedBinPrice

/-! The compactified finite witness is the original native physical
selected overlap with its true CP49 spectrum and genuine D0 budget.
No conditional normalizing of the selected event is introduced. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory A62U12.Path
open A62U12.Ideal hiding Film
open U12B169 U12B182 U12B191 U12B197 U12B203 U12B206 U12B213 U12B216 U12B220
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

include law in
theorem native_selected_compact_witness (seed : X) (d : X → Bool) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (rp : 0 < ∑ i : Inside d, entering C d i) :
    let r := ∑ i : Inside d, entering C d i
    let V := P.map (U12B213.colorFilm (opp d))
    ∃ F W : FiniteMeasure ℝ≥0∞,
      W.mass ≤ 1 ∧
        (∀ D : Set ℝ≥0∞,
            MeasurableSet D →
              (F : Measure ℝ≥0∞).real D = observedBin V hk G (ENNReal.ofReal ⁻¹' D) r) ∧
          (compactMixture W : Measure ℝ≥0∞) ≤ (F : Measure ℝ≥0∞) ∧
            finiteLLR (F : Measure ℝ≥0∞) (compactMixture W : Measure ℝ≥0∞) ∧
              r * logEntropy (F : Measure ℝ≥0∞) (compactMixture W : Measure ℝ≥0∞) ≤
                (k : ℝ) * dissipation C := by
  dsimp only
  let r : ℝ≥0 := ⟨∑ i : Inside d, entering C d i, rp.le⟩
  let F := r⁻¹ • physicalSelected d (2 * k - 1) G (sampledAnchor C P law seed d)
  let H := gatedCenter d k (chosen d k G) (r⁻¹ • overlap C d k)
  have S : selectedPriceSpec C d k r F H :=
    original_physical_duration_price C P law seed d k hk rp mG
  have hf := S.2.2.1
  let _ : IsFiniteMeasure F := ⟨hf.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure H :=
    ⟨(Measure.le_iff.mp S.2.1 univ MeasurableSet.univ).trans_lt
        (hf.trans_lt ENNReal.one_lt_top)⟩
  obtain ⟨weight, lam, wn, lp, wm, e⟩ :=
    original_selected_exponential_mixture C P law seed d hk rp mG
  let F' : FiniteMeasure ℝ≥0∞ := ⟨F.map ENNReal.ofReal, inferInstance⟩
  let W := compactAtoms weight lam
  have Wm : W.mass ≤ 1 := by
    apply ENNReal.coe_le_coe.mp
    change (↑(((W : Measure ℝ≥0∞) univ).toNNReal) : ℝ≥0∞) ≤ 1
    rw [ENNReal.coe_toNNReal (measure_ne_top _ _), compactAtoms_total weight lam wn]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal wm
  have eq : (compactMixture W : Measure ℝ≥0∞) = H.map ENNReal.ofReal := by
    change H = atomicExpMixture weight lam at e
    rw [e]
    exact compactAtoms_matches_native weight lam lp
  have dom : (compactMixture W : Measure ℝ≥0∞) ≤ (F' : Measure ℝ≥0∞) := by
    rw [eq]
    exact Measure.map_mono S.2.1 ENNReal.measurable_ofReal
  have cost := log_entropy_map ENNReal.measurable_ofReal S.1
  rw [← eq] at cost
  refine ⟨F', W, Wm, ?_, dom, cost.1, ?_⟩
  · intro D mD
    change ((F.map ENNReal.ofReal) D).toReal = _
    rw [Measure.map_apply ENNReal.measurable_ofReal mD]
    exact
      native_selected_bin_normalized C P law seed d hk mG
        (mD.preimage ENNReal.measurable_ofReal) rp
  · exact (mul_le_mul_of_nonneg_left cost.2 rp.le).trans S.2.2.2.2

end
end U12B223
