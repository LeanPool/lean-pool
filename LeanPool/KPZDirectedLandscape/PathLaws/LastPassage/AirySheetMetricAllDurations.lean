/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBinaryScaleTransfer
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMeasurableComposition

/-! # Airy sheet metric all durations -/

@[expose] public section

open Set

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)

/-- Positive duration scaling preserves simultaneous square-window attainment,
using `sheetSeamMaximizers_scaleField` (DOV Proposition 9.2). -/
theorem scaleField_square_maximizers {c : ℝ} (hc : 0 < c)
    (q : Sheet × Sheet)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, scaleField c q.1 (p.1, v) + scaleField c q.2 (v, p.2) ≤
          scaleField c q.1 (p.1, w) + scaleField c q.2 (w, p.2) := by
  let u := c ^ ((2 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hc _
  intro m
  -- Enclose the inverse-dilated endpoint square in an integer square.
  obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) / u)
  obtain ⟨J, hJ⟩ := h k
  obtain ⟨N, hN⟩ := exists_nat_gt (u * J)
  refine ⟨N, ?_⟩
  rintro ⟨x, z⟩ hp
  have hp' : (x / u, z / u) ∈ airySheetEndpointSquare k := by
    change |x / u| ≤ k ∧ |z / u| ≤ k
    change |x| ≤ m ∧ |z| ≤ m at hp
    constructor
    · rw [abs_div, abs_of_pos hu]
      exact (div_le_div_of_nonneg_right hp.1 hu.le).trans hk.le
    · rw [abs_div, abs_of_pos hu]
      exact (div_le_div_of_nonneg_right hp.2 hu.le).trans hk.le
  obtain ⟨w, hw, hmax⟩ := hJ (x / u, z / u) hp'
  -- Dilate the maximizing seam and its uniform window together.
  have hmem : u * w ∈ sheetSeamMaximizers
      (fun p => scaleField c q.1 p) (fun p => scaleField c q.2 p) (x, z) := by
    rw [sheetSeamMaximizers_scaleField hc]
    exact ⟨w, hmax, rfl⟩
  refine ⟨u * w, ⟨?_, ?_⟩, hmem⟩
  · have := mul_le_mul_of_nonneg_left hw.1 hu.le
    linarith
  · have := mul_le_mul_of_nonneg_left hw.2 hu.le
    linarith

/-- The canonical composer intertwines positive scaling on pairs with uniform
attained windows and extrema, by `scaleField_attained_composition` and
`airySheetMeasurableComposition_eq_of_maximizers` (DOV Proposition 9.2). -/
theorem scaleField_measurableComposition_of_maximizers {c : ℝ} (hc : 0 < c)
    (q : Sheet × Sheet)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
      ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2))
    (left : ℝ × ℝ → ℝ)
    (hl : ∀ p, left p ∈ sheetSeamMaximizers (fun p => q.1 p) (fun p => q.2 p) p) :
    airySheetMeasurableComposition (scaleField c q.1, scaleField c q.2) =
      scaleField c (airySheetMeasurableComposition q) := by
  -- The unit composer is the attained maximum at each endpoint.
  have hP : ∀ x z, (∀ y, q.1 (x, y) + q.2 (y, z) ≤
      airySheetMeasurableComposition q (x, z)) ∧
      ∃ y, airySheetMeasurableComposition q (x, z) = q.1 (x, y) + q.2 (y, z) := by
    intro x z
    have hm := hl (x, z)
  -- On the unit event, attained maximizers identify the two composers.
    have heq := airySheetMeasurableComposition_eq_of_maximizers q h (x, z) (left (x, z)) hm
    exact ⟨fun y => heq ▸ hm y, ⟨left (x, z), heq⟩⟩
  -- Transfer the attained parent and compare it with the scaled canonical composer.
  have hs := scaleField_attained_composition hc q.1 q.2 (airySheetMeasurableComposition q) hP
  have hw := scaleField_square_maximizers hc q h
  ext ⟨x, z⟩
  obtain ⟨hupper, w, heq⟩ := hs x z
  apply (airySheetMeasurableComposition_eq_of_maximizers _ hw (x, z) w ?_).trans heq.symm
  intro v
  exact (hupper v).trans_eq heq

private theorem measurable_scaleField_all (c : ℝ) : Measurable (scaleField c) := by
  exact ((ContinuousMap.continuous_precomp (Z := ℝ)
    ⟨fun p : ℝ × ℝ => (p.1 * c ^ (-(2 : ℝ) / 3), p.2 * c ^ (-(2 : ℝ) / 3)),
      by fun_prop⟩).const_smul (c ^ ((1 : ℝ) / 3))).measurable

/-- The positive-duration form of DOV Proposition 9.2 follows from its
unit-duration law and simultaneous square attainment and extreme seams. -/
theorem airySheet_metric_all_durations (σ : MeasureTheory.ProbabilityMeasure Sheet)
    (hunit : ∀ θ : ℝ, 0 < θ → θ < 1 →
      let μ := (σ.toMeasure.map (scaleField θ)).prod
        (σ.toMeasure.map (scaleField (1 - θ)))
      μ.map airySheetMeasurableComposition = σ.toMeasure ∧
      ∀ᵐ q ∂μ,
        (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
          ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
            ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) ∧
        ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
          IsLeast (sheetSeamMaximizers (fun x => q.1 x) (fun x => q.2 x) p) (left p) ∧
          IsGreatest (sheetSeamMaximizers (fun x => q.1 x) (fun x => q.2 x) p) (right p))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let μ := (σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))
    μ.map airySheetMeasurableComposition = σ.toMeasure.map (scaleField (a + b)) ∧
    ∀ᵐ q ∂μ,
      (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
        ∃ w ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
          ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) ∧
      ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
        IsLeast (sheetSeamMaximizers (fun x => q.1 x) (fun x => q.2 x) p) (left p) ∧
        IsGreatest (sheetSeamMaximizers (fun x => q.1 x) (fun x => q.2 x) p) (right p) := by
  let D := a + b
  let θ := a / D
  have hD : 0 < D := add_pos ha hb
  have hθ : 0 < θ := div_pos ha hD
  have hθ1 : θ < 1 := (div_lt_one hD).2 (by dsimp [D]; linarith)
  have hψ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hDa : D * θ = a := mul_div_cancel₀ a (ne_of_gt hD)
  have hDb : D * (1 - θ) = b := by dsimp [D] at *; linarith
  let μ := (σ.toMeasure.map (scaleField θ)).prod
    (σ.toMeasure.map (scaleField (1 - θ)))
  let T : Sheet × Sheet → Sheet × Sheet := Prod.map (scaleField D) (scaleField D)
  have hT : Measurable T := (measurable_scaleField_all D).prodMap (measurable_scaleField_all D)
  -- Positive field scaling has a measurable inverse, so arbitrary conull events transport.
  have hone (f : Sheet) : scaleField 1 f = f := by
    ext p
    simp [scaleField]
  have hinv (f : Sheet) : scaleField D⁻¹ (scaleField D f) = f := by
    rw [scaleField_compose (inv_pos.mpr hD) hD, inv_mul_cancel₀ (ne_of_gt hD), hone]
  have hinv' (f : Sheet) : scaleField D (scaleField D⁻¹ f) = f := by
    rw [scaleField_compose hD (inv_pos.mpr hD), mul_inv_cancel₀ (ne_of_gt hD), hone]
  let S : Sheet × Sheet → Sheet × Sheet := Prod.map (scaleField D⁻¹) (scaleField D⁻¹)
  have hS : Measurable S := (measurable_scaleField_all D⁻¹).prodMap (measurable_scaleField_all D⁻¹)
  have hleft : Function.LeftInverse S T := by
    intro q
    exact Prod.ext (hinv q.1) (hinv q.2)
  have hsurj : Function.Surjective T := by
    intro q
    exact ⟨S q, Prod.ext (hinv' q.1) (hinv' q.2)⟩
  have hemb : MeasurableEmbedding T :=
    MeasurableEmbedding.of_measurable_inverse hT (by rw [hsurj.range_eq]; exact MeasurableSet.univ)
      hS hleft
  -- Identify the target product as the image of the unit product.
  have hprod : (σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b)) =
      μ.map T := by
    dsimp [μ, T]
    rw [← MeasureTheory.Measure.map_prod_map _ _ (measurable_scaleField_all D)
      (measurable_scaleField_all D), MeasureTheory.Measure.map_map (measurable_scaleField_all D)
      (measurable_scaleField_all θ), MeasureTheory.Measure.map_map (measurable_scaleField_all D)
      (measurable_scaleField_all (1 - θ))]
    simp only [Function.comp_def, scaleField_compose hD hθ, scaleField_compose hD hψ, hDa, hDb]
  obtain ⟨hlaw, hevent⟩ := hunit θ hθ hθ1
  change μ.map airySheetMeasurableComposition = σ.toMeasure at hlaw
  change ∀ᵐ q ∂μ, _ at hevent
  -- On the unit event, attained maximizers identify the two composers.
  have heq : ∀ᵐ q ∂μ, airySheetMeasurableComposition (T q) =
      scaleField D (airySheetMeasurableComposition q) := by
    filter_upwards [hevent] with q hq
    obtain ⟨hw, left, right, hl, hr, he⟩ := hq
    exact scaleField_measurableComposition_of_maximizers hD q hw left (fun p => (he p).1.1)
  constructor
  · change ((σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))).map
      airySheetMeasurableComposition = σ.toMeasure.map (scaleField D)
    rw [hprod, MeasureTheory.Measure.map_map measurable_airySheetMeasurableComposition hT]
    change MeasureTheory.Measure.map (fun q => airySheetMeasurableComposition (T q)) μ = _
    rw [MeasureTheory.Measure.map_congr heq]
    change MeasureTheory.Measure.map (scaleField D ∘ airySheetMeasurableComposition) μ = _
    rw [
      ← MeasureTheory.Measure.map_map (measurable_scaleField_all D)
        measurable_airySheetMeasurableComposition,
      hlaw]
  ·
    rw [hprod]
    apply hemb.ae_map_iff.2
    filter_upwards [hevent] with q hq
    obtain ⟨hw, left, right, hl, hr, he⟩ := hq
    refine ⟨scaleField_square_maximizers hD q hw, ?_⟩
    exact ⟨_, _, scaleField_sheetSeam_extremes hD q.1 q.2 left right hl hr he⟩

end PathLaws.DL
end
