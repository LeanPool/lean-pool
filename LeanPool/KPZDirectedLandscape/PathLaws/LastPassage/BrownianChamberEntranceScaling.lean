/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberDoobEntrance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSurvivalAsymptotic

/-! # Scaling of the Brownian chamber entrance density -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace PathLaws

/-- The Vandermonde and divided-gap factors cancel their positive scaling,
using `vandermonde_det_mul_start` for the density in
`brownianChamberEntranceMeasure_map`. -/
theorem brownian_entrance_pair_factors_scale {n : ℕ} (a : ℝ) (ha : 0 < a)
    (x : Fin n → ℝ) :
    (Matrix.vandermonde (fun i => a * x i)).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (a * x j - a * x i) / (a ^ 2 * ((j : ℝ) - (i : ℝ)))) =
    (Matrix.vandermonde x).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (x j - x i) / ((j : ℝ) - (i : ℝ))) := by
  classical
  have hane : a ≠ 0 := ne_of_gt ha
  -- Count the same ordered pairs by their upper index.
  have hcount : (∏ k : Fin n, a ^ k.val) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a := by
    calc
      _ = ∏ j : Fin n, ∏ i ∈ Finset.Iio j, a := by
        apply Finset.prod_congr rfl
        intro j hj
        simp only [Finset.prod_const, Fin.card_Iio]
      _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a := by
        apply Finset.prod_comm'
        intro j i
        simp only [Finset.mem_univ, true_and, and_true, Finset.mem_Iio, Finset.mem_Ioi]
  -- Each divided gap contributes one inverse scale per ordered pair.
  have hgap (i j : Fin n) :
      (a * x j - a * x i) / (a ^ 2 * ((j : ℝ) - (i : ℝ))) =
        a⁻¹ * ((x j - x i) / ((j : ℝ) - (i : ℝ))) := by
    field_simp
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (a * x j - a * x i) / (a ^ 2 * ((j : ℝ) - (i : ℝ)))) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a⁻¹) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x j - x i) / ((j : ℝ) - (i : ℝ))) := by
    simp_rw [hgap, Finset.prod_mul_distrib]
  -- Scale the Vandermonde by its accepted column formula and cancel pairs.
  rw [vandermonde_det_mul_start, hprod, hcount]
  have hcancel : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    exact mul_inv_cancel₀ hane
  calc
    _ = ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, a⁻¹)) *
        ((Matrix.vandermonde x).det *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (x j - x i) / ((j : ℝ) - (i : ℝ)))) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- The Gaussian and ordered-pair factors scale as in
`gaussianPDFReal_sqrt_time_scale` and `brownianChamberEntranceMeasure_map`. -/
theorem brownian_entrance_density_sqrt_scale {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (x : Fin n → ℝ) :
    (∏ j : Fin n, gaussianPDFReal 0 t (Real.sqrt t * x j)) *
      (Matrix.vandermonde (fun i => Real.sqrt t * x i)).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (Real.sqrt t * x j - Real.sqrt t * x i) /
          ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) =
    ((Real.sqrt t)⁻¹) ^ n *
      ((∏ j : Fin n, gaussianPDFReal 0 1 (x j)) *
        (Matrix.vandermonde x).det *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (x j - x i) / ((j : ℝ) - (i : ℝ)))) := by
  classical
  -- Scale the Gaussian product coordinate by coordinate.
  have hg : (∏ j : Fin n, gaussianPDFReal 0 t (Real.sqrt t * x j)) =
      ((Real.sqrt t)⁻¹) ^ n * ∏ j : Fin n, gaussianPDFReal 0 1 (x j) := by
    simp only [gaussianPDFReal_sqrt_time_scale t ht, mul_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]
  -- The square-root time and the ordered-pair factors cancel.
  have hp := brownian_entrance_pair_factors_scale (Real.sqrt t)
    (Real.sqrt_pos.2 (show (0 : ℝ) < t from ht)) x
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ t from t.val_nonneg)] at hp
  rw [hg]
  calc
    _ = ((Real.sqrt t)⁻¹) ^ n * (∏ j : Fin n, gaussianPDFReal 0 1 (x j)) *
      ((Matrix.vandermonde (fun i => Real.sqrt t * x i)).det *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (Real.sqrt t * x j - Real.sqrt t * x i) /
            ((t : ℝ) * ((j : ℝ) - (i : ℝ))))) := by ring
    _ = _ := by rw [hp]; ring

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  -- Rewrite both measures on a measurable set and change variables.
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs),
    withDensity_apply _ hs, Measure.restrict_map hf hs, lintegral_map hg hf]
  rfl

/-- Ambient scaling of the entrance density, using
`brownianChamberEntranceMeasure_map` and `map_restrict_chamber_positive_pi_scale`. -/
theorem brownian_entrance_density_measure_sqrt_scale (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    Measure.map (fun x : Fin n → ℝ => fun i => Real.sqrt t * x i)
      (((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
        ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) *
          (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (y j - y i) / ((j : ℝ) - (i : ℝ)))))).restrict {y | StrictMono y}) =
    (((volume : Measure (Fin n → ℝ)).withDensity (fun y =>
      ENNReal.ofReal ((∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
        (Matrix.vandermonde y).det * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ))))))).restrict {y | StrictMono y}) := by
  classical
  let a : ℝ := Real.sqrt t
  let f : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => a * x i
  let C : Set (Fin n → ℝ) := {x | StrictMono x}
  let μ : Measure (Fin n → ℝ) := volume.restrict C
  let d : ℝ≥0 → (Fin n → ℝ) → ℝ := fun s y =>
    (∏ j : Fin n, gaussianPDFReal 0 s (y j)) * (Matrix.vandermonde y).det *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))
  have ha : 0 < a := Real.sqrt_pos.2 (show (0 : ℝ) < t from ht)
  have hc : MeasurableSet C := measurableSet_brownian_chamber n
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hd : Measurable (fun y => ENNReal.ofReal (d t y)) := by
    apply Measurable.ennreal_ofReal
    dsimp only [d]
    have hg : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, gaussianPDFReal 0 t (y j)) :=
      Finset.measurable_prod _ fun j _ => (measurable_gaussianPDFReal 0 t).comp (measurable_pi_apply
        j)
    apply Measurable.mul (Measurable.mul hg ?_) ?_
    · simp_rw [Matrix.det_vandermonde]
      fun_prop
    · fun_prop
  -- The density equality includes the Jacobian on every point.
  have he (x : Fin n → ℝ) : d 1 x = a ^ n * d t (f x) := by
    have h : d t (f x) = a⁻¹ ^ n * d 1 x := by
      simpa only [d, f, a, NNReal.coe_one, one_mul] using
        brownian_entrance_density_sqrt_scale t ht x
    rw [h, inv_pow]
    field_simp
  have he' : (fun x => ENNReal.ofReal (d 1 x)) =
      (fun x => ENNReal.ofReal (a ^ n) * ENNReal.ofReal (d t (f x))) := by
    funext x
    rw [he x, ENNReal.ofReal_mul (pow_nonneg ha.le n)]
  -- Map the density and cancel its Jacobian against the volume scaling.
  rw [restrict_withDensity hc, restrict_withDensity hc]
  suffices hm : Measure.map f (μ.withDensity (fun x => ENNReal.ofReal (d 1 x))) =
      μ.withDensity (fun x => ENNReal.ofReal (d t x)) by
    simpa only [f, a, μ, d, NNReal.coe_one, one_mul] using hm
  rw [he']
  change Measure.map f (μ.withDensity (ENNReal.ofReal (a ^ n) •
      ((fun y => ENNReal.ofReal (d t y)) ∘ f))) = _
  rw [withDensity_smul _ (hd.comp hf), Measure.map_smul, map_withDensity_comp μ f hf _ hd]
  · have hm := map_restrict_chamber_positive_pi_scale (n := n) a ha
    change Measure.map f μ = _ at hm
    rw [hm, withDensity_smul_measure, smul_smul,
      ENNReal.ofReal_inv_of_pos (pow_pos ha n), ENNReal.mul_inv_cancel]
    · simp only [one_smul]
      rfl
    · exact ne_of_gt (ENNReal.ofReal_pos.2 (pow_pos ha n))
    · exact ENNReal.ofReal_ne_top
  · exact hf.aemeasurable

/-- Scaling by the square root of time sends the unit-time entrance measure
onto the time-`t` entrance measure, as in `brownianChamberEntranceMeasure_map`. -/
theorem brownianChamberEntranceMeasure_sqrt_scale (n : ℕ) (t : ℝ≥0) (ht : 0 < t) :
    (brownianChamberEntranceMeasure n 1).map
      (fun x : BrownianChamber n =>
        (⟨fun i => Real.sqrt t * x.val i,
          fun _ _ hij => mul_lt_mul_of_pos_left (x.property hij)
            (Real.sqrt_pos.2 (show (0 : ℝ) < t from ht))⟩ : BrownianChamber n)) =
      brownianChamberEntranceMeasure n t := by
  let f : BrownianChamber n → BrownianChamber n := fun x =>
    ⟨fun i => Real.sqrt t * x.val i,
      fun _ _ hij => mul_lt_mul_of_pos_left (x.property hij)
        (Real.sqrt_pos.2 (show (0 : ℝ) < t from ht))⟩
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => Real.sqrt t * x i
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    exact hg.comp measurable_subtypeVal
  -- Compare the pushforwards under the measurable chamber embedding.
  apply (MeasurableEmbedding.subtypeVal (measurableSet_brownian_chamber n)).map_injective
  change Measure.map Subtype.val (Measure.map f (brownianChamberEntranceMeasure n 1)) = _
  rw [Measure.map_map measurable_subtypeVal hf]
  have hcomp : Subtype.val ∘ f = g ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map hg measurable_subtypeVal,
    brownianChamberEntranceMeasure_map, brownianChamberEntranceMeasure_map]
  -- Transfer the established ambient density scaling back to the subtype.
  simpa only [g, NNReal.coe_one, one_mul] using
    brownian_entrance_density_measure_sqrt_scale n t ht

/-- A positive spatial scale `a` sends the unit entrance measure to time
`a²`, by `brownianChamberEntranceMeasure_sqrt_scale`. -/
theorem brownianChamberEntranceMeasure_sq_scale (n : ℕ) (a : ℝ≥0) (ha : 0 < a) :
    (brownianChamberEntranceMeasure n 1).map
      (fun x : BrownianChamber n =>
        (⟨fun i => (a : ℝ) * x.val i,
          fun _ _ hij => mul_lt_mul_of_pos_left (x.property hij)
            (show (0 : ℝ) < a from ha)⟩ : BrownianChamber n)) =
      brownianChamberEntranceMeasure n (a ^ 2) := by
  -- The positive square root of the squared scale is the scale itself.
  have hs : Real.sqrt ((a ^ 2 : ℝ≥0) : ℝ) = a := by
    rw [NNReal.coe_pow, Real.sqrt_sq_eq_abs, abs_of_pos (show (0 : ℝ) < a from ha)]
  simpa only [hs] using brownianChamberEntranceMeasure_sqrt_scale n (a ^ 2) (pow_pos ha 2)

end PathLaws
