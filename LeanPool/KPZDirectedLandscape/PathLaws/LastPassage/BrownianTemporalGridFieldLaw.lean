/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuous
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridMoments

/-! # Brownian temporal grid field law -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- The compact spatial box for the Brownian grid field. -/
abbrev BrownianGridBox (b : ℝ) := Set.Icc (-b) b × Set.Icc (-b) b

variable {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
variable (b n t₀ s₀ : ℝ) (ℓ₀ k₀ : ℤ) (N M : ℕ)
variable (hb : 0 < b) (hn : 1 ≤ n)
variable (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
variable (hgap : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  1 / b ≤ (s₀ + (j.val : ℝ) / n) - (t₀ + (i.val : ℝ) / n))
variable (hupper : ∀ i : Fin (N + 2), ∀ j : Fin (M + 2),
  (s₀ + (j.val : ℝ) / n) - (t₀ + (i.val : ℝ) / n) ≤ 2 * b)
variable (hℓ : ∀ i : Fin (N + 2), ((ℓ₀ - (i.val : ℤ) : ℤ) : ℝ) =
  -n * (t₀ + (i.val : ℝ) / n))
variable (hk : ∀ j : Fin (M + 2), ((k₀ - (j.val : ℤ) : ℤ) : ℝ) =
  -n * (s₀ + (j.val : ℝ) / n))

/-- The supported vertices are the literal `brownianTemporalRectangleGrid` readouts;
indices outside the rectangle are unused by the gluing construction. -/
noncomputable def brownianGridVertex (ω : Ω) (i j : ℕ) (z : BrownianGridBox b) : ℝ :=
  if hi : i ≤ N + 1 then
    if hj : j ≤ M + 1 then
      brownianPublicGridReadout B b n z.1 z.2 (t₀ + (i : ℝ) / n) (s₀ + (j : ℝ) / n)
        (ℓ₀ - (i : ℤ)) (k₀ - (j : ℤ)) hb hn
        (hgap ⟨i, by omega⟩ ⟨j, by omega⟩) (hupper ⟨i, by omega⟩ ⟨j, by omega⟩)
        (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale
        (hℓ ⟨i, by omega⟩) (hk ⟨j, by omega⟩) ω
    else 0
  else 0

/-- Each supported profile is continuous by `continuous_brownianPublicGridReadout`. -/
theorem continuous_brownianGridVertex (ω : Ω) (i j : ℕ) (hi : i ≤ N + 1) (hj : j ≤ M + 1) :
    Continuous (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω i j) := by
  -- Embed the compact box into the spatial carrier of the accepted theorem.
  have hc := continuous_brownianPublicGridReadout B b n (t₀ + (i : ℝ) / n)
    (s₀ + (j : ℝ) / n) (ℓ₀ - (i : ℤ)) (k₀ - (j : ℤ)) hb hn
    (hgap ⟨i, by omega⟩ ⟨j, by omega⟩) (hupper ⟨i, by omega⟩ ⟨j, by omega⟩)
    hscale (hℓ ⟨i, by omega⟩) (hk ⟨j, by omega⟩) ω
  have hz : Continuous (fun z : BrownianGridBox b =>
      (⟨((z.1 : ℝ), (z.2 : ℝ)), abs_le.mpr z.1.property, abs_le.mpr z.2.property⟩ :
        {p : ℝ × ℝ // |p.1| ≤ b ∧ |p.2| ≤ b})) := by
    apply Continuous.subtype_mk
    fun_prop
  convert hc.comp hz using 1
  funext z
  simp only [brownianGridVertex, dite_eq_left hi, dite_eq_left hj, Function.comp_apply]

/-- The actual Brownian grid interpolant as a continuous physical-time field,
using `temporalGridPhysicalContinuousMap`. -/
noncomputable def brownianTemporalGridContinuousMap (ω : Ω) :
    C((BrownianGridBox b × TemporalGridPhysicalInterval N t₀ (1 / n)) ×
      TemporalGridPhysicalInterval M s₀ (1 / n), ℝ) :=
  temporalGridPhysicalContinuousMap N M t₀ s₀ (1 / n) (by positivity)
    (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω)
    (continuous_brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω)

/-- The Brownian field is measurable on the completion, by
`brownian_public_grid_readout_aemeasurable` and
`measurable_temporalGridPhysicalContinuousMap`. -/
theorem measurable_brownianTemporalGridContinuousMap [MeasurableSpace Ω] (μ : Measure Ω)
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    @Measurable (NullMeasurableSpace Ω μ) _ _ _
      (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk) := by
  -- Complete each a.e. measurable vertex evaluation in the original sample.
  apply measurable_temporalGridPhysicalContinuousMap
  intro z i j hi hj
  convert
    (brownian_public_grid_readout_aemeasurable μ B hB b n z.1 z.2
      (t₀ + (i : ℝ) / n) (s₀ + (j : ℝ) / n) (ℓ₀ - (i : ℤ)) (k₀ - (j : ℤ))
      hb hn (hgap ⟨i, by omega⟩ ⟨j, by omega⟩) (hupper ⟨i, by omega⟩ ⟨j, by omega⟩)
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale
      (hℓ ⟨i, by omega⟩) (hk ⟨j, by omega⟩)).nullMeasurable.measurable' using 1
  simp only [brownianGridVertex, dite_eq_left hi, dite_eq_left hj]
  rfl

/-- Each physical cell has the four array vertices and the physical
fractions, by `temporalGridPhysicalField_eq_cell`. -/
theorem brownianTemporalGridContinuousMap_eq_cell (ω : Ω) (z : BrownianGridBox b)
    (t : TemporalGridPhysicalInterval N t₀ (1 / n))
    (s : TemporalGridPhysicalInterval M s₀ (1 / n)) (i j : ℕ)
    (hi0 : t₀ + (1 / n) * i ≤ t) (hi1 : (t : ℝ) ≤ t₀ + (1 / n) * (i + 1))
    (hj0 : s₀ + (1 / n) * j ≤ s) (hj1 : (s : ℝ) ≤ s₀ + (1 / n) * (j + 1)) :
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z, t), s) =
    temporalGridBilinear
      (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω i j z)
      (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω (i + 1) j z)
      (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω i (j + 1) z)
      (brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω (i + 1) (j + 1) z)
      (((t : ℝ) - (t₀ + (1 / n) * i)) / (1 / n)) (((s : ℝ) - (s₀ + (1 / n) * j)) / (1 / n)) := by
  -- Apply the accepted physical-cell formula to the actual vertex array.
  exact temporalGridPhysicalField_eq_cell N M t₀ s₀ (1 / n) (by positivity) _ z t s i j hi0 hi1 hj0
    hj1

/-- On any supported closed cell, including its edges, the field is the bilinear interpolation of
the four literal Brownian readouts, with physical-time cell fractions. This reuses
`temporalGridPhysicalField_eq_cell` and the guarded vertex interface
`brownianGridVertex_eq`. -/
theorem brownianTemporalGridContinuousMap_eq_readouts (ω : Ω) (z : BrownianGridBox b)
    (t : TemporalGridPhysicalInterval N t₀ (1 / n))
    (s : TemporalGridPhysicalInterval M s₀ (1 / n)) (i j : ℕ)
    (hi : i ≤ N) (hj : j ≤ M)
    (ht0 : t₀ + (1 / n) * i ≤ t) (ht1 : (t : ℝ) ≤ t₀ + (1 / n) * (i + 1))
    (hs0 : s₀ + (1 / n) * j ≤ s) (hs1 : (s : ℝ) ≤ s₀ + (1 / n) * (j + 1)) :
    let r := fun (a : Fin (N + 2)) (c : Fin (M + 2)) =>
      brownianPublicGridReadout B b n z.1 z.2 (t₀ + (a.val : ℝ) / n) (s₀ + (c.val : ℝ) / n)
        (ℓ₀ - (a.val : ℤ)) (k₀ - (c.val : ℤ)) hb hn (hgap a c) (hupper a c)
        (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale (hℓ a) (hk c) ω
    brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω
      ((z, t), s) =
    temporalGridBilinear (r ⟨i, by omega⟩ ⟨j, by omega⟩)
      (r ⟨i + 1, by omega⟩ ⟨j, by omega⟩) (r ⟨i, by omega⟩ ⟨j + 1, by omega⟩)
      (r ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩)
      (((t : ℝ) - (t₀ + (1 / n) * i)) / (1 / n)) (((s : ℝ) - (s₀ + (1 / n) * j)) / (1 / n)) := by
  -- Express the field on this physical cell using its four guarded vertices.
  rw [brownianTemporalGridContinuousMap_eq_cell B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk
    ω z t s i j ht0 ht1 hs0 hs1]
  -- The support bounds discharge each vertex guard and expose its readout.
  simp only [brownianGridVertex, dite_eq_left (show i ≤ N + 1 by omega),
    dite_eq_left (show i + 1 ≤ N + 1 by omega), dite_eq_left (show j ≤ M + 1 by omega),
    dite_eq_left (show j + 1 ≤ M + 1 by omega)]

/-- Supported vertices agree with `brownianTemporalRectangleGrid_eq` and hence
with the original Brownian readout. -/
theorem brownianGridVertex_eq (ω : Ω) (i j : ℕ) (hi : i ≤ N + 1) (hj : j ≤ M + 1)
    (z : BrownianGridBox b) :
    brownianGridVertex B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω i j z =
    brownianPublicGridReadout B b n z.1 z.2 (t₀ + (i : ℝ) / n) (s₀ + (j : ℝ) / n)
      (ℓ₀ - (i : ℤ)) (k₀ - (j : ℤ)) hb hn
      (hgap ⟨i, by omega⟩ ⟨j, by omega⟩) (hupper ⟨i, by omega⟩ ⟨j, by omega⟩)
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) hscale
      (hℓ ⟨i, by omega⟩) (hk ⟨j, by omega⟩) ω := by
  -- Unwrap the guard at supported indices.
  simp only [brownianGridVertex, dite_eq_left hi, dite_eq_left hj]

/-- The completed-source map also has original a.e. measurability, by
`NullMeasurable.aemeasurable`. -/
theorem aemeasurable_brownianTemporalGridContinuousMap [MeasurableSpace Ω] (μ : Measure Ω)
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    AEMeasurable (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper
      hℓ hk) μ := by
  -- The completed measurable map is null measurable for the original measure.
  have h : NullMeasurable (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap
    hupper hℓ hk) μ :=
    measurable_brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ
      hk μ hB
  exact h.aemeasurable

/-- Completing the sample does not change the induced field law, by
`Measure.map_apply_of_aemeasurable` and `Measure.completion_apply`. -/
theorem brownianTemporalGrid_map_completion [MeasurableSpace Ω] (μ : Measure Ω)
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) :
    μ.completion.map (fun ω : NullMeasurableSpace Ω μ => brownianTemporalGridContinuousMap B b n t₀
      s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk ω) =
    μ.map (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn hscale hgap hupper hℓ hk)
      := by
  -- Compare the two pushforwards on measurable target sets.
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn
    hscale hgap hupper hℓ hk μ hB) hA,
    Measure.map_apply_of_aemeasurable (aemeasurable_brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀
      k₀ N M hb hn hscale hgap hupper hℓ hk μ hB) hA]
  rfl

/-- The induced continuous-field law is a probability, by `Measure.map`.
Its completed-source representation is `brownianTemporalGrid_map_completion`. -/
theorem brownianTemporalGrid_law_probability [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (brownianTemporalGridContinuousMap B b n t₀ s₀ ℓ₀ k₀ N M hb hn
      hscale hgap hupper hℓ hk)) := by
  -- Pushforward preserves probability.
  infer_instance

end PathLaws.DL
