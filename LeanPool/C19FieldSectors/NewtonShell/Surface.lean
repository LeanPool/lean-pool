/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Cone
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Surface measure and its axial distribution -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Pointwise ENNReal

/-- The geometric unit sphere before dilation to the selected radius. -/
abbrev UnitSphere := sphere (0 : Space) 1

/-- Surface measure comes from conical volumes in the ambient Euclidean space. -/
def surface : Measure UnitSphere := (volume : Measure Space).toSphere

instance : IsFiniteMeasure surface := inferInstanceAs
  (IsFiniteMeasure (volume : Measure Space).toSphere)

theorem norm_unit (x : UnitSphere) : ‖(x : Space)‖ = 1 := by
  have h := x.property
  simpa only [mem_sphere, dist_zero_right] using h

theorem surface_univ : surface univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [surface, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show (↑(3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    show ENNReal.ofReal (1 : ℝ) ^ 3 = 1 by norm_num, one_mul,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

/-- The first-coordinate projection of a source position on the unit sphere. -/
def height (x : UnitSphere) : ℝ := (x : Space) 0

theorem height_measurable : Measurable height := by
  unfold height
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp measurable_subtype_coe

theorem height_abs_le (x : UnitSphere) : |height x| ≤ 1 := by
  simpa only [height, Real.norm_eq_abs, norm_unit] using PiLp.norm_apply_le (x : Space) 0

/-- The restriction of an ambient linear isometry to the unit sphere. -/
def sphereMap (e : Space ≃ₗᵢ[ℝ] Space) (x : UnitSphere) : UnitSphere :=
  ⟨e x, by simpa only [mem_sphere, dist_zero_right, e.norm_map] using norm_unit x⟩

theorem sphereMap_measurable (e : Space ≃ₗᵢ[ℝ] Space) : Measurable (sphereMap e) :=
  (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem cone_preimage (e : Space ≃ₗᵢ[ℝ] Space) (A : Set UnitSphere) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' A)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r, hr, e (x : Space), ⟨sphereMap e x, hx, rfl⟩, (e.map_smul r _).symm⟩
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hz⟩
    let y := sphereMap e.symm x
    have ey : sphereMap e y = x := Subtype.ext (e.apply_symm_apply (x : Space))
    refine ⟨r, hr, y, ⟨y, ?_, rfl⟩, ?_⟩
    · exact show sphereMap e y ∈ A by rwa [ey]
    · apply e.injective
      rw [e.map_smul]
      exact (congrArg (fun u : UnitSphere => r • (u : Space)) ey).trans hz

theorem sphereMap_preserves (e : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (sphereMap e) surface surface := by
  refine ⟨sphereMap_measurable e, ?_⟩
  ext A hm
  rw [Measure.map_apply (sphereMap_measurable e) hm, surface,
    Measure.toSphere_apply' _ ((sphereMap_measurable e) hm), Measure.toSphere_apply' _ hm,
    cone_preimage]
  congr 1
  apply e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv)

private theorem cap_cone {c : ℝ} :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (height ⁻¹' Ici c)) =
      {x : Space | ‖x‖ < 1 ∧ c * ‖x‖ ≤ x 0} \ {0} := by
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
    have hcoord : c ≤ height x := hx
    have hnorm : ‖r • (x : Space)‖ = r := by
      rw [norm_smul, norm_unit, Real.norm_of_nonneg hr.1.le, mul_one]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change ‖r • (x : Space)‖ < 1
      rw [hnorm]
      exact hr.2
    · rw [hnorm]
      change c * r ≤ r * height x
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hcoord hr.1.le
    · exact fun hz => (ne_of_gt hr.1) ((hnorm.symm.trans
        (norm_eq_zero.mpr (mem_singleton_iff.mp hz))))
  · rintro ⟨⟨hball, hc⟩, hzero⟩
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => hzero (mem_singleton_iff.mpr h))
    let x : UnitSphere := ⟨‖z‖⁻¹ • z, by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), hz.ne']⟩
    have hx : c ≤ height x := by
      change c ≤ ‖z‖⁻¹ * z 0
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hz).2 hc
    refine ⟨‖z‖, ⟨hz, hball⟩, x, ⟨x, hx, rfl⟩, ?_⟩
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

theorem positive_cap {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    surface (height ⁻¹' Ici c) = ENNReal.ofReal (2 * Real.pi * (1 - c)) := by
  rw [surface, Measure.toSphere_apply' _ (height_measurable measurableSet_Ici),
    cap_cone, measure_sdiff_null (measure_singleton _), open_cone_volume hc hc']
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show (↑(3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

/-- Azimuth-integrated reference measure, derived below from conical volume. -/
def heightMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi) • (volume.restrict (Icc (-1 : ℝ) 1))

private theorem heightMeasure_univ : heightMeasure univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [heightMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  change ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 - (-1)) = _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1
  ring

private theorem heightMeasure_cap {c : ℝ} (hc : 0 < c) :
    heightMeasure (Ici c) = ENNReal.ofReal (2 * Real.pi * (1 - c)) := by
  rw [heightMeasure, smul_apply, Measure.restrict_apply measurableSet_Ici]
  have eq : Ici c ∩ Icc (-1 : ℝ) 1 = Icc c 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · tauto
    · intro h
      exact ⟨h.1, by linarith [h.1], h.2⟩
  rw [eq, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]

private theorem positive_tail (c : ℝ) (hc : 0 < c) :
    (surface.map height) (Ici c) = heightMeasure (Ici c) := by
  rw [Measure.map_apply height_measurable measurableSet_Ici]
  by_cases h : c ≤ 1
  · rw [positive_cap hc h, heightMeasure_cap hc]
  · have left_empty : height ⁻¹' Ici c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ((show c ≤ height x from hx).trans
        ((le_abs_self _).trans (height_abs_le x)))
    have right_empty : Ici c ∩ Icc (-1 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h (hx.1.trans hx.2.2)
    simp [left_empty, heightMeasure, Measure.restrict_apply measurableSet_Ici, right_empty]

private theorem open_tail (c : ℝ) (hc : 0 ≤ c) :
    (surface.map height) (Ioi c) = heightMeasure (Ioi c) := by
  obtain ⟨f, hf, hmem, hlim⟩ := exists_seq_strictAnti_tendsto' (lt_add_one c)
  have decomp := iUnion_Ici_eq_Ioi_of_lt_of_tendsto (fun n => (hmem n).1) hlim
  have hd : Directed (· ≤ ·) (fun n => Ici (f n)) :=
    (hf.antitone.Ici).directed_le
  rw [← decomp, hd.measure_iUnion, hd.measure_iUnion]
  congr 1
  funext n
  exact positive_tail _ (hc.trans_lt (hmem n).1)

private theorem surface_height_reflect (c : ℝ) :
    (surface.map height) (Iio c) = (surface.map height) (Ioi (-c)) := by
  rw [Measure.map_apply height_measurable measurableSet_Iio,
    Measure.map_apply height_measurable measurableSet_Ioi]
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  have h : sphereMap e ⁻¹' (height ⁻¹' Ioi (-c)) = height ⁻¹' Iio c := by
    ext x
    change -c < -height x ↔ height x < c
    exact neg_lt_neg_iff
  rw [← h]
  exact (sphereMap_preserves e).measure_preimage
    (height_measurable measurableSet_Ioi).nullMeasurableSet

private theorem reference_height_reflect (c : ℝ) :
    heightMeasure (Iio c) = heightMeasure (Ioi (-c)) := by
  rw [heightMeasure, smul_apply, smul_apply,
    Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Ioi]
  congr 1
  have h : (fun x : ℝ => -x) ⁻¹' (Ioi (-c) ∩ Icc (-1 : ℝ) 1) =
      Iio c ∩ Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ioi, mem_Iio, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  rw [← h]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurableSet_Ioi.inter measurableSet_Icc).nullMeasurableSet

/-- The direction cosine of the geometric surface measure is exactly flat.
The coefficient is measured by integrating circular sections of the cone. -/
theorem height_distribution : surface.map height = heightMeasure := by
  let : IsFiniteMeasure (surface.map height) := Measure.isFiniteMeasure_map surface height
  apply Measure.ext_of_Ici
  intro c
  by_cases h : 0 < c
  · exact positive_tail c h
  · have h' : 0 ≤ -c := by linarith
    rw [← compl_Iio, measure_compl measurableSet_Iio (by finiteness),
      measure_compl measurableSet_Iio (by
        rw [reference_height_reflect, ← open_tail _ h']
        finiteness),
      surface_height_reflect, reference_height_reflect, open_tail _ h',
      Measure.map_apply height_measurable MeasurableSet.univ, preimage_univ,
      surface_univ, heightMeasure_univ]

end

end LeanEinstein.Stage2.NewtonShell
