/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import LeanPool.C182DirectionalRank.C182Rank.TransverseSinc

/-! # Reverse Cell Average -/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace

namespace C181Broader

/-- Normalized Haar measure on the unit circle for the reverse cell averaging map. -/
local instance reverseCellHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The Euclidean space underlying the spatial aperture and frequency band. -/
abbrev PhysicalSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- The physical signal space with Lebesgue measure. -/
abbrev PhysicalL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (PhysicalSpace d))
/-- The cell coefficient space with normalized torus Haar measure. -/
abbrev UnitCellL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- The half-open cells of the physical cycle-frequency lattice. The mesh is
the reciprocal of the physical side length, not the angular frequency spacing. -/
def frequencyCell {d : ℕ} (h : ℝ) (k : Fin d → ℤ) : Set (PhysicalSpace d) :=
  (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun i => Ico ((k i : ℝ) * h - h / 2) ((k i : ℝ) * h + h / 2))

private theorem frequencyCell_measurable {d : ℕ} (h : ℝ) (k : Fin d → ℤ) :
    MeasurableSet (frequencyCell h k) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem frequencyCell_volume {d : ℕ} {h : ℝ} (hh : 0 < h) (k : Fin d → ℤ) :
    volume (frequencyCell h k) = ENNReal.ofReal (h ^ d) := by
  rw [frequencyCell, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet, volume_pi_pi]
  have width (i : Fin d) : (k i : ℝ) * h + h / 2 - ((k i : ℝ) * h - h / 2) = h := by ring
  simp only [Real.volume_Ico, width]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hh.le]

private theorem disjoint_frequencyCell {d : ℕ} {h : ℝ} (hh : 0 < h)
    {j k : Fin d → ℤ} (hne : j ≠ k) :
    Disjoint (frequencyCell h j) (frequencyCell h k) := by
  have existsCoordinate : ∃ i, j i ≠ k i := by
    by_contra hn
    exact hne (funext fun i => not_ne_iff.mp (fun hi => hn ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := existsCoordinate
  refine Set.disjoint_left.mpr fun x hj hk => ?_
  have hji := hj i (mem_univ i)
  have hki := hk i (mem_univ i)
  rcases lt_or_gt_of_ne hi with hjk | hkj
  · have hstep : (j i : ℝ) + 1 ≤ k i := by exact_mod_cast (show j i + 1 ≤ k i by omega)
    have hb := mul_le_mul_of_nonneg_right hstep hh.le
    linarith only [hji.2, hki.1, hb]
  · have hstep : (k i : ℝ) + 1 ≤ j i := by exact_mod_cast (show k i + 1 ≤ j i by omega)
    have hb := mul_le_mul_of_nonneg_right hstep hh.le
    linarith only [hki.2, hji.1, hb]

private def cellScale (h : ℝ) (d : ℕ) : ℝ := (Real.sqrt (h ^ d))⁻¹

private def cellMode {d : ℕ} {h : ℝ} (hh : 0 < h) (k : Fin d → ℤ) : PhysicalL2 d :=
  indicatorConstLp 2 (frequencyCell_measurable h k)
    (by rw [frequencyCell_volume hh]; exact ENNReal.ofReal_ne_top)
    (cellScale h d : ℂ)

private theorem cellMode_inner {d : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin d → ℤ) (v : PhysicalL2 d) :
    inner ℂ (cellMode hh k) v = (cellScale h d : ℂ) * ∫ p in frequencyCell h k, v p := by
  have hmode : ⇑(cellMode hh k) =ᵐ[volume]
      (frequencyCell h k).indicator (fun _ => (cellScale h d : ℂ)) :=
    indicatorConstLp_coeFn
  have hp : (fun p => inner ℂ (cellMode hh k p) (v p)) =ᵐ[volume]
      (frequencyCell h k).indicator (fun p => (cellScale h d : ℂ) * v p) := by
    filter_upwards [hmode] with p hp
    by_cases hm : p ∈ frequencyCell h k
    · simp [hp, hm, RCLike.inner_apply, mul_comm]
    · simp [hp, hm]
  rw [MeasureTheory.L2.inner_def, integral_congr_ae hp, integral_indicator
    (frequencyCell_measurable h k), integral_const_mul]

private theorem cellMode_orthonormal {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Orthonormal ℂ (fun k : Fin d → ℤ => cellMode hh k) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [cellMode_inner]
  by_cases he : j = k
  · subst k
    rw [ite_eq_left rfl]
    have hmode : ⇑(cellMode hh j) =ᵐ[volume]
        (frequencyCell h j).indicator (fun _ => (cellScale h d : ℂ)) :=
      indicatorConstLp_coeFn
    have hm : ∀ᵐ p ∂volume.restrict (frequencyCell h j),
        cellMode hh j p = (cellScale h d : ℂ) := by
      filter_upwards [ae_restrict_of_ae hmode, ae_restrict_mem (frequencyCell_measurable h j)]
        with p hp hi
      simpa only [indicator_of_mem hi] using hp
    rw [integral_congr_ae hm, setIntegral_const, measureReal_def, frequencyCell_volume hh,
      ENNReal.toReal_ofReal (pow_nonneg hh.le _)]
    change (cellScale h d : ℂ) * ((h ^ d : ℝ) • (cellScale h d : ℂ)) = 1
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hpos : 0 < Real.sqrt (h ^ d) := Real.sqrt_pos.2 (pow_pos hh _)
    have hnorm : cellScale h d * (h ^ d * cellScale h d) = 1 := by
      unfold cellScale
      have hsquare := Real.sq_sqrt (pow_nonneg hh.le d)
      field_simp [hpos.ne']
      nlinarith only [hsquare]
    rw [hnorm, Complex.ofReal_one]
  · rw [ite_eq_right he]
    have hm : ∀ᵐ p ∂volume.restrict (frequencyCell h j), cellMode hh k p = 0 := by
      have hmode : ⇑(cellMode hh k) =ᵐ[volume]
          (frequencyCell h k).indicator (fun _ => (cellScale h d : ℂ)) :=
        indicatorConstLp_coeFn
      filter_upwards [ae_restrict_of_ae hmode, ae_restrict_mem (frequencyCell_measurable h j)]
        with p hp hi
      have hnot : p ∉ frequencyCell h k := fun hj =>
        Set.disjoint_left.mp (disjoint_frequencyCell hh he) hi hj
      simp [hp, hnot]
    rw [integral_congr_ae hm, integral_zero, mul_zero]

private def cardinalLift {d : ℕ} {h : ℝ} (hh : 0 < h) :
    UnitCellL2 d →ₗᵢ[ℂ] PhysicalL2 d :=
  (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm.toLinearIsometry.comp
    ((cellMode_orthonormal (d := d) hh).orthogonalFamily.linearIsometry.comp
      (UnitAddTorus.mFourierBasis (d := Fin d)).repr.toLinearIsometry)

private theorem cardinalLift_fourier_basis {d : ℕ} {h : ℝ} (hh : 0 < h)
    (k : Fin d → ℤ) :
    Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ (cardinalLift hh (UnitAddTorus.mFourierBasis k)) =
      cellMode hh k := by
  classical
  let F := Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ
  let b := UnitAddTorus.mFourierBasis (d := Fin d)
  let u := (cellMode_orthonormal (d := d) hh).orthogonalFamily
  change F (F.symm (u.linearIsometry (b.repr (b k)))) = cellMode hh k
  rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self,
    OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]

/-- The concrete plane-to-torus map in Fourier cells, represented on the
normalized unit torus. Under the physical isometry to a period of side h⁻¹,
the unit Fourier character corresponds to the physical mode of constant
magnitude h^(d/2). -/
def reverseCellAverage {d : ℕ} {h : ℝ} (hh : 0 < h) :
    PhysicalL2 d →L[ℂ] UnitCellL2 d :=
  (cardinalLift hh).toContinuousLinearMap.adjoint

/-- The exact Fourier coefficient of the reverse map is the normalized
integral over a half-open cell. It never samples an L² representative. -/
theorem reverseCellAverage_coeff {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : PhysicalL2 d) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (reverseCellAverage hh f) k =
      (↑((Real.sqrt (h ^ d))⁻¹) : ℂ) * ∫ p in frequencyCell h k,
        Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ f p := by
  rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  change inner ℂ (UnitAddTorus.mFourierBasis k)
    ((cardinalLift hh).toContinuousLinearMap.adjoint f) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (cardinalLift hh (UnitAddTorus.mFourierBasis k)) f = _
  rw [← (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).inner_map_map,
    cardinalLift_fourier_basis, cellMode_inner]
  rfl

/-- Any mode outside the actual closed half-mesh padding has zero coefficient
for every plane field whose unitary Fourier transform is supported a.e. in P. -/
theorem reverseCellAverage_coeff_zero_outside_padding {d : ℕ} {h : ℝ}
    (hh : 0 < h) (P : Set (PhysicalSpace d)) (f : PhysicalL2 d)
    (support : ∀ᵐ p ∂volume, p ∉ P → Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ f p = 0)
    (k : Fin d → ℤ)
    (outside : ¬ ∃ p ∈ P, ∀ i, |(WithLp.ofLp p) i - (k i : ℝ) * h| ≤ h / 2) :
    UnitAddTorus.mFourierCoeff (reverseCellAverage hh f) k = 0 := by
  rw [reverseCellAverage_coeff hh]
  have hz : ∀ᵐ p ∂volume.restrict (frequencyCell h k),
      Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ f p = 0 := by
    filter_upwards [ae_restrict_of_ae support, ae_restrict_mem (frequencyCell_measurable h k)]
      with p hp hcell
    apply hp
    intro hP
    apply outside
    refine ⟨p, hP, fun i => abs_le.mpr ?_⟩
    have hi := hcell i (mem_univ i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  rw [integral_congr_ae hz, integral_zero, mul_zero]

private theorem shiftedCellExp {h : ℝ} (hh : 0 < h) (c r : ℝ) :
    (∫ t in Ico (c - h / 2) (c + h / 2),
      Complex.exp (↑(r * t) * Complex.I)) =
      Complex.exp (↑(r * c) * Complex.I) * ↑(h * Real.sinc (r * (h / 2))) := by
  let χ : ℝ → ℂ := fun t => Complex.exp (↑(r * t) * Complex.I)
  change (∫ t in Ico (c - h / 2) (c + h / 2), χ t) = _
  have a : 0 ≤ h / 2 := by positivity
  have ha : -(h / 2) ≤ h / 2 := by linarith
  have hb : c - h / 2 ≤ c + h / 2 := by linarith
  have e₁ : -(h / 2) + c = c - h / 2 := by ring
  have e₂ : h / 2 + c = c + h / 2 := by ring
  calc
    _ = ∫ t in c - h / 2..c + h / 2, χ t := by
      rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ico]
    _ = ∫ t in -(h / 2)..h / 2, χ (t + c) := by
      rw [intervalIntegral.integral_comp_add_right, e₁, e₂]
    _ = Complex.exp (↑(r * c) * Complex.I) *
          ∫ t in Icc (-(h / 2)) (h / 2), χ t := by
      rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      dsimp only [χ]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [C182Rank.symmetric_cexp_integral a]
      have hu : 2 * (h / 2) = h := by ring
      rw [hu]

/-- Spatial readback of the adjoint on every normalized torus basis mode.
The restriction needs no values of an arbitrary L² representative at points. -/
theorem reverseCellAverage_adjoint_basis_on_aperture {d : ℕ} {h : ℝ}
    (hh : 0 < h) (H : Set (PhysicalSpace d)) (k : Fin d → ℤ) :
    ⇑((reverseCellAverage hh).adjoint (UnitAddTorus.mFourierBasis k))
      =ᵐ[volume.restrict H] fun x =>
        (Real.sqrt (h ^ d) : ℂ) *
          UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)) *
          ∏ i, (Real.sinc (Real.pi * h * x.ofLp i) : ℂ) := by
  classical
  let ρ : PhysicalSpace d → ℂ :=
    (frequencyCell h k).indicator fun _ => (cellScale h d : ℂ)
  have hmTop : volume (frequencyCell h k) ≠ ⊤ := by
    rw [frequencyCell_volume hh]
    exact ENNReal.ofReal_ne_top
  have hm : MeasurableSet (frequencyCell h k) := frequencyCell_measurable h k
  let : IsFiniteMeasure ((volume : Measure (PhysicalSpace d)).restrict (frequencyCell h k)) :=
    isFiniteMeasure_restrict.mpr hmTop
  have hρ₁ : Integrable ρ := (integrable_indicator_iff hm).mpr (integrable_const _)
  have hρ₂ : MemLp ρ 2 := by
    apply (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr
    exact memLp_const _
  have hrho : hρ₂.toLp ρ = cellMode hh k := by
    apply Lp.ext
    exact (hρ₂.coeFn_toLp).trans indicatorConstLp_coeFn.symm
  have read := C182Rank.unitary_eq_classical_inverse_ae hρ₁ hρ₂
  rw [hrho] at read
  have hadj : (reverseCellAverage hh).adjoint =
      (cardinalLift hh : UnitCellL2 d →ₗᵢ[ℂ] PhysicalL2 d).toContinuousLinearMap := by
    rw [reverseCellAverage, ContinuousLinearMap.adjoint_adjoint]
  rw [hadj]
  have hc : cardinalLift hh (UnitAddTorus.mFourierBasis k) =
      (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).symm (cellMode hh k) := by
    apply (Lp.fourierTransformₗᵢ (PhysicalSpace d) ℂ).injective
    rw [LinearIsometryEquiv.apply_symm_apply, cardinalLift_fourier_basis]
  change ⇑(cardinalLift hh (UnitAddTorus.mFourierBasis k)) =ᵐ[volume.restrict H] _
  rw [hc]
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae read) ?_
  filter_upwards with x
  rw [Real.fourierInv_eq']
  let bounds (i : Fin d) : Set ℝ :=
    Ico ((k i : ℝ) * h - h / 2) ((k i : ℝ) * h + h / 2)
  let χ (i : Fin d) (p : ℝ) : ℂ :=
    Complex.exp (↑((2 * Real.pi * x.ofLp i) * p) * Complex.I)
  let coordinate := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have pointwise (p : PhysicalSpace d) :
      Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I) • ρ p =
        (cellScale h d : ℂ) *
          ∏ i, (bounds i).indicator (χ i) (coordinate p i) := by
    have coord (i : Fin d) : coordinate p i = p.ofLp i := rfl
    by_cases hp : p ∈ frequencyCell h k
    · have all (i : Fin d) : coordinate p i ∈ bounds i := hp i (mem_univ i)
      simp only [Set.indicator_of_mem hp, ρ, smul_eq_mul, indicator_of_mem (all _)]
      rw [mul_comm]
      congr 1
      rw [PiLp.inner_apply, ← Complex.exp_sum]
      congr 1
      simp only [coord, Real.inner_apply]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · have missing : ∃ i : Fin d, coordinate p i ∉ bounds i := by
        by_contra no
        apply hp
        exact fun i _ => not_not.mp (fun h => no ⟨i, h⟩)
      obtain ⟨i, hi⟩ := missing
      rw [show ρ p = 0 from indicator_of_notMem hp _, smul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]
  simp_rw [pointwise, integral_const_mul]
  rw [(PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
    (f := coordinate) (fun p => ∏ i, (bounds i).indicator (χ i) (p i))]
  rw [integral_fintype_prod_volume_eq_prod]
  have oneCoord (i : Fin d) :
      (∫ p, (bounds i).indicator (χ i) p) =
        fourier (k i) ((h * x.ofLp i : ℝ) : UnitAddCircle) *
          ((h : ℂ) * Real.sinc (Real.pi * h * x.ofLp i)) := by
    rw [integral_indicator (by exact measurableSet_Ico : MeasurableSet (bounds i))]
    change (∫ p in Ico ((k i : ℝ) * h - h / 2) ((k i : ℝ) * h + h / 2),
      Complex.exp (↑((2 * Real.pi * x.ofLp i) * p) * Complex.I)) = _
    rw [shiftedCellExp hh, fourier_coe_apply]
    have angle : (2 * Real.pi * x.ofLp i) * (h / 2) = Real.pi * h * x.ofLp i := by ring
    rw [angle, Complex.ofReal_mul]
    congr 2
    · push_cast
      ring
    · exact Complex.ofReal_mul _ _
  simp_rw [oneCoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  change (cellScale h d : ℂ) * (_ * ((h : ℂ)^d * _)) =
    (Real.sqrt (h ^ d) : ℂ) * _ * _
  have scale : (cellScale h d : ℂ) * (h : ℂ)^d = (Real.sqrt (h ^ d) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have pos : 0 < Real.sqrt (h ^ d) := Real.sqrt_pos.2 (pow_pos hh _)
    have sq := Real.sq_sqrt (pow_nonneg hh.le d)
    unfold cellScale
    field_simp [pos.ne']
    nlinarith only [sq]
  calc
    _ = ((cellScale h d : ℂ) * (h : ℂ)^d) *
          UnitAddTorus.mFourier k (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)) *
          ∏ i, (Real.sinc (Real.pi * h * x.ofLp i) : ℂ) := by
      change _ = _ * (∏ i, fourier (k i) ((h * x.ofLp i : ℝ) : UnitAddCircle)) * _
      ring
    _ = _ := by rw [scale]

private def unitSpatialCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}

private theorem unitSpatialCube_measurable (d : ℕ) : MeasurableSet (unitSpatialCube d) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

private def unitQuotient {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun i => (x i : UnitAddCircle)

private theorem unitQuotient_preserves (d : ℕ) :
    MeasurePreserving (@unitQuotient d) (volume.restrict (unitSpatialCube d)) volume := by
  let a : Fin d → ℝ := fun _ => -(1 / 2 : ℝ)
  have hm : Measurable (@unitQuotient d) :=
    .of_eval (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))
  have he := (UnitAddTorus.measurePreserving_equivPiIoc a).symm
  have hv := measurePreserving_subtype_coe (μa := (volume : Measure (Fin d → ℝ)))
    (unitSpatialCube_measurable d)
  refine ⟨hm, ?_⟩
  rw [← hv.map_eq, Measure.map_map hm hv.measurable]
  exact he.map_eq

private def scaledCoords {d : ℕ} {h : ℝ} (hh : 0 < h) : PhysicalSpace d ≃ᵐ (Fin d → ℝ) :=
  (MeasurableEquiv.smul₀ h hh.ne').trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm

/-- The physical central cell, scaled from the normalized torus cell. -/
def centralSpatialCell {d : ℕ} {h : ℝ} (hh : 0 < h) : Set (PhysicalSpace d) :=
  scaledCoords hh ⁻¹' unitSpatialCube d

private def normalizationMass (h : ℝ) (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (h ^ d)

private theorem normalizationMass_ne_zero {h : ℝ} (hh : 0 < h) (d : ℕ) :
    normalizationMass h d ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hh d)).ne'

private theorem scaledCoords_preserves {d : ℕ} {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (scaledCoords (d := d) hh) (normalizationMass h d • volume) volume := by
  have hs : MeasurePreserving (MeasurableEquiv.smul₀ h hh.ne' : PhysicalSpace d ≃ᵐ _)
      (normalizationMass h d • volume) volume := by
    refine ⟨(MeasurableEquiv.smul₀ h hh.ne' : PhysicalSpace d ≃ᵐ _).measurable, ?_⟩
    rw [MeasurableEquiv.coe_smul₀, Measure.map_smul _ (measurable_const_smul h).aemeasurable,
      Measure.map_addHaar_smul (volume : Measure (PhysicalSpace d)) hh.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hh _))]
    rw [normalizationMass, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hh.le _),
      mul_inv_cancel₀ (pow_ne_zero _ hh.ne'), ENNReal.ofReal_one, one_smul]
  exact (PiLp.volume_preserving_ofLp (Fin d)).comp hs

private def quotientAtPhysical {d : ℕ} {h : ℝ} (hh : 0 < h) :
    PhysicalSpace d → UnitAddTorus (Fin d) := unitQuotient ∘ scaledCoords hh

private theorem quotientAtPhysical_preserves {d : ℕ} {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (quotientAtPhysical (d := d) hh)
      (normalizationMass h d • (volume.restrict (centralSpatialCell hh))) volume := by
  have hs := scaledCoords_preserves (d := d) hh
  have hr : MeasurePreserving (scaledCoords (d := d) hh)
      ((normalizationMass h d • (volume : Measure (PhysicalSpace d))).restrict
        (centralSpatialCell hh))
      (volume.restrict (unitSpatialCube d)) := by
    refine ⟨hs.measurable, ?_⟩
    rw [centralSpatialCell, ← MeasurableEquiv.restrict_map, hs.map_eq]
  rw [← Measure.restrict_smul]
  exact (unitQuotient_preserves d).comp hr

private theorem rawScaled_memLp {d : ℕ} {h : ℝ} (hh : 0 < h) (g : UnitCellL2 d) :
    MemLp (fun x => (Real.sqrt (h ^ d) : ℂ) * g (quotientAtPhysical hh x)) 2
      (volume.restrict (centralSpatialCell hh)) := by
  let m : Measure (PhysicalSpace d) := volume.restrict (centralSpatialCell hh)
  let c := normalizationMass h d
  have hc : c ≠ 0 := normalizationMass_ne_zero hh d
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu := (Lp.memLp g).comp_measurePreserving (quotientAtPhysical_preserves hh)
  have hv := (hu.const_smul (Real.sqrt (h ^ d) : ℂ)).smul_measure (c := c⁻¹)
    (ENNReal.inv_ne_top.mpr hc)
  change MemLp _ 2 (c⁻¹ • (c • m)) at hv
  rw [smul_smul, ENNReal.inv_mul_cancel hc ht, one_smul] at hv
  exact hv

private theorem lpSq_readback {d : ℕ} {μ : Measure (PhysicalSpace d)}
    (v : Lp ℂ 2 μ) {f : PhysicalSpace d → ℂ} (hf : ⇑v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

private def scaledCellIsometry {d : ℕ} {h : ℝ} (hh : 0 < h) :
    UnitCellL2 d →ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict (centralSpatialCell
      hh)) := by
  let J (g : UnitCellL2 d) := (rawScaled_memLp hh g).toLp _
  have rep (g : UnitCellL2 d) :
      ⇑(J g) =ᵐ[volume.restrict (centralSpatialCell hh)]
        fun x => (Real.sqrt (h ^ d) : ℂ) * g (quotientAtPhysical hh x) :=
    (rawScaled_memLp hh g).coeFn_toLp
  let m : Measure (PhysicalSpace d) := volume.restrict (centralSpatialCell hh)
  have pullAE {f g : UnitAddTorus (Fin d) → ℂ} (hfg : f =ᵐ[volume] g) :
      (f ∘ quotientAtPhysical hh) =ᵐ[m] (g ∘ quotientAtPhysical hh) := by
    have hp := (quotientAtPhysical_preserves (d := d) hh).quasiMeasurePreserving.tendsto_ae hfg
    exact (Measure.ae_ennreal_smul_measure_iff (normalizationMass_ne_zero hh d)).mp hp
  refine { toFun := J, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro f g
    apply Lp.ext
    filter_upwards [rep (f + g), rep f, rep g, Lp.coeFn_add (J f) (J g),
      pullAE (Lp.coeFn_add f g)] with x hfg hf hg hadd hp
    simp only [Function.comp_apply, Pi.add_apply] at hp
    rw [hfg, hadd, Pi.add_apply, hf, hg, hp, mul_add]
  · intro c f
    change J (c • f) = c • J f
    apply Lp.ext
    filter_upwards [rep (c • f), rep f, Lp.coeFn_smul c (J f),
      pullAE (Lp.coeFn_smul c f)] with x hcf hf hsm hp
    simp only [Function.comp_apply, Pi.smul_apply] at hp
    rw [hcf, hsm, Pi.smul_apply, hf, hp, smul_eq_mul, smul_eq_mul]
    ring
  · intro f
    change ‖J f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let v := Lp.compMeasurePreserving (quotientAtPhysical hh)
      (quotientAtPhysical_preserves hh) f
    calc
      ‖J f‖ ^ 2 = ∫ x, ‖(Real.sqrt (h ^ d) : ℂ) * f (quotientAtPhysical hh x)‖ ^ 2 ∂m :=
        lpSq_readback (J f) (rep f)
      _ = ∫ x, ‖f (quotientAtPhysical hh x)‖ ^ 2 ∂(normalizationMass h d • m) := by
        simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (pow_nonneg hh.le d)]
        rw [integral_smul_measure, normalizationMass,
          ENNReal.toReal_ofReal (pow_nonneg hh.le d), smul_eq_mul, integral_const_mul]
      _ = ‖v‖ ^ 2 :=
        (lpSq_readback v (Lp.coeFn_compMeasurePreserving f (quotientAtPhysical_preserves hh))).symm
      _ = ‖f‖ ^ 2 := by rw [Lp.norm_compMeasurePreserving]


/-- Restrict the actual physical pullback to the aperture. The scalar factor
is the square root of the Haar normalization (and is part of the map). -/
def scaledApertureRestriction {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) :
    UnitCellL2 d →L[ℂ] Lp ℂ 2 (volume.restrict H) := by
  let m : Measure (PhysicalSpace d) := volume.restrict H
  let J := scaledCellIsometry (d := d) hh
  have hle : m ≤ volume.restrict (centralSpatialCell hh) :=
    Measure.restrict_mono_set volume inside
  let K (g : UnitCellL2 d) := ((Lp.memLp (J g)).mono_measure hle).toLp (J g)
  have rep (g : UnitCellL2 d) : ⇑(K g) =ᵐ[m] (J g : PhysicalSpace d → ℂ) :=
    MemLp.coeFn_toLp _
  refine LinearMap.mkContinuous { toFun := K, map_add' := ?_, map_smul' := ?_ } 1 ?_
  · intro f g
    apply Lp.ext
    filter_upwards [rep (f + g), rep f, rep g, Lp.coeFn_add (K f) (K g),
      (ae_mono hle) (Lp.coeFn_add (J f) (J g))] with x hfg hf hg hadd hp
    rw [hfg, hadd, Pi.add_apply, hf, hg, map_add, hp]
    rfl
  · intro c f
    change K (c • f) = c • K f
    apply Lp.ext
    filter_upwards [rep (c • f), rep f, Lp.coeFn_smul c (K f),
      (ae_mono hle) (Lp.coeFn_smul c (J f))] with x hcf hf hsm hp
    rw [hcf, hsm, Pi.smul_apply, hf, map_smul, hp]
    rfl
  · intro f
    change ‖K f‖ ≤ 1 * ‖f‖
    rw [one_mul, ← J.norm_map f]
    rw [Lp.norm_def (K f), Lp.norm_def (J f), eLpNorm_congr_ae (rep f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hle)

private theorem scaledApertureRestriction_rep {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) (g : UnitCellL2 d) :
    ⇑(scaledApertureRestriction hh H inside g) =ᵐ[volume.restrict H]
      fun x => (Real.sqrt (h ^ d) : ℂ) * g (quotientAtPhysical hh x) := by
  have hle := Measure.restrict_mono_set (volume : Measure (PhysicalSpace d)) inside
  exact Filter.EventuallyEq.trans
    (MemLp.coeFn_toLp ((Lp.memLp (scaledCellIsometry hh g)).mono_measure hle))
    ((ae_mono hle) ((rawScaled_memLp hh g).coeFn_toLp))

private def sincWeight {d : ℕ} (h : ℝ) (x : PhysicalSpace d) : ℂ :=
  ∏ i, (Real.sinc (Real.pi * h * x.ofLp i) : ℂ)

private theorem norm_sincWeight {d : ℕ} (h : ℝ) (x : PhysicalSpace d) :
    ‖sincWeight h x‖ ≤ 1 := by
  rw [sincWeight, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sinc_le_one _)

private theorem sincProduct_memLp {d : ℕ} (h : ℝ) (μ : Measure (PhysicalSpace d))
    (f : Lp ℂ 2 μ) : MemLp (fun x => sincWeight h x * f x) 2 μ := by
  have hc : Continuous (@sincWeight d h) := by
    unfold sincWeight
    fun_prop
  apply (Lp.memLp f).of_le_mul (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (c := 1)
  exact Filter.Eventually.of_forall fun x => by
    change ‖sincWeight h x * f x‖ ≤ 1 * ‖f x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_sincWeight h x) (norm_nonneg _)

private def sincMultiplier {d : ℕ} (h : ℝ) (μ : Measure (PhysicalSpace d)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  let M (f : Lp ℂ 2 μ) := (sincProduct_memLp h μ f).toLp _
  have rep (f : Lp ℂ 2 μ) : ⇑(M f) =ᵐ[μ] (fun x => sincWeight h x * f x) :=
    (sincProduct_memLp h μ f).coeFn_toLp
  refine LinearMap.mkContinuous { toFun := M, map_add' := ?_, map_smul' := ?_ } 1 ?_
  · intro f g
    apply Lp.ext
    filter_upwards [rep (f + g), rep f, rep g, Lp.coeFn_add (M f) (M g),
      Lp.coeFn_add f g] with x hfg hf hg hadd hp
    rw [hfg, hadd, hp, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  · intro c f
    change M (c • f) = c • M f
    apply Lp.ext
    filter_upwards [rep (c • f), rep f, Lp.coeFn_smul c (M f),
      Lp.coeFn_smul c f] with x hcf hf hsm hp
    rw [hcf, hsm, hp, Pi.smul_apply, Pi.smul_apply, hf, smul_eq_mul, smul_eq_mul]
    ring
  · intro f
    change ‖M f‖ ≤ 1 * ‖f‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [rep f] with x hx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_sincWeight h x) (norm_nonneg _)

/-- All-vector central readback, as the exact restricted L² identity.
The otherwise non-periodic sinc factor appears only on the aperture. -/
theorem reverseCellAverage_adjoint_on_aperture {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) (g : UnitCellL2 d) :
    ⇑(LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H ((reverseCellAverage hh).adjoint g))
      =ᵐ[volume.restrict H]
        fun x => (∏ i, (Real.sinc (Real.pi * h * x.ofLp i) : ℂ)) *
          scaledApertureRestriction hh H inside g x := by
  let m : Measure (PhysicalSpace d) := volume.restrict H
  let b := UnitAddTorus.mFourierBasis (d := Fin d)
  let A := (LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H).comp
    (reverseCellAverage hh).adjoint
  let B := (sincMultiplier h m).comp (scaledApertureRestriction hh H inside)
  have basisEq (k : Fin d → ℤ) : A (b k) = B (b k) := by
    have he : ⇑(b k) =ᵐ[volume] UnitAddTorus.mFourier k := by
      rw [show b k = UnitAddTorus.mFourierLp 2 k from congrFun UnitAddTorus.coe_mFourierBasis k]
      exact UnitAddTorus.coeFn_mFourierLp 2 k
    have pullAE := (quotientAtPhysical_preserves (d := d) hh).quasiMeasurePreserving.tendsto_ae he
    have pullQ := (Measure.ae_ennreal_smul_measure_iff (normalizationMass_ne_zero hh d)).mp pullAE
    have pullH := (ae_mono (Measure.restrict_mono_set volume inside)) pullQ
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ H ((reverseCellAverage hh).adjoint (b k)),
      reverseCellAverage_adjoint_basis_on_aperture hh H k,
      scaledApertureRestriction_rep hh H inside (b k),
      (sincProduct_memLp h m (scaledApertureRestriction hh H inside (b k))).coeFn_toLp,
      pullH] with x hA hU hj hB hp
    change ((LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H)
      ((reverseCellAverage hh).adjoint (b k))) x =
      (sincMultiplier h m (scaledApertureRestriction hh H inside (b k))) x
    change (sincMultiplier h m (scaledApertureRestriction hh H inside (b k))) x = _ at hB
    rw [hA, hU, hB, hj]
    change (b k) (quotientAtPhysical hh x) = _ at hp
    rw [hp, sincWeight]
    exact mul_comm _ _
  have eq : A g = B g := by
    have hA := (b.hasSum_repr g).mapL A
    have hB := (b.hasSum_repr g).mapL B
    simp only [map_smul, basisEq] at hA hB
    exact hA.unique hB
  change ⇑(A g) =ᵐ[m] _
  rw [eq]
  exact (sincProduct_memLp h m (scaledApertureRestriction hh H inside g)).coeFn_toLp

private def centralRepresentative {d : ℕ} {h : ℝ} (hh : 0 < h) :
    UnitAddTorus (Fin d) → PhysicalSpace d :=
  (scaledCoords hh).symm ∘ Subtype.val ∘
    UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))

private theorem centralRepresentative_left_inv {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x : PhysicalSpace d} (hx : x ∈ centralSpatialCell hh) :
    centralRepresentative hh (quotientAtPhysical hh x) = x := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
  let v : {y : Fin d → ℝ // ∀ i, y i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} :=
    ⟨scaledCoords hh x, hx⟩
  change (scaledCoords hh).symm (e (e.symm v)).val = x
  rw [MeasurableEquiv.apply_symm_apply]
  exact (scaledCoords hh).symm_apply_apply x

private theorem centralRepresentative_preserves {d : ℕ} {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (centralRepresentative (d := d) hh) volume
      (normalizationMass h d • volume.restrict (centralSpatialCell hh)) := by
  let m : Measure (PhysicalSpace d) :=
    normalizationMass h d • volume.restrict (centralSpatialCell hh)
  have hq := quotientAtPhysical_preserves (d := d) hh
  have hmeas : Measurable (centralRepresentative (d := d) hh) :=
    (scaledCoords hh).symm.measurable.comp (measurable_subtype_coe.comp
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))).measurable)
  refine ⟨hmeas, ?_⟩
  change Measure.map (centralRepresentative hh) volume = m
  rw [← hq.map_eq, Measure.map_map hmeas hq.measurable, ← Measure.map_id (μ := m)]
  apply Measure.map_congr
  have hs : MeasurableSet (centralSpatialCell (d := d) hh) :=
    (unitSpatialCube_measurable d).preimage (scaledCoords hh).measurable
  have full : ∀ᵐ x ∂m, x ∈ centralSpatialCell hh :=
    Measure.ae_smul_measure (ae_restrict_mem hs) (normalizationMass h d)
  filter_upwards [full] with x hx
  exact centralRepresentative_left_inv hh hx

private theorem scopedCentralPullback_surjective {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Function.Surjective (scaledCellIsometry (d := d) hh) := by
  intro f
  let a := Real.sqrt (h ^ d)
  have ha0 : 0 < a := Real.sqrt_pos.2 (pow_pos hh _)
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  let m : Measure (PhysicalSpace d) := volume.restrict (centralSpatialCell hh)
  let v : UnitAddTorus (Fin d) → ℂ :=
    fun z => (a : ℂ)⁻¹ * f (centralRepresentative hh z)
  have hf := (Lp.memLp f).smul_measure (c := normalizationMass h d) ENNReal.ofReal_ne_top
  have hv : MemLp v 2 volume :=
    (hf.comp_measurePreserving (centralRepresentative_preserves hh)).const_smul (a : ℂ)⁻¹
  let g := hv.toLp v
  have hg := hv.coeFn_toLp
  have hg' : ∀ᵐ x ∂m, g (quotientAtPhysical hh x) = v (quotientAtPhysical hh x) :=
    (Measure.ae_ennreal_smul_measure_iff (normalizationMass_ne_zero hh d)).mp
      ((quotientAtPhysical_preserves (d := d) hh).quasiMeasurePreserving.tendsto_ae hg)
  have hs : MeasurableSet (centralSpatialCell (d := d) hh) :=
    (unitSpatialCube_measurable d).preimage (scaledCoords hh).measurable
  refine ⟨g, Lp.ext ?_⟩
  change ⇑((rawScaled_memLp hh g).toLp _) =ᵐ[m] (f : PhysicalSpace d → ℂ)
  filter_upwards [(rawScaled_memLp hh g).coeFn_toLp, hg', ae_restrict_mem hs]
    with x hx hgi hxi
  rw [hx, hgi]
  change (a : ℂ) * ((a : ℂ)⁻¹ * f (centralRepresentative hh (quotientAtPhysical hh x))) = f x
  rw [centralRepresentative_left_inv hh hxi, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- The true normalized aperture restriction has a norm-preserving right
inverse: extend by zero on the central physical cell, then take its unique
normalized torus representative. -/
theorem scaledApertureRestriction_norm_preserving_preimage {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hmeas : MeasurableSet H) (inside : H ⊆ centralSpatialCell hh)
    (f : Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict H)) :
    ∃ g : UnitCellL2 d, scaledApertureRestriction hh H inside g = f ∧ ‖g‖ = ‖f‖ := by
  let m : Measure (PhysicalSpace d) := volume.restrict (centralSpatialCell hh)
  have hm : m.restrict H = volume.restrict H := Measure.restrict_restrict_of_subset inside
  have hle : volume.restrict H ≤ m := Measure.restrict_mono_set volume inside
  have hw : MemLp (H.indicator (⇑f)) 2 m := by
    apply (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr
    rw [hm]
    exact Lp.memLp f
  let w := hw.toLp (H.indicator (⇑f))
  have wr := hw.coeFn_toLp
  obtain ⟨g, hg⟩ := scopedCentralPullback_surjective hh w
  refine ⟨g, ?_, ?_⟩
  · apply Lp.ext
    change ⇑(((Lp.memLp (scaledCellIsometry hh g)).mono_measure hle).toLp _) =ᵐ[volume.restrict
      H] _
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (scaledCellIsometry hh g)).mono_measure hle),
      (ae_mono hle) wr, ae_restrict_mem hmeas] with x hx hwr hxH
    rw [hx, hg, hwr, indicator_of_mem hxH]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖g‖ ^ 2 = ‖w‖ ^ 2 := by rw [← hg, (scaledCellIsometry hh).norm_map]
      _ = ∫ x, ‖(H.indicator (⇑f)) x‖ ^ 2 ∂m := lpSq_readback w wr
      _ = ∫ x, ‖f x‖ ^ 2 ∂volume.restrict H := by
        have e : (fun x => ‖(H.indicator (⇑f)) x‖ ^ 2) =
            H.indicator (fun x => ‖f x‖ ^ 2) := by
          funext x
          by_cases h : x ∈ H <;> simp [h]
        rw [e, integral_indicator hmeas, hm]
      _ = ‖f‖ ^ 2 := (lpSq_readback f Filter.EventuallyEq.rfl).symm


open scoped ComplexConjugate

private theorem coisometry_of_norm_preimages {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : A →L[ℂ] B) (bound : ∀ x, ‖T x‖ ≤ ‖x‖)
    (lift : ∀ y, ∃ x, T x = y ∧ ‖x‖ = ‖y‖) :
    ∀ y, T (T.adjoint y) = y := by
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one fun x => by simpa using bound x
  intro y
  obtain ⟨x, hxy, hxNorm⟩ := lift y
  have hadj : ‖T.adjoint y‖ ≤ ‖y‖ := by
    have h := T.adjoint.le_opNorm y
    rw [ContinuousLinearMap.adjoint.norm_map] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg y))
  have hinner : RCLike.re (inner ℂ x (T.adjoint y)) = ‖y‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right, hxy, inner_self_eq_norm_sq]
  have zero : x - T.adjoint y = 0 := by
    apply norm_eq_zero.mp
    have sq : ‖x - T.adjoint y‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hinner, hxNorm]
      nlinarith only [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg y)).mpr hadj]
    by_contra h
    exact (not_lt_of_ge sq) (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))
  rw [← sub_eq_zero.mp zero, hxy]

private theorem coisometric_exterior_sq {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : A →L[ℂ] B) (right : ∀ y, T (T.adjoint y) = y) (x : A) :
    ‖x - T.adjoint (T x)‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  have hadj : ‖T.adjoint (T x)‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [T.adjoint.apply_norm_sq_eq_inner_adjoint_right, ContinuousLinearMap.adjoint_adjoint]
    change RCLike.re (inner ℂ (T x) (T (T.adjoint (T x)))) = _
    rw [right, inner_self_eq_norm_sq]
  have hi : RCLike.re (inner ℂ x (T.adjoint (T x))) = ‖T x‖ ^ 2 :=
    (T.apply_norm_sq_eq_inner_adjoint_right x).symm
  rw [norm_sub_sq (𝕜 := ℂ), hi, hadj]
  ring

private theorem physicalApertureNormPreimage {d : ℕ} (H : Set (PhysicalSpace d))
    (hm : MeasurableSet H) (v : Lp ℂ 2 (volume.restrict H)) :
    ∃ f : PhysicalL2 d,
      LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H f = v ∧ ‖f‖ = ‖v‖ := by
  have he : MemLp (H.indicator (⇑v)) 2 (volume : Measure (PhysicalSpace d)) :=
    (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Lp.memLp v)
  let f := he.toLp (H.indicator (⇑v))
  have rep := he.coeFn_toLp
  refine ⟨f, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ H f, ae_restrict_of_ae rep,
      ae_restrict_mem hm] with x hR hf hx
    rw [hR, hf, indicator_of_mem hx]
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lpSq_readback f rep, lpSq_readback v Filter.EventuallyEq.rfl]
    have e : (fun x => ‖(H.indicator (⇑v)) x‖ ^ 2) = H.indicator (fun x => ‖v x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ H <;> simp [hx]
    rw [e, integral_indicator hm]

private theorem reverse_exterior_control {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (R : X →L[ℂ] Z) (j : Y →L[ℂ] Z) (D : X →L[ℂ] Y) (M : Z →L[ℂ] Z)
    (Rco : ∀ y, R (R.adjoint y) = y) (jco : ∀ y, j (j.adjoint y) = y)
    (isU : ∀ g, ‖D.adjoint g‖ = ‖g‖) (modeRead : R.comp D.adjoint = M.comp j) (f : X) :
    ‖D f‖ ^ 2 - ‖j (D f)‖ ^ 2 ≤ ‖f‖ ^ 2 - ‖R f‖ ^ 2 := by
  let U := D.adjoint
  let E := ContinuousLinearMap.id ℂ (X) - R.adjoint.comp R
  let P := ContinuousLinearMap.id ℂ (Y) - j.adjoint.comp j
  have Uadj : U.adjoint = D := ContinuousLinearMap.adjoint_adjoint D
  have Dnorm : ‖D‖ ≤ 1 := by
    rw [← Uadj, ContinuousLinearMap.adjoint.norm_map]
    exact U.opNorm_le_bound zero_le_one fun g => by rw [one_mul, isU]
  have eSq (x : X) : ‖E x‖ ^ 2 = ‖x‖ ^ 2 - ‖R x‖ ^ 2 :=
    coisometric_exterior_sq R Rco x
  have pSq (g : Y) : ‖P g‖ ^ 2 = ‖g‖ ^ 2 - ‖j g‖ ^ 2 :=
    coisometric_exterior_sq j jco g
  have pAdj : P.adjoint = P := by simp [P, ContinuousLinearMap.adjoint_id]
  have pJ (g : Y) : j (P g) = 0 := by
    change j (g - j.adjoint (j g)) = 0
    rw [map_sub, jco, sub_self]
  have read (g : Y) : R (U g) = M (j g) :=
    congrArg (fun T : Y →L[ℂ] _ => T g) modeRead
  have RUP : R.comp (U.comp P) = 0 := by
    apply ContinuousLinearMap.ext
    intro g
    change R (U (P g)) = 0
    rw [read, pJ, map_zero]
  have PDR : P.comp (D.comp R.adjoint) = 0 := by
    have a := congrArg (fun T : Y →L[ℂ] _ => T.adjoint) RUP
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
      Uadj, pAdj, map_zero] using a
  have cut (x : X) : P (D (E x)) = P (D x) := by
    change P (D (x - R.adjoint (R x))) = P (D x)
    rw [map_sub, map_sub]
    have z : P (D (R.adjoint (R x))) = 0 :=
      congrArg (fun T : _ →L[ℂ] Y => T (R x)) PDR
    rw [z, sub_zero]
  have ext_le (x : X) : ‖P (D x)‖ ≤ ‖E x‖ := by
    rw [← cut]
    have hp : ‖P (D (E x))‖ ≤ ‖D (E x)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [pSq]
      exact sub_le_self _ (sq_nonneg _)
    exact hp.trans ((D.le_opNorm (E x)).trans (by
      simpa using mul_le_mul_of_nonneg_right Dnorm (norm_nonneg (E x))))
  have sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (ext_le f)
  rwa [pSq, eSq] at sq

private theorem reverse_center_control {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    (R : X →L[ℂ] Z) (j : Y →L[ℂ] Z) (D : X →L[ℂ] Y) (M : Z →L[ℂ] Z)
    (Rco : ∀ y, R (R.adjoint y) = y) (jco : ∀ y, j (j.adjoint y) = y)
    (isU : ∀ g, ‖D.adjoint g‖ = ‖g‖) (modeRead : R.comp D.adjoint = M.comp j)
    (Mself : M.adjoint = M) (Mlower : ∀ v, (Real.sqrt 3 / 2) * ‖v‖ ≤ ‖M v‖) (f : X) :
    ‖M (R f)‖ ≤ ‖j (D f)‖ + ‖f - R.adjoint (R f)‖ / 2 := by
  let U := D.adjoint
  let E := ContinuousLinearMap.id ℂ (X) - R.adjoint.comp R
  let γ : ℝ := Real.sqrt 3 / 2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγsq : γ ^ 2 = 3 / 4 := by
    dsimp [γ]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have Uadj : U.adjoint = D := ContinuousLinearMap.adjoint_adjoint D
  have eSq (x : X) : ‖E x‖ ^ 2 = ‖x‖ ^ 2 - ‖R x‖ ^ 2 :=
    coisometric_exterior_sq R Rco x
  have eAdj : E.adjoint = E := by simp [E, ContinuousLinearMap.adjoint_id]
  have eR (x : X) : R (E x) = 0 := by
    change R (x - R.adjoint (R x)) = 0
    rw [map_sub, Rco, sub_self]
  have idem (x : X) : E (E x) = E x := by
    change E x - R.adjoint (R (E x)) = E x
    rw [eR, map_zero, sub_zero]
  have read (g : Y) : R (U g) = M (j g) :=
    congrArg (fun T : Y →L[ℂ] _ => T g) modeRead
  have jDR (v : Z) : j (D (R.adjoint v)) = M v := by
    have a := congrArg (fun T : Y →L[ℂ] _ => T.adjoint) modeRead
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, Mself] at a
    have h := congrArg (fun T : _ →L[ℂ] Y => T v) a
    change D (R.adjoint v) = j.adjoint (M v) at h
    rw [h, jco]
  let T := E.comp (U.comp j.adjoint)
  have jadjNorm (v : Z) : ‖j.adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [j.adjoint.apply_norm_sq_eq_inner_adjoint_right, ContinuousLinearMap.adjoint_adjoint]
    change RCLike.re (inner ℂ v (j (j.adjoint v))) = _
    rw [jco, inner_self_eq_norm_sq]
  have Tnorm : ‖T‖ ≤ 1 / 2 := by
    apply T.opNorm_le_bound (by norm_num)
    intro v
    have lower := (sq_le_sq₀ (mul_nonneg hγ.le (norm_nonneg v)) (norm_nonneg _)).mpr (Mlower v)
    rw [mul_pow, hγsq] at lower
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp
    change ‖E (U (j.adjoint v))‖ ^ 2 ≤ _
    rw [eSq, read, jco, isU, jadjNorm]
    nlinarith only [lower]
  have remainder : ‖j (D (E f))‖ ≤ ‖E f‖ / 2 := by
    have Tadj : T.adjoint = j.comp (D.comp E) := by
      change (E.comp (U.comp j.adjoint)).adjoint = j.comp (D.comp E)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, Uadj, eAdj, ContinuousLinearMap.comp_assoc]
    have h := T.adjoint.le_opNorm (E f)
    rw [ContinuousLinearMap.adjoint.norm_map, Tadj] at h
    change ‖j (D (E (E f)))‖ ≤ ‖T‖ * ‖E f‖ at h
    rw [idem] at h
    refine h.trans ?_
    calc
      ‖T‖ * ‖E f‖ ≤ (1 / 2 : ℝ) * ‖E f‖ :=
        mul_le_mul_of_nonneg_right Tnorm (norm_nonneg (E f))
      _ = ‖E f‖ / 2 := by ring
  have center : j (D f) = M (R f) + j (D (E f)) := by
    have part : R.adjoint (R f) + E f = f := by
      change R.adjoint (R f) + (f - R.adjoint (R f)) = f
      abel
    calc
      j (D f) = j (D (R.adjoint (R f) + E f)) := congrArg (fun x => j (D x)) part.symm
      _ = _ := by rw [map_add, map_add, jDR]
  have tri := norm_add_le (j (D f)) (-(j (D (E f))))
  have lhs : j (D f) + -(j (D (E f))) = M (R f) := by rw [center]; abel
  rw [lhs, norm_neg] at tri
  exact tri.trans (add_le_add_right remainder _)

/-- Exact plane-to-torus leakage estimates in the physical aperture norms.
The retained small-cell geometry is the pointwise central window lower bound;
the map, normalization, and concentration comparison are not hypotheses. -/
theorem reverseCellAverage_leakage {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hm : MeasurableSet H) (inside : H ⊆ centralSpatialCell hh)
    (window : ∀ x ∈ H, Real.sqrt 3 / 2 ≤ ∏ i, Real.sinc (Real.pi * h * x.ofLp i))
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1 / 4) (f : PhysicalL2 d)
    (leak : ‖f‖ ^ 2 - ‖LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H f‖ ^ 2 ≤ q * ‖f‖ ^ 2) :
    ‖f‖ ^ 2 / 4 ≤ ‖reverseCellAverage hh f‖ ^ 2 ∧
      ‖reverseCellAverage hh f‖ ^ 2 -
        ‖scaledApertureRestriction hh H inside (reverseCellAverage hh f)‖ ^ 2 ≤
        (4 * q) * ‖reverseCellAverage hh f‖ ^ 2 := by
  let R := LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H
  have leakR : ‖f‖ ^ 2 - ‖R f‖ ^ 2 ≤ q * ‖f‖ ^ 2 := leak
  let j := scaledApertureRestriction hh H inside
  let D := reverseCellAverage (d := d) hh
  let U := D.adjoint
  let E := ContinuousLinearMap.id ℂ (PhysicalL2 d) - R.adjoint.comp R
  let M := sincMultiplier h (volume.restrict H)
  let γ : ℝ := Real.sqrt 3 / 2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγsq : γ ^ 2 = 3 / 4 := by
    dsimp [γ]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have Rco := coisometry_of_norm_preimages R (norm_Lp_toLp_restrict_le H)
    (physicalApertureNormPreimage H hm)
  have jBound : ‖j‖ ≤ 1 := by
    unfold j scaledApertureRestriction
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have jNormBound (x : UnitCellL2 d) : ‖j x‖ ≤ ‖x‖ := by
    refine (j.le_opNorm x).trans ?_
    simpa using mul_le_mul_of_nonneg_right jBound (norm_nonneg x)
  have jco := coisometry_of_norm_preimages j jNormBound
    (scaledApertureRestriction_norm_preserving_preimage hh H hm inside)
  have isU (g : UnitCellL2 d) : ‖U g‖ = ‖g‖ := by
    change ‖((reverseCellAverage hh).adjoint) g‖ = _
    rw [reverseCellAverage, ContinuousLinearMap.adjoint_adjoint]
    exact (cardinalLift hh).norm_map g
  have eSq (x : PhysicalL2 d) : ‖E x‖ ^ 2 = ‖x‖ ^ 2 - ‖R x‖ ^ 2 :=
    coisometric_exterior_sq R Rco x
  have modeRead : R.comp U = M.comp j := by
    apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    exact Filter.EventuallyEq.trans
      (reverseCellAverage_adjoint_on_aperture hh H inside g)
      ((sincProduct_memLp h (volume.restrict H) (j g)).coeFn_toLp.symm)
  have Mself : M.adjoint = M := by
    apply LinearMap.IsSymmetric.clm_adjoint_eq
    intro v w
    change inner ℂ (M v) w = inner ℂ v (M w)
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(sincProduct_memLp h (volume.restrict H) v).coeFn_toLp,
      (sincProduct_memLp h (volume.restrict H) w).coeFn_toLp] with x hv hw
    change (M v) x = _ at hv
    change (M w) x = _ at hw
    rw [hv, hw, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have reW : conj (sincWeight h x) = sincWeight h x := by
      simp only [sincWeight, map_prod, Complex.conj_ofReal]
    rw [reW]
    ring
  have Mlower (v : Lp ℂ 2 (volume.restrict H)) : γ * ‖v‖ ≤ ‖M v‖ := by
    have hv : ‖v‖ ≤ γ⁻¹ * ‖M v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [ae_restrict_mem hm, (sincProduct_memLp h (volume.restrict H) v).coeFn_toLp]
        with x hx hr
      change (M v) x = _ at hr
      have hw : γ ≤ ‖sincWeight h x‖ := by
        rw [sincWeight, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs]
        exact (window x hx).trans (le_abs_self _)
      rw [hr, norm_mul]
      have hb := mul_le_mul_of_nonneg_right hw (norm_nonneg (v x))
      exact (le_inv_mul_iff₀ hγ).mpr hb
    exact (le_inv_mul_iff₀ hγ).mp hv
  have tri := reverse_center_control R j D M Rco jco isU modeRead Mself Mlower f
  have hOutside := reverse_exterior_control R j D M Rco jco isU modeRead f
  have hE : ‖E f‖ ≤ ‖f‖ / 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [eSq]
    nlinarith only [leakR, mul_le_mul_of_nonneg_right hq₁ (sq_nonneg ‖f‖)]
  have hR : (3 / 4 : ℝ) * ‖f‖ ≤ γ * ‖R f‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hγsq]
    nlinarith only [leakR, mul_le_mul_of_nonneg_right hq₁ (sq_nonneg ‖f‖)]
  have hInner : ‖f‖ / 2 ≤ ‖j (D f)‖ := by
    change ‖M (R f)‖ ≤ ‖j (D f)‖ + ‖E f‖ / 2 at tri
    linarith only [hR, Mlower (R f), tri, hE]
  have hDJ := (j.le_opNorm (D f)).trans
    (by simpa using mul_le_mul_of_nonneg_right jBound (norm_nonneg (D f)))
  have hNorm : ‖f‖ ^ 2 / 4 ≤ ‖D f‖ ^ 2 := by
    have h := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hInner.trans hDJ)
    nlinarith only [h]
  exact ⟨hNorm, hOutside.trans (leakR.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hNorm hq₀]))⟩

open scoped Pointwise

/-- The actual fixed-body radius/cell choice: the uniform small parameter is
chosen before the integer cell scale. The central sinc margin and aperture
inclusion then hold simultaneously for every positive cell scale. -/
theorem reverseCellAverage_smallCell_geometry {d : ℕ} (A : Set (PhysicalSpace d))
    {M : ℝ} (hM : 0 < M) (bound : ∀ x ∈ A, ‖x‖ ≤ M) :
    ∃ s₀ > 0, ∀ (n : ℕ) (hn : 0 < n) (s : ℝ), 0 < s → s < s₀ →
      (s * (n : ℝ)) • A ⊆ centralSpatialCell
        (h := (2 * Real.pi * (n : ℝ))⁻¹) (by positivity) ∧
      ∀ x ∈ (s * (n : ℝ)) • A,
        Real.sqrt 3 / 2 ≤ ∏ i, Real.sinc (Real.pi * (2 * Real.pi * (n : ℝ))⁻¹ * x.ofLp i) := by
  classical
  let W (y : PhysicalSpace d) : ℝ := ∏ i, Real.sinc (Real.pi * y.ofLp i)
  have cw : Continuous W := by unfold W; fun_prop
  have Wzero : W 0 = 1 := by
    simp [W, Real.sinc_zero]
  have k : Real.sqrt 3 / 2 < (1 : ℝ) := by
    have square := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [square, Real.sqrt_nonneg (3 : ℝ)]
  obtain ⟨δ, hδ, hw⟩ := Metric.continuousAt_iff.mp
    (cw.continuousAt (x := (0 : PhysicalSpace d))) (1 - Real.sqrt 3 / 2) (sub_pos.mpr k)
  let r := min δ (1 / 2 : ℝ)
  have hr : 0 < r := lt_min hδ (by norm_num)
  let s₀ := (2 * Real.pi) * r / M
  refine ⟨s₀, by positivity, ?_⟩
  intro n hn s hs hss
  let h : ℝ := (2 * Real.pi * (n : ℝ))⁻¹
  have nr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := by dsimp [h]; positivity
  have hs₂ : 0 ≤ s / (2 * Real.pi) := by positivity
  have hhr : h * (s * (n : ℝ)) = s / (2 * Real.pi) := by
    dsimp [h]
    field_simp [nr.ne', Real.pi_ne_zero]
  have hsmall : s / (2 * Real.pi) * M < r := by
    have h1 := (lt_div_iff₀ hM).mp hss
    have h2 := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).2
      (show s * M < r * (2 * Real.pi) by simpa only [mul_comm r] using h1)
    simpa only [div_mul_eq_mul_div] using h2
  have small (x : PhysicalSpace d) (hx : x ∈ (s * (n : ℝ)) • A) : ‖h • x‖ < r := by
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
    rw [smul_smul, hhr, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₂]
    exact (mul_le_mul_of_nonneg_left (bound y hy) hs₂).trans_lt hsmall
  constructor
  · intro x hx
    change x ∈ centralSpatialCell hh
    change ∀ i : Fin d, (h • x).ofLp i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
    intro i
    have ha : |(h • x).ofLp i| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (h • x) i).trans_lt ((small x hx).trans_le (min_le_right _ _))
    have lh := abs_lt.mp ha
    exact ⟨lh.1, by linarith only [lh.2]⟩
  · intro x hx
    have hd : dist (h • x) 0 < δ := by
      rw [dist_zero_right]
      exact (small x hx).trans_le (min_le_left _ _)
    have w := hw hd
    rw [Wzero, Real.dist_eq] at w
    have lower := (abs_lt.mp w).1
    have lw : Real.sqrt 3 / 2 ≤ W (h • x) := by linarith only [lower]
    change Real.sqrt 3 / 2 ≤ ∏ i, Real.sinc (Real.pi * h * x.ofLp i)
    simpa only [W, PiLp.smul_apply, smul_eq_mul, mul_assoc] using lw



/-- The already-used reverse torus cell is the same half-open physical cell as
the printed forward spread, not a separately normalized region. -/
theorem centralSpatialCell_inv_iff {d : ℕ} {L : ℝ} (hL : 0 < L) (x : PhysicalSpace d) :
    x ∈ centralSpatialCell (inv_pos.mpr hL) ↔
      ∀ i, x.ofLp i ∈ Ioc (-(L / 2)) (L / 2) := by
  change (∀ i, L⁻¹ * x.ofLp i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) ↔ _
  simp only [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, inv_mul_eq_div, mem_Ioc]
  constructor
  · intro hh i
    have hi := hh i
    have l := (lt_div_iff₀ hL).1 hi.1
    have u := (div_le_iff₀ hL).1 hi.2
    exact ⟨by linarith only [l], by linarith only [u]⟩
  · intro hh i
    have hi := hh i
    exact ⟨(lt_div_iff₀ hL).2 (by linarith only [hi.1]),
      (div_le_iff₀ hL).2 (by linarith only [hi.2])⟩

/-- Read the actual already checked torus aperture restriction on an arbitrary
chosen representative, preserving its built-in Haar normalization. -/
theorem scaledApertureRestriction_actual_readback {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) (g : UnitCellL2 d)
    (f : UnitAddTorus (Fin d) → ℂ) (rep : ⇑g =ᵐ[volume] f) :
    ⇑(scaledApertureRestriction hh H inside g) =ᵐ[volume.restrict H]
      fun x => (Real.sqrt (h ^ d) : ℂ) * f (fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)) := by
  have atCentral :=
    (quotientAtPhysical_preserves (d := d) hh).quasiMeasurePreserving.tendsto_ae rep
  have clean := (Measure.ae_ennreal_smul_measure_iff (normalizationMass_ne_zero hh d)).mp atCentral
  filter_upwards [scaledApertureRestriction_rep hh H inside g,
    ae_mono (Measure.restrict_mono_set (volume : Measure (PhysicalSpace d)) inside) clean] with x
      hx hrep
  change _ = (Real.sqrt (h ^ d) : ℂ) * f (quotientAtPhysical hh x)
  change g (quotientAtPhysical hh x) = f (quotientAtPhysical hh x) at hrep
  rw [hx, hrep]

/-- The actual restriction into the entire physical torus cell has no norm
loss. No new measure-preserving chart is introduced. -/
theorem scaledApertureRestriction_central_norm {d : ℕ} {h : ℝ} (hh : 0 < h)
    (g : UnitCellL2 d) :
    ‖scaledApertureRestriction hh (centralSpatialCell hh) Subset.rfl g‖ = ‖g‖ := by
  have e : scaledApertureRestriction hh (centralSpatialCell hh) Subset.rfl g =
      scaledCellIsometry hh g := by
    apply Lp.ext
    exact (scaledApertureRestriction_rep hh (centralSpatialCell hh) Subset.rfl g).trans
      ((rawScaled_memLp hh g).coeFn_toLp).symm
  rw [e, (scaledCellIsometry hh).norm_map]

/-- Exterior versus Gram defect for the same physical aperture map. -/
theorem physicalPlane_aperture_sq_split {d : ℕ} (H : Set (PhysicalSpace d))
    (hm : MeasurableSet H) (f : PhysicalL2 d) :
    ‖f‖ ^ 2 - ‖LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 H f‖ ^ 2 =
      ‖LpToLpRestrictCLM (PhysicalSpace d) ℂ ℂ volume 2 Hᶜ f‖ ^ 2 := by
  have hInt : Integrable (fun x => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [lpSq_readback f Filter.EventuallyEq.rfl,
    lpSq_readback _ (LpToLpRestrictCLM_coeFn ℂ H f),
    lpSq_readback _ (LpToLpRestrictCLM_coeFn ℂ Hᶜ f)]
  have e := integral_add_compl hm hInt
  linarith only [e]


/-- The exact angular aperture in the normalized unit-period Haar coordinates. -/
def fixedCellAngularWindow {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) : Set (UnitAddTorus (Fin d)) :=
  centralRepresentative hh ⁻¹' H

theorem fixedCellAngularWindow_measurable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {H : Set (PhysicalSpace d)} (hH : MeasurableSet H) :
    MeasurableSet (fixedCellAngularWindow hh H) :=
  hH.preimage (centralRepresentative_preserves hh).measurable

/-- For H inside the existing central cell, this is the literal angular quotient image,
with neither periodization outside the cell nor any discarded boundary mass. -/
theorem fixedCellAngularWindow_eq_image {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (inside : H ⊆ centralSpatialCell hh) :
    fixedCellAngularWindow hh H =
      (fun x : PhysicalSpace d => fun i => ((h * x.ofLp i : ℝ) : UnitAddCircle)) '' H := by
  change (centralRepresentative hh ⁻¹' H) = quotientAtPhysical hh '' H
  have right (y : UnitAddTorus (Fin d)) :
      quotientAtPhysical hh (centralRepresentative hh y) = y := by
    let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))
    change unitQuotient
      (scaledCoords hh ((scaledCoords hh).symm (e y).val)) = y
    rw [(scaledCoords hh).apply_symm_apply]
    change e.symm (e y) = y
    exact e.symm_apply_apply y
  ext y
  constructor
  · intro hy
    exact ⟨centralRepresentative hh y, hy, right y⟩
  · rintro ⟨x, hx, rfl⟩
    change centralRepresentative hh (quotientAtPhysical hh x) ∈ H
    rw [centralRepresentative_left_inv hh (inside hx)]
    exact hx

/-- The measured matrix of the actual scaled physical restriction, on two normalized
torus modes, is exactly the printed normalized-Haar integral over its angular window. -/
theorem scaledApertureRestriction_character_gram {d : ℕ} {h : ℝ} (hh : 0 < h)
    (H : Set (PhysicalSpace d)) (hH : MeasurableSet H)
    (inside : H ⊆ centralSpatialCell hh) (k l : Fin d → ℤ) :
    inner ℂ
      (scaledApertureRestriction hh H inside (UnitAddTorus.mFourierLp 2 k))
      (scaledApertureRestriction hh H inside (UnitAddTorus.mFourierLp 2 l)) =
      ∫ t in fixedCellAngularWindow hh H,
        conj (UnitAddTorus.mFourier k t) * UnitAddTorus.mFourier l t := by
  let U := fixedCellAngularWindow hh H
  let J : Set (PhysicalSpace d) := centralSpatialCell hh
  let m : Measure (PhysicalSpace d) := normalizationMass h d • volume.restrict J
  let f : UnitAddTorus (Fin d) → ℂ := fun t =>
    conj (UnitAddTorus.mFourier k t) * UnitAddTorus.mFourier l t
  have hU : MeasurableSet U := fixedCellAngularWindow_measurable hh hH
  have hq : MeasurePreserving (quotientAtPhysical hh) m volume :=
    quotientAtPhysical_preserves hh
  have hpre : (quotientAtPhysical hh ⁻¹' U) ∩ J = H := by
    ext x
    constructor
    · rintro ⟨hx, hxJ⟩
      change centralRepresentative hh (quotientAtPhysical hh x) ∈ H at hx
      rwa [centralRepresentative_left_inv hh hxJ] at hx
    · intro hx
      refine ⟨?_, inside hx⟩
      change centralRepresentative hh (quotientAtPhysical hh x) ∈ H
      rwa [centralRepresentative_left_inv hh (inside hx)]
  have hr : m.restrict (quotientAtPhysical hh ⁻¹' U) =
      normalizationMass h d • volume.restrict H := by
    change (normalizationMass h d • volume.restrict J).restrict _ = _
    rw [Measure.restrict_smul, Measure.restrict_restrict (hq.measurable hU), hpre]
  have hf : AEStronglyMeasurable f (Measure.map (quotientAtPhysical hh) m) :=
    (((UnitAddTorus.mFourier k).continuous.star).mul
      (UnitAddTorus.mFourier l).continuous).aestronglyMeasurable
  have hchange := setIntegral_map hU hf hq.measurable.aemeasurable
  rw [hq.map_eq, hr] at hchange
  let a : ℂ := (Real.sqrt (h ^ d) : ℂ)
  let u := scaledApertureRestriction hh H inside (UnitAddTorus.mFourierLp 2 k)
  let v := scaledApertureRestriction hh H inside (UnitAddTorus.mFourierLp 2 l)
  have hu : ⇑u =ᵐ[volume.restrict H] fun x => a * UnitAddTorus.mFourier k (quotientAtPhysical hh
    x) :=
    scaledApertureRestriction_actual_readback hh H inside (UnitAddTorus.mFourierLp 2 k) _
      (UnitAddTorus.coeFn_mFourierLp 2 k)
  have hv : ⇑v =ᵐ[volume.restrict H] fun x => a * UnitAddTorus.mFourier l (quotientAtPhysical hh
    x) :=
    scaledApertureRestriction_actual_readback hh H inside (UnitAddTorus.mFourierLp 2 l) _
      (UnitAddTorus.coeFn_mFourierLp 2 l)
  have ha : a * a = (↑(h ^ d) : ℂ) := by
    dsimp [a]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pow_nonneg hh.le d)]
  change inner ℂ u v = ∫ t in U, f t
  rw [L2.inner_def]
  calc
    (∫ x in H, inner ℂ (u x) (v x)) =
        ∫ x in H, (h ^ d : ℝ) • f (quotientAtPhysical hh x) := by
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hux hvx
      change inner ℂ (u x) (v x) = (↑(h ^ d) : ℂ) * f (quotientAtPhysical hh x)
      rw [hux, hvx, RCLike.inner_apply', map_mul, show conj a = a from RCLike.conj_ofReal _]
      dsimp [f]
      rw [← ha]
      ring
    _ = ∫ x, f (quotientAtPhysical hh x) ∂(normalizationMass h d • volume.restrict H) := by
      rw [integral_smul, integral_smul_measure, normalizationMass, ENNReal.toReal_ofReal
        (pow_nonneg hh.le d)]
    _ = ∫ t in U, f t := hchange.symm

end C181Broader
