/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.BoundaryBlockEstimate
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.HomogeneousRescaling
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentAxes
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import Mathlib.Algebra.Module.Prod
import LeanPool.LPPCommonDirection.Martin2004.Probability.WeakNegativeShape
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic

/-!
# Axis limits of the shape gradient

The transverse shape derivative diverges at an axis, while the longitudinal derivative tends to
the weight mean. A block-walk bound and concavity prove the limits of Lemma A.1 of *Geodesics
with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.NoThreeGeodesics

private def axisShape (g : DifferentiableShape) (t : ℝ≥0) : ℝ := g.val (1, t)

/--
Linearity of the gradient writes its value at a point of the nonnegative quadrant as the sum of
its coordinate contributions, as used in the proof of Lemma A.1.
-/
theorem shapeGradient_apply_quadrantInclusion (g : DifferentiableShape)
    (ξ : Direction) (z : Quadrant) :
    shapeGradient g ξ (quadrantInclusion z) =
      (z.1 : ℝ) * shapeGradient g ξ (1, 0) +
        (z.2 : ℝ) * shapeGradient g ξ (0, 1) := by
  have hz : quadrantInclusion z = (z.1 : ℝ) • (1, 0) + (z.2 : ℝ) • (0, 1) := by
    ext <;> simp [quadrantInclusion]
  calc
    shapeGradient g ξ (quadrantInclusion z) =
        shapeGradient g ξ ((z.1 : ℝ) • (1, 0) + (z.2 : ℝ) • (0, 1)) := congrArg _ hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/--
Concavity gives the tangent majorant, and homogeneity gives contact with its through-origin
plane, as used in the proofs of Lemmas A.1 and 3.2(b).
-/
theorem shapeGradient_majorant_and_contact
    (g : DifferentiableShape) (hHom : IsHomogeneous g.val)
    (hConc : IsConcaveOnQuadrant g.val) (ξ : Direction) :
    (∀ z : Quadrant, g.val z ≤ shapeGradient g ξ (quadrantInclusion z)) ∧
      g.val ξ.val = shapeGradient g ξ (quadrantInclusion ξ.val) := by
  let D := shapeGradient g ξ
  have hDiff := g.property (quadrantInclusion ξ.val)
    (by exact_mod_cast ξ.property.1) (by exact_mod_cast ξ.property.2.1)
  have hD : HasFDerivAt (quadrantExtension g.val) D (quadrantInclusion ξ.val) :=
    hDiff.hasFDerivAt
  -- Euler's identity follows by differentiating positive radial scaling.
  have hEuler : D (quadrantInclusion ξ.val) = g.val ξ.val := by
    have h := HasFDerivAt.apply_self_eq_smul_of_eventuallyEq hD
      (hasDerivAt_id (1 : ℝ)) (by
        filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with r hr
        exact quadrantExtension_smul g.val hHom ⟨r, hr.le⟩ (quadrantInclusion ξ.val))
    simpa only [one_smul, quadrantExtension_quadrantInclusion] using h
  refine ⟨?_, hEuler.symm⟩
  intro z
  -- Restrict concavity to the segment from ξ to z and differentiate at ξ.
  let H : ℝ → ℝ := fun t => quadrantExtension g.val
    ((1 - t) • quadrantInclusion ξ.val + t • quadrantInclusion z)
  have hPoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      toQuadrant ((1 - t) • quadrantInclusion ξ.val + t • quadrantInclusion z) =
        (NNReal.mk (1 - t) (sub_nonneg.mpr ht.2) * ξ.val.1 +
          NNReal.mk t ht.1 * z.1,
        NNReal.mk (1 - t) (sub_nonneg.mpr ht.2) * ξ.val.2 +
          NNReal.mk t ht.1 * z.2) := by
    ext <;> simp [toQuadrant, quadrantInclusion, Real.toNNReal_add,
      mul_nonneg (sub_nonneg.mpr ht.2), mul_nonneg ht.1,
      Real.toNNReal_of_nonneg]
  have hHC : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) H := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro t ht s hs a b ha hb hab
    have hmix := (convex_Icc (0 : ℝ) 1) ht hs ha hb hab
    have h := hConc (toQuadrant ((1 - t) • quadrantInclusion ξ.val + t • quadrantInclusion z))
      (toQuadrant ((1 - s) • quadrantInclusion ξ.val + s • quadrantInclusion z))
      (NNReal.mk a ha) (NNReal.mk b hb) (by apply NNReal.coe_injective; exact hab)
    let qt := toQuadrant ((1 - t) • quadrantInclusion ξ.val + t • quadrantInclusion z)
    let qs := toQuadrant ((1 - s) • quadrantInclusion ξ.val + s • quadrantInclusion z)
    have hcoords : (NNReal.mk a ha * qt.1 + NNReal.mk b hb * qs.1,
        NNReal.mk a ha * qt.2 + NNReal.mk b hb * qs.2) =
        toQuadrant ((1 - (a • t + b • s)) • quadrantInclusion ξ.val +
          (a • t + b • s) • quadrantInclusion z) := by
      dsimp only [qt, qs]
      rw [hPoint t ht, hPoint s hs, hPoint _ hmix]
      ext <;>
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, smul_eq_mul] <;> nlinarith only
          [hab]
    change a * g.val qt + b * g.val qs ≤ g.val _ at h
    rw [hcoords] at h
    exact h
  have hCurve : HasDerivAt (fun t : ℝ =>
      (1 - t) • quadrantInclusion ξ.val + t • quadrantInclusion z)
      (quadrantInclusion z - quadrantInclusion ξ.val) 0 := by
    convert (((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const
      (quadrantInclusion ξ.val)).add ((hasDerivAt_id 0).smul_const
        (quadrantInclusion z)) using 1
    · rfl
    · simp only [zero_sub, neg_one_smul, one_smul]
      abel
  have hH : HasDerivAt H (D (quadrantInclusion z - quadrantInclusion ξ.val)) 0 := by
    exact hD.comp_hasDerivAt_of_eq 0 hCurve (by simp)
  have hSlope := hHC.slope_le_of_hasDerivAt (by simp) (by simp) zero_lt_one hH
  simpa only [slope_def_field, H, sub_zero, sub_self, one_smul, zero_smul,
    zero_add, add_zero, quadrantExtension_quadrantInclusion, div_one,
    map_sub, hEuler, sub_le_sub_iff_right] using hSlope

private def rotateQuadrant (north : Bool) (z : Quadrant) : Quadrant :=
  if north then z.swap else z

private def axisQuadrant (north : Bool) : Quadrant := rotateQuadrant north (1, 0)

private theorem shape_gradient_axis_limits_at
    (g : DifferentiableShape) (hCont : Continuous g.val)
    (hHom : IsHomogeneous g.val) (hConc : IsConcaveOnQuadrant g.val)
    (north : Bool) (m : ℝ) (haxis : g.val (1, 0) = m)
    (hsymmetric : ∀ z : Quadrant, g.val z.swap = g.val z)
    (hBlocks : Tendsto (fun k : ℕ => g.val (k, 1) - (k : ℝ) * m) atTop atTop) :
    Tendsto (fun ξ : Direction =>
        if north then shapeGradient g ξ (1, 0) else shapeGradient g ξ (0, 1))
      (approachDirection (axisQuadrant north)) atTop ∧
    Tendsto (fun ξ : Direction =>
        if north then shapeGradient g ξ (0, 1) else shapeGradient g ξ (1, 0))
      (approachDirection (axisQuadrant north)) (𝓝 m) := by
  let p (ξ : Direction) := rotateQuadrant north ξ.val
  let x (ξ : Direction) := (p ξ).1
  let y (ξ : Direction) := (p ξ).2
  let t (ξ : Direction) := y ξ / x ξ
  let f := axisShape g
  let f' (ξ : Direction) :=
    if north then shapeGradient g ξ (1, 0) else shapeGradient g ξ (0, 1)
  let A (ξ : Direction) :=
    if north then shapeGradient g ξ (0, 1) else shapeGradient g ξ (1, 0)
  have hrotContinuous : Continuous (rotateQuadrant north) := by
    cases north
    · exact continuous_id
    · exact continuous_swap
  have hpTendsto : Tendsto p (approachDirection (axisQuadrant north))
      (𝓝 ((1, 0) : Quadrant)) := by
    have hval : Tendsto (fun ξ : Direction => ξ.val)
        (approachDirection (axisQuadrant north)) (𝓝 (axisQuadrant north)) := tendsto_comap
    have hrot := hrotContinuous.tendsto (axisQuadrant north)
    have haxisRot : rotateQuadrant north (axisQuadrant north) = ((1, 0) : Quadrant) := by
      cases north <;> rfl
    rw [haxisRot] at hrot
    exact hrot.comp hval
  have hxPos (ξ : Direction) : 0 < x ξ := by
    cases north
    · exact ξ.property.1
    · exact ξ.property.2.1
  have hmajor (ξ : Direction) (z : Quadrant) :
      g.val z ≤ A ξ * (z.1 : ℝ) + f' ξ * (z.2 : ℝ) := by
    have h := (shapeGradient_majorant_and_contact g hHom hConc ξ).1
      (rotateQuadrant north z)
    rw [shapeGradient_apply_quadrantInclusion] at h
    cases north
    · simpa only [rotateQuadrant, Bool.false_eq_true, ↓reduceIte,
        quadrantInclusion, A, f', mul_comm] using h
    · change g.val z.swap ≤ _ at h
      rw [hsymmetric] at h
      simpa only [rotateQuadrant, ↓reduceIte, quadrantInclusion, Prod.fst_swap,
        Prod.snd_swap, A, f', mul_comm, add_comm] using h
  have hcontact (ξ : Direction) : f (t ξ) = A ξ + f' ξ * (t ξ : ℝ) := by
    have hc := (shapeGradient_majorant_and_contact g hHom hConc ξ).2
    rw [shapeGradient_apply_quadrantInclusion] at hc
    have hp : g.val (p ξ) = A ξ * (x ξ : ℝ) + f' ξ * (y ξ : ℝ) := by
      cases north
      · simpa only [p, x, y, rotateQuadrant, Bool.false_eq_true, ↓reduceIte,
          A, f', smul_eq_mul, mul_comm] using hc
      · change g.val ξ.val.swap = shapeGradient g ξ (0, 1) * (ξ.val.2 : ℝ) +
          shapeGradient g ξ (1, 0) * (ξ.val.1 : ℝ)
        rw [hsymmetric]
        simpa only [Prod.fst_swap, Prod.snd_swap, smul_eq_mul, mul_comm, add_comm] using hc
    have hpoint : p ξ = x ξ • ((1, t ξ) : Quadrant) := by
      apply Prod.ext
      · simp only [Prod.smul_fst, smul_eq_mul, mul_one, x]
      · change y ξ = x ξ * (y ξ / x ξ)
        exact (mul_div_cancel₀ _ (ne_of_gt (hxPos ξ))).symm
    rw [hpoint] at hp
    rw [show g.val (x ξ • ((1, t ξ) : Quadrant)) = (x ξ : ℝ) * g.val (1, t ξ) from
      hHom (x ξ) (1, t ξ)] at hp
    have hxne : (x ξ : ℝ) ≠ 0 := by exact_mod_cast (hxPos ξ).ne'
    have hy : (y ξ : ℝ) = (x ξ : ℝ) * (t ξ : ℝ) := by
      dsimp [t]
      exact (mul_div_cancel₀ _ hxne).symm
    rw [hy] at hp
    change f (t ξ) = _
    dsimp [f, axisShape]
    apply mul_left_cancel₀ hxne
    nlinarith only [hp]
  have htZero : Tendsto t (approachDirection (axisQuadrant north)) (𝓝 (0 : ℝ≥0)) := by
    have hx : Tendsto x (approachDirection (axisQuadrant north)) (𝓝 1) := hpTendsto.fst_nhds
    have hy : Tendsto y (approachDirection (axisQuadrant north)) (𝓝 0) := hpTendsto.snd_nhds
    have h := hy.div hx (by norm_num)
    simp only [zero_div] at h
    exact h
  -- Longitudinal concavity squeeze: t f'(1) ≤ t f'(t) ≤ f(t) - f(0).
  let η : Direction := ⟨(1 / 2, 1 / 2), by norm_num, by norm_num, by norm_num⟩
  have htη : t η = 1 := by cases north <;> norm_num [t, x, y, p, rotateQuadrant, η]
  have hlongLower (ξ : Direction) : m ≤ A ξ := by
    have h := hmajor ξ (1, 0)
    simpa only [haxis, NNReal.coe_one, NNReal.coe_zero, mul_one, mul_zero, add_zero] using h
  have hlongUpper : ∀ᶠ ξ in approachDirection (axisQuadrant north),
      A ξ ≤ f (t ξ) - (t ξ : ℝ) * f' η := by
    have hsmall : ∀ᶠ ξ in approachDirection (axisQuadrant north), t ξ < 1 :=
      htZero.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hsmall] with ξ hξ
    have h₁ := hmajor ξ (1, 1)
    have h₂ := hmajor η (1, t ξ)
    have hc := hcontact ξ
    have hcη := hcontact η
    rw [htη] at hcη
    have htR : (t ξ : ℝ) < 1 := by exact_mod_cast hξ
    simp only [NNReal.coe_one, mul_one] at h₁ h₂ hcη
    have hmono : f' η ≤ f' ξ := by
      change f (t ξ) ≤ A η + f' η * (t ξ : ℝ) at h₂
      change f 1 ≤ A ξ + f' ξ at h₁
      nlinarith only [h₁, h₂, hc, hcη, htR]
    nlinarith only [hc, mul_le_mul_of_nonneg_left hmono (NNReal.coe_nonneg (t ξ))]
  have hfZero : Tendsto (fun ξ => f (t ξ)) (approachDirection (axisQuadrant north)) (𝓝 m) := by
    have h : Continuous (fun t : ℝ≥0 => g.val (1, t)) :=
      hCont.comp (continuous_const.prodMk continuous_id)
    have hf : Tendsto f (𝓝 (0 : ℝ≥0)) (𝓝 m) := by
      change Tendsto (fun t : ℝ≥0 => g.val (1, t)) (𝓝 0) (𝓝 m)
      simpa only [haxis] using h.tendsto 0
    exact hf.comp htZero
  have htf' : Tendsto (fun ξ => (t ξ : ℝ) * f' η)
      (approachDirection (axisQuadrant north)) (𝓝 0) := by
    simpa only [Function.comp_def, NNReal.coe_zero, zero_mul] using
      ((NNReal.continuous_coe.tendsto 0).comp htZero).mul_const (f' η)
  have hlong : Tendsto A (approachDirection (axisQuadrant north)) (𝓝 m) := by
    have hupper : Tendsto (fun ξ => f (t ξ) - (t ξ : ℝ) * f' η)
        (approachDirection (axisQuadrant north)) (𝓝 m) := by
      simpa only [sub_zero] using hfZero.sub htf'
    exact tendsto_const_nhds.squeeze' hupper
      (Filter.Eventually.of_forall hlongLower) hlongUpper
  -- Fixed boundary secants dominate every prescribed bound, by the block-walk estimate.
  have htrans : Tendsto f' (approachDirection (axisQuadrant north)) atTop := by
    refine Filter.tendsto_atTop.mpr ?_
    intro M
    obtain ⟨k, hk⟩ := (hBlocks.eventually (eventually_ge_atTop (M + 1))).exists
    have herror : Tendsto (fun ξ => (k : ℝ) * (A ξ - m))
        (approachDirection (axisQuadrant north)) (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (hlong.sub_const m).const_mul (k : ℝ)
    filter_upwards [herror.eventually (Iio_mem_nhds zero_lt_one)] with ξ hξ
    have h := hmajor ξ (k, 1)
    simp only [NNReal.coe_natCast, NNReal.coe_one, mul_one] at h
    nlinarith only [h, hk, hξ]
  exact ⟨htrans, hlong⟩

/--
Lemma A.1: an absolute moment above two gives both axis limits of the shape gradient. It also
implies that each gradient face is compact and stays away from the axes.
-/
theorem shape_gradient_axis_limits_of_absolute_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    Tendsto (fun ξ : Direction => shapeGradient g ξ (0, 1))
      (approachDirection (1, 0)) atTop ∧
    Tendsto (fun ξ : Direction => shapeGradient g ξ (1, 0))
      (approachDirection (1, 0)) (𝓝 (weightMean μ)) ∧
    Tendsto (fun ξ : Direction => shapeGradient g ξ (1, 0))
      (approachDirection (0, 1)) atTop ∧
    Tendsto (fun ξ : Direction => shapeGradient g ξ (0, 1))
      (approachDirection (0, 1)) (𝓝 (weightMean μ)) := by
  have hRate := GeodesicGeometry.expected_rate_shape_of_shape_function μ hmoment g.val hShape
  obtain ⟨hsym, hEast, _⟩ :=
    expected_rate_shape_axes_and_symmetry_of_absolute_moment μ hmoment g.val hRate
  obtain ⟨p, hp, hmomentp⟩ := hmoment
  have hTails := ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment
    μ hp hmomentp
  have hInt := integrable_id_of_negative_moment_and_positive_tail μ hTails.1 hTails.2
  -- The block maximum and centered walk supply the unbounded boundary excess.
  have hBlocks := tendsto_shape_sub_mean_atTop μ hInt
    ((notAPointMass_iff_not_ae_const μ).mp hμ) g.val hShape
  have haxis : g.val (1, 0) = weightMean μ := by
    simpa only [NNReal.coe_one, mul_one, weightMean] using hEast 1
  have heast := shape_gradient_axis_limits_at g hShape.1 hShape.2.1 hShape.2.2.1
    false (weightMean μ) haxis hsym hBlocks
  have hnorth := shape_gradient_axis_limits_at g hShape.1 hShape.2.1 hShape.2.2.1
    true (weightMean μ) haxis hsym hBlocks
  exact ⟨heast.1, heast.2, hnorth.1, hnorth.2⟩

/--
The transverse gradient diverges and the longitudinal gradient tends to the weight mean at
either axis, through interior directions (Lemma A.1).
-/
theorem Proof.shape_gradient_axis_limits
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    Tendsto (fun ξ : Direction => (shapeGradient g ξ) (0, 1))
      (approachDirection (1, 0)) atTop ∧
    Tendsto (fun ξ : Direction => (shapeGradient g ξ) (1, 0))
      (approachDirection (1, 0)) (𝓝 (weightMean μ)) ∧
    Tendsto (fun ξ : Direction => (shapeGradient g ξ) (1, 0))
      (approachDirection (0, 1)) atTop ∧
    Tendsto (fun ξ : Direction => (shapeGradient g ξ) (0, 1))
      (approachDirection (0, 1)) (𝓝 (weightMean μ)) := by
  exact shape_gradient_axis_limits_of_absolute_moment μ hμ
    (has_absolute_moment_above_two_of_part_moments μ hneg hpos) g hShape

end LPP.NoThreeGeodesics
