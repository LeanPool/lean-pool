/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.PairedEvaluationMeasurability
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Process
public import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates
import LeanPool.LPPCommonDirection.Busemann.Process.GradientCoalescingTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.CoalescingTiltTimeIndex
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentTail
import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.AbsoluteMomentLowerTail
import LeanPool.LPPCommonDirection.Martin2004.Shape.MartinShapeExpectedRate
import all LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateShape
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Joint measurability of the directional process

The negative one-sided shape gradients give measurable direction indices. Evaluating a jointly
measurable strong process at these indices realizes the directional fields in Theorem A.1 of
arXiv:1908.09040v3.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal NNReal Topology

namespace LPP.GeodesicGeometry

/-- The negative one-sided gradient varies measurably with direction. Concavity in
Section 2.1 of arXiv:1908.09040v3 orders its coordinates along the unit segment: the
first increases and the second decreases. This supports the measurability in Theorem A.1(3). -/
theorem measurable_oneSidedSupportTilt
    (μ : Measure ℝ)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) (right : Bool) :
    Measurable (fun ξ : InteriorDirection => oneSidedSupportTilt μ g hShape ξ right) := by
  let e := directionCoordinateHomeomorph
  let tilt := fun t : Ioo (0 : ℝ) 1 => oneSidedSupportTilt μ g hShape (e.symm t) right
  have hCoord (t : Ioo (0 : ℝ) 1) : ((e.symm t).val.1 : ℝ) = t.val :=
    congrArg Subtype.val (e.apply_symm_apply t)
  have hSupport (t : Ioo (0 : ℝ) 1) : SupportsAt g (e.symm t) (tilt t).val := by
    have hs := oneSidedSupportTilt_supports_and_extreme μ g hShape (e.symm t)
    cases right
    · exact hs.1
    · exact hs.2.1
  -- Order along the unit segment makes both scalar coordinate maps measurable.
  have hFirst : Monotone (fun t : Ioo (0 : ℝ) 1 => (tilt t).val.1) := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hlt | rfl
    · apply support_first_coord_le_of_direction_lt g hShape.2.1
        (e.symm a) (e.symm b) (tilt a) (tilt b) _ (hSupport a) (hSupport b)
      rw [hCoord a, hCoord b]
      exact Subtype.coe_lt_coe.mpr hlt
    · exact le_rfl
  have hSecond : Antitone (fun t : Ioo (0 : ℝ) 1 => (tilt t).val.2) := by
    intro a b hab
    rcases lt_or_eq_of_le (hFirst hab) with hlt | heq
    · exact ((supportTilt_coordinate_order g hShape.2.1 (tilt a) (tilt b)).1 hlt).1.le
    · have hsame := (supportTilt_coordinate_order g hShape.2.1 (tilt a) (tilt b)).2 heq
      exact le_of_eq (congrArg (fun h : SupportTilt g => h.val.2) hsame.symm)
  have hMeas : Measurable (fun t : Ioo (0 : ℝ) 1 => (tilt t).val) :=
    hFirst.measurable.prodMk hSecond.measurable
  have hResult := hMeas.comp e.continuous.measurable
  have hValues : (fun ξ => (tilt (e ξ)).val) =
      (fun ξ => (oneSidedSupportTilt μ g hShape ξ right).val) := by
    funext ξ
    simp only [tilt, e.symm_apply_apply]
  change Measurable (fun ξ => (tilt (e ξ)).val) at hResult
  rw [hValues] at hResult
  exact hResult.subtype_mk

/-- The direction's negative one-sided gradient belongs to the strong-process tilt set.
This supplies tilt-set membership for the directional construction `eq:app-dirindex`
in Geodesics with a common direction. -/
theorem oneSidedSupportTilt_mem_coalescingTilts
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (ξ : InteriorDirection) (right : Bool) :
    (oneSidedSupportTilt μ g hShape ξ right).val ∈ coalescingTilts μ := by
  -- The given almost-sure shape is also the expected-rate shape.
  obtain ⟨p, hp, hpm⟩ := hmoment
  have hpos := (ProbabilityBasics.negative_moment_and_positive_tail_of_absolute_moment
    μ hp hpm).2
  have hneg := ProbabilityBasics.integrated_sqrt_lower_tail_lt_top_of_absolute_moment
    μ hp hpm
  have hRate : LPPDifferentiability.IsExpectedRateShape μ g :=
    Martin.martin_shape_tendsto_expected_rate μ hneg hpos g hShape
  have hGradient := one_sided_coordinate_gradient_tilts_mem_coalescingTilts
    μ hμ ⟨p, hp, hpm⟩ g hRate ξ
  cases right
  · exact hGradient.1
  · exact hGradient.2

/-- The direction index for `eq:app-dirindex` in Geodesics with a common direction,
with exactly the negative one-sided gradient as its value in the strong-process tilt set. -/
noncomputable def directionalTiltIndex
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g)
    (ξ : InteriorDirection) (right : Bool) : CoalescingTilt μ :=
  ⟨(oneSidedSupportTilt μ g hShape ξ right).val,
    oneSidedSupportTilt_mem_coalescingTilts μ hμ hmoment g hShape ξ right⟩

/-- The direction index is measurable for either sign. This is the
direction-to-tilt step supporting the joint measurability in Theorem A.1(3)
of arXiv:1908.09040v3. -/
theorem measurable_directionalTiltIndex
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) (right : Bool) :
    Measurable (fun ξ => directionalTiltIndex μ hμ hmoment g hShape ξ right) :=
  ((measurable_oneSidedSupportTilt μ g hShape right).subtypeVal).subtype_mk

/-- The paired path's time is measurable as a function of direction, as
needed to realize the joint measurability in Theorem A.1(3) of
arXiv:1908.09040v3. -/
theorem measurable_directionalTimeIndex
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) (right : Bool) :
    Measurable (fun ξ => timeIndex μ (directionalTiltIndex μ hμ hmoment g hShape ξ right)) := by
  have hTime : Measurable (timeIndex μ) :=
    (timeIndex_isEmbedding μ hμ hmoment).continuous.measurable
  exact hTime.comp (measurable_directionalTiltIndex μ hμ hmoment g hShape right)

end LPP.GeodesicGeometry

namespace LPP.GeodesicGeometry

private theorem forwardCoalescingClass_of_common_ae_eq
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (Bm Bp Cm Cp : StrongField μ)
    (hClass : ForwardCoalescingClass μ Bm Bp)
    (hForward : ∀ h, IsForwardMeasurable (Cm h))
    (hJoint : ∀ x y,
      Measurable (fun p : CoalescingTilt μ × Environment => Cm p.1 x y p.2) ∧
      Measurable (fun p : CoalescingTilt μ × Environment => Cp p.1 x y p.2))
    (hEqual : ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
      Cm h x y ω = Bm h x y ω ∧ Cp h x y ω = Bp h x y ω) :
    ForwardCoalescingClass μ Cm Cp := by
  intro h
  have hMeas (right : Bool) : Measurable
      (fun p : (Lattice × Lattice) × Environment =>
        if right then Cp h p.1.1 p.1.2 p.2 else Cm h p.1.1 p.1.2 p.2) := by
    apply measurable_from_prod_countable_right
    intro xy
    cases right
    · exact (hJoint xy.1 xy.2).1.comp (measurable_const.prodMk measurable_id)
    · exact (hJoint xy.1 xy.2).2.comp (measurable_const.prodMk measurable_id)
  have heq : ∀ᵐ ω ∂environmentLaw μ, ∀ x y, Cm h x y ω = Bm h x y ω := by
    filter_upwards [hEqual] with ω hω
    exact fun x y => (hω h x y).1
  have hGen := (hClass h).2.1
  -- Covariance uses the equality event at the translated environment as well.
  have hCov (x y z : Lattice) : ∀ᵐ ω ∂environmentLaw μ,
      Cm h (x + z) (y + z) ω = Cm h x y (environmentTranslationEquiv z ω) := by
    have hShifted := (measurePreserving_environmentTranslationEquiv μ z)
      |>.quasiMeasurePreserving.ae heq
    filter_upwards [heq, hShifted, hGen.1.2.1 x y z] with ω hw hs hc
    rw [hw (x + z) (y + z), hc, hs x y]
  have hAdd : ∀ᵐ ω ∂environmentLaw μ, isAdditive (fun x y => Cm h x y ω) := by
    filter_upwards [heq, hGen.1.2.2] with ω hw ha
    intro x y z
    change Cm h x y ω + Cm h y z ω = Cm h x z ω
    rw [hw x y, hw y z, hw x z]
    exact ha x y z
  have hRec : recoversWeightMapAE (environmentLaw μ) (fun ω => ω) (Cm h) := by
    filter_upwards [heq, hGen.2.1] with ω hw hr
    intro x
    change min (Cm h x (x + (1, 0)) ω) (Cm h x (x + (0, 1)) ω) = ω x
    rw [hw x (x + (1, 0)), hw x (x + (0, 1))]
    exact hr x
  have hInt (x y : Lattice) : Integrable (Cm h x y) (environmentLaw μ) :=
    (hGen.2.2 x y).congr (heq.mono (fun _ hw => (hw x y).symm))
  have hGeneralized : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) (Cm h) :=
    ⟨⟨hMeas false, hCov, hAdd⟩, hRec, hInt⟩
  have hCoal : HasCoalescingRightmostPaths (environmentLaw μ) (Cm h) := by
    filter_upwards [heq, (hClass h).2.2.1] with ω hw hc
    have hFields : (fun x y => Cm h x y ω) = (fun x y => Bm h x y ω) :=
      funext (fun x => funext (fun y => hw x y))
    simpa only [hFields] using hc
  exact ⟨hMeas true, hGeneralized, hCoal, hForward h⟩

/-- There is an almost surely unique strong process jointly measurable in tilt
and environment, with both branches forward measurable at every tilt.
It satisfies the strong-process laws needed for a canonical directional realization
of the process in Theorem A.1 of arXiv:1908.09040v3. -/
theorem exists_unique_jointly_measurable_forward_strong_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2) :
    ∃ Bm Bp : StrongField μ,
      BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
      WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧ OneSidedLimits μ Bm Bp ∧
      SkorokhodRealization μ Bm Bp ∧
      (∀ Bm' Bp' : StrongField μ,
        (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
          MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
          StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
        ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
          Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) ∧
      (∀ x y,
        Measurable (fun p : CoalescingTilt μ × Environment => Bm p.1 x y p.2) ∧
        Measurable (fun p : CoalescingTilt μ × Environment => Bp p.1 x y p.2)) ∧
      ∀ h : CoalescingTilt μ,
        IsForwardMeasurable (Bm h) ∧ IsForwardMeasurable (Bp h) := by
  obtain ⟨Bm, Bp, hAgreement, hClass, hMean, hWithin, hCross, hLimits, hReal, hUnique⟩ :=
    exists_unique_strong_busemann_process μ hμ hmoment
  obtain ⟨Cm, hmForward, hmJoint, hmEqual⟩ :=
    exists_jointly_measurable_forward_branch μ hμ hmoment Bm Bp hAgreement hClass hReal false
  obtain ⟨Cp, hpForward, hpJoint, hpEqual⟩ :=
    exists_jointly_measurable_forward_branch μ hμ hmoment Bm Bp hAgreement hClass hReal true
  have hEqual : ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
      Cm h x y ω = Bm h x y ω ∧ Cp h x y ω = Bp h x y ω := by
    filter_upwards [hmEqual, hpEqual] with ω hm hp
    exact fun h x y => ⟨hm h x y, hp h x y⟩
  have hJoint := fun x y => And.intro (hmJoint x y) (hpJoint x y)
  -- Fixed-tilt properties use the common equality event at those tilts.
  have hAgreementC : BranchAgreement μ Cm Cp := by
    intro h
    filter_upwards [hEqual, hAgreement h] with ω he ha
    intro x y
    rw [(he h x y).1, (he h x y).2]
    exact ha x y
  have hClassC := forwardCoalescingClass_of_common_ae_eq
    μ Bm Bp Cm Cp hClass hmForward hJoint hEqual
  have hMeanC : MeanTilt μ Cm := by
    intro h
    have he (x y : Lattice) : Cm h x y =ᵐ[environmentLaw μ] Bm h x y :=
      hEqual.mono (fun _ hw => (hw h x y).1)
    exact ⟨(integral_congr_ae (he 0 (1, 0))).trans (hMean h).1,
      (integral_congr_ae (he 0 (0, 1))).trans (hMean h).2⟩
  have hWithinC : WithinTiltOrder μ Cm Cp := by
    intro h x
    filter_upwards [hEqual, hWithin h x] with ω he hw
    rw [(he h x (x + (1, 0))).2, (he h x (x + (1, 0))).1,
      (he h x (x + (0, 1))).1, (he h x (x + (0, 1))).2]
    exact hw
  have hCrossC : StrictCrossTiltOrder μ Cm Cp := by
    intro h k hhk x
    filter_upwards [hEqual, hCross h k hhk x] with ω he hc
    rw [(he k x (x + (1, 0))).1, (he h x (x + (1, 0))).2,
      (he h x (x + (0, 1))).2, (he k x (x + (0, 1))).1]
    exact hc
  -- One common event transfers all tilt limits, without an uncountable intersection.
  have hLimitsC : OneSidedLimits μ Cm Cp := by
    filter_upwards [hEqual, hLimits] with ω he hl
    have hm (h : CoalescingTilt μ) (x y : Lattice) := (he h x y).1
    have hp (h : CoalescingTilt μ) (x y : Lattice) := (he h x y).2
    simp only [hm, hp]
    exact hl
  have hRealC : SkorokhodRealization μ Cm Cp := by
    obtain ⟨hClosed, Φ, hΦ, hΦEqual⟩ := hReal
    refine ⟨hClosed, Φ, hΦ, ?_⟩
    filter_upwards [hEqual, hΦEqual] with ω he hr
    exact fun h x y => ⟨(hr h x y).1.trans (he h x y).1.symm,
      (hr h x y).2.trans (he h x y).2.symm⟩
  have hUniqueC : ∀ Bm' Bp' : StrongField μ,
      (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
        MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
        StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
      ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
        Bm' h x y ω = Cm h x y ω ∧ Bp' h x y ω = Cp h x y ω := by
    intro Bm' Bp' hs
    filter_upwards [hEqual, hUnique Bm' Bp' hs] with ω he hu
    exact fun h x y => ⟨(hu h x y).1.trans (he h x y).1.symm,
      (hu h x y).2.trans (he h x y).2.symm⟩
  -- Keep both exact forward-measurability conclusions for the same canonical pair.
  exact ⟨Cm, Cp, hAgreementC, hClassC, hMeanC, hWithinC, hCrossC,
    hLimitsC, hRealC, hUniqueC, hJoint, fun h => ⟨hmForward h, hpForward h⟩⟩

/-- There is an almost surely unique strong process jointly measurable in tilt
and environment. It satisfies the strong-process laws needed for a canonical
directional realization of the process in Theorem A.1 of arXiv:1908.09040v3. -/
theorem exists_unique_jointly_measurable_strong_busemann_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2) :
    ∃ Bm Bp : StrongField μ,
      BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
      WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧ OneSidedLimits μ Bm Bp ∧
      SkorokhodRealization μ Bm Bp ∧
      (∀ Bm' Bp' : StrongField μ,
        (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
          MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
          StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
        ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
          Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) ∧
      ∀ x y,
        Measurable (fun p : CoalescingTilt μ × Environment => Bm p.1 x y p.2) ∧
        Measurable (fun p : CoalescingTilt μ × Environment => Bp p.1 x y p.2) := by
  obtain ⟨Bm, Bp, ha, hc, hm, hw, ho, hl, hr, hu, hj, _hf⟩ :=
    exists_unique_jointly_measurable_forward_strong_busemann_process μ hμ hmoment
  exact ⟨Bm, Bp, ha, hc, hm, hw, ho, hl, hr, hu, hj⟩

/-- The full strong-process witnesses can be chosen so that both directional
fields are jointly measurable in direction and environment, with exactly the
negative one-sided gradients in Theorem A.1(c) and (2.9) of arXiv:1908.09040v3. -/
theorem exists_unique_jointly_measurable_directional_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : IsShapeFunction μ g) :
    ∃ Bm Bp : StrongField μ,
      BranchAgreement μ Bm Bp ∧ ForwardCoalescingClass μ Bm Bp ∧ MeanTilt μ Bm ∧
      WithinTiltOrder μ Bm Bp ∧ StrictCrossTiltOrder μ Bm Bp ∧ OneSidedLimits μ Bm Bp ∧
      SkorokhodRealization μ Bm Bp ∧
      (∀ Bm' Bp' : StrongField μ,
        (BranchAgreement μ Bm' Bp' ∧ ForwardCoalescingClass μ Bm' Bp' ∧
          MeanTilt μ Bm' ∧ WithinTiltOrder μ Bm' Bp' ∧
          StrictCrossTiltOrder μ Bm' Bp' ∧ OneSidedLimits μ Bm' Bp') →
        ∀ᵐ ω ∂environmentLaw μ, ∀ h x y,
          Bm' h x y ω = Bm h x y ω ∧ Bp' h x y ω = Bp h x y ω) ∧
      ∃ ι : InteriorDirection → Bool → CoalescingTilt μ,
        (∀ ξ right, (ι ξ right).val = (oneSidedSupportTilt μ g hShape ξ right).val) ∧
        ∀ right x y, Measurable (fun p : InteriorDirection × Environment =>
          directionalBusemannField Bm Bp ι p.1 right x y p.2) := by
  obtain ⟨Bm, Bp, ha, hc, hm, hw, ho, hl, hr, hu, hj⟩ :=
    exists_unique_jointly_measurable_strong_busemann_process μ hμ hmoment
  let ι := directionalTiltIndex μ hμ hmoment g hShape
  refine ⟨Bm, Bp, ha, hc, hm, hw, ho, hl, hr, hu, ι, fun _ _ => rfl, ?_⟩
  intro right x y
  have hIndex : Measurable (fun p : InteriorDirection × Environment => (ι p.1 right, p.2)) :=
    ((measurable_directionalTiltIndex μ hμ hmoment g hShape right).comp measurable_fst)
      |>.prodMk measurable_snd
  cases right
  · exact (hj x y).1.comp hIndex
  · exact (hj x y).2.comp hIndex

end LPP.GeodesicGeometry
