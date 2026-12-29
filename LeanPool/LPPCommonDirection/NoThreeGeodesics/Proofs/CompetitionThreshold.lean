/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessAxisLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessDirectionalLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessOrderEvent
import LeanPool.LPPCommonDirection.Busemann.Geometry.BoundarySupportMeans
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ForwardRandomDirectionNoTies
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CocycleDiagonal
import LeanPool.LPPCommonDirection.Busemann.Geometry.DirectionCoordinates

/-!
# Signed thresholds for the competition interface

The diagonal Busemann increments change sign at an interior threshold direction. Axis limits
give interior bounds, and face constancy forces the threshold face to be a singleton. This
supports Remark 4.4 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem exists_dense_direction_between
    (q : ℕ → Direction) (hq : DenseRange q) (ξ ζ : Direction)
    (h : ξ.val.1 < ζ.val.1) : ∃ n, ξ.val.1 < (q n).val.1 ∧ (q n).val.1 < ζ.val.1 := by
  obtain ⟨i, hi, hlim⟩ := GeodesicGeometry.exists_dense_directions_from_right q hq ξ
  have hcoord := ((continuous_fst.comp continuous_subtypeVal).tendsto ξ).comp hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hcoord).2 ζ.val.1 h).exists
  exact ⟨i n, hi n, hn⟩

private theorem exists_signed_threshold
    (F : Direction → Bool → ℝ) (q : ℕ → Direction) (hq : DenseRange q)
    (horder : ∀ ξ ζ : Direction, ξ.val.1 < ζ.val.1 →
      ∀ s t : Bool, F ξ s ≤ F ζ t)
    (hne : ∀ n, F (q n) false ≠ 0)
    (hnegative : ∃ ξ, F ξ false < 0) (hpositive : ∃ ξ, 0 < F ξ false) :
    ∃ c : Direction,
      (∀ (ζ : Direction) (s : Bool), ζ.val.1 < c.val.1 → F ζ s < 0) ∧
      (∀ (ζ : Direction) (s : Bool), c.val.1 < ζ.val.1 → 0 < F ζ s) := by
  classical
  -- The negative directions have a positive lower witness and an interior upper bound.
  let S : Set ℝ := {r | ∃ n : ℕ, r = (q n).val.1 ∧ F (q n) false < 0}
  obtain ⟨a₀, ha₀⟩ := hnegative
  obtain ⟨i, hi, _hlim⟩ := GeodesicGeometry.exists_dense_directions_from_left q hq a₀
  let a := q (i 0)
  have ha : F a false < 0 := (horder a a₀ (hi 0) false false).trans_lt ha₀
  obtain ⟨b, hb⟩ := hpositive
  have haS : (a.val.1 : ℝ) ∈ S := ⟨i 0, rfl, ha⟩
  have hS : S.Nonempty := ⟨_, haS⟩
  have hbound : ∀ r ∈ S, r ≤ (b.val.1 : ℝ) := by
    rintro r ⟨n, rfl, hn⟩
    by_contra h
    have hlt : b.val.1 < (q n).val.1 := by exact_mod_cast (lt_of_not_ge h)
    exact (not_lt_of_ge (hb.le.trans (horder b (q n) hlt false false))) hn
  have hbounded : BddAbove S := ⟨_, hbound⟩
  have hzero : 0 < sSup S :=
    (NNReal.coe_pos.mpr a.property.1).trans_le (le_csSup hbounded haS)
  have hone : sSup S < 1 := by
    have hb1 : (b.val.1 : ℝ) < 1 := by
      linarith only [b.property.2.2, NNReal.coe_pos.mpr b.property.2.1]
    exact (csSup_le hS hbound).trans_lt hb1
  let c : Direction :=
    ⟨(Real.toNNReal (sSup S), Real.toNNReal (1 - sSup S)),
      Real.toNNReal_pos.mpr hzero, Real.toNNReal_pos.mpr (sub_pos.mpr hone), by
        rw [Real.coe_toNNReal _ hzero.le,
          Real.coe_toNNReal _ (sub_nonneg.mpr hone.le)]
        ring⟩
  have hc : (c.val.1 : ℝ) = sSup S := Real.coe_toNNReal _ hzero.le
  refine ⟨c, ?_, ?_⟩
  · intro ζ s hζ
    -- Below the supremum, a later negative direction supplies a strict bound.
    have hζ' : (ζ.val.1 : ℝ) < sSup S := by
      rw [← hc]
      exact_mod_cast hζ
    obtain ⟨r, ⟨n, hr, hn⟩, hlt⟩ := (lt_csSup_iff hbounded hS).mp hζ'
    have hζn : ζ.val.1 < (q n).val.1 := by exact_mod_cast (hr ▸ hlt)
    exact (horder ζ (q n) hζn s false).trans_lt hn
  · intro ζ s hζ
    -- Above the supremum, an intervening dense direction is strictly positive.
    obtain ⟨n, hcn, hnζ⟩ := exists_dense_direction_between q hq c ζ hζ
    have hn : 0 ≤ F (q n) false := by
      by_contra h
      have hmem : ((q n).val.1 : ℝ) ∈ S := ⟨n, rfl, lt_of_not_ge h⟩
      have hnle := le_csSup hbounded hmem
      have hcn' : sSup S < ((q n).val.1 : ℝ) := by
        rw [← hc]
        exact_mod_cast hcn
      exact (not_lt_of_ge hnle) hcn'
    exact (lt_of_le_of_ne hn (Ne.symm (hne n))).trans_le (horder (q n) ζ hnζ false s)

/-- Supporting Remark 4.4(1)–(2): interior thresholds have singleton faces and signed increments. -/
theorem exists_competition_thresholds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ, ∃ c : Lattice → Direction, ∀ y : Lattice,
      𝒰[g, c y] = {c y} ∧
      (∀ (ζ : Direction) (plus : Bool), ζ.val.1 < (c y).val.1 → branchField P ζ plus ω (y + e₁)
        (y + e₂) < 0) ∧
      (∀ (ζ : Direction) (plus : Bool), (c y).val.1 < ζ.val.1 → 0 < branchField P ζ plus ω (y + e₁)
        (y + e₂)) ∧
      P.minus (c y) ω (y + e₁) (y + e₂) ≤ 0 ∧ 0 ≤ P.plus (c y) ω (y + e₁) (y + e₂) := by
  classical
  have hmoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Direction
  -- Take one event for order, face constancy, axis limits, and face-endpoint limits.
  obtain ⟨O, hOMeas, hOFull, _hOInv, hOP, hOrder, hConst, hAgree⟩ :=
    exists_process_order_event μ hμ hmoment g hShape P
  obtain ⟨A, hAMeas, hAFull, _hAP, hAxes⟩ :=
    exists_process_axis_limit_event μ hμ hmoment g hShape P
  obtain ⟨L, left, right, hLMeas, hLFull, _hLP, hFace, hLimits⟩ :=
    exists_process_directional_limits μ hμ hneg hpos g hShape P
  have hOAE := (mem_ae_iff_prob_eq_one hOMeas).mpr hOFull
  have hAAE := (mem_ae_iff_prob_eq_one hAMeas).mpr hAFull
  have hLAE := (mem_ae_iff_prob_eq_one hLMeas).mpr hLFull
  -- Constant selectors give no ties simultaneously on the countable dense set.
  have hNoTies : ∀ᵐ ω ∂weightLaw μ, ∀ n : ℕ, ∀ y : Lattice,
      ¬HasTie (branchField P (q n) false ω) y := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro y
    have h := Proof.no_tie_at_forward_random_direction μ hμ hneg hpos g hShape P
      y (fun _ => closedDirection (q n)) measurable_const
    filter_upwards [h] with ω hω
    exact hω (q n) rfl false
  -- Reuse boundary contacts to approach both axes through actual interior directions.
  obtain ⟨ξE, ξN, _hE, _hN, _hMonoE, _hMonoN, _hContacts, hELim, hNLim, _hMeans⟩ :=
    exists_ordered_boundary_contacts μ hmoment g.val
      (GeodesicGeometry.expected_rate_shape_of_shape_function μ hmoment g.val hShape)
  have hEApproach : Tendsto ξE atTop (approachDirection (1, 0)) :=
    tendsto_comap_iff.mpr hELim
  have hNApproach : Tendsto ξN atTop (approachDirection (0, 1)) :=
    tendsto_comap_iff.mpr hNLim
  filter_upwards [hOAE, hAAE, hLAE, hNoTies] with ω hωO hωA hωL hωNoTies
  have hωP := hOP hωO
  have hAdd (ξ : Direction) (plus : Bool) : isAdditive (branchField P ξ plus ω) := by
    cases plus with
    | false => exact (P.cocycles_on_event ω hωP ξ).1
    | true => exact (P.cocycles_on_event ω hωP ξ).2.2.1
  have hCross (ξ ζ : Direction) (hlt : ξ.val.1 < ζ.val.1) (s t : Bool) (y : Lattice) :
      branchField P ξ s ω (y + e₁) (y + e₂) ≤
        branchField P ζ t ω (y + e₁) (y + e₂) := by
    have hc := (hOrder ω hωO ξ).2 ζ (by exact_mod_cast hlt)
    have hst : cocycleSoutheastLE (branchField P ξ s ω) (branchField P ζ t ω) := by
      cases s <;> cases t
      · exact cocycleSoutheastLE_trans (hOrder ω hωO ξ).1 hc
      · exact cocycleSoutheastLE_trans
          (cocycleSoutheastLE_trans (hOrder ω hωO ξ).1 hc) (hOrder ω hωO ζ).1
      · exact hc
      · exact cocycleSoutheastLE_trans hc (hOrder ω hωO ζ).1
    exact diagonalIncrement_mono_of_cocycleSoutheastLE _ _ (hAdd ξ s) (hAdd ζ t) hst y
  have hRoot (y : Lattice) : ∃ c : Direction,
      𝒰[g, c] = {c} ∧
      (∀ (ζ : Direction) (s : Bool),
        ζ.val.1 < c.val.1 → branchField P ζ s ω (y + e₁) (y + e₂) < 0) ∧
      (∀ (ζ : Direction) (s : Bool),
        c.val.1 < ζ.val.1 → 0 < branchField P ζ s ω (y + e₁) (y + e₂)) ∧
      P.minus c ω (y + e₁) (y + e₂) ≤ 0 ∧
        0 ≤ P.plus c ω (y + e₁) (y + e₂) := by
    let F : Direction → Bool → ℝ := fun ξ s => branchField P ξ s ω (y + e₁) (y + e₂)
    have hne (n : ℕ) : F (q n) false ≠ 0 := by
      intro hzero
      apply hωNoTies n y
      change branchField P (q n) false ω y (y + e₁) =
        branchField P (q n) false ω y (y + e₂)
      have h := hAdd (q n) false y (y + e₁) (y + e₂)
      change _ + F (q n) false = _ at h
      simpa only [hzero, add_zero] using h
    -- The limits along and transverse to an axis give opposite diagonal signs.
    have hEAxes := hAxes ω hωA y false
    have hNAxes := hEAxes.2.2
    have hELong := hEAxes.1.comp hEApproach
    have hETrans := hEAxes.2.1.comp hEApproach
    have hNLong := hNAxes.1.comp hNApproach
    have hNTrans := hNAxes.2.comp hNApproach
    obtain ⟨i, hiTrans, hiLong⟩ :=
      ((hNTrans.eventually_gt_atTop (ω y + 1)).and
        ((tendsto_order.mp hNLong).2 (ω y + 1) (lt_add_one _))).exists
    have hnegative : F (ξN i) false < 0 := by
      dsimp only [F]
      rw [cocycle_diagonal_eq_north_sub_east_of_additive _ (hAdd (ξN i) false) y]
      change P.minus (ξN i) ω y (y + e₂) - P.minus (ξN i) ω y (y + e₁) < 0
      exact sub_neg.mpr (hiLong.trans hiTrans)
    obtain ⟨j, hjTrans, hjLong⟩ :=
      ((hETrans.eventually_gt_atTop (ω y + 1)).and
        ((tendsto_order.mp hELong).2 (ω y + 1) (lt_add_one _))).exists
    have hpositive : 0 < F (ξE j) false := by
      dsimp only [F]
      rw [cocycle_diagonal_eq_north_sub_east_of_additive _ (hAdd (ξE j) false) y]
      change 0 < P.minus (ξE j) ω y (y + e₂) - P.minus (ξE j) ω y (y + e₁)
      exact sub_pos.mpr (hjLong.trans hjTrans)
    obtain ⟨c, hBelow, hAbove⟩ := exists_signed_threshold F q hq
      (fun ξ ζ h s t => hCross ξ ζ h s t y) hne ⟨_, hnegative⟩ ⟨_, hpositive⟩
    -- Approach the face from outside its endpoints to get the two weak signs.
    obtain ⟨iL, hiL, hLimL⟩ :=
      GeodesicGeometry.exists_dense_directions_from_left q hq (left c)
    obtain ⟨iR, hiR, hLimR⟩ :=
      GeodesicGeometry.exists_dense_directions_from_right q hq (right c)
    have hLeftTendsto :=
      (hLimits ω hωL c false (y + e₁) (y + e₂)).2.2.1.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hLimL, Eventually.of_forall hiL⟩)
    have hRightTendsto :=
      (hLimits ω hωL c false (y + e₁) (y + e₂)).1.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hLimR, Eventually.of_forall hiR⟩)
    have hMinus : P.minus c ω (y + e₁) (y + e₂) ≤ 0 := by
      rw [← (hLimits ω hωL c false (y + e₁) (y + e₂)).2.2.2]
      apply le_of_tendsto hLeftTendsto
      exact Eventually.of_forall fun n =>
        (hBelow (q (iL n)) false ((hiL n).trans_le (hFace c).2.1)).le
    have hPlus : 0 ≤ P.plus c ω (y + e₁) (y + e₂) := by
      rw [← (hLimits ω hωL c false (y + e₁) (y + e₂)).2.1]
      apply ge_of_tendsto hRightTendsto
      exact Eventually.of_forall fun n =>
        (hAbove (q (iR n)) false ((hFace c).2.2.trans_lt (hiR n))).le
    -- A nondegenerate face has agreeing branches and contains a dense direction.
    have hSingleton : 𝒰[g, c] = {c} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨show c ∈ 𝒰[g, c] from rfl, ?_⟩
      intro ζ hζ
      by_contra hζc
      have hAgreement := hAgree ω hωO c ⟨ζ, hζc, hζ⟩ c rfl
      have hNonneg : 0 ≤ F c false := by
        change 0 ≤ P.minus c ω (y + e₁) (y + e₂)
        rw [hAgreement]
        exact hPlus
      have hzero : F c false = 0 := le_antisymm hMinus hNonneg
      have hNondeg : (left c).val.1 < (right c).val.1 := by
        have hζBounds : (left c).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right c).val.1 := by
          simpa only [(hFace c).1, Set.mem_ofPred_eq] using hζ
        apply lt_of_le_of_ne ((hFace c).2.1.trans (hFace c).2.2)
        intro hEq
        apply hζc
        apply interiorDirection_eq_of_first_coordinate
        exact_mod_cast (le_antisymm
          (hζBounds.2.trans (hEq ▸ (hFace c).2.1))
          ((hFace c).2.2.trans (hEq ▸ hζBounds.1)))
      obtain ⟨n, hln, hnr⟩ := exists_dense_direction_between q hq (left c) (right c) hNondeg
      have hMem : q n ∈ 𝒰[g, c] := by
        rw [(hFace c).1]
        exact ⟨hln.le, hnr.le⟩
      have hEqual := (hConst ω hωO c (q n) hMem).1
      apply hne n
      change P.minus (q n) ω (y + e₁) (y + e₂) = 0
      rw [← hEqual]
      exact hzero
    exact ⟨c, hSingleton, hBelow, hAbove, hMinus, hPlus⟩
  -- Choose all root witnesses after establishing the common probability-one event.
  choose c hc using hRoot
  exact ⟨c, hc⟩

end LPP.NoThreeGeodesics
