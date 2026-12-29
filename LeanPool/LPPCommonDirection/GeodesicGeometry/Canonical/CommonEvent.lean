/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.ForwardCoalescingClass
public import LeanPool.LPPCommonDirection.Busemann.Frozen.StrongExistence.Definitions.OneSidedLimits
public import LeanPool.LPPCommonDirection.Busemann.Process.TiltIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.OneSidedSupportTilts
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Probability.InvariantFullEvents
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.EnvironmentEvents
public import LeanPool.LPPCommonDirection.GeodesicGeometry.Frozen.Definitions.DirectionalBusemannField
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
import LeanPool.LPPCommonDirection.Busemann.Geometry.CanonicalHSidedSequences
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import LeanPool.LPPCommonDirection.Busemann.Geometry.SupportOrder
import LeanPool.LPPCommonDirection.Busemann.Process.CanonicalHRawSidedContinuityAux
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# A common event for directional cocycle laws

The canonical directional fields satisfy covariance, additivity, recovery and edge order on one
measurable invariant event. These are the algebraic and order properties in Theorem A.1(e)-(f)
of arXiv:1908.09040v3, used in Theorem A.4.
-/

@[expose] public section

open Filter MeasureTheory Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal Topology

namespace LPP.GeodesicGeometry.Canonical

private def FieldLaws (F : Lattice → Lattice → Environment → ℝ)
    (ω : Environment) : Prop :=
  (∀ x y z : Lattice,
    F (x + z) (y + z) ω = F x y (environmentTranslationEquiv z ω)) ∧
  isAdditive (fun x y => F x y ω) ∧
  recoversEnvironment ω (fun x y => F x y ω)

private def EdgeOrder (F G : Lattice → Lattice → ℝ) : Prop :=
  ∀ x : Lattice, G x (x + (1, 0)) ≤ F x (x + (1, 0)) ∧
    F x (x + (0, 1)) ≤ G x (x + (0, 1))

private theorem ae_all_tilt_laws
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (Bm Bp : StrongField μ) (hAgreement : BranchAgreement μ Bm Bp)
    (hClass : ForwardCoalescingClass μ Bm Bp)
    (hCross : StrictCrossTiltOrder μ Bm Bp)
    (hLimits : OneSidedLimits μ Bm Bp) :
    ∀ᵐ ω ∂environmentLaw μ,
      (∀ (h : CoalescingTilt μ) (right : Bool),
        FieldLaws (if right then Bp h else Bm h) ω) ∧
      (∀ h : CoalescingTilt μ,
        EdgeOrder (fun x y => Bm h x y ω) (fun x y => Bp h x y ω)) ∧
      (∀ h k : CoalescingTilt μ, h.val.1 < k.val.1 →
        EdgeOrder (fun x y => Bp h x y ω) (fun x y => Bm k x y ω)) := by
  classical
  -- Sample both strict tilt sides, including every tilt without two strict sides.
  obtain ⟨D, hD, hSides⟩ :=
    exists_countable_sided_sample_coalescingTilts μ hμ hmoment
  obtain ⟨left, right, hSequences⟩ :=
    exists_canonical_H_sample_sided_sequences μ hμ hmoment D hSides
  have : Countable {d : CoalescingTilt μ // d ∈ D} := hD.to_subtype
  have hSample : ∀ᵐ ω ∂environmentLaw μ,
      ∀ d : {d : CoalescingTilt μ // d ∈ D},
        FieldLaws (Bm d.val) ω ∧ ∀ x y, Bm d.val x y ω = Bp d.val x y ω := by
    apply ae_all_iff.mpr
    intro d
    have hCov : ∀ᵐ ω ∂environmentLaw μ, ∀ x y z : Lattice,
        Bm d.val (x + z) (y + z) ω =
          Bm d.val x y (environmentTranslationEquiv z ω) := by
      exact ae_all_iff.mpr fun x => ae_all_iff.mpr fun y =>
        ae_all_iff.mpr fun z => (hClass d.val).2.1.1.2.1 x y z
    filter_upwards [hCov, (hClass d.val).2.1.1.2.2,
      (hClass d.val).2.1.2.1, hAgreement d.val] with ω hc ha hr he
    exact ⟨⟨hc, ha, hr⟩, he⟩
  have hOrder : ∀ᵐ ω ∂environmentLaw μ,
      ∀ a b : {d : CoalescingTilt μ // d ∈ D},
        a.val.val.1 < b.val.val.1 →
        EdgeOrder (fun x y => Bm a.val x y ω) (fun x y => Bm b.val x y ω) := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : a.val.val.1 < b.val.val.1
    · have ho := ae_all_iff.mpr (hCross a.val b.val hab)
      filter_upwards [ho, hAgreement a.val] with ω hw he
      intro _ x
      simpa only [← he x (x + (1, 0)), ← he x (x + (0, 1))] using hw x
    · exact .of_forall fun _ hab' => (hab hab').elim
  -- Include the shifted limit events before taking any limits in covariance.
  have hShifted : ∀ᵐ ω ∂environmentLaw μ, ∀ z : Lattice,
      (∀ d : {d : CoalescingTilt μ // d ∈ D},
        FieldLaws (Bm d.val) (environmentTranslationEquiv z ω) ∧
        ∀ x y, Bm d.val x y (environmentTranslationEquiv z ω) =
          Bp d.val x y (environmentTranslationEquiv z ω)) ∧
      ∀ (h : CoalescingTilt μ) (x y : Lattice),
        (∀ hs : ℕ → CoalescingTilt μ,
          (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bm (hs n) x y (environmentTranslationEquiv z ω))
            atTop (𝓝 (Bm h x y (environmentTranslationEquiv z ω))) ∧
          Tendsto (fun n => Bp (hs n) x y (environmentTranslationEquiv z ω))
            atTop (𝓝 (Bm h x y (environmentTranslationEquiv z ω)))) ∧
        (∀ hs : ℕ → CoalescingTilt μ,
          (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bm (hs n) x y (environmentTranslationEquiv z ω))
            atTop (𝓝 (Bp h x y (environmentTranslationEquiv z ω))) ∧
          Tendsto (fun n => Bp (hs n) x y (environmentTranslationEquiv z ω))
            atTop (𝓝 (Bp h x y (environmentTranslationEquiv z ω)))) := by
    apply ae_all_iff.mpr
    intro z
    exact (measurePreserving_environmentTranslationEquiv μ z).quasiMeasurePreserving.ae
      (hSample.and hLimits)
  filter_upwards [hSample, hLimits, hShifted, hOrder] with ω hSampleω hLimitsω hShiftω hOrderω
  let seq (h : CoalescingTilt μ) (s : Bool) := if s then right h else left h
  let F (h : CoalescingTilt μ) (s : Bool) := if s then Bp h else Bm h
  have hSeqMem (h : CoalescingTilt μ) (s : Bool) (n : ℕ) : seq h s n ∈ D := by
    by_cases hd : h ∈ D
    · cases s <;> simp only [seq, Bool.false_eq_true, ↓reduceIte,
        (hSequences h).1 hd] <;> exact hd
    · rcases (hSequences h).2 hd with ⟨hl, _, _, hr, _, _⟩
      cases s
      · exact (hl n).1
      · exact (hr n).1
  have hConverges (v : Environment)
      (hv : ∀ d : {d : CoalescingTilt μ // d ∈ D},
        FieldLaws (Bm d.val) v ∧ ∀ x y, Bm d.val x y v = Bp d.val x y v)
      (hlim : ∀ (h : CoalescingTilt μ) (x y : Lattice),
        (∀ hs : ℕ → CoalescingTilt μ,
          (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bm (hs n) x y v) atTop (𝓝 (Bm h x y v)) ∧
          Tendsto (fun n => Bp (hs n) x y v) atTop (𝓝 (Bm h x y v))) ∧
        (∀ hs : ℕ → CoalescingTilt μ,
          (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bm (hs n) x y v) atTop (𝓝 (Bp h x y v)) ∧
          Tendsto (fun n => Bp (hs n) x y v) atTop (𝓝 (Bp h x y v))))
      (h : CoalescingTilt μ) (s : Bool) (x y : Lattice) :
      Tendsto (fun n => Bm (seq h s n) x y v) atTop (𝓝 (F h s x y v)) := by
    by_cases hd : h ∈ D
    · have he := (hv ⟨h, hd⟩).2 x y
      cases s <;> simp only [seq, F, Bool.false_eq_true, ↓reduceIte,
        (hSequences h).1 hd, ← he] <;> exact tendsto_const_nhds
    · rcases (hSequences h).2 hd with ⟨hl, _, hll, hr, _, hrl⟩
      cases s
      · exact ((hlim h x y).1 (left h) (fun n => (hl n).2) hll).1
      · exact ((hlim h x y).2 (right h) (fun n => (hr n).2) hrl).1
  have hLimit := hConverges ω hSampleω hLimitsω
  have hRaw (h : CoalescingTilt μ) (s : Bool) (x y : Lattice) :
      limUnder atTop (fun n => Bm (seq h s n) x y ω) = F h s x y ω :=
    (hLimit h s x y).limUnder_eq
  -- Covariance, additivity and recovery pass through the same finite limits.
  have hLaws (h : CoalescingTilt μ) (s : Bool) : FieldLaws (F h s) ω := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      exact tendsto_nhds_unique
        ((hLimit h s (x + z) (y + z)).congr fun n =>
          (hSampleω ⟨seq h s n, hSeqMem h s n⟩).1.1 x y z)
        (hConverges _ (hShiftω z).1 (hShiftω z).2 h s x y)
    · intro x y z
      exact tendsto_nhds_unique
        (((hLimit h s x y).add (hLimit h s y z)).congr fun n =>
          (hSampleω ⟨seq h s n, hSeqMem h s n⟩).1.2.1 x y z)
        (hLimit h s x z)
    · intro x
      exact tendsto_nhds_unique
        (((hLimit h s x (x + (1, 0))).min (hLimit h s x (x + (0, 1)))).congr
          fun n => (hSampleω ⟨seq h s n, hSeqMem h s n⟩).1.2.2 x)
        tendsto_const_nhds
  -- The scalar sampled-order theorem gives simultaneous order at all tilts.
  have hScalar (x : Lattice) (north : Bool) :=
    canonical_H_scalar_raw_limits_and_order μ D left right hSequences
      (fun d => if north then -(Bm d x (x + (0, 1)) ω)
        else Bm d x (x + (1, 0)) ω)
      (by
        intro a b ha hb hab
        have ho := hOrderω ⟨a, ha⟩ ⟨b, hb⟩ hab x
        cases north
        · exact ho.1
        · exact neg_le_neg ho.2)
  have hNegRaw (h : CoalescingTilt μ) (s : Bool) (x : Lattice) :
      limUnder atTop (fun n => -(Bm (seq h s n) x (x + (0, 1)) ω)) =
        -(F h s x (x + (0, 1)) ω) := (hLimit h s x (x + (0, 1))).neg.limUnder_eq
  refine ⟨hLaws, ?_, ?_⟩
  · intro h x
    have he := (hScalar x false).2.1 h
    have hn := (hScalar x true).2.1 h
    change limUnder atTop (fun n => Bm (seq h true n) x (x + (1, 0)) ω) ≤
      limUnder atTop (fun n => Bm (seq h false n) x (x + (1, 0)) ω) at he
    change limUnder atTop (fun n => -(Bm (seq h true n) x (x + (0, 1)) ω)) ≤
      limUnder atTop (fun n => -(Bm (seq h false n) x (x + (0, 1)) ω)) at hn
    rw [hRaw, hRaw] at he
    rw [hNegRaw, hNegRaw, neg_le_neg_iff] at hn
    exact ⟨he, hn⟩
  · intro h k hhk x
    have he := (hScalar x false).2.2 h k hhk
    have hn := (hScalar x true).2.2 h k hhk
    change limUnder atTop (fun n => Bm (seq k false n) x (x + (1, 0)) ω) ≤
      limUnder atTop (fun n => Bm (seq h true n) x (x + (1, 0)) ω) at he
    change limUnder atTop (fun n => -(Bm (seq k false n) x (x + (0, 1)) ω)) ≤
      limUnder atTop (fun n => -(Bm (seq h true n) x (x + (0, 1)) ω)) at hn
    rw [hRaw, hRaw] at he
    rw [hNegRaw, hNegRaw, neg_le_neg_iff] at hn
    exact ⟨he, hn⟩

/-- Theorem A.1(e)-(f) of arXiv:1908.09040v3: the canonical directional fields have one
measurable, full, shift-invariant event carrying covariance, the cocycle law,
recovery and both signed and cross-direction edge orders. The hypotheses on
the fields are precisely the properties given by strong existence; the
index values are the prescribed one-sided support tilts. -/
theorem exists_directional_common_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : Quadrant → ℝ) (hShape : LPPStatements.IsShapeFunction μ g)
    (Bm Bp : StrongField μ) (hProcess : IsTiltIndexedBusemannProcess μ Bm Bp)
    (ι : InteriorDirection → Bool → CoalescingTilt μ)
    (hι : ∀ (ξ : InteriorDirection) (right : Bool),
      (ι ξ right).val = (oneSidedSupportTilt μ g hShape ξ right).val) :
    let B := LPP.GeodesicGeometry.directionalBusemannField Bm Bp ι
    ∃ C : Set Environment, MeasurableSet C ∧ environmentLaw μ C = 1 ∧
      (∀ (z : Lattice) (ω : Environment),
        ω ∈ C → environmentTranslationEquiv z ω ∈ C) ∧
      (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
        B ξ right (x + z) (y + z) ω = B ξ right x y (environmentTranslationEquiv z ω)) ∧
      (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (right : Bool) (x y z : Lattice),
        B ξ right x y ω + B ξ right y z ω = B ξ right x z ω) ∧
      (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (right : Bool),
        recoversEnvironment ω (fun x y => B ξ right x y ω)) ∧
      (∀ ω ∈ C, ∀ (ξ : InteriorDirection) (x : Lattice),
        B ξ true x (x + (1, 0)) ω ≤ B ξ false x (x + (1, 0)) ω ∧
        B ξ false x (x + (0, 1)) ω ≤ B ξ true x (x + (0, 1)) ω) ∧
      (∀ ω ∈ C, ∀ (ξ ζ : InteriorDirection), ξ.val.1 < ζ.val.1 → ∀ x : Lattice,
        B ζ false x (x + (1, 0)) ω ≤ B ξ true x (x + (1, 0)) ω ∧
        B ξ true x (x + (0, 1)) ω ≤ B ζ false x (x + (0, 1)) ω) := by
  classical
  intro B
  let tilt := oneSidedSupportTilt μ g hShape
  have hSupport (ξ : InteriorDirection) (s : Bool) : SupportsAt g ξ (tilt ξ s).val := by
    have hh := oneSidedSupportTilt_supports_and_extreme μ g hShape ξ
    cases s
    · exact hh.1
    · exact hh.2.1
  have hIndexEq (ξ ζ : InteriorDirection) (s t : Bool)
      (he : (ι ξ s).val.1 = (ι ζ t).val.1) : ι ξ s = ι ζ t := by
    have hTiltEq : tilt ξ s = tilt ζ t :=
      (supportTilt_coordinate_order g hShape.2.1 (tilt ξ s) (tilt ζ t)).2
        (by simpa only [hι] using he)
    apply Subtype.ext
    rw [hι, hι]
    exact congrArg Subtype.val hTiltEq
  have hCrossTilt (ξ ζ : InteriorDirection) (s t : Bool)
      (hξζ : ξ.val.1 < ζ.val.1) : (ι ξ s).val.1 ≤ (ι ζ t).val.1 := by
    rw [hι, hι]
    exact support_first_coord_le_of_direction_lt g hShape.2.1 ξ ζ
      (tilt ξ s) (tilt ζ t) (by exact_mod_cast hξζ) (hSupport ξ s) (hSupport ζ t)
  have hWithinTilt (ξ : InteriorDirection) : (ι ξ false).val.1 ≤ (ι ξ true).val.1 := by
    rw [hι, hι]
    exact (oneSidedSupportTilt_supports_and_extreme μ g hShape ξ).2.2
      (tilt ξ true) (hSupport ξ true) |>.1
  -- Dense deterministic directions sample every tilt shared across a flat face.
  have : Nonempty InteriorDirection := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq InteriorDirection
  have hFlat : ∀ᵐ ω ∂environmentLaw μ, ∀ (n : ℕ) (s : Bool) (x y : Lattice),
      Bm (ι (q n) s) x y ω = Bp (ι (q n) s) x y ω := by
    exact ae_all_iff.mpr fun n => ae_all_iff.mpr fun s => hProcess.1 (ι (q n) s)
  have hAll := ae_all_tilt_laws μ hμ hmoment Bm Bp hProcess.1 hProcess.2.1
    hProcess.2.2.2.2.1 hProcess.2.2.2.2.2
  obtain ⟨C, hCMeas, hCFull, hCInv, hC⟩ := exists_invariant_full_subset μ
    {ω | ((∀ (h : CoalescingTilt μ) (right : Bool),
      FieldLaws (if right then Bp h else Bm h) ω) ∧
      (∀ h : CoalescingTilt μ,
        EdgeOrder (fun x y => Bm h x y ω) (fun x y => Bp h x y ω)) ∧
      (∀ h k : CoalescingTilt μ, h.val.1 < k.val.1 →
        EdgeOrder (fun x y => Bp h x y ω) (fun x y => Bm k x y ω))) ∧
      ∀ (n : ℕ) (s : Bool) (x y : Lattice),
        Bm (ι (q n) s) x y ω = Bp (ι (q n) s) x y ω}
    (hAll.and hFlat)
  have hDirectionalLaws (ω : Environment) (hω : ω ∈ C)
      (ξ : InteriorDirection) (s : Bool) : FieldLaws (B ξ s) ω := by
    have hh := (hC hω).1.1 (ι ξ s) s
    cases s <;> exact hh
  refine ⟨C, hCMeas, hCFull, hCInv, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω ξ s
    exact (hDirectionalLaws ω hω ξ s).1
  · intro ω hω ξ s
    exact (hDirectionalLaws ω hω ξ s).2.1
  · intro ω hω ξ s
    exact (hDirectionalLaws ω hω ξ s).2.2
  · intro ω hω ξ x
    -- Support-tilt order and all-tilt edge order give the signed inequalities.
    rcases lt_or_eq_of_le (hWithinTilt ξ) with hlt | heq
    · have ha := (hC hω).1.2.1 (ι ξ false) x
      have hb := (hC hω).1.2.1 (ι ξ true) x
      have hab := (hC hω).1.2.2 (ι ξ false) (ι ξ true) hlt x
      exact ⟨hb.1.trans (hab.1.trans ha.1), ha.2.trans (hab.2.trans hb.2)⟩
    · have hi := hIndexEq ξ ξ false true heq
      have hh := (hC hω).1.2.1 (ι ξ false) x
      simpa only [B, LPP.GeodesicGeometry.directionalBusemannField,
        Bool.false_eq_true, ↓reduceIte, ← hi] using hh
  · intro ω hω ξ ζ hξζ x
    rcases lt_or_eq_of_le (hCrossTilt ξ ζ true false hξζ) with hlt | heq
    · exact (hC hω).1.2.2 (ι ξ true) (ι ζ false) hlt x
    · -- An equal cross-direction tilt is sampled strictly inside the flat interval.
      obtain ⟨i, hiSide, hiLim⟩ := exists_dense_directions_from_right q hq ξ
      have hcoord := ((continuous_fst.comp continuous_subtypeVal).tendsto ξ).comp hiLim
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hcoord).2 ζ.val.1 hξζ).exists
      have hlow := hCrossTilt ξ (q (i n)) true false (hiSide n)
      have hupp := hCrossTilt (q (i n)) ζ false false hn
      have hSampleEq : ι (q (i n)) false = ι ξ true :=
        hIndexEq (q (i n)) ξ false true
          (le_antisymm (hupp.trans_eq heq.symm) hlow)
      have hIndices := hIndexEq ξ ζ true false heq
      have hAgree (a b : Lattice) : Bm (ι ξ true) a b ω = Bp (ι ξ true) a b ω := by
        rw [← hSampleEq]
        exact (hC hω).2 (i n) false a b
      constructor
      · change Bm (ι ζ false) x (x + (1, 0)) ω ≤ Bp (ι ξ true) x (x + (1, 0)) ω
        rw [← hIndices, hAgree]
      · change Bp (ι ξ true) x (x + (0, 1)) ω ≤ Bm (ι ζ false) x (x + (0, 1)) ω
        rw [← hIndices, hAgree]

end LPP.GeodesicGeometry.Canonical
