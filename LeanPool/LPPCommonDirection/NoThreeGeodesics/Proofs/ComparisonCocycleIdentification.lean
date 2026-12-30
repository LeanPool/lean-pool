/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.DirectionIndexedBusemannProcess
public import LeanPool.LPPCommonDirection.Busemann.Process.BackwardIndependence
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessShift
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.WeightMoments
import LeanPool.LPPCommonDirection.Busemann.Process.FullEventCocycles
import LeanPool.LPPCommonDirection.Busemann.Process.RightmostPathCoalescenceApplications
import LeanPool.LPPCommonDirection.Busemann.Process.NativeExtremeDriftPinning
import LeanPool.LPPCommonDirection.Busemann.Process.PinnedOriginalSpaceCocycle
import LeanPool.LPPCommonDirection.Busemann.Process.CanonicalCocycleUniqueness
import LeanPool.LPPCommonDirection.Busemann.Probability.CanonicalInvariantConditionalMean
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseOrderedTilts
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
import LeanPool.LPPCommonDirection.GeodesicGeometry.Canonical.ShapeFaces
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport

/-!
# Identification of comparison cocycles

A coupled comparison family agrees almost surely with the canonical Busemann process at every
supporting direction. Coalescence gives equality at fixed tilts, and one-sided limits extend it
simultaneously to all directions as in Appendix A of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped ENNReal Topology

namespace LPP.NoThreeGeodesics

private theorem canonical_invariant_tilt_of_means
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (B : Lattice → Lattice → Environment → ℝ)
    (hB : IsGeneralizedBusemann (environmentLaw μ)
      (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) B)
    (h : ℝ × ℝ)
    (hMeans : (∫ ω, B 0 (1, 0) ω ∂environmentLaw μ) = -h.1 ∧
      (∫ ω, B 0 (0, 1) ω ∂environmentLaw μ) = -h.2) :
    ∀ᵐ ω ∂environmentLaw μ,
      invariantCocycleTilt (environmentLaw μ)
        (fun z ω => environmentTranslationEquiv z ω) (fun ω => ω) B hB ω = h := by
  have hEast := canonical_condExp_full_invariants_eq_mean μ
    (B 0 (1, 0)) (hB.2.2 0 (1, 0))
  have hNorth := canonical_condExp_full_invariants_eq_mean μ
    (B 0 (0, 1)) (hB.2.2 0 (0, 1))
  filter_upwards [hEast, hNorth] with ω he hn
  apply Prod.ext
  · change -((environmentLaw μ)[B 0 (1, 0) |
        latticeInvariantSigma (fun z ω => environmentTranslationEquiv z ω)] ω) = h.1
    rw [he, hMeans.1, neg_neg]
  · change -((environmentLaw μ)[B 0 (0, 1) |
        latticeInvariantSigma (fun z ω => environmentTranslationEquiv z ω)] ω) = h.2
    rw [hn, hMeans.2, neg_neg]

private theorem fixed_comparison_cocycle_eq_canonical
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    {g : DifferentiableShape} (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (Q : Measure ProcessSample) [IsProbabilityMeasure Q]
    (hMarginal : Q.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, Q.map (processShift z) = Q)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : IsGeneralizedBusemann Q processShift processEnvironment B)
    (hCoal : HasCoalescingRightmostPaths Q B)
    (ξ : Direction) (h : SupportTilt g.val) (hh : SupportsAt g.val ξ h.val)
    (hMeans : (∫ s, B 0 (1, 0) s ∂Q) = -h.val.1 ∧
      (∫ s, B 0 (0, 1) s ∂Q) = -h.val.2) :
    ∀ᵐ s ∂Q, ∀ x y : Lattice,
      B x y s = P.minusTiltField (P.tilt ξ) x y (processEnvironment s) := by
  -- The unique supporting tilt determines the invariant tilt of the comparison cocycle.
  have hRate := GeodesicGeometry.expected_rate_shape_of_shape_function
    μ hmoment g.val hShape
  have hVal := support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 ξ h hh
  have hExtreme : ∀ k : SupportTilt g.val, SupportsAt g.val ξ k.val → h.val.1 ≤ k.val.1 := by
    intro k hk
    rw [hVal, support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 ξ k hk]
  have hFiniteMeans : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂Q) = -finiteTiltCoordinate h.val i := by
    intro i
    fin_cases i
    · exact hMeans.1
    · exact hMeans.2
  have hPinnedRaw := ae_canonical_drift_pinned_at_extreme_support
    μ hmoment Q hMarginal (fun z => ⟨measurable_processShift z, hShift z⟩)
    B hB.1 hB.2.2 hB.2.1 g.val hRate ξ h hh (Or.inl hExtreme) hFiniteMeans
  have hPinned : ∀ᵐ s ∂Q,
      invariantCocycleTilt Q processShift processEnvironment B hB s = h.val := by
    filter_upwards [hPinnedRaw] with s hs
    apply Prod.ext
    · change -(Q[B 0 (1, 0) | latticeInvariantSigma processShift] s) = h.val.1
      simpa only [finiteTiltCoordinate, finiteEdgeStep, latticeInvariantSigma,
        Fin.val_zero, ite_true, neg_neg] using
        congrArg Neg.neg (hs.2 0)
    · change -(Q[B 0 (0, 1) | latticeInvariantSigma processShift] s) = h.val.2
      simpa only [finiteTiltCoordinate, finiteEdgeStep, latticeInvariantSigma,
        Fin.val_one, one_ne_zero, ite_false, neg_neg] using
        congrArg Neg.neg (hs.2 1)
  -- Represent the comparison cocycle as a function of the original environment.
  obtain ⟨C, hC, _hForward, hCCoal, hCEast, hCNorth, hPullback⟩ :=
    exists_original_forward_cocycle_of_pinned_coupled_cocycle
      μ hμ hmoment Q hMarginal hShift B hB hCoal h.val hPinned
  -- Coalescing cocycles with equal deterministic tilts agree almost surely.
  have hIndexVal : h.val = (P.tilt ξ).val := hVal.trans (P.tilt_eq ξ).symm
  have hCMeans : (∫ ω, C 0 (1, 0) ω ∂environmentLaw μ) = -(P.tilt ξ).val.1 ∧
      (∫ ω, C 0 (0, 1) ω ∂environmentLaw μ) = -(P.tilt ξ).val.2 := by
    rw [← hIndexVal]
    exact ⟨hCEast, hCNorth⟩
  have hCanonical := P.canonical.1.2.1 (P.tilt ξ)
  have hEqual := ae_eq_of_coalescing_canonical_cocycles_same_tilt
    μ C (P.minusTiltField (P.tilt ξ)) hC hCanonical.2.1
    hCCoal hCanonical.2.2.1 (P.tilt ξ).val
    (canonical_invariant_tilt_of_means C hC (P.tilt ξ).val hCMeans)
    (canonical_invariant_tilt_of_means _ hCanonical.2.1 (P.tilt ξ).val
      (P.canonical.1.2.2.1 (P.tilt ξ)))
  have hProjection : MeasurePreserving processEnvironment Q (environmentLaw μ) :=
    ⟨measurable_fst, hMarginal⟩
  have hEqualPullback : ∀ᵐ s ∂Q, ∀ x y : Lattice,
      C x y (processEnvironment s) =
        P.minusTiltField (P.tilt ξ) x y (processEnvironment s) :=
    hProjection.quasiMeasurePreserving.ae hEqual
  filter_upwards [hPullback, hEqualPullback] with s hs ht
  exact fun x y => (hs x y).trans (ht x y)

/--
On one event of probability one, the coupled comparison family equals the canonical process at
every supporting direction. This is the identification in Appendix A following `eq:app-dirindex`;
it follows from recovery, coalescence, and one-sided continuity.
-/
theorem comparison_family_eq_canonical
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    {g : DifferentiableShape} (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (Q : Measure ProcessSample) [IsProbabilityMeasure Q]
    (Bm Bp : SupportTilt g.val → Lattice → Lattice → ProcessSample → ℝ)
    (hMarginal : Q.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, Q.map (processShift z) = Q)
    (hMeasMinus : Measurable
      (fun q : SupportTilt g.val × (Lattice × (Lattice × ProcessSample)) =>
        Bm q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hMeasPlus : Measurable
      (fun q : SupportTilt g.val × (Lattice × (Lattice × ProcessSample)) =>
        Bp q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hBackward : HasBackwardIndependence g.val Q Bm Bp)
    (hInt : ∀ h : SupportTilt g.val, ∀ x y : Lattice,
      Integrable (Bm h x y) Q ∧ Integrable (Bp h x y) Q)
    (hMeans : ∀ h : SupportTilt g.val,
      (∫ s, Bm h 0 (1, 0) s ∂Q) = -h.val.1 ∧
      (∫ s, Bp h 0 (1, 0) s ∂Q) = -h.val.1 ∧
      (∫ s, Bm h 0 (0, 1) s ∂Q) = -h.val.2 ∧
      (∫ s, Bp h 0 (0, 1) s ∂Q) = -h.val.2)
    (E : Set ProcessSample) (hEMeas : MeasurableSet E) (hEProb : Q E = 1)
    (hOnE : ∀ s ∈ E, ∀ h : SupportTilt g.val, ∀ x y z : Lattice,
      Bm h (x + z) (y + z) s = Bm h x y (processShift z s) ∧
      Bp h (x + z) (y + z) s = Bp h x y (processShift z s) ∧
      Bm h x y s + Bm h y z s = Bm h x z s ∧
      Bp h x y s + Bp h y z s = Bp h x z s)
    (hRec : ∀ s ∈ E, ∀ h : SupportTilt g.val,
      recoversEnvironment (processEnvironment s) (fun x y => Bm h x y s) ∧
      recoversEnvironment (processEnvironment s) (fun x y => Bp h x y s))
    (hBelow : ∀ s ∈ E, ∀ h : SupportTilt g.val, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g.val,
        (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bm (hs n) x y s) atTop (𝓝 (Bm h x y s)) ∧
        Tendsto (fun n => Bp (hs n) x y s) atTop (𝓝 (Bm h x y s)))
    (hAbove : ∀ s ∈ E, ∀ h : SupportTilt g.val, ∀ x y : Lattice,
      ∀ hs : ℕ → SupportTilt g.val,
        (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => Bm (hs n) x y s) atTop (𝓝 (Bp h x y s)) ∧
        Tendsto (fun n => Bp (hs n) x y s) atTop (𝓝 (Bp h x y s))) :
    ∀ᵐ s ∂Q, ∀ (ξ : Direction) (h : SupportTilt g.val),
      SupportsAt g.val ξ h.val → ∀ x y : Lattice,
        Bm h x y s = P.minus ξ (processEnvironment s) x y ∧
        Bp h x y s = P.plus ξ (processEnvironment s) x y := by
  classical
  have hProjection : MeasurePreserving processEnvironment Q (environmentLaw μ) :=
    ⟨measurable_fst, hMarginal⟩
  -- The common-event identities make each family member an integrable recovering cocycle.
  have hMinusData := cocycle_and_recovery_ae_of_full_event
    g.val Q Bm E hEMeas hEProb hMeasMinus
    (fun s hs h x y z =>
      ⟨(hOnE s hs h x y z).1, (hOnE s hs h x y z).2.2.1⟩)
    (fun s hs h => (hRec s hs h).1)
  have hPlusData := cocycle_and_recovery_ae_of_full_event
    g.val Q Bp E hEMeas hEProb hMeasPlus
    (fun s hs h x y z =>
      ⟨(hOnE s hs h x y z).2.1, (hOnE s hs h x y z).2.2.2⟩)
    (fun s hs h => (hRec s hs h).2)
  have hGenMinus (h : SupportTilt g.val) :
      IsGeneralizedBusemann Q processShift processEnvironment (Bm h) :=
    ⟨(hMinusData h).1, (hMinusData h).2, fun x y => (hInt h x y).1⟩
  have hGenPlus (h : SupportTilt g.val) :
      IsGeneralizedBusemann Q processShift processEnvironment (Bp h) :=
    ⟨(hPlusData h).1, (hPlusData h).2, fun x y => (hInt h x y).2⟩
  -- Backward independence supplies coalescence with the constant east tie rule.
  have hCoalMinus (h : SupportTilt g.val) : HasCoalescingRightmostPaths Q (Bm h) := by
    exact hasCoalescingRightmostPaths_native_family_of_backward_independence
      μ hμ hmoment g.val Q (measure_univ) Bm Bp hMarginal hShift
      hMeasMinus hMeasPlus hBackward h false (hGenMinus h).1
      (hGenMinus h).2.1 ((hInt h 0 (1, 0)).1) ((hInt h 0 (0, 1)).1)
  have hCoalPlus (h : SupportTilt g.val) : HasCoalescingRightmostPaths Q (Bp h) := by
    exact hasCoalescingRightmostPaths_native_family_of_backward_independence
      μ hμ hmoment g.val Q (measure_univ) Bm Bp hMarginal hShift
      hMeasMinus hMeasPlus hBackward h true (hGenPlus h).1
      (hGenPlus h).2.1 ((hInt h 0 (1, 0)).2) ((hInt h 0 (0, 1)).2)
  -- Choose a contact only to index supports; its tilt is independent of that choice.
  let contact : SupportTilt g.val → Direction := fun h => Classical.choose h.property
  have hContact (h : SupportTilt g.val) : SupportsAt g.val (contact h) h.val :=
    Classical.choose_spec h.property
  let index : SupportTilt g.val → CoalescingTilt μ := fun h => P.tilt (contact h)
  have hIndexVal (h : SupportTilt g.val) : (index h).val = h.val :=
    (P.tilt_eq (contact h)).trans
      (support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1
        (contact h) h (hContact h)).symm
  have hAtTilt (h : SupportTilt g.val) : ∀ᵐ s ∂Q, ∀ x y : Lattice,
      Bm h x y s = P.minusTiltField (index h) x y (processEnvironment s) ∧
      Bp h x y s = P.plusTiltField (index h) x y (processEnvironment s) := by
    have hm := fixed_comparison_cocycle_eq_canonical hμ hmoment hShape P Q hMarginal hShift
      (Bm h) (hGenMinus h) (hCoalMinus h) (contact h) h (hContact h)
      ⟨(hMeans h).1, (hMeans h).2.2.1⟩
    have hp := fixed_comparison_cocycle_eq_canonical hμ hmoment hShape P Q hMarginal hShift
      (Bp h) (hGenPlus h) (hCoalPlus h) (contact h) h (hContact h)
      ⟨(hMeans h).2.1, (hMeans h).2.2.2⟩
    have hAgreement : ∀ᵐ s ∂Q, ∀ x y : Lattice,
        P.minusTiltField (index h) x y (processEnvironment s) =
          P.plusTiltField (index h) x y (processEnvironment s) :=
      hProjection.quasiMeasurePreserving.ae (P.canonical.1.1 (index h))
    filter_upwards [hm, hp, hAgreement] with s hm hp ha
    exact fun x y => ⟨hm x y, (hp x y).trans (ha x y)⟩
  -- Intersect the fixed-tilt equality events over a countable family approaching every tilt from
  -- both sides.
  have hRate := GeodesicGeometry.expected_rate_shape_of_shape_function
    μ hmoment g.val hShape
  obtain ⟨D, _hDense, hApprox⟩ :=
    exists_dense_ordered_support_family_of_absolute_moment μ hmoment hμ g.val hRate
  have hSample : ∀ᵐ s ∂Q, ∀ n : ℕ, ∀ x y : Lattice,
      Bm (D n) x y s = P.minusTiltField (index (D n)) x y (processEnvironment s) ∧
      Bp (D n) x y s = P.plusTiltField (index (D n)) x y (processEnvironment s) :=
    ae_all_iff.mpr (fun n => hAtTilt (D n))
  have hLimits : ∀ᵐ s ∂Q, ∀ (h : CoalescingTilt μ) (x y : Lattice),
      (∀ hs : ℕ → CoalescingTilt μ,
        (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => P.minusTiltField (hs n) x y (processEnvironment s))
          atTop (𝓝 (P.minusTiltField h x y (processEnvironment s))) ∧
        Tendsto (fun n => P.plusTiltField (hs n) x y (processEnvironment s))
          atTop (𝓝 (P.minusTiltField h x y (processEnvironment s)))) ∧
      (∀ hs : ℕ → CoalescingTilt μ,
        (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
        Tendsto (fun n => P.minusTiltField (hs n) x y (processEnvironment s))
          atTop (𝓝 (P.plusTiltField h x y (processEnvironment s))) ∧
        Tendsto (fun n => P.plusTiltField (hs n) x y (processEnvironment s))
          atTop (𝓝 (P.plusTiltField h x y (processEnvironment s)))) :=
    hProjection.quasiMeasurePreserving.ae P.canonical.1.2.2.2.2.2
  have hEvent : ∀ᵐ s ∂Q, s ∈ E :=
    (mem_ae_iff_prob_eq_one hEMeas).mpr hEProb
  have hProcessEvent : ∀ᵐ s ∂Q, processEnvironment s ∈ P.event :=
    hProjection.quasiMeasurePreserving.ae
      ((mem_ae_iff_prob_eq_one P.measurable_event).mpr P.full_event)
  filter_upwards [hSample, hLimits, hEvent, hProcessEvent] with s hSample hLimits hs hω
  intro ξ h hh x y
  -- The same countable family approaches every support from both sides in either tilt
  -- representation.
  obtain ⟨a, b, _haMono, _hbAnti, hSides, ha, hb, _haSecond, _hbSecond, _hSecondSides⟩ :=
    hApprox h
  have haSupport : Tendsto (fun n => D (a n)) atTop (𝓝 h) :=
    tendsto_subtype_rng.mpr ha
  have hbSupport : Tendsto (fun n => D (b n)) atTop (𝓝 h) :=
    tendsto_subtype_rng.mpr hb
  have haIndex : Tendsto (fun n => index (D (a n))) atTop (𝓝 (index h)) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hIndexVal] using ha
  have hbIndex : Tendsto (fun n => index (D (b n))) atTop (𝓝 (index h)) := by
    apply tendsto_subtype_rng.mpr
    simpa only [hIndexVal] using hb
  have hIndexEq : index h = P.tilt ξ := by
    apply Subtype.ext
    rw [hIndexVal, P.tilt_eq ξ,
      support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 ξ h hh]
  -- Uniqueness of sided limits extends equality to every signed lattice pair.
  have hLeftNative := (hBelow s hs h x y (fun n => D (a n))
    (fun n => (hSides n).1) haSupport).1
  have hLeftCanonical := ((hLimits (index h) x y).1
    (fun n => index (D (a n))) (by simpa only [hIndexVal] using fun n => (hSides n).1)
    haIndex).1
  have hRightNative := (hAbove s hs h x y (fun n => D (b n))
    (fun n => (hSides n).2) hbSupport).2
  have hRightCanonical := ((hLimits (index h) x y).2
    (fun n => index (D (b n))) (by simpa only [hIndexVal] using fun n => (hSides n).2)
    hbIndex).2
  have hMinusEq : Bm h x y s = P.minusTiltField (index h) x y (processEnvironment s) :=
    tendsto_nhds_unique hLeftNative (hLeftCanonical.congr'
      (Eventually.of_forall fun n => (hSample (a n) x y).1.symm))
  have hPlusEq : Bp h x y s = P.plusTiltField (index h) x y (processEnvironment s) :=
    tendsto_nhds_unique hRightNative (hRightCanonical.congr'
      (Eventually.of_forall fun n => (hSample (b n) x y).2.symm))
  rw [hIndexEq] at hMinusEq hPlusEq
  exact ⟨hMinusEq.trans (P.canonical_on_event _ hω ξ x y).1.symm,
    hPlusEq.trans (P.canonical_on_event _ hω ξ x y).2.symm⟩

end LPP.NoThreeGeodesics
