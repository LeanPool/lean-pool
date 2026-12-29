/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Translate
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
import Mathlib.Algebra.Order.Monoid.Prod
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedFamilyConsequences
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventMeasurability

/-!
# Translation of marked events

Translation commutes with ray Busemann limits and preserves the marked-witness condition.
Invariance of the environment law then gives the stationarity identity used in Proposition 6.3
of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem latticeLe_sub_translate_iff (x y z : Lattice) :
    x ≤ y - z ↔ x + z ≤ y :=
  le_sub_iff_add_le

private theorem natDisplacement_sub_translate (x y z : Lattice)
    (h : x ≤ y - z) :
    natDisplacement x (y - z) = natDisplacement (x + z) y := by
  have h' : x + z ≤ y := (latticeLe_sub_translate_iff x y z).mp h
  have hStep := add_cast_natDisplacement x (y - z) h
  have hTranslated :
      (x + z) + (((natDisplacement x (y - z)).1 : ℤ),
        ((natDisplacement x (y - z)).2 : ℤ)) = y := by
    calc
      _ = (x + (((natDisplacement x (y - z)).1 : ℤ),
          ((natDisplacement x (y - z)).2 : ℤ))) + z := by abel
      _ = (y - z) + z := congrArg (fun w : Lattice => w + z) hStep
      _ = y := sub_add_cancel y z
  exact natDisplacement_unique (x + z) y _ hTranslated h'

private theorem finiteTargetDifference_shift (ω : WeightEnvironment)
    (π : ℕ → Lattice) (z x y : Lattice) (n : ℕ) :
    finiteTargetDifference (shiftEnvironment z ω) (fun k => π k - z) x y n =
      finiteTargetDifference ω π (x + z) (y + z) n := by
  change (if x ≤ π n - z ∧ y ≤ π n - z then
      lastPassage (shiftEnvironment z ω) x
        (natDisplacement x (π n - z)) -
        lastPassage (shiftEnvironment z ω) y
          (natDisplacement y (π n - z)) else 0) =
    (if x + z ≤ π n ∧ y + z ≤ π n then
      lastPassage ω (x + z) (natDisplacement (x + z) (π n)) -
        lastPassage ω (y + z) (natDisplacement (y + z) (π n)) else 0)
  by_cases hReach : x ≤ π n - z ∧ y ≤ π n - z
  · have hReach' : x + z ≤ π n ∧ y + z ≤ π n := by
      exact ⟨(latticeLe_sub_translate_iff x (π n) z).mp hReach.1,
        (latticeLe_sub_translate_iff y (π n) z).mp hReach.2⟩
    simp only [hReach, hReach', true_and, ↓reduceIte]
    have hx := natDisplacement_sub_translate x (π n) z hReach.1
    have hy := natDisplacement_sub_translate y (π n) z hReach.2
    -- Translation identifies both passage times and their finite displacements.
    rw [hx, hy]
    change lastPassage (fun w : Lattice => ω (z + w)) x
        (natDisplacement (x + z) (π n)) -
      lastPassage (fun w : Lattice => ω (z + w)) y
        (natDisplacement (y + z) (π n)) = _
    rw [lastPassage_translate, lastPassage_translate,
      add_comm z x, add_comm z y]
  · have hReach' : ¬ (x + z ≤ π n ∧ y + z ≤ π n) := by
      intro h
      apply hReach
      exact ⟨(latticeLe_sub_translate_iff x (π n) z).mpr h.1,
        (latticeLe_sub_translate_iff y (π n) z).mpr h.2⟩
    simp only [hReach, hReach', ↓reduceIte]

/--
`eq:Api`: the defaulted finite-target limit commutes with translating both the environment and
its selected ray.
-/
theorem geodesicBusemannVersion_shift (ω : WeightEnvironment)
    (π : ℕ → Lattice) (z : Lattice) :
    geodesicBusemannVersion (shiftEnvironment z ω) (fun n => π n - z) =
      fun x y => geodesicBusemannVersion ω π (x + z) (y + z) := by
  funext x y
  unfold geodesicBusemannVersion
  have hFinite :
      finiteTargetDifference (shiftEnvironment z ω) (fun n => π n - z) x y =
        finiteTargetDifference ω π (x + z) (y + z) := by
    funext n
    exact finiteTargetDifference_shift ω π z x y n
  rw [hFinite]

private theorem normalizedRay_translate_cluster_iff (z : Lattice)
    (π : ℕ → Lattice) (η : ℝ × ℝ) :
    MapClusterPt η atTop (normalizedRay (fun n => z + π n)) ↔
      MapClusterPt η atTop (normalizedRay π) := by
  let offset : ℕ → ℝ × ℝ := fun n =>
    ((z.1 : ℝ) / (n : ℝ), (z.2 : ℝ) / (n : ℝ))
  have hTranslate (n : ℕ) :
      normalizedRay (fun k => z + π k) n = offset n + normalizedRay π n := by
    ext <;> simp [normalizedRay, offset, Int.cast_add, add_div]
  have hOffset : Tendsto offset atTop (𝓝 (0, 0)) := by
    have hFirst : Tendsto (fun n : ℕ => (z.1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (z.1 : ℝ)
    have hSecond : Tendsto (fun n : ℕ => (z.2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (z.2 : ℝ)
    simpa only [offset] using hFirst.prodMk_nhds hSecond
  constructor
  · intro hCluster
    -- A fixed lattice offset vanishes along every subsequence tending to infinity.
    obtain ⟨φ, hSeq, hφTop⟩ := MapClusterPt.exists_seq_tendsto hCluster
    have hOffsetSeq : Tendsto (fun k => offset (φ k)) atTop (𝓝 (0, 0)) :=
      hOffset.comp hφTop
    have hOriginalSeq : Tendsto (fun k => normalizedRay π (φ k)) atTop (𝓝 η) := by
      have hDifference := hSeq.sub hOffsetSeq
      change Tendsto
        (fun k => normalizedRay (fun n => z + π n) (φ k) - offset (φ k))
        atTop (𝓝 (η - (0, 0))) at hDifference
      have hFunctions :
          (fun k => normalizedRay (fun n => z + π n) (φ k) - offset (φ k)) =
            fun k => normalizedRay π (φ k) := by
        funext k
        rw [hTranslate]
        simp
      rw [hFunctions] at hDifference
      have hLimit : η - (0, 0) = η := by ext <;> simp
      rw [hLimit] at hDifference
      exact hDifference
    exact hOriginalSeq.mapClusterPt.of_comp hφTop
  · intro hCluster
    obtain ⟨φ, hSeq, hφTop⟩ := MapClusterPt.exists_seq_tendsto hCluster
    have hOffsetSeq : Tendsto (fun k => offset (φ k)) atTop (𝓝 (0, 0)) :=
      hOffset.comp hφTop
    have hTranslatedSeq :
        Tendsto (fun k => normalizedRay (fun n => z + π n) (φ k)) atTop (𝓝 η) := by
      have hSum := hOffsetSeq.add hSeq
      change Tendsto
        (fun k => offset (φ k) + normalizedRay π (φ k))
        atTop (𝓝 ((0, 0) + η)) at hSum
      have hFunctions :
          (fun k => offset (φ k) + normalizedRay π (φ k)) =
            fun k => normalizedRay (fun n => z + π n) (φ k) := by
        funext k
        rw [hTranslate]
      rw [hFunctions] at hSum
      have hLimit : (0, 0) + η = η := by ext <;> simp
      rw [hLimit] at hSum
      exact hSum
    exact hTranslatedSeq.mapClusterPt.of_comp hφTop

private theorem isFaceDirected_translate_iff (g : DifferentiableShape)
    (ξ : Direction) (z : Lattice) (π : ℕ → Lattice) :
    IsFaceDirected g ξ (fun n => z + π n) ↔ IsFaceDirected g ξ π := by
  change GeodesicGeometry.IsDirectedInto (fun n => z + π n)
      (Subtype.val '' 𝒰[g, ξ]) ↔
    GeodesicGeometry.IsDirectedInto π (Subtype.val '' 𝒰[g, ξ])
  simp only [GeodesicGeometry.IsDirectedInto]
  constructor
  · intro h η hη
    exact h η ((normalizedRay_translate_cluster_iff z π η).mpr hη)
  · intro h η hη
    exact h η ((normalizedRay_translate_cluster_iff z π η).mp hη)

private theorem isNontrivialRay_translate_iff (z : Lattice) (π : ℕ → Lattice) :
    IsNontrivialRay (fun n => z + π n) ↔ IsNontrivialRay π := by
  unfold IsNontrivialRay
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    constructor
    · refine ⟨n, ?_⟩
      have h' : z + π (n + 1) = z + (π n + e₁) := by
        simpa [add_assoc] using hn
      exact add_left_cancel h'
    · refine ⟨m, ?_⟩
      have h' : z + π (m + 1) = z + (π m + e₂) := by
        simpa [add_assoc] using hm
      exact add_left_cancel h'
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    constructor
    · refine ⟨n, ?_⟩
      simp [hn, add_assoc]
    · refine ⟨m, ?_⟩
      simp [hm, add_assoc]

private theorem discreteJacobian_shift
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (ω : WeightEnvironment)
    (hω : ω ∈ P.event) (ξ : Direction) (π : ℕ → Lattice) (z : Lattice) :
    J[B⁻[P,ξ] (shiftEnvironment z ω),
      geodesicBusemannVersion (shiftEnvironment z ω) (fun n => π n - z),
      B⁺[P, ξ] (shiftEnvironment z ω)] (0 : Lattice) =
    J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z := by
  -- Covariance identifies both Busemann edge increments at the translated plaquette.
  have hMinus :
      P.minus ξ (shiftEnvironment z ω) ((0 : Lattice) - e₁) 0 =
        P.minus ξ ω (z - e₁) z := by
    simpa [sub_eq_add_neg, add_assoc, add_comm] using
      (P.covariance_on_event ω hω ξ ((0 : Lattice) - e₁) 0 z).1.symm
  have hAminus :
      geodesicBusemannVersion (shiftEnvironment z ω) (fun n => π n - z)
          ((0 : Lattice) - e₁) 0 =
        geodesicBusemannVersion ω π (z - e₁) z := by
    simpa [sub_eq_add_neg, add_assoc, add_comm] using
      congrFun (congrFun (geodesicBusemannVersion_shift ω π z)
        ((0 : Lattice) - e₁)) (0 : Lattice)
  have hPlus :
      P.plus ξ (shiftEnvironment z ω) ((0 : Lattice) - e₂) 0 =
        P.plus ξ ω (z - e₂) z := by
    simpa [sub_eq_add_neg, add_assoc, add_comm] using
      (P.covariance_on_event ω hω ξ ((0 : Lattice) - e₂) 0 z).2.symm
  have hAplus :
      geodesicBusemannVersion (shiftEnvironment z ω) (fun n => π n - z)
          ((0 : Lattice) - e₂) 0 =
        geodesicBusemannVersion ω π (z - e₂) z := by
    simpa [sub_eq_add_neg, add_assoc, add_comm] using
      congrFun (congrFun (geodesicBusemannVersion_shift ω π z)
        ((0 : Lattice) - e₂)) (0 : Lattice)
  simp only [discreteJacobian, busemannMinus, busemannPlus]
  rw [hMinus, hAminus, hPlus, hAplus]

private theorem markedEvent_shift_iff
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (z : Lattice) (ω : WeightEnvironment) :
    ω ∈ markedEvent P D ζ₁ ζ₂ δ z ↔
      shiftEnvironment z ω ∈ markedEvent P D ζ₁ ζ₂ δ 0 := by
  classical
  change (ω ∈ signEqualityEvent P D ∧
      ∃ π ∈ selectedGeodesicFamily ω,
        IsNontrivialRay π ∧ ∃ ξ : Direction,
          IsFaceDirected g ξ π ∧
          TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ξ) ∧
          TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ₂) ∧
          (δ : ℝ) < J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π,
            B⁺[P, ξ] ω] z) ↔
    (shiftEnvironment z ω ∈ signEqualityEvent P D ∧
      ∃ π ∈ selectedGeodesicFamily (shiftEnvironment z ω),
        IsNontrivialRay π ∧ ∃ ξ : Direction,
          IsFaceDirected g ξ π ∧
          TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ξ) ∧
          TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ₂) ∧
          (δ : ℝ) < J[B⁻[P,ξ] (shiftEnvironment z ω),
            geodesicBusemannVersion (shiftEnvironment z ω) π,
            B⁺[P, ξ] (shiftEnvironment z ω)] 0)
  constructor
  · rintro ⟨hSign, π, hFamily, hNontrivial, ξ, hFace, hLeftTilt, hRightTilt,
      hJacobian⟩
    -- Translate the selected ray and retain its limiting face and witness value.
    let τ : ℕ → Lattice := fun n => π n - z
    have hTranslate : (fun n => z + τ n) = π := by
      funext n
      simp [τ]
    have hFamilyTranslated : (fun n => z + τ n) ∈ selectedGeodesicFamily ω := by
      simpa only [hTranslate] using hFamily
    have hFamilyShifted : τ ∈ selectedGeodesicFamily (shiftEnvironment z ω) :=
      (selectedGeodesicFamily_shift_iff ω z τ).mpr hFamilyTranslated
    have hNontrivialTranslated : IsNontrivialRay (fun n => z + τ n) := by
      simpa only [hTranslate] using hNontrivial
    have hNontrivialShifted := (isNontrivialRay_translate_iff z τ).mp
      hNontrivialTranslated
    have hFaceTranslated : IsFaceDirected g ξ (fun n => z + τ n) := by
      simpa only [hTranslate] using hFace
    have hFaceShifted := (isFaceDirected_translate_iff g ξ z τ).mp
      hFaceTranslated
    have hJacobianShifted :
        J[B⁻[P,ξ] (shiftEnvironment z ω),
          geodesicBusemannVersion (shiftEnvironment z ω) τ,
          B⁺[P, ξ] (shiftEnvironment z ω)] 0 =
        J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z := by
      exact discreteJacobian_shift P ω hSign.1 ξ π z
    have hJacobian' : (δ : ℝ) <
        J[B⁻[P,ξ] (shiftEnvironment z ω), geodesicBusemannVersion
          (shiftEnvironment z ω) τ, B⁺[P, ξ] (shiftEnvironment z ω)] 0 := by
      rw [hJacobianShifted]
      exact hJacobian
    refine ⟨(sign_equality_event_shift_iff P D z ω).mpr hSign, τ,
      hFamilyShifted, hNontrivialShifted, ξ, hFaceShifted, hLeftTilt,
      hRightTilt, ?_⟩
    simpa only [τ] using hJacobian'
  · rintro ⟨hSign, τ, hFamily, hNontrivial, ξ, hFace, hLeftTilt, hRightTilt,
      hJacobian⟩
    -- The inverse translation carries the witness back to the original event.
    let π : ℕ → Lattice := fun n => z + τ n
    have hFamilyOriginal := (selectedGeodesicFamily_shift_iff ω z τ).mp hFamily
    have hNontrivialOriginal := (isNontrivialRay_translate_iff z τ).mpr hNontrivial
    have hFaceOriginal := (isFaceDirected_translate_iff g ξ z τ).mpr hFace
    have hProcessShifted : shiftEnvironment z ω ∈ P.event := hSign.1
    have hProcessOriginal : ω ∈ P.event :=
      (P.invariant_event z ω).mp hProcessShifted
    have hJacobianShifted :
        J[B⁻[P,ξ] (shiftEnvironment z ω),
          geodesicBusemannVersion (shiftEnvironment z ω) (fun n => π n - z),
          B⁺[P, ξ] (shiftEnvironment z ω)] 0 =
        J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z := by
      exact discreteJacobian_shift P ω hProcessOriginal ξ π z
    have hJacobianOriginal :
        (δ : ℝ) < J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π,
          B⁺[P, ξ] ω] z := by
      rw [← hJacobianShifted]
      have hRay : (fun n => π n - z) = τ := by
        funext n
        dsimp [π]
        simp [sub_eq_add_neg, add_assoc]
      simpa only [hRay] using hJacobian
    refine ⟨(sign_equality_event_shift_iff P D z ω).mp hSign,
      π, hFamilyOriginal, hNontrivialOriginal, ξ, hFaceOriginal,
      hLeftTilt, hRightTilt, hJacobianOriginal⟩

/--
`eq:mark-stat`: marked events translate pointwise, and their probabilities are the same at every
lattice site.
-/
theorem Proof.marked_event_stationarity
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    {hμ : NotAPointMass μ} {hmoment : HasAbsoluteMomentAbove μ 2}
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (hShape : IsShapeFunction μ g.val)
    (D : Set Direction) (hDcount : D.Countable)
    (ζ₁ ζ₂ : Direction) (δ : ℚ) (z : Lattice) :
    (∀ ω : WeightEnvironment,
      ω ∈ markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z ↔
        shiftEnvironment z ω ∈
          markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ (0, 0)) ∧
    weightLaw μ
        (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ z) =
      weightLaw μ
        (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ (0, 0)) := by
  classical
  let P := Q.toDirectionIndexedBusemannProcess
  constructor
  · intro ω
    exact markedEvent_shift_iff P D ζ₁ ζ₂ δ z ω
  · -- The countable-prefix representation makes the marked event measurable.
    have _hMeasurable : MeasurableSet (markedEvent P D ζ₁ ζ₂ δ (0 : Lattice)) :=
      (Proof.measurable_marked_events Q hShape D hDcount ζ₁ ζ₂ δ 0).2.2
    have hOrigin : (0 : Lattice) = (0, 0) := rfl
    have hEventEq : markedEvent P D ζ₁ ζ₂ δ z =
        shiftEnvironment z ⁻¹' markedEvent P D ζ₁ ζ₂ δ 0 := by
      ext ω
      exact markedEvent_shift_iff P D ζ₁ ζ₂ δ z ω
    rw [hEventEq]
    -- Apply invariance of the iid environment law under the same translation.
    simpa only [weightLaw, P, shiftEnvironment, hOrigin] using
      (measurePreserving_environmentTranslationEquiv μ z).measure_preimage_equiv
        (markedEvent Q.toDirectionIndexedBusemannProcess D ζ₁ ζ₂ δ 0)

end LPP.NoThreeGeodesics
