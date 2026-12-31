/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessInputs
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventNull
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JacobianNonnegativity
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.EastFirstExtensionSelector
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ErgodicEvents
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceIntervalSeparation
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedBoxWitnesses
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.MarkedEventMeasurability
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences

/-!
# Vanishing Jacobians along selected geodesics

Countably many null marked events are removed on one event of probability one. Dense directions
bracket every gradient face and force the Jacobian to vanish, as in Proposition 6.3 of
*Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory LPPDifferentiability LPPStatements LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

private theorem exists_dense_direction_sequence
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    ∃ seq : ℕ → Direction, D = Set.range seq ∧ DenseRange seq := by
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨seq, hseq⟩ := hDcount.exists_eq_range hDdense.nonempty
  refine ⟨seq, hseq, ?_⟩
  change Dense (Set.range seq)
  rw [← hseq]
  exact hDdense

private theorem exists_dense_direction_below
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D)
    (ξ : Direction) :
    ∃ ζ ∈ D, (ζ.val.1 : ℝ) < (ξ.val.1 : ℝ) := by
  obtain ⟨seq, hseq, hseqDense⟩ := exists_dense_direction_sequence D hDcount hDdense
  obtain ⟨i, hleft, _⟩ :=
    LPP.GeodesicGeometry.exists_dense_directions_from_left seq hseqDense ξ
  refine ⟨seq (i 0), ?_, hleft 0⟩
  rw [hseq]
  exact Set.mem_range_self _

private theorem exists_dense_direction_above
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D)
    (ξ : Direction) :
    ∃ ζ ∈ D, (ξ.val.1 : ℝ) < (ζ.val.1 : ℝ) := by
  obtain ⟨seq, hseq, hseqDense⟩ := exists_dense_direction_sequence D hDcount hDdense
  obtain ⟨i, hright, _⟩ :=
    LPP.GeodesicGeometry.exists_dense_directions_from_right seq hseqDense ξ
  refine ⟨seq (i 0), ?_, hright 0⟩
  rw [hseq]
  exact Set.mem_range_self _

/--
For the given process, origin nullity removes every positive rational Jacobian charge on one
full event (Proposition 6.3, `eq:nocharge`).
-/
theorem exists_no_jacobian_charge_event_for_process
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (Q : GeodesicBusemannProcess μ g hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos))
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent Q.toDirectionIndexedBusemannProcess D ∧
      E ⊆ geodesicBusemannEvent μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ∧
      ∀ ω ∈ E, ∀ π ∈ selectedGeodesicFamily ω,
        IsNontrivialRay π →
        ∀ ξ : Direction, IsFaceDirected g ξ π →
          ∀ z : Lattice,
            J[Q.minus ξ ω,geodesicBusemannVersion ω π,Q.plus ξ ω] z = 0 := by
  classical
  let QP := Q.toDirectionIndexedBusemannProcess
  -- First reduce Proposition 6.3 to nullity at the origin, before invoking the count.
  suffices hOriginNull : ∀ (ζ₁ ζ₂ : Direction), ζ₁ ∈ D → ζ₂ ∈ D →
      TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂) →
      ∀ δ : ℚ, 0 < δ → weightLaw μ (markedEvent QP D ζ₁ ζ₂ δ (0, 0)) = 0 by
    let DDirection := {ζ : Direction // ζ ∈ D}
    let Bracket :=
      {p : DDirection × DDirection //
        TiltStrictlyBefore (directionTilt g p.1.val) (directionTilt g p.2.val)}
    let PositiveRational := {δ : ℚ // 0 < δ}
    let bad : Set WeightEnvironment :=
      ⋃ p : Bracket, ⋃ δ : PositiveRational, ⋃ z : Lattice,
        markedEvent QP D p.val.1.val p.val.2.val δ.val z
    let E : Set WeightEnvironment :=
      signEqualityEvent QP D ∩ badᶜ
    have : Countable DDirection := hDcount.to_subtype
    have : Countable Bracket := inferInstance
    have : Countable PositiveRational := inferInstance
    -- Marked events are measurable; countability makes their simultaneous removal measurable.
    have hBadMeasurable : MeasurableSet bad := by
      dsimp only [bad]
      exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun δ =>
        MeasurableSet.iUnion fun z =>
          (Proof.measurable_marked_events Q hShape D hDcount
            p.val.1.val p.val.2.val δ.val z).2.2
    have hNoBad : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∉ bad := by
      change ∀ᵐ ω : WeightEnvironment ∂weightLaw μ,
        ω ∉ ⋃ p : Bracket, ⋃ δ : PositiveRational, ⋃ z : Lattice,
          markedEvent QP D p.val.1.val p.val.2.val δ.val z
      simp only [Set.mem_iUnion, not_exists]
      apply ae_all_iff.mpr
      intro p
      apply ae_all_iff.mpr
      intro δ
      apply ae_all_iff.mpr
      intro z
      -- `eq:mark-stat` transfers the assumed origin nullity to this same site.
      have hNull : weightLaw μ
          (markedEvent QP D p.val.1.val p.val.2.val δ.val z) = 0 := by
        rw [(Proof.marked_event_stationarity Q hShape D hDcount
          p.val.1.val p.val.2.val δ.val z).2]
        exact hOriginNull p.val.1.val p.val.2.val p.val.1.property p.val.2.property p.property δ.val
            δ.property
      rw [ae_iff]
      have hDoubleCompl :
          {ω : WeightEnvironment |
            ¬ω ∉ markedEvent QP D p.val.1.val p.val.2.val δ.val z} =
            markedEvent QP D p.val.1.val p.val.2.val δ.val z := by
        ext ω
        simp
      rw [hDoubleCompl]
      exact hNull
    have hQEvents := Proof.ergodic_events μ hμ hneg hpos g hShape QP D hDcount hDdense
    have hQae : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ signEqualityEvent QP D :=
      (mem_ae_iff_prob_eq_one hQEvents.1).2 hQEvents.2.1
    have hEmeasurable : MeasurableSet E := by
      exact hQEvents.1.inter hBadMeasurable.compl
    have hEae : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ E := by
      filter_upwards [hQae, hNoBad] with ω hQω hBadω
      exact ⟨hQω, hBadω⟩
    have hEfull : weightLaw μ E = 1 :=
      (mem_ae_iff_prob_eq_one hEmeasurable).1 hEae
    -- Face interval endpoints let the dense set bracket every directed face.
    obtain ⟨faceLeft, faceRight, hFaces, _hSameOrDisjoint, hSeparation⟩ :=
      Proof.gFace_interval_and_separation μ hμ hneg hpos g hShape
    have hSeparatedLeft {ζ ξ : Direction}
        (hζ : (ζ.val.1 : ℝ) < ((faceLeft ξ).val.1 : ℝ)) :
        ((faceRight ζ).val.1 : ℝ) < ((faceLeft ξ).val.1 : ℝ) := by
      have hζ' : ζ.val.1 < (faceLeft ξ).val.1 := by exact_mod_cast hζ
      exact_mod_cast (exterior_face_separation g faceLeft faceRight
        (fun η => (hFaces η).2.1) (fun η => (hFaces η).2.2) ξ ζ).1 hζ'
    have hSeparatedRight {ξ ζ : Direction}
        (hζ : ((faceRight ξ).val.1 : ℝ) < (ζ.val.1 : ℝ)) :
        ((faceRight ξ).val.1 : ℝ) < ((faceLeft ζ).val.1 : ℝ) := by
      have hζ' : (faceRight ξ).val.1 < ζ.val.1 := by exact_mod_cast hζ
      exact_mod_cast (exterior_face_separation g faceLeft faceRight
        (fun η => (hFaces η).2.1) (fun η => (hFaces η).2.2) ξ ζ).2 hζ'
    refine ⟨E, hEmeasurable, hEfull, ?_, ?_, ?_⟩
    · intro ω hω
      exact hω.1
    · intro ω hω
      exact Q.busemann_event_subset hω.1.1
    · intro ω hω π hπ hNontrivial ξ hdir z
      rcases hπ with ⟨u, d, σ, hExtendable, rfl⟩
      let selected : ExtendableEnvironment σ := ⟨ω, hExtendable⟩
      have hGeodesic : eastFirstExtension σ selected ∈ 𝒢[ω,u] :=
        (Proof.eastFirstExtension_spec σ).2.2.1 selected |>.1
      have hωQ : ω ∈ Q.event := hω.1.1
      have hSandwich := Q.sandwich_on_event ω hωQ ξ u _ hGeodesic hdir
      obtain ⟨ζ₁, hζ₁D, hζ₁coord⟩ :=
        exists_dense_direction_below D hDcount hDdense (faceLeft ξ)
      obtain ⟨ζ₂, hζ₂D, hζ₂coord⟩ :=
        exists_dense_direction_above D hDcount hDdense (faceRight ξ)
      have hζ₁left := hSeparatedLeft hζ₁coord
      have hleftTilt :
          TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ξ) :=
        by simpa only [TiltStrictlyBefore, and_assoc] using (hSeparation ζ₁ ξ).2 hζ₁left
      have hζ₂right := hSeparatedRight hζ₂coord
      have hrightTilt :
          TiltStrictlyBefore (directionTilt g ξ) (directionTilt g ζ₂) :=
        by simpa only [TiltStrictlyBefore, and_assoc] using (hSeparation ξ ζ₂).2 hζ₂right
      have hJacobianNonnegative :=
        discreteJacobian_nonneg_of_southeast_order _ _ _ hSandwich.1 hSandwich.2 z
      by_contra hJacobianNe
      have hJacobianPositive :
          0 < J[B⁻[QP,ξ] ω,
            geodesicBusemannVersion ω (eastFirstExtension σ selected),
            B⁺[QP, ξ] ω] z :=
        lt_of_le_of_ne hJacobianNonnegative (Ne.symm hJacobianNe)
      obtain ⟨δ, hδ, hδJacobian⟩ := exists_rat_btwn hJacobianPositive
      have hOuterTilt : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂) := by
        rcases hleftTilt with ⟨hAleft, hBleft, hleftNe⟩
        rcases hrightTilt with ⟨hAright, hBright, _hrightNe⟩
        have hNe : directionTilt g ζ₁ ≠ directionTilt g ζ₂ := by
          intro heq
          apply hleftNe
          apply Prod.ext
          · apply le_antisymm hAleft
            exact hAright.trans (le_of_eq (congrArg Prod.fst heq).symm)
          · apply le_antisymm
            · exact (le_of_eq (congrArg Prod.snd heq)).trans hBright
            · exact hBleft
        exact ⟨le_trans hAleft hAright, le_trans hBright hBleft, hNe⟩
      let p : Bracket := ⟨⟨⟨ζ₁, hζ₁D⟩, ⟨ζ₂, hζ₂D⟩⟩, hOuterTilt⟩
      have hδRat : (0 : ℚ) < δ := by exact_mod_cast hδ
      let δpos : PositiveRational := ⟨δ, hδRat⟩
      have hMarked :
          ω ∈ markedEvent QP D ζ₁ ζ₂ δ z := by
        refine ⟨hω.1, eastFirstExtension σ selected, ?_, hNontrivial,
          ξ, hdir, hleftTilt, hrightTilt, hδJacobian⟩
        exact ⟨u, d, σ, hExtendable, rfl⟩
      have hBad : ω ∈ bad := by
        exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨δpos,
          Set.mem_iUnion.2 ⟨z, hMarked⟩⟩⟩
      exact hω.2 hBad
  -- `eq:count`, `eq:expect` and `eq:chain-eta` supply the required origin nullity.
  intro ζ₁ ζ₂ hζ₁ hζ₂ horder δ hδ
  exact marked_event_probability_zero Q hneg hpos hShape D hDcount hDdense
    ζ₁ ζ₂ hζ₁ hζ₂ horder δ hδ (0, 0)

/--
Proposition 6.3: for any direction-indexed process, the Jacobian vanishes on one event of
probability one. Restricting the event preserves both branch fields everywhere.
-/
theorem exists_no_jacobian_charge_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g)
    (D : Set Direction) (hDcount : D.Countable) (hDdense : Dense D) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ signEqualityEvent P D ∧
      E ⊆ geodesicBusemannEvent μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ∧
      ∀ ω ∈ E, ∀ π ∈ selectedGeodesicFamily ω,
        IsNontrivialRay π →
        ∀ ξ : Direction, IsFaceDirected g ξ π →
          ∀ z : Lattice,
            J[B⁻[P,ξ] ω, geodesicBusemannVersion ω π, B⁺[P, ξ] ω] z = 0 := by
  obtain ⟨Q, hMinus, hPlus, hSubset⟩ :=
    Proof.exists_geodesic_busemann_process μ hμ hneg hpos g hShape P
  obtain ⟨E, hMeasurable, hFull, hSign, hApi, hZero⟩ :=
    exists_no_jacobian_charge_event_for_process μ hμ hneg hpos g hShape Q D hDcount hDdense
  refine ⟨E, hMeasurable, hFull, ?_, hApi, ?_⟩
  · intro ω hω
    have hAgreement := hSign hω
    refine ⟨hSubset hAgreement.1, ?_⟩
    intro ξ hξ
    have hBranches := hAgreement.2 ξ hξ
    change Q.minus ξ ω = Q.plus ξ ω at hBranches
    simpa only [hMinus, hPlus] using hBranches
  · intro ω hω π hπ hNontrivial ξ hdir z
    have hJacobian := hZero ω hω π hπ hNontrivial ξ hdir z
    change J[Q.minus ξ ω,geodesicBusemannVersion ω π,Q.plus ξ ω] z = 0 at hJacobian
    simpa only [hMinus, hPlus] using hJacobian

end LPP.NoThreeGeodesics
