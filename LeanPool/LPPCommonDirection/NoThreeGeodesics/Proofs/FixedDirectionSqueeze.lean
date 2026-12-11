/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceDirectedTargets
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CalibrationAndFaces
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Frozen.Definitions.FiniteTargetDifference
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Process.CoupledProcessSqueeze
import LeanPool.LPPCommonDirection.Busemann.Geometry.DenseDifferentiabilityTilts
import LeanPool.LPPCommonDirection.Busemann.Process.AdditiveLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ShapeSupport
import Mathlib.Tactic

/-!
# Passage limits from the coupled squeeze

Differentiability identifies the two extreme support faces with the same gradient face. The
coupled squeeze then gives passage-difference limits for every sequence directed into that face,
on one measurable event. This supports Theorem 3.4 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology

namespace LPP.NoThreeGeodesics

private theorem support_tilts_agree_on_gradient_face
    (μ : Measure ℝ) (g : DifferentiableShape)
    (hShape : IsShapeFunction μ g.1) {η ξ : Direction}
    (hη : η ∈ gFace g ξ) (a b : SupportTilt g.1)
    (ha : SupportsAt g.1 η a.1) (hb : SupportsAt g.1 ξ b.1) : a = b := by
  apply Subtype.ext
  calc
    a.1 = directionTilt g η :=
      support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 η a ha
    _ = directionTilt g ξ := by
      change shapeGradient g η = shapeGradient g ξ at hη
      simp only [directionTilt, hη]
    _ = b.1 :=
      (support_tilt_eq_directionTilt g hShape.2.2.1 hShape.2.1 ξ b hb).symm

/-- The coupled squeeze gives the Busemann limit along every face-directed sequence on one
measurable event. Differentiability identifies the two support faces with the gradient face,
and additivity extends edge limits to all pairs of lattice sites (Theorem 3.4, `eq:buslim`). -/
theorem fixed_direction_limits_of_coupled_squeeze
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hAbsoluteMoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.1)
    (Q : Measure ProcessSample) [IsProbabilityMeasure Q]
    (Bminus Bplus : SupportTilt g.1 → Lattice → Lattice → ProcessSample → ℝ)
    (hL hR : Direction → SupportTilt g.1)
    (leftEndpoint rightEndpoint : Direction → Direction)
    (hExtreme : ∀ ξ : Direction,
      SupportsAt g.1 ξ (hL ξ).1 ∧ SupportsAt g.1 ξ (hR ξ).1 ∧
        ∀ h : SupportTilt g.1, SupportsAt g.1 ξ h.1 →
          (hL ξ).1.1 ≤ h.1.1 ∧ h.1.1 ≤ (hR ξ).1.1)
    (hInterval : ∀ ξ η : Direction,
      η ∈ supportFacesUnion g.1 (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).1.1 ≤ η.1.1 ∧ η.1.1 ≤ (rightEndpoint ξ).1.1)
    (C : Set ProcessSample)
    (hAddPlus : ∀ s ∈ C, ∀ h : SupportTilt g.1, ∀ x y z : Lattice,
      Bplus h x y s + Bplus h y z s = Bplus h x z s)
    (hBranchEq : ∀ h : SupportTilt g.1,
      ∃ E : Set ProcessSample, MeasurableSet E ∧ E ⊆ C ∧ Q E = 1 ∧
        ∀ s ∈ E, ∀ x y : Lattice, Bminus h x y s = Bplus h x y s)
    (hSqueeze : ∀ ξ : Direction,
      ∃ E : Set ProcessSample, MeasurableSet E ∧ E ⊆ C ∧ Q E = 1 ∧
        ∀ s ∈ E, ∀ x : Lattice, ∀ i : Fin 2,
          ∀ v : ℕ → ℕ × ℕ,
            approachesFaceInterval v (leftEndpoint ξ) (rightEndpoint ξ) →
            ∃ (N : ℕ)
              (hreach : ∀ n : ℕ, N ≤ n →
                x ≤ latticeEndpoint (v n) ∧
                  x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
              (if i = 0 then
                (Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                  (x + finiteEdgeStep i) s : EReal)
               else
                (Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s : EReal)) ≤
                liminf (fun n : {k : ℕ // N ≤ k} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                  atTop ∧
              limsup (fun n : {k : ℕ // N ≤ k} =>
                (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                atTop ≤
                (if i = 0 then
                  (Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                    (x + finiteEdgeStep i) s : EReal)
                 else
                  (Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s : EReal)) ∧
              ((if i = 0 then
                  Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s
                else
                  Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                    (x + finiteEdgeStep i) s) =
                (if i = 0 then
                  Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                    (x + finiteEdgeStep i) s
                else
                  Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s) →
                Tendsto (passageDifferenceOnTail (processEnvironment s) x i v N hreach)
                  atTop
                  (𝓝 (if i = 0 then
                    Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                      (x + finiteEdgeStep i) s
                  else
                    Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                      (x + finiteEdgeStep i) s))))
    (ξ : Direction) :
    ∃ E : Set ProcessSample, MeasurableSet E ∧ E ⊆ C ∧ Q E = 1 ∧
      ∀ s ∈ E, ∀ v : ℕ → Lattice,
        IsFaceDirectedSequence g ξ v → ∀ x y : Lattice,
          Tendsto (fun n => finiteTargetDifference (processEnvironment s) v x y n)
            atTop (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) x y s)) := by
  -- Differentiability turns each extreme support contact face into the same gradient face.
  have hUnionEq (η : Direction) :
      supportFacesUnion g.1 (hL η) (hR η) = gFace g η := by
    have hLeft := Proof.gFace_eq_supportFace μ g hShape η (hL η) (hExtreme η).1
    have hRight := Proof.gFace_eq_supportFace μ g hShape η (hR η) (hExtreme η).2.1
    ext ζ
    simp only [supportFacesUnion, Set.mem_union]
    rw [← hLeft, ← hRight]
    simp
  have hCoupledInterval (η ξ' : Direction) :
      η ∈ gFace g ξ' ↔
        (leftEndpoint ξ').1.1 ≤ η.1.1 ∧ η.1.1 ≤ (rightEndpoint ξ').1.1 := by
    rw [← hUnionEq ξ']
    exact hInterval ξ' η
  have hFaceNonempty (ξ' : Direction) : ξ' ∈ gFace g ξ' := by
    change shapeGradient g ξ' = shapeGradient g ξ'
    rfl
  have hCoupledBounds (ξ' : Direction) :
      (leftEndpoint ξ').1.1 ≤ ξ'.1.1 ∧
        ξ'.1.1 ≤ (rightEndpoint ξ').1.1 := by
    have hξSupport : ξ' ∈ supportFacesUnion g.1 (hL ξ') (hR ξ') := by
      apply Or.inl
      change SupportsAt g.1 ξ' (hL ξ').1
      exact (hExtreme ξ').1
    exact (hInterval ξ' ξ').mp hξSupport
  have hEndpointFace (ξ' : Direction) :
      leftEndpoint ξ' ∈ gFace g ξ' ∧ rightEndpoint ξ' ∈ gFace g ξ' := by
    constructor
    · apply (hCoupledInterval (leftEndpoint ξ') ξ').2
      exact ⟨le_rfl, (hCoupledBounds ξ').1.trans (hCoupledBounds ξ').2⟩
    · apply (hCoupledInterval (rightEndpoint ξ') ξ').2
      exact ⟨(hCoupledBounds ξ').1.trans (hCoupledBounds ξ').2, le_rfl⟩
  have hSameFace (η : Direction) (hη : η ∈ gFace g ξ) :
      gFace g η = gFace g ξ := by
    ext ζ
    change shapeGradient g ζ = shapeGradient g η ↔
      shapeGradient g ζ = shapeGradient g ξ
    rw [show shapeGradient g η = shapeGradient g ξ from hη]
  have hNestedLeftFace : leftEndpoint (leftEndpoint ξ) ∈ gFace g ξ := by
    have h := (hEndpointFace (leftEndpoint ξ)).1
    rw [hSameFace (leftEndpoint ξ) (hEndpointFace ξ).1] at h
    exact h
  have hNestedRightFace : rightEndpoint (rightEndpoint ξ) ∈ gFace g ξ := by
    have h := (hEndpointFace (rightEndpoint ξ)).2
    rw [hSameFace (rightEndpoint ξ) (hEndpointFace ξ).2] at h
    exact h
  have hNestedL := support_tilts_agree_on_gradient_face μ g hShape hNestedLeftFace
    (hL (leftEndpoint (leftEndpoint ξ))) (hL ξ) (hExtreme _).1 (hExtreme ξ).1
  have hNestedR := support_tilts_agree_on_gradient_face μ g hShape hNestedRightFace
    (hR (rightEndpoint (rightEndpoint ξ))) (hL ξ) (hExtreme _).2.1 (hExtreme ξ).1
  -- Choose the squeeze event and the fixed-tilt equality event together.
  obtain ⟨E₀, hE₀meas, hE₀sub, hE₀prob, hSqueezeOnE₀⟩ := hSqueeze ξ
  obtain ⟨E₁, hE₁meas, _, hE₁prob, hBranchEqOnE₁⟩ := hBranchEq (hL ξ)
  let E : Set ProcessSample := E₀ ∩ E₁
  have hEmeas : MeasurableSet E := hE₀meas.inter hE₁meas
  have hEprob : Q E = 1 := by
    change Q (E₀ ∩ E₁) = 1
    calc
      Q (E₀ ∩ E₁) = Q (E₁ ∩ E₀) := by rw [Set.inter_comm]
      _ = Q E₀ :=
        Measure.measure_inter_eq_of_ae
          ((mem_ae_iff_prob_eq_one hE₁meas).mpr hE₁prob)
      _ = 1 := hE₀prob
  refine ⟨E, hEmeas, ?_, hEprob, ?_⟩
  · intro s hs
    exact hE₀sub hs.1
  · intro s hs v hv x y
    -- Natural displacements preserve the target indices and approach the same face.
    obtain ⟨targetLeft, targetRight, hTargetFace, hApproach, hTargetAgree⟩ :=
      faceDirectedSequence_approachesFaceInterval
        μ hμ hAbsoluteMoment g hShape ξ v hv
    have hTargetEndpoints := interval_bounds_eq_of_same_set (gFace g ξ)
      targetLeft targetRight (leftEndpoint ξ) (rightEndpoint ξ)
      hTargetFace (hCoupledInterval · ξ) ⟨ξ, hFaceNonempty ξ⟩
    have hApproachCoupled :
        approachesFaceInterval (fun n =>
          ((v n).1.toNat, (v n).2.toNat)) (leftEndpoint ξ) (rightEndpoint ξ) := by
      rcases hApproach with ⟨hLevel, hLiminf, hLimsup⟩
      refine ⟨hLevel, ?_, ?_⟩
      · rw [← congrArg (fun t : ℝ≥0 => (t : ℝ)) hTargetEndpoints.1]
        exact hLiminf
      · rw [← congrArg (fun t : ℝ≥0 => (t : ℝ)) hTargetEndpoints.2]
        exact hLimsup
    let targets : ℕ → ℕ × ℕ := fun n => ((v n).1.toNat, (v n).2.toNat)
    have hTargetEq : ∀ᶠ n : ℕ in atTop, latticeEndpoint (targets n) = v n := by
      filter_upwards [hTargetAgree] with n hn
      exact Prod.ext hn.1 hn.2
    let seqField : ℕ → Lattice → Lattice → ℝ := fun n a b =>
      lastPassage (processEnvironment s) a (natDisplacement a (v n)) -
        lastPassage (processEnvironment s) b (natDisplacement b (v n))
    have hSeqAdd (n : ℕ) : isAdditive (seqField n) := by
      intro a b c
      dsimp [seqField]
      ring
    have hLimitFieldAdd : isAdditive (fun a b =>
        Bplus (hR (rightEndpoint (rightEndpoint ξ))) a b s) := by
      intro a b c
      exact hAddPlus s (hE₀sub hs.1) (hR (rightEndpoint (rightEndpoint ξ))) a b c
    have hEdgeLimit (z : Lattice) (i : Fin 2) :
        Tendsto (fun n => seqField n z (z + finiteEdgeStep i)) atTop
          (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
            (z + finiteEdgeStep i) s)) := by
      obtain ⟨N, hreach, _hLower, _hUpper, hLimit⟩ :=
        hSqueezeOnE₀ s hs.1 z i targets hApproachCoupled
      have hFieldEq (a b : Lattice) :
          Bplus (hR (rightEndpoint (rightEndpoint ξ))) a b s =
            Bminus (hL (leftEndpoint (leftEndpoint ξ))) a b s := by
        calc
          Bplus (hR (rightEndpoint (rightEndpoint ξ))) a b s =
              Bplus (hL ξ) a b s := by rw [hNestedR]
          _ = Bminus (hL ξ) a b s := (hBranchEqOnE₁ s hs.2 a b).symm
          _ = Bminus (hL (leftEndpoint (leftEndpoint ξ))) a b s := by
                rw [← hNestedL]
      have hBoundsEqual :
          (if i = 0 then
            Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
              (z + finiteEdgeStep i) s
           else
            Bminus (hL (leftEndpoint (leftEndpoint ξ))) z
              (z + finiteEdgeStep i) s) =
          (if i = 0 then
            Bminus (hL (leftEndpoint (leftEndpoint ξ))) z
              (z + finiteEdgeStep i) s
           else
            Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
              (z + finiteEdgeStep i) s) := by
        by_cases hi : i = 0
        · simpa [hi] using hFieldEq z (z + finiteEdgeStep i)
        · simpa [hi] using (hFieldEq z (z + finiteEdgeStep i)).symm
      have hTailLimit := hLimit hBoundsEqual
      have hTailLimitFixed : Tendsto
          (passageDifferenceOnTail (processEnvironment s) z i targets N hreach)
          atTop (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
            (z + finiteEdgeStep i) s)) := by
        by_cases hi : i = 0
        · simpa [hi] using hTailLimit
        · simpa [hi, hFieldEq z (z + finiteEdgeStep i)] using hTailLimit
      let natField : ℕ → Lattice → Lattice → ℝ := fun n a b =>
        lastPassage (processEnvironment s) a
            (natDisplacement a (latticeEndpoint (targets n))) -
          lastPassage (processEnvironment s) b
            (natDisplacement b (latticeEndpoint (targets n)))
      have hTailNat : Tendsto
          (fun n : {k : ℕ // N ≤ k} => natField n.1 z (z + finiteEdgeStep i))
          atTop (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
            (z + finiteEdgeStep i) s)) := by
        have hFunEq :
            (fun n : {k : ℕ // N ≤ k} => natField n.1 z
              (z + finiteEdgeStep i)) =
              passageDifferenceOnTail (processEnvironment s) z i targets N hreach := by
          funext n
          rfl
        rw [hFunEq]
        exact hTailLimitFixed
      have hFullNat : Tendsto
          (fun n => natField n z (z + finiteEdgeStep i)) atTop
          (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
            (z + finiteEdgeStep i) s)) :=
        (Filter.tendsto_comp_val_Ici_atTop (a := N)).mp hTailNat
      have hNatEq :
          (fun n => natField n z (z + finiteEdgeStep i)) =ᶠ[atTop]
            (fun n => seqField n z (z + finiteEdgeStep i)) := by
        filter_upwards [hTargetEq] with n hn
        simp [natField, seqField, hn]
      exact hFullNat.congr' hNatEq
    have hEdges : ∀ z i, Tendsto
        (fun n => seqField n z (z + finiteEdgeStep i)) atTop
        (𝓝 (Bplus (hR (rightEndpoint (rightEndpoint ξ))) z
          (z + finiteEdgeStep i) s)) := by
      intro z i
      exact hEdgeLimit z i
    have hPairLimit := LPP.Busemann.tendsto_additive_pair_of_edge_tendsto
      seqField (fun a b => Bplus (hR (rightEndpoint (rightEndpoint ξ))) a b s)
      hSeqAdd hLimitFieldAdd hEdges x y
    -- Every fixed pair is eventually below the same target sequence.
    obtain ⟨Nx, hNx⟩ := faceDirectedSequence_eventually_reaches
      μ hμ hAbsoluteMoment g hShape ξ v hv x
    obtain ⟨Ny, hNy⟩ := faceDirectedSequence_eventually_reaches
      μ hμ hAbsoluteMoment g hShape ξ v hv y
    have hReached : ∀ᶠ n : ℕ in atTop, x ≤ v n ∧ y ≤ v n := by
      exact eventually_atTop.2 ⟨max Nx Ny, fun n hn =>
        ⟨hNx n ((le_max_left Nx Ny).trans hn),
          hNy n ((le_max_right Nx Ny).trans hn)⟩⟩
    have hFiniteEq :
        (fun n => seqField n x y) =ᶠ[atTop]
          (fun n => finiteTargetDifference (processEnvironment s) v x y n) := by
      filter_upwards [hReached] with n hn
      simp [seqField, finiteTargetDifference, hn]
    exact hPairLimit.congr' hFiniteEq

end LPP.NoThreeGeodesics
