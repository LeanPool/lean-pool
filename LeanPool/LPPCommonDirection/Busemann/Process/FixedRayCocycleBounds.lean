/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.TailLimitBounds
public import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeGeometry
import LeanPool.LPPCommonDirection.Busemann.Geometry.StrictSupportFaceSeparation
import LeanPool.LPPCommonDirection.Busemann.Geometry.NativeSupportGaps
import LeanPool.LPPCommonDirection.LPP_Foundations.Analysis.AbsoluteMomentShape

/-!
# Cocycle bounds on fixed comparison rays

Extreme supporting tilts beyond a direction face bound passage differences along a rounded ray.
The horizontal and vertical inequalities give the two sides of Theorem 3.4 of
arXiv:1510.00860v2.
-/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- A maximal remote support strictly beyond the right face of a fixed ray
gives the right comparison ray's horizontal lower and vertical upper bounds.
All stochastic inputs are the original cocycle and recovery clauses. -/
theorem ae_fixed_right_ray_bounds_of_remote_extreme_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (B : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (hB : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (B h) ∧
      recoversWeightMapAE P processEnvironment (B h))
    (hInt : ∀ h : SupportTilt g, ∀ x y, Integrable (B h x y) P)
    (hMean : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, B h 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (hL hR : InteriorDirection → SupportTilt g)
    (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
    (hExtreme : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
          η.val.1 ≤ (rightEndpoint ξ).val.1)
    (q t : InteriorDirection)
    (hrt : (rightEndpoint q).val.1 < t.val.1) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v q q → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        if i = 0 then
          (B (hR t) x (x + finiteEdgeStep i) s : EReal) ≤
            liminf (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
        else
          limsup (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
            (B (hR t) x (x + finiteEdgeStep i) s : EReal) := by
  have hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ z ∂μ, z = c :=
    (LPPStatements.notAPointMass_iff_not_ae_const μ).mp hμ
  obtain ⟨hgcont, hhom, hconc⟩ :=
    expected_rate_shape_geometry_of_absolute_moment μ g hmoment hg
  have hface : ∀ ζ ∈ supportFace g (hR q),
      (ζ.val.1 : ℝ) ≤ ((rightEndpoint q).val.1 : ℝ) := by
    intro ζ hζ
    exact_mod_cast ((hInterval q ζ).mp (Or.inr hζ)).2
  have hgap := support_tilt_strict_axis_gaps_of_absolute_moment
    μ hmoment hnonconstant g hg (hR t)
  obtain ⟨θ, hθ0, hθ1, hqθ, hθface⟩ :=
    exists_strict_threshold_right_of_maximal_support_face
      g hgcont hconc hhom q (rightEndpoint q) t (hR q) (hR t)
      (hExtreme q).2.1 (fun k hk => ((hExtreme q).2.2 k hk).2)
      hface (hExtreme t).2.1 (by exact_mod_cast hrt) hgap.1 hgap.2
  exact ae_tail_limit_bounds_left_of_support_face
    μ hmoment hnonconstant P hMarginal hShift (B (hR t))
    (hB (hR t)).1 (hInt (hR t)) (hB (hR t)).2
    g hg t (hR t) (hExtreme t).2.1
    (Or.inr (fun k hk => ((hExtreme t).2.2 k hk).2))
    (hMean (hR t)) θ hθ0 hθ1 hθface q q hqθ

/-- A minimal remote support strictly beyond the left face of a fixed ray
gives the left comparison ray's horizontal upper and vertical lower bounds. -/
theorem ae_fixed_left_ray_bounds_of_remote_extreme_support
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (B : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
    (hB : ∀ h : SupportTilt g,
      isShiftCovariantCocycle P processShift (B h) ∧
      recoversWeightMapAE P processEnvironment (B h))
    (hInt : ∀ h : SupportTilt g, ∀ x y, Integrable (B h x y) P)
    (hMean : ∀ h : SupportTilt g, ∀ i : Fin 2,
      (∫ s, B h 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (hL hR : InteriorDirection → SupportTilt g)
    (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
    (hExtreme : ∀ ξ : InteriorDirection,
      SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
      ∀ h : SupportTilt g, SupportsAt g ξ h.val →
        (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1)
    (hInterval : ∀ ξ η : InteriorDirection,
      η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
        (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
          η.val.1 ≤ (rightEndpoint ξ).val.1)
    (q t : InteriorDirection)
    (htl : t.val.1 < (leftEndpoint q).val.1) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v q q → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        if i = 0 then
          limsup (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
            (B (hL t) x (x + finiteEdgeStep i) s : EReal)
        else
          (B (hL t) x (x + finiteEdgeStep i) s : EReal) ≤
            liminf (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop := by
  have hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ z ∂μ, z = c :=
    (LPPStatements.notAPointMass_iff_not_ae_const μ).mp hμ
  obtain ⟨hgcont, hhom, hconc⟩ :=
    expected_rate_shape_geometry_of_absolute_moment μ g hmoment hg
  have hface : ∀ ζ ∈ supportFace g (hL q),
      ((leftEndpoint q).val.1 : ℝ) ≤ (ζ.val.1 : ℝ) := by
    intro ζ hζ
    exact_mod_cast ((hInterval q ζ).mp (Or.inl hζ)).1
  have hgap := support_tilt_strict_axis_gaps_of_absolute_moment
    μ hmoment hnonconstant g hg (hL t)
  obtain ⟨θ, _hθ0, hθ1, hθq, hθface⟩ :=
    exists_strict_threshold_left_of_minimal_support_face
      g hgcont hconc hhom q (leftEndpoint q) t (hL q) (hL t)
      (hExtreme q).1 (fun k hk => ((hExtreme q).2.2 k hk).1)
      hface (hExtreme t).1 (by exact_mod_cast htl) hgap.1 hgap.2
  have hθpositive : 0 < θ := by
    have htθ := hθface t (hExtreme t).1
    exact lt_trans (NNReal.coe_pos.mpr t.property.1) htθ
  exact ae_tail_limit_bounds_right_of_support_face
    μ hmoment hnonconstant P hMarginal hShift (B (hL t))
    (hB (hL t)).1 (hInt (hL t)) (hB (hL t)).2
    g hg t (hL t) (hExtreme t).1
    (Or.inl (fun k hk => ((hExtreme t).2.2 k hk).1))
    (hMean (hL t)) θ hθpositive hθ1.le hθface q q hθq

end LPP.Busemann
