/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Process.TailPassageBounds
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Extended-real limits of tail passage differences

Finite tail comparisons imply lower and upper limit bounds for passage differences. These are
the strict-side bounds in Theorem 3.4 of arXiv:1510.00860v2.
-/

public section

open MeasureTheory Filter LPPDifferentiability
open scoped ENNReal NNReal Topology

namespace LPP.Busemann

/-- Left-of-face comparisons give a lower liminf on horizontal tails
and an upper limsup on vertical tails. Source: arXiv:1510.00860v2,
Theorem 3.4, extended-real limit bounds strictly to one side of the support face. -/
theorem ae_tail_limit_bounds_left_of_support_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ t ∂μ, t = c)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g,
      SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g,
        SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hθface : ∀ ζ ∈ supportFace g h, θ < (ζ.val.1 : ℝ))
    (left right : InteriorDirection)
    (hrightθ : (right.val.1 : ℝ) < θ) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v left right → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        if i = 0 then
          (B x (x + finiteEdgeStep i) s : EReal) ≤
            liminf (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop
        else
          limsup (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
            (B x (x + finiteEdgeStep i) s : EReal) := by
  classical
  -- The finite-tail bounds hold on one event for every start and edge.
  have hNative := ae_tail_passage_bounds_left_of_support_face
    μ hmoment hnonconstant P hMarginal hShift B hB hInt hRec
    g hg η h hh hext hMean θ hθ0 hθ1 hθface left right hrightθ
  filter_upwards [hNative] with s hs
  intro x v hv i
  obtain ⟨N, hreach, hcomparison⟩ := hs x v hv i
  refine ⟨N, hreach, ?_⟩
  by_cases hi : i = 0
  · simp only [ite_eq_left hi] at hcomparison ⊢
    have hPointwise : ∀ n : {k : ℕ // N ≤ k},
        B x (x + finiteEdgeStep i) s ≤
          passageDifferenceOnTail (processEnvironment s) x i v N hreach n := by
      intro n
      exact hcomparison n
    have hEventually : ∀ᶠ n : {k : ℕ // N ≤ k} in atTop,
        (B x (x + finiteEdgeStep i) s : EReal) ≤
          (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal) :=
      Eventually.of_forall fun n => EReal.coe_le_coe (hPointwise n)
    exact le_liminf_of_le (h := hEventually)
  · simp only [ite_eq_right hi] at hcomparison ⊢
    have hPointwise : ∀ n : {k : ℕ // N ≤ k},
        passageDifferenceOnTail (processEnvironment s) x i v N hreach n ≤
          B x (x + finiteEdgeStep i) s := by
      intro n
      exact hcomparison n
    have hEventually : ∀ᶠ n : {k : ℕ // N ≤ k} in atTop,
        (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal) ≤
          (B x (x + finiteEdgeStep i) s : EReal) :=
      Eventually.of_forall fun n => EReal.coe_le_coe (hPointwise n)
    exact limsup_le_of_le (h := hEventually)

/-- Right-of-face comparisons give an upper limsup on horizontal tails
and a lower liminf on vertical tails. Source: arXiv:1510.00860v2,
Theorem 3.4, extended-real limit bounds strictly to one side of the support face. -/
theorem ae_tail_limit_bounds_right_of_support_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ᵐ t ∂μ, t = c)
    (P : Measure ProcessSample) [IsProbabilityMeasure P]
    (hMarginal : P.map processEnvironment = environmentLaw μ)
    (hShift : ∀ z : Lattice, MeasurePreserving (processShift z) P P)
    (B : Lattice → Lattice → ProcessSample → ℝ)
    (hB : isShiftCovariantCocycle P processShift B)
    (hInt : ∀ x y, Integrable (B x y) P)
    (hRec : recoversWeightMapAE P processEnvironment B)
    (g : Quadrant → ℝ) (hg : IsExpectedRateShape μ g)
    (η : InteriorDirection) (h : SupportTilt g)
    (hh : SupportsAt g η h.val)
    (hext : (∀ k : SupportTilt g,
      SupportsAt g η k.val → h.val.1 ≤ k.val.1) ∨
      (∀ k : SupportTilt g,
        SupportsAt g η k.val → k.val.1 ≤ h.val.1))
    (hMean : ∀ i : Fin 2,
      (∫ s, B 0 (finiteEdgeStep i) s ∂P) =
        -finiteTiltCoordinate h.val i)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθface : ∀ ζ ∈ supportFace g h, (ζ.val.1 : ℝ) < θ)
    (left right : InteriorDirection)
    (hθleft : θ < (left.val.1 : ℝ)) :
    ∀ᵐ s ∂P, ∀ x : Lattice, ∀ v : ℕ → ℕ × ℕ,
      approachesFaceInterval v left right → ∀ i : Fin 2,
      ∃ (N : ℕ)
        (hreach : ∀ n : ℕ, N ≤ n →
          x ≤ latticeEndpoint (v n) ∧
            x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
        if i = 0 then
          limsup (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop ≤
            (B x (x + finiteEdgeStep i) s : EReal)
        else
          (B x (x + finiteEdgeStep i) s : EReal) ≤
            liminf (fun n : {k : ℕ // N ≤ k} =>
              (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal)) atTop := by
  classical
  -- The finite-tail bounds hold on one event for every start and edge.
  have hNative := ae_tail_passage_bounds_right_of_support_face
    μ hmoment hnonconstant P hMarginal hShift B hB hInt hRec
    g hg η h hh hext hMean θ hθ0 hθ1 hθface left right hθleft
  filter_upwards [hNative] with s hs
  intro x v hv i
  obtain ⟨N, hreach, hcomparison⟩ := hs x v hv i
  refine ⟨N, hreach, ?_⟩
  by_cases hi : i = 0
  · simp only [ite_eq_left hi] at hcomparison ⊢
    have hPointwise : ∀ n : {k : ℕ // N ≤ k},
        passageDifferenceOnTail (processEnvironment s) x i v N hreach n ≤
          B x (x + finiteEdgeStep i) s := by
      intro n
      exact hcomparison n
    have hEventually : ∀ᶠ n : {k : ℕ // N ≤ k} in atTop,
        (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal) ≤
          (B x (x + finiteEdgeStep i) s : EReal) :=
      Eventually.of_forall fun n => EReal.coe_le_coe (hPointwise n)
    exact limsup_le_of_le (h := hEventually)
  · simp only [ite_eq_right hi] at hcomparison ⊢
    have hPointwise : ∀ n : {k : ℕ // N ≤ k},
        B x (x + finiteEdgeStep i) s ≤
          passageDifferenceOnTail (processEnvironment s) x i v N hreach n := by
      intro n
      exact hcomparison n
    have hEventually : ∀ᶠ n : {k : ℕ // N ≤ k} in atTop,
        (B x (x + finiteEdgeStep i) s : EReal) ≤
          (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal) :=
      Eventually.of_forall fun n => EReal.coe_le_coe (hPointwise n)
    exact le_liminf_of_le (h := hEventually)

end LPP.Busemann
