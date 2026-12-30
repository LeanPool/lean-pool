/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Martin2004.Shape.ExpectedRateShape
public import Mathlib.Topology.Order.LiminfLimsup
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.LastPassage
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.EnvironmentLaw
public import LeanPool.LPPCommonDirection.ProbabilityBasics.Probability.UniformOrigin
public import Mathlib.Data.EReal.Basic
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.RandomCocycle
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.Recovery
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.TranslationEquiv
public import LeanPool.LPPCommonDirection.LPP_Foundations.Frozen.Model.Quadrant
public import LeanPool.LPPCommonDirection.Martin2004.Probability.WeakNegativeShape
public import LeanPool.LPPCommonDirection.LPP_Foundations.Statements.ShapeDefinitions
public import Mathlib.Probability.Independence.Basic
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.InteriorDirection
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportsAt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportTilt
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFace
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.SupportFacesUnion
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ApproachesFaceInterval
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FiniteEdgeStep
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessSample
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessEnvironment
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ProcessShift
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.FutureVariables
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PastVariables
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.OrderedPassage
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.LatticeEndpoint
public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PassageDifferenceOnTail
public import LeanPool.LPPCommonDirection.Busemann.Full.CoupledProcess

/-! # Coupled process squeeze -/

@[expose] public section

open LPPDifferentiability MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace LPP.Busemann

/-- There is a coupled zero-temperature Busemann process whose one-sided fields bound passage
differences along every sequence approaching a fixed direction face. These are the
fixed-direction bounds of Theorem 3.4 of arXiv:1510.00860v2. -/
theorem exists_coupled_busemann_process_and_fixed_direction_squeeze
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : LPPStatements.NotAPointMass μ)
    (hmoment : ∃ p : ℝ, 2 < p ∧
      (∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂μ) < ∞) :
    ∃ (g : Quadrant → ℝ)
      (P : Measure ProcessSample)
      (Bminus Bplus : SupportTilt g → Lattice → Lattice → ProcessSample → ℝ)
      (hL hR : InteriorDirection → SupportTilt g)
      (leftEndpoint rightEndpoint : InteriorDirection → InteriorDirection)
      (C : Set ProcessSample),
      LPPStatements.IsShapeFunction μ g ∧
      LPPDifferentiability.IsExpectedRateShape μ g ∧
      P Set.univ = 1 ∧
      P.map processEnvironment = environmentLaw μ ∧
      (∀ z : Lattice, P.map (processShift z) = P) ∧
      Measurable (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        Bminus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      Measurable (fun q : SupportTilt g × (Lattice × (Lattice × ProcessSample)) =>
        Bplus q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ I : Set Lattice,
        ProbabilityTheory.IndepFun
          (futureVariables g I Bminus Bplus) (pastVariables I) P) ∧
      (∀ h : SupportTilt g, ∀ x y : Lattice,
        Integrable (Bminus h x y) P ∧ Integrable (Bplus h x y) P) ∧
      (∀ h : SupportTilt g, ∀ x : Lattice,
        (∫ s, Bminus h x (x + ((1 : ℤ), (0 : ℤ))) s ∂P) = -h.val.1 ∧
        (∫ s, Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ∂P) = -h.val.1 ∧
        (∫ s, Bminus h x (x + ((0 : ℤ), (1 : ℤ))) s ∂P) = -h.val.2 ∧
        (∫ s, Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s ∂P) = -h.val.2) ∧
      MeasurableSet C ∧ P C = 1 ∧
      (∀ z : Lattice, ∀ s ∈ C, processShift z s ∈ C) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y z : Lattice,
        Bminus h (x + z) (y + z) s = Bminus h x y (processShift z s) ∧
        Bplus h (x + z) (y + z) s = Bplus h x y (processShift z s) ∧
        Bminus h x y s + Bminus h y z s = Bminus h x z s ∧
        Bplus h x y s + Bplus h y z s = Bplus h x z s) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g,
        recoversEnvironment (processEnvironment s) (fun x y => Bminus h x y s) ∧
        recoversEnvironment (processEnvironment s) (fun x y => Bplus h x y s)) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x : Lattice,
        Bminus h x (x + ((1 : ℤ), (0 : ℤ))) s ≥
          Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ∧
        Bminus h x (x + ((0 : ℤ), (1 : ℤ))) s ≤
          Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s) ∧
      (∀ s ∈ C, ∀ h h' : SupportTilt g, h.val.1 < h'.val.1 → ∀ x : Lattice,
        Bplus h x (x + ((1 : ℤ), (0 : ℤ))) s ≥
          Bminus h' x (x + ((1 : ℤ), (0 : ℤ))) s ∧
        Bplus h x (x + ((0 : ℤ), (1 : ℤ))) s ≤
          Bminus h' x (x + ((0 : ℤ), (1 : ℤ))) s) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        ∀ hs : ℕ → SupportTilt g,
          (∀ n, (hs n).val.1 < h.val.1) → Tendsto hs atTop (𝓝 h) →
            Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
            Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s))) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        ∀ hs : ℕ → SupportTilt g,
          (∀ n, h.val.1 < (hs n).val.1) → Tendsto hs atTop (𝓝 h) →
            Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bplus h x y s)) ∧
            Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bplus h x y s))) ∧
      (∀ s ∈ C, ∀ h : SupportTilt g, ∀ x y : Lattice,
        Bminus h x y s = Bplus h x y s →
        ∀ hs : ℕ → SupportTilt g, Tendsto hs atTop (𝓝 h) →
          Tendsto (fun n => Bminus (hs n) x y s) atTop (𝓝 (Bminus h x y s)) ∧
          Tendsto (fun n => Bplus (hs n) x y s) atTop (𝓝 (Bminus h x y s))) ∧
      (∀ h : SupportTilt g, ∃ E : Set ProcessSample,
        MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
        ∀ s ∈ E, ∀ x y : Lattice,
          Bminus h x y s = Bplus h x y s) ∧
      (∀ ξ : InteriorDirection,
        SupportsAt g ξ (hL ξ).val ∧ SupportsAt g ξ (hR ξ).val ∧
        ∀ h : SupportTilt g, SupportsAt g ξ h.val →
          (hL ξ).val.1 ≤ h.val.1 ∧ h.val.1 ≤ (hR ξ).val.1) ∧
      (∀ ξ η : InteriorDirection,
        η ∈ supportFacesUnion g (hL ξ) (hR ξ) ↔
          (leftEndpoint ξ).val.1 ≤ η.val.1 ∧
            η.val.1 ≤ (rightEndpoint ξ).val.1) ∧
      (∀ ξ : InteriorDirection, ∃ E : Set ProcessSample,
        MeasurableSet E ∧ E ⊆ C ∧ P E = 1 ∧
        ∀ s ∈ E, ∀ x : Lattice, ∀ i : Fin 2,
          ∀ v : ℕ → ℕ × ℕ,
            approachesFaceInterval v (leftEndpoint ξ) (rightEndpoint ξ) →
            ∃ (N : ℕ)
              (hreach : ∀ n : ℕ, N ≤ n →
                x ≤ latticeEndpoint (v n) ∧
                x + finiteEdgeStep i ≤ latticeEndpoint (v n)),
              (if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x (x + finiteEdgeStep i) s
                else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s : EReal) ≤
                liminf (fun n : {k : ℕ // N ≤ k} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                  atTop ∧
              limsup (fun n : {k : ℕ // N ≤ k} =>
                  (passageDifferenceOnTail (processEnvironment s) x i v N hreach n : EReal))
                  atTop ≤
                (if i = 0 then Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s
                  else Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s : EReal) ∧
              ((if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                (x + finiteEdgeStep i) s
                  else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x (x + finiteEdgeStep i) s) =
                (if i = 0 then Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                  (x + finiteEdgeStep i) s
                  else Bplus (hR (rightEndpoint (rightEndpoint ξ))) x (x + finiteEdgeStep i) s) →
                Tendsto (passageDifferenceOnTail (processEnvironment s) x i v N hreach)
                  atTop
                  (𝓝 (if i = 0 then Bplus (hR (rightEndpoint (rightEndpoint ξ))) x
                    (x + finiteEdgeStep i) s
                    else Bminus (hL (leftEndpoint (leftEndpoint ξ))) x
                      (x + finiteEdgeStep i) s)))) := by
  exact LPP.Busemann.Proof.exists_coupled_busemann_process_and_fixed_direction_squeeze μ hμ hmoment

end LPP.Busemann
