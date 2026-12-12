/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.LCAnalysis.BoundedBelow
public import LeanPool.LCAnalysis.Higher
public import LeanPool.LCAnalysis.IntegralExistence
public import LeanPool.LCAnalysis.MBFrechet
public import LeanPool.LCAnalysis.MackeyLipschitz
public import LeanPool.LCAnalysis.MichalBastiani
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_comp.{u, v, u_1} :
    ∀ {G : Type u_1} [AddCommGroup G] [Module ℝ G]
      [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
      [LocallyConvexSpace ℝ G] [T2Space G] {k : ℕ} {E₁ : Type u} [AddCommGroup E₁]
      [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
      [ContinuousSMul ℝ E₁] [LocallyConvexSpace ℝ E₁] [T2Space E₁] {F₁ : Type v}
      [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
      [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁] [LocallyConvexSpace ℝ F₁]
      [T2Space F₁] {f : E₁ → F₁} {g : F₁ → G} {U : Set E₁} {V : Set F₁},
      IsOpen U →
        IsOpen V →
          LCAnalysis.ContDiffMBOn k g V →
            LCAnalysis.ContDiffMBOn k f U →
              Set.MapsTo f U V → LCAnalysis.ContDiffMBOn k (g ∘ f) U :=
  _root_.LCAnalysis.ContDiffMBOn.comp

public theorem problem_exists_iteratedDMB_multilinear.{u, v} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
      [TopologicalSpace E] {F : Type v} [AddCommGroup F]
      [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
      [IsTopologicalAddGroup F] [LocallyConvexSpace ℝ F] [T2Space F] {k : ℕ} {f : E → F}
      {U : Set E},
      IsOpen U →
        LCAnalysis.ContDiffMBOn k f U →
          ∀ {x : E},
            x ∈ U →
              ∃ (M : E [×k]→L[ℝ] F),
                (∀ (v : Fin k → E),
                    (M : (Fin k → E) → F) v = LCAnalysis.iteratedDMB k f (x, v)) ∧
                  ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → E),
                    Eq.{v + 1} (α := F)
                      ((M : (Fin k → E) → F) (v ∘ (⇑σ : Fin k → Fin k)) : F)
                      ((M : (Fin k → E) → F) v : F) :=
  _root_.LCAnalysis.ContDiffMBOn.exists_iteratedDMB_multilinear

public theorem problem_smoothMBOn_iff_contDiffOn.{u, v} :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type v}
      [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E},
      IsOpen U → (LCAnalysis.SmoothMBOn f U ↔ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f U) :=
  _root_.LCAnalysis.smoothMBOn_iff_contDiffOn

public theorem problem_exists_hasWeakIntegral.{v} :
    ∀ {F : Type v} [AddCommGroup F] [Module ℝ F]
      [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
      [LocallyConvexSpace ℝ F] {γ : ℝ → F} {a b : ℝ} [LCAnalysis.SeqComplete F],
      ContinuousOn γ (Set.uIcc a b) → ∃ (y : F), LCAnalysis.HasWeakIntegral γ a b y :=
  _root_.LCAnalysis.exists_hasWeakIntegral

public theorem problem_mackeyComplete_iff_integratesLipschitzCurves.{v} :
    ∀ {F : Type v} [AddCommGroup F] [Module ℝ F]
      [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
      [LocallyConvexSpace ℝ F],
      LCAnalysis.MackeyComplete F ↔ LCAnalysis.IntegratesLipschitzCurves F :=
  _root_.LCAnalysis.mackeyComplete_iff_integratesLipschitzCurves

public theorem problem_of_comp_of_boundedBelow.{u, v, w} :
    ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {F : Type w} [NormedAddCommGroup F]
      [NormedSpace ℝ F] {j : E → F} {U : Set E},
      IsOpen U →
        LCAnalysis.SmoothMBOn j U →
          ∀ {m : ℝ},
            0 < m →
              (∀ x ∈ U,
                  ∀ (v : E),
                    m * ‖v‖ ≤ Norm.norm.{w} (E := F) ((fderiv ℝ j x : E → F) v : F)) →
                ∀ (k : ℕ) {H : Type u} [AddCommGroup H] [Module ℝ H]
                  [TopologicalSpace H] [IsTopologicalAddGroup H]
                  [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H] {W : Set H}
                  {γ : H → E},
                  IsOpen W →
                    ContinuousOn γ W →
                      Set.MapsTo γ W U →
                        LCAnalysis.ContDiffMBOn k (j ∘ γ) W → LCAnalysis.ContDiffMBOn k γ W :=
  _root_.LCAnalysis.ContDiffMBOn.of_comp_of_boundedBelow
