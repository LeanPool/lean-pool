/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Elliptic.FirstOrderDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LaplacianOperators
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LaplacianRegularity
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LaplacianLinearity
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.LaplacianProduct
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.CovariantDerivative
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Bundle

/-!
# Covariant differentiation and divergence as first-order operators
-/

namespace ExoticFourSphere

public section


namespace Yamabe.Elliptic

open Manifolds Set
open scoped NormedInstances

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {P : VectorBundle X V} {A : VectorConnection X V}

theorem firstOrder_covD [CompleteSpace V] (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A) :
    FirstOrder P ((tangentBundle X).hom P) (P.covariantDerivative A) (fun _ ξ v =>
      ξ.smulRight v) where
  smooth {x _} hu := (hA x).covariantDerivativeWithin (mem_univ _) uniqueDiffOnLeaves_univ (hP x) hu
  add hu hv := Bundle.covariantDerivativeWithin_add (mem_univ _) uniqueDiffOnLeaves_univ hu hv
  leibniz hf hu := Bundle.covariantDerivativeWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ
    (hP.self _) hf hu

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
variable {g : Riemannian X}

theorem firstOrder_codiv (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A) (hg : g.SmoothMetric ⊤) :
    FirstOrder ((tangentBundle X).hom P) P (P.covariantDivergence g A) (fun x ξ α =>
      α ((g x).inverse ξ)) where
  smooth {x _} hα := Bundle.SmoothSectionWithin.covariantDivergence uniqueDiffOnLeaves_univ
    (mem_univ x) (hP x) (hg x) (hA x) hα
  add hα hβ := Bundle.covariantDivergenceWithin_add uniqueDiffOnLeaves_univ (mem_univ _) hα hβ
  leibniz hf hα :=
    Bundle.covariantDivergenceWithin_smul uniqueDiffOnLeaves_univ (mem_univ _) ((hP _).of_le
      le_top) (hg.isGram _) hf hα

end Yamabe.Elliptic

end

end ExoticFourSphere
