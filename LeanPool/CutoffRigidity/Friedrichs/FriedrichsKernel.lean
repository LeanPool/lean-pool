/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/
module

public import LeanPool.CutoffRigidity.Friedrichs.DiffusionDynkin
public import LeanPool.CutoffRigidity.Friedrichs.SemigroupSmoothing
import LeanPool.CutoffRigidity.RiemannianSplitting.Riemann.WeightedSupport

/-! # Transition kernels of the smooth weighted Friedrichs semigroup

Adapts the construction in `DiffKer2.lean`, `DiffKer5.lean` and `DiffKer9.lean`
to the existing weighted Friedrichs form and kernel API.
-/

public section

open Bundle MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold NNReal

namespace CutoffRigidity.Riemann.Diff

open CutCur L2Kernel

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
  [MeasurableSpace M] [BorelSpace M]
  {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : IsWeightedVolume F μ V)

/-- Smooth representatives of the positive-time semigroup supply the regularity
needed to construct its pointwise transition kernels. -/
theorem hasContinuousDiffusion : HasContinuousDiffusion F hV hμ := by
  intro t ht u
  obtain ⟨f, hf, heq⟩ := smooth_rep_semigroup F hV hμ ht u
  exact ⟨⟨f, hf.continuous⟩, heq⟩

/-- The transition kernel of the weighted Friedrichs semigroup. -/
@[expose] noncomputable def friedrichsKernel (t : ℝ≥0) : Kernel M M :=
  diffusionTransitionKernel F hV hμ (hasContinuousDiffusion F hV hμ) t

/-- The action of the positive-time transition kernel on weighted L² data is smooth. -/
theorem smooth_friedrichsKernel_integral {t : ℝ≥0} (ht : t ≠ 0) (u : M →₂[μ] ℝ) :
    MSmooth F (fun x ↦ ∫ y, u y ∂friedrichsKernel F hV hμ t x) := by
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_of_weighted F hV hμ
  obtain ⟨f, hf, heq⟩ := smooth_rep_semigroup F hV hμ ht u
  have hRep : (hasContinuousDiffusion F hV hμ t ht).representative u =
      (⟨f, hf.continuous⟩ : C(M, ℝ)) :=
    (hasContinuousDiffusion F hV hμ t ht).representative_eq heq
  have hAction : (fun x ↦ ∫ y, u y ∂friedrichsKernel F hV hμ t x) = f := by
    funext x
    change (∫ y, u y ∂diffusionTransitionKernel F hV hμ
      (hasContinuousDiffusion F hV hμ) t x) = f x
    rw [(diffusionTransitionKernel_integral F hV hμ (hasContinuousDiffusion F hV hμ) ht x u).2,
      hRep]
    rfl
  rw [hAction]
  exact hf

variable [IsRiemannianManifold 𝓘(ℝ, F) M] [ConnectedSpace M] [CompleteSpace M]

/-- The weighted Friedrichs kernels form a conservative Markov semigroup
satisfying the pointwise Dynkin identity for smooth compactly supported tests. -/
theorem friedrichsKernel_markov_dynkin :
    (∀ t, IsMarkovKernel (friedrichsKernel F hV hμ t)) ∧
    (∀ s t, friedrichsKernel F hV hμ (s + t) =
      friedrichsKernel F hV hμ t ∘ₖ friedrichsKernel F hV hμ s) ∧
    (∀ t, μ.bind (friedrichsKernel F hV hμ t) = μ) ∧
    ∀ (f : testSub F M) (x : M) (t : ℝ≥0),
      ∫ y, (f : M → ℝ) y ∂friedrichsKernel F hV hμ t x = (f : M → ℝ) x +
        ∫ s in (0 : ℝ)..(t : ℝ),
          ∫ y, mgenerator F V (f : M → ℝ) y ∂friedrichsKernel F hV hμ s.toNNReal x := by
  let regular := hasContinuousDiffusion F hV hμ
  exact ⟨diffusionTransitionKernel_markov F hV hμ regular,
    diffusionTransitionKernel_add F hV hμ regular,
    diffusionTransitionKernel_invariant F hV hμ regular,
    diffusionTransitionKernel_dynkin F hV hμ regular⟩

end CutoffRigidity.Riemann.Diff
