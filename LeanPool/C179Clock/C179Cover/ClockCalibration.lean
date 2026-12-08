/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.UnmarkedTrain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Cancellation of reported clock evaluations on genuine physical arrival sets. -/

@[expose] public section

namespace C179Cover

open A62U5.Deck C179Ax.UnmarkedTrain Polynomial Set
open scoped MatrixGroups UpperHalfPlane

noncomputable section

private theorem clockEvaluationInjectiveOn (P : ℝ[X])
    (hP : ∀ x, 0 ≤ x → 0 < P.derivative.eval x) : (Ici 0).InjOn P.eval := by
  apply StrictMonoOn.injOn
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) P.differentiable.continuous.continuousOn ?_
  intro x hx
  rw [Polynomial.deriv]
  exact hP x (interior_subset hx)

private theorem marks_nonnegative (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    marks Γ u v ⊆ Ici 0 := by
  rintro _ ⟨g, rfl⟩
  exact dist_nonneg

/-- After the clocks agree, the separate complete reported guest window calibrates to lengths. -/
theorem calibrated_containment_of_clock_agreement (Γ Λ : Subgroup PGL(2, ℝ))
    (u v u' v' : ℍ) (P Q : ℝ[X]) (I : Set ℝ)
    (hDerivative : ∀ x, 0 ≤ x → 0 < P.derivative.eval x)
    (hClock : EqOn P.eval Q.eval (Ici 0))
    (hInclusion : Q.eval '' (marks Λ u' v' ∩ I) ⊆ P.eval '' marks Γ u v) :
    marks Λ u' v' ∩ I ⊆ marks Γ u v := by
  intro x hx
  obtain ⟨y, hy, heval⟩ := hInclusion (mem_image_of_mem Q.eval hx)
  have hx₀ := marks_nonnegative Λ u' v' hx.1
  have hy₀ := marks_nonnegative Γ u v hy
  have hEqual : y = x := clockEvaluationInjectiveOn P hDerivative hy₀ hx₀
    (heval.trans (hClock hx₀).symm)
  exact hEqual ▸ hy

/-- Equality of complete reported sets over a shared physical window calibrates to
length equality. -/
theorem calibrated_equality_of_clock_agreement (Γ Λ : Subgroup PGL(2, ℝ))
    (u v u' v' : ℍ) (P Q : ℝ[X]) (I : Set ℝ)
    (hP : ∀ x, 0 ≤ x → 0 < P.derivative.eval x)
    (hQ : ∀ x, 0 ≤ x → 0 < Q.derivative.eval x)
    (hClock : EqOn P.eval Q.eval (Ici 0))
    (hEqual : P.eval '' (marks Γ u v ∩ I) = Q.eval '' (marks Λ u' v' ∩ I)) :
    marks Γ u v ∩ I = marks Λ u' v' ∩ I := by
  apply Subset.antisymm
  · intro x hx
    have h := calibrated_containment_of_clock_agreement Λ Γ u' v' u v Q P I hQ hClock.symm
      (fun y hy => (hEqual ▸ hy : y ∈ Q.eval '' (marks Λ u' v' ∩ I)).elim
        (fun z hz => ⟨z, hz.1.1, hz.2⟩))
    exact ⟨h hx, hx.2⟩
  · intro x hx
    have h := calibrated_containment_of_clock_agreement Γ Λ u v u' v' P Q I hP hClock
      (fun y hy => (hEqual.symm ▸ hy : y ∈ P.eval '' (marks Γ u v ∩ I)).elim
        (fun z hz => ⟨z, hz.1.1, hz.2⟩))
    exact ⟨h hx, hx.2⟩

end
end C179Cover
