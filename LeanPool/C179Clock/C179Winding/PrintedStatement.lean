/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ProductClockSync
public import LeanPool.C179Clock.C179Ax.UnmarkedTrain

/-! # Printed Statement

Support for the physical clock synchronization theorem. -/

public section
namespace C179Winding.PrintedStatement
open A62U5.Deck Set MeasureTheory Polynomial Matrix C179Analytic.QuotientPortPairDescent
open C179Ax.UnmarkedTrain
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel

/-- Exact set-containment form of the printed quadratic-clock statement.
No guest matching, marked observations, host window or hidden proof witnesses
are part of the hypothesis: the observations are sets of reported numbers. -/
theorem manuscript_headline (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)] (A B : Set ℍ) :
    ∀ᵐ z ∂(restrictedPortArea Γ A).prod (restrictedPortArea Γ B),
      ∀ (u v:ℍ),Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ:Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t:ℝ),DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o:Bool),(o=true → PositiveHost Δ) → ∀ (a b:ℍ) (P Q:ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ x,0≤x → 0<P.derivative.eval x) →
        (∀ x,0≤x → 0<Q.derivative.eval x) →
        Q.eval '' (marks Δ a b ∩ Icc t (t+(if o then 26*D else 50*D)))
          ⊆ P.eval '' marks Γ u v → Set.EqOn P.eval Q.eval (Ici 0) := by
  filter_upwards [ProductClockSync.product_clock Γ A B] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht o orient a b P Q hP hQ dP dQ included
  have eq := hz u v hu hv Δ D t hD h0 ht o orient a b P Q hP hQ dP dQ
    ((gate_iff Γ Δ u v a b P Q _).mp included)
  exact fun _ _ => eq ▸ rfl

end C179Winding.PrintedStatement
