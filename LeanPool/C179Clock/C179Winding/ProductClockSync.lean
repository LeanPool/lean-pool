/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.OriginalClockSync
public import LeanPool.C179Clock.C179Ax.ProductAreaCarry

/-! # Product Clock Sync

Support for the physical clock synchronization theorem. -/

public section
namespace C179Winding.ProductClockSync
open A62U5.Deck Set MeasureTheory Polynomial Matrix C179Analytic.QuotientPortPairDescent
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel

/-- Product-area version of the printed 26D/50D unlabelled quadratic-clock
theorem. The single a.e. quantifier precedes all guest choices, assignments,
clocks and window data. The separately restricted true hyperbolic port
measures can be taken on fundamental regions or on unrestricted lifts. -/
theorem product_clock (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)] (A B : Set ℍ) :
    ∀ᵐ z ∂(restrictedPortArea Γ A).prod (restrictedPortArea Γ B),
      ∀ (u v:ℍ),Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ:Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t:ℝ),DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o:Bool),(o=true → PositiveHost Δ) → ∀ (a b:ℍ) (P Q:ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ x,0≤x → 0<P.derivative.eval x) →
        (∀ x,0≤x → 0<Q.derivative.eval x) →
        (∀ w:Δ,dist a (w • b)∈Icc t (t+(if o then 26*D else 50*D)) →
          ∃ k:Γ,P.eval (dist u (k • v))=Q.eval (dist a (w • b))) → P=Q :=
            (C179Ax.ProductAreaCarry.product_to_full_chart Γ A B).ae_le
  (C179Winding.OriginalClockSync.original_clock Γ univ)

end C179Winding.ProductClockSync
