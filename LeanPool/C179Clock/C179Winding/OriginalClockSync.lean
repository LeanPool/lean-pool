/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.AcquiredAffine
public import LeanPool.C179Clock.C179Recovered.C179F.RationalGate

/-! # Original Clock Sync

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.OriginalClockSync
open A62U5.Deck Set MeasureTheory Polynomial Matrix
open C179Ax.ChartClockCut C179Winding.NativePairInputs
open scoped UpperHalfPlane MatrixGroups ENNReal
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel

/-- For almost every original quotient-port pair (in the restricted
hyperbolic area law), every complete guest gate of the stated width identifies
the original real clocks. All physical host/guest marks are unlabelled. -/
theorem original_clock (Γ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Γ]
    [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (HostSurface Γ)] (s : Set Chart) :
    ∀ᵐ z ∂(chartArea s).map (quotientPorts Γ),
      ∀ (u v:ℍ),Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ:Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t:ℝ),DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o:Bool),(o=true → PositiveHost Δ) → ∀ (a b:ℍ) (P Q:ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ x,0≤x → 0<P.derivative.eval x) →
        (∀ x,0≤x → 0<Q.derivative.eval x) →
        (∀ w:Δ,dist a (w • b)∈Icc t (t+(if o then 26*D else 50*D)) →
          ∃ k:Γ,P.eval (dist u (k • v))=Q.eval (dist a (w • b))) → P=Q := by
  classical
  have : SFinite (chartArea s) := (chart_interface s).1
  filter_upwards [C179Winding.AcquiredAffine.complete_window_to_rational_branch Γ s,
    C179F.ae_qualified Γ (chartArea s) (chart_interface s).2] with z affine approved
  intro u v hu hv Δ _ _ _ D t hD h0 ht o orient a b P Q hP hQ dP dQ gate
  obtain ⟨m,q,h,hm,hq,cop,line,_,twelve⟩ := affine u v hu hv Δ D t hD h0 ht o orient a b P Q hP hQ
    dP dQ gate
  obtain ⟨om,oq,oh⟩ := C179F.rational_gate Γ (approved u v hu hv) Δ hD h0 ht o orient a b
    m q hm hq cop h twelve
  simpa [om,oq,oh] using line

end C179Winding.OriginalClockSync
