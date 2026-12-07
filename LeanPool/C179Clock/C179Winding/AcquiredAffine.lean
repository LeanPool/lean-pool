/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.MeasuredLine
public import LeanPool.C179Clock.C179Ax.RationalWindow

/-! # Acquired Affine

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.AcquiredAffine
open A62U5.Deck Set MeasureTheory Polynomial Matrix
open C179Ax.ChartClockCut C179Winding.NativePairInputs
open scoped UpperHalfPlane MatrixGroups ENNReal
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel

/-- An entire anonymous 26D/50D pass, not a hand-picked 13-mark input, forces both
original recorders to agree up to one common positive rational affine change
on the entire nonnegative physical mark domain. The forward/backward contact
statement applies to *any* nonnegative pair, not only the pilot sample. No
Kummer, integer-fold or quotient-area promotion is assumed here. -/
theorem complete_window_to_rational_branch (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (s : Set Chart) :
    ∀ᵐ z ∂(chartArea s).map (quotientPorts Γ),
      ∀ (u v:ℍ),Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ:Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t:ℝ),DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o:Bool),(o=true → PositiveHost Δ) → ∀ (a b:ℍ) (P Q:ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ x,0≤x → 0<P.derivative.eval x) →
        (∀ x,0≤x → 0<Q.derivative.eval x) →
        (∀ w:Δ,dist a (w • b)∈Icc t (t+(if o then 26*D else 50*D)) →
          ∃ k:Γ,P.eval (dist u (k • v))=Q.eval (dist a (w • b))) →
          ∃ (m q:ℕ) (h:ℝ),0<m ∧ 0<q ∧ m.Coprime q ∧
            P=Q.comp (C ((m:ℝ)/q)*X+C h) ∧
            (∀ (x y:ℝ),0≤x → 0≤y → (P.eval x=Q.eval y ↔ y=((m:ℝ)/q)*x+h)) ∧
            ∀ w:Δ,dist a (w • b)∈Icc t (t+(if o then 24*D else 46*D)) →
              ∃ k:Γ,dist a (w • b)=((m:ℝ)/q)*dist u (k • v)+h := by
  classical
  filter_upwards [complete_window_to_genuine_pairs Γ s] with z native
  intro u v hu hv Δ _ _ _ D t hD h0 ht o orient a b P Q hP hQ dP dQ gate
  obtain ⟨g,w,k,_,_,_,hit,_,off,_,_,gp⟩ :=
    native u v hu hv Δ D t hD h0 ht o orient a b P Q hP hQ dP dQ gate
  let y (i:Fin 13) := dist a (g^i.val • (w • b))
  let x (i:Fin 13) := dist u (k i • v)
  have xp (i) : 0<x i := by
    apply dist_pos.mpr
    intro eq
    have inv : (k i)⁻¹ • u=v := by simp [eq]
    exact off i (congrArg UpperHalfPlane.re inv.symm)
  obtain ⟨i,r,_,line,_⟩ :=
    MeasuredLine.measured_rational_line (fun i=>(k i).val) u v y P Q gp xp
      (fun _=>dist_nonneg) (fun l=>(hit l).2) hQ dP dQ
  let h := y i-(r:ℝ)*x i
  have L : P=Q.comp (C (r:ℝ)*X+C h) := line
  obtain ⟨m,q,hm,hq,cop,normal,twelve⟩ := C179Ax.RationalWindow.from_clock_line
    Γ Δ u v a b o D t h0 P Q dP dQ r (x i) (y i) (xp i).le dist_nonneg L gate
  have allFits := (C179Ax.PhysicalBranch.all_matches (xp i).le
    (show 0≤y i from dist_nonneg) dP dQ L).2
  refine ⟨m,q,h,hm,hq,cop,by simpa only [←normal] using L,?_,twelve⟩
  intro xx yy px py
  rw [←normal]
  constructor
  · exact allFits xx yy px py
  · rintro rfl
    simp [L,Polynomial.eval_comp]

end C179Winding.AcquiredAffine
