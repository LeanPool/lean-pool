/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.AcquiredFormalHost
public import LeanPool.C179Clock.C179Winding.SameHostFractionData
public import LeanPool.C179Clock.C179Winding.GuestField
public import LeanPool.C179Clock.C179Winding.ClockField

/-! # Native Pair Inputs

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.NativePairInputs
open C179Winding.ScalarTaylorGerm C179Winding.RealMeasuredTaylor C179Winding.ActualHeightField
open C179Winding.GuestExp C179Winding.GuestField C179Winding.FractionConstants
  C179Winding.ClockField
open C179Winding.FiveTermFormalFit C179Analytic.FiveTermClock C179Analytic.PrincipalComplexHost
open C179Analytic.FourGeneratorRecurrence A62U5.Deck Matrix Set Filter MeasureTheory Polynomial
open C179Winding.AcquiredFormalHost C179Winding.NativeWindow
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
attribute [local instance] C179Analytic.QuotientPortPairDescent.surfaceBorel
local notation "S" => PowerSeries ℂ
local notation "F" => FractionRing S
local notation "j" => algebraMap S F

/-- Formal differential and algebraic data at ONE receiver and ONE actual
thirteen-mark fit. The two four-generator fields are not confused: the first
contains the recorder coefficients and the second the measured cosh coordinates.
Neither independence of the paired coordinates nor the Ax conclusion is assumed. -/
@[expose] def GenuinePairs (g : Fin 13 → PGL(2, ℝ)) (u v : ℍ) (y : Fin 13 → ℝ)
    (P Q : ℝ[X]) : Prop :=
  let L := fun i : Fin 13 => b1NativeHeightLog v.re ((g i)⁻¹ • u)
  let Xh := fun i => jet (v.im:ℂ) (L i)
  let Eh := fun i => j (jet (v.im:ℂ) (fun z => Complex.exp (L i z)))
  let T := realComplexMap v.im
  ∃ (a : Fin 5 → analyticFuncs v.im) (b : Fin 13 → analyticFuncs v.im) (G : Fin 4 → analyticFuncs
    v.im),
    (∀ t, (a 3).val t=1) ∧
    supportBipoly (fun i => (a i).val v.im)=
      Polynomial.C (Polynomial.C (-(Q.coeff 1))⁻¹) * (Polynomial.C P - Q.map Polynomial.C) ∧
    AlgebraicIndependent ℂ (fun k : Option (Fin 13) => j (jet (v.im:ℂ)
      (fun w => k.elim w (fun i => L i w)))) ∧
    (∀ z : F, δ z=0 ↔ ∃ e : ℂ, z=algebraMap ℂ F e) ∧
    (∀ i, (T (b i)).constantCoeff=(y i:ℂ)) ∧
    (∀ i, aeval (j (Xh i)) (hostPoly a)=aeval (j (T (b i))) (guestPoly a)) ∧
    (∀ i, ∀ E : IntermediateField (coeffField a) F, j (Xh i) ∈ E → IsAlgebraic E (j (T (b i)))) ∧
    (∀ i, (MvPolynomial.eval₂Hom qSeries (fun n => T (G n))) (coordinate i.val)=T (coshFun (b i))) ∧
    (∀ i, Eh i≠0 ∧ IsAlgebraic (heightField (v.im:ℂ)) (Eh i) ∧ δ (Eh i)=Eh i*δ (j (Xh i))) ∧
    (∀ i, let E := j (T (eFun (b i))); E≠0 ∧ IsAlgebraic (commonFour G) E ∧ δ E=E*δ (j (T (b i))))

theorem genuine_pairs {g : Fin 13 → PGL(2, ℝ)} {u v : ℍ} {y : Fin 13 → ℝ} {P Q : ℝ[X]}
    (hOrig : OriginalGerms g u v y P Q)
    (hInd : AlgebraicIndependent ℂ (fun i : Option (Fin 13) => jet (v.im:ℂ)
      (fun z => i.elim z (fun k => b1NativeHeightLog v.re ((g k)⁻¹ • u) z)))) :
    GenuinePairs g u v y P Q := by
  obtain ⟨ind,host⟩ := SameHostFractionData.same_host_field_data hOrig hInd
  obtain ⟨a,b,G,B,hn,hb,hpq,hB,hr,hs⟩ := actual_five_support hOrig
  have hcos i : B i = coshFun (b i) := Subtype.ext (funext (hB i))
  have hcoord (i : Fin 13) : (MvPolynomial.eval₂Hom qSeries (fun n => realComplexMap v.im (G n)))
    (coordinate i.val) =
      realComplexMap v.im (coshFun (b i)) := (hr i).trans (congrArg (realComplexMap v.im) (hcos i))
  exact ⟨a,b,G,hn,hpq,ind,fraction_constant_iff,hb,fun i => normalized_fit a _ _ hn (hs i),
    fun i E h => actual_guest_length_algebraic a _ _ hn (hs i) E h,hcoord,host,fun i =>
      guest_exp_over_four (b i) G _ (hcoord i)⟩

/-- The complete physical receiver-window statement with the formal input
to the Ax step attached at those very same 13 acquired marks. -/
theorem complete_window_to_genuine_pairs (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] (s : Set Chart) :
    ∀ᵐ z ∂(((chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val
      3)^2)⁻¹))).map
      (quotientPorts Γ)), ∀ (u v : ℍ), Quotient.mk _ u=z.1 → Quotient.mk _ v=z.2 →
      ∀ (Δ : Subgroup PGL(2,ℝ)) [IsMulTorsionFree Δ] [ProperlyDiscontinuousSMul Δ ℍ]
        [CompactSpace (HostSurface Δ)] (D t : ℝ), DiamLe Δ D → 0≤D → 0≤t →
      ∀ (o : Bool), (o=true → PositiveHost Δ) → ∀ (a b : ℍ) (P Q : ℝ[X]),
        P.natDegree≤2 → Q.natDegree≤2 → (∀ r, 0≤r → 0<P.derivative.eval r) →
        (∀ r, 0≤r → 0<Q.derivative.eval r) →
        let width := if o then 26*D else 50*D
        (∀ h : Δ, dist a (h • b) ∈ Icc t (t+width) →
          ∃ k : Γ, P.eval (dist u (k • v))=Q.eval (dist a (h • b))) →
        ∃ (g w : Δ) (k : Fin 13 → Γ) (τ : ℝ),
          let y := fun n : ℕ => dist a (g^n • (w • b))
          let x := fun i : Fin 13 => dist u (k i • v)
          let p := fun i => (k i)⁻¹ • u
          StrictMono y ∧ StrictMono x ∧ (∀ i : Fin 13, y i.val ∈ Icc t (t+width) ∧
            P.eval (x i)=Q.eval (y i.val)) ∧
          (∀ n, Real.cosh (y (n+3))-Real.cosh (y n)=τ*(Real.cosh (y (n+2))-Real.cosh (y (n+1)))) ∧
          (∀ i, v.re≠(p i).re) ∧ (∀ i l, v.re≠((p i).re+(p l).re)/2) ∧ Function.Injective p ∧
          GenuinePairs (fun i => (k i).val) u v (fun i => y i.val) P Q := by
  filter_upwards [complete_window_to_algebraically_independent_formal_host Γ s] with z hz
  intro u v hu hv Δ _ _ _ D t hD h0 ht o ho a b P Q hP hQ dP dQ
  dsimp only
  intro gate
  obtain ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,original,ind⟩ :=
    hz u v hu hv Δ D t hD h0 ht o ho a b P Q hP hQ dP dQ gate
  exact ⟨g,w,k,τ,hym,hxm,hit,rec,ha,hm,hp,genuine_pairs original ind⟩

end C179Winding.NativePairInputs
