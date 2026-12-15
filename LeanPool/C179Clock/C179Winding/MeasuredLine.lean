/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.NativePairInputs
public import LeanPool.C179Clock.C179Winding.ClockSpecialization
public import LeanPool.C179Clock.C179Ax.CountedLine
public import LeanPool.C179Clock.C179Ax.PhysicalBranch

/-! # Measured Line

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.MeasuredLine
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

open C179Winding.NativePairInputs C179Winding.ClockSpecialization
open C179Analytic.RecurrenceCountableAtlas C179Analytic.NativeUpperHalfClock

/-- The analytic Taylor constant is the *same physical distance* at the inverse
orbit site; no abstract evaluation of the meromorphic field is being performed. -/
private theorem host_center (g : PGL(2,ℝ)) (u v : ℍ) (hx : 0<dist u (g • v)) :
    (jet (v.im:ℂ) (b1NativeHeightLog v.re (g⁻¹ • u))).constantCoeff=(dist u (g • v):ℂ) := by
  let z := height u v v.im
  have hp : positive z := ⟨u.im_pos,v.im_pos⟩
  have hu : point 0 1 z hp.1=u := UpperHalfPlane.ext (Complex.re_add_im u)
  have hv : point 2 3 z hp.2=v := UpperHalfPlane.ext (Complex.re_add_im v)
  have eqn : nativeDist g z=dist u (g • v) := by rw [nativeDist,dite_eq_left hp,hu,hv]
  have germ := (physical_inverse_site_principal g u v (eqn ▸ hx)).2.self_of_nhds
  rw [jet_zero_value]
  exact germ.trans (congrArg (fun y:ℝ => (y:ℂ)) eqn)

/-- Thirteen actually measured host/guest marks force an affine rational
real clock identity and the *same* positive affine fit at every matched index.
The rational line, offset, rank, host selection, and auxiliary derivation are
all conclusions or constructions, not premises. -/
theorem measured_rational_line (g : Fin 13 → PGL(2, ℝ)) (u v : ℍ) (y : Fin 13 → ℝ)
    (P Q : ℝ[X]) (gp : GenuinePairs g u v y P Q)
    (hx : ∀ i, 0 < dist u (g i • v)) (hy : ∀ i, 0 ≤ y i)
    (matched : ∀ i, P.eval (dist u (g i • v)) = Q.eval (y i))
    (hQ : Q.natDegree ≤ 2) (hdP : ∀ w, 0 ≤ w → 0 < P.derivative.eval w)
    (hdQ : ∀ w, 0 ≤ w → 0 < Q.derivative.eval w) :
    ∃ (i:Fin 13) (r:ℚ),0<r ∧
      let h := y i-(r:ℝ)*dist u (g i • v)
      P=Q.comp (C (r:ℝ)*X+C h) ∧ ∀ l,y l=(r:ℝ)*dist u (g l • v)+h := by
  classical
  let L (i:Fin 13) := b1NativeHeightLog v.re ((g i)⁻¹ • u)
  let Xs (i:Fin 13) := jet (v.im:ℂ) (L i)
  let x (i:Fin 13) := j (Xs i)
  let ex (i:Fin 13) := j (jet (v.im:ℂ) (fun z => Complex.exp (L i z)))
  let T := realComplexMap v.im
  obtain ⟨a,b,G,hnorm,hB,ih,ker,vals,fit,_,_,host,guest⟩ := gp
  have ind : AlgebraicIndependent ℂ x := ih.comp some (Option.some_injective _)
  let h : F := j (jet (v.im:ℂ) id)
  let Y (i:Fin 13) := j (T (b i))
  let ey (i:Fin 13) := j (T (eFun (b i)))
  let mask (n:Fin 4) := j (T (G n))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨i,r,line⟩ := C179Ax.CountedLine.counted_line (C:=ℂ) (N:=13) (L:=4) (b:=4)
    (by decide) x Y ex ey ind (vCoef a) mask h (fun i=>(host i).2.1)
    (fun i=>(guest i).2.1) δ (fun z hz=>(ker z).mp hz |>.imp fun _ e=>e.symm)
    (fun i=>(host i).1) (fun i=>(guest i).1) (fun i=>(host i).2.2)
    (fun i=>(guest i).2.2) (hostPoly a) (guestPoly a) (guest_nondegenerate a) fit
  have realId := specialize_original_real_clock a (Xs i) (T (b i)) (dist u (g i • v))
    (y i) r P Q hB (hnorm v.im) (monotone_clock_coefficients Q hQ hdQ).1.ne'
    (host_center (g i) u v (hx i)) (vals i) line
  obtain ⟨positive,every⟩ := C179Ax.PhysicalBranch.all_matches (hx i).le (hy i) hdP hdQ realId
  exact ⟨i,r,positive,realId,fun l=>every _ _ (hx l).le (hy l) (matched l)⟩

end C179Winding.MeasuredLine
