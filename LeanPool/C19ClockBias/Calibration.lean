/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanDarkMatterDerivation. -/
module

public import LeanPool.C19ClockBias.Dynamics

/-! # Local clock inference on C19. Calibration -/

@[expose] public section

noncomputable section
namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open V37WeakSourceBalance
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Use the finite C19 inverse before making a continuum interpretation. -/
def decode (d : Dent.Site → ℝ) (i : Dent.Site) := 12*D*FlatClock.L d i

theorem calibrated (u : Dent.Site → ℝ) (hu : BoundedProfile u) (decay : Tendsto u cofinite (𝓝 0))
    (n : ℕ) (i : Dent.Site) :
    decode (fun j => deriv (fun s => bodyDent u s n j) 0) i =
      deriv (fun s => nativeEnergy (bodyHistory u s n) (bodyHistory u s (n+1)) i) 0 := by
  have e := measured_body u hu decay n
  simp only [decode,(e.1 _).deriv,(e.2 _).deriv,FlatClock.L,radialLaplacian,
    Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem point_calibration (n : ℕ) :
    (∀ i, decode (fun j => deriv (fun s => relativeDent s n j) 0) i =
      deriv (fun s => nativeEnergy (history s n) (history s (n+1)) i) 0) ∧
    Tendsto (fun i => latticeRadius i * deriv (fun s => relativeDent s n i) 0)
      cofinite (𝓝 ((12*D/χref)/(4*Real.pi*(12*D)))) := by
  obtain ⟨x,y,z⟩ := measured_point_response n
  refine ⟨fun i => ?_,z⟩
  simp only [(x _).deriv,(y _).deriv]
  have l : FlatClock.L (fun j => c19SliceKernel j/χref) i = FlatClock.L c19SliceKernel i/χref := by
    unfold FlatClock.L radialLaplacian
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [decode,l,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
  split <;> ring

/-- Fractional magnitude deficit at release. -/
def observed (q s : ℝ) (i : Dent.Site) :=
  1 - V37CycleClockLoad.clock (state (path q s 2)) i / (χref/19)

/-- Squared relative magnitude after a real-axis displacement. -/
def ratio (x : ℝ) := 1-2*b*x+x^2

theorem norm_sub (z : ℂ) (hz : wt z = 1) (A B : ℝ) :
    wt ((A:ℂ)*z-B) = A^2-2*A*B*z.re+B^2 := by
  simp only [wt,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im] at hz ⊢
  linear_combination A^2*hz

theorem wc (x : ℝ) : wt ((r:ℂ)*(z-x)) = r^2*ratio x := by
  have e := norm_sub z wz 1 x
  rw [Complex.ofReal_one,one_mul] at e
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,e,show z.re = b by rfl,ratio]; ring

theorem read (q s i) : observed q s i = 1-Real.sqrt (ratio (shift q (mark i s))) := by
  unfold observed
  rw [release]
  change 1-Real.sqrt (density (cz _))/19/(χref/19) = _
  rw [den_c,show (after q s).c i = (r:ℂ)*(z-shift q (mark i s)) by rfl,wc,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq (by unfold r; norm_num)]
  unfold r; ring

theorem shift0 (q) : shift q 0 = 0 := by unfold shift; ring

theorem ordinary (q s i) (e : i ≠ O) : observed q s i = 0 := by
  simp [read,mark,e,shift0,ratio]

theorem central (q s) :
    decode (observed q s) O = 48*D*(1-Real.sqrt (ratio (shift q s))) := by
  have step (d) : observed q s (nb O d) = 0 := ordinary _ _ _ (face0 d)
  unfold decode FlatClock.L radialLaplacian
  simp only [← show nb = infiniteGeometry.neighbor from rfl,step,sub_zero,normalizedWeight,
    ← Finset.sum_mul,← Finset.sum_div,total_weight]
  rw [read,show mark O s = s by simp [mark]]
  ring

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Substrate intensity at a given displacement. -/
def Y (x : ℝ) := r^2 * ratio x

/-- Material coefficient in the forward difference. -/
def U (x : ℝ) := 1-h^2*(Y x+bath)

/-- Substrate coefficient before adding the spring contribution. -/
def V (x : ℝ) := 1-h^2*(bath+w (Y x))

/-- Substrate difference factor including the neighboring spring. -/
def J (x : ℝ) := 1+(V x-48*h^2)*x

/-- Squared material increment in the central energy measurement. -/
def pk (q s x : ℝ) := bath*((U x*a-1-s)^2+j*(U x-q*s)^2)

/-- Squared substrate increment in the central energy measurement. -/
def ck (x : ℝ) := r^2*(V x^2-2*V x*J x*b+J x^2)

/-- Local potential at the reference material intensity. -/
def well (y : ℝ) := (y-361)^6/(4*19^8)+y*bath/2+bath^2/4

/-- Expanded central energy including the assigned bonds. -/
def meter (q s : ℝ) :=
  let x := shift q s
  (pk q s x+ck x)/(2*h^2)+well (Y x)+12*r^2*x^2

/-- Energy from the gravity library on the release layer and its successor. -/
def actual (q s : ℝ) := nativeEnergy (state (path q s 2)) (state (path q s 3)) O

theorem wpP : wt (P*wave) = bath := by
  rw [wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,wp,← p2]; ring

theorem readP (q s : ℝ) :
    wt ((advance (hit q s) (after q s)).p O - (after q s).p O) = pk q s (shift q s) := by
  have eq : (advance (hit q s) (after q s)).p O - (after q s).p O =
      (P:ℂ)*((U (shift q s):ℂ)*wave-boost q s) := by
    simp only [advance,after,hit,show mark O s = s by simp [mark],wpP,wc,U,Y]
    push_cast; ring
  rw [eq,wt,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,boost,pk,← im2,show wave.re = a by rfl]
  rw [← p2]
  ring

theorem readC (q s : ℝ) :
    wt ((advance (hit q s) (after q s)).c O - (after q s).c O) = ck (shift q s) := by
  have eq : (advance (hit q s) (after q s)).c O - (after q s).c O =
      (r:ℂ)*((V (shift q s):ℂ)*z-J (shift q s)) := by
    simp only [advance,atCenter]
    simp only [after,hit,show mark O s = s by simp [mark],wpP,wc,J,V,Y]
    push_cast; ring
  rw [eq,wt,Complex.normSq_mul,Complex.normSq_ofReal,← wt,norm_sub z wz,show z.re = b by rfl,ck]
  ring

theorem spring (q s) :
    ∑ d, c19Weight d/2 * wt ((after q s).c (nb O d)-(after q s).c O) =
      12*r^2*shift q s^2 := by
  have eq (d) : (after q s).c (nb O d)-(after q s).c O = ((r*shift q s:ℝ):ℂ) := by
    simp [after,mark,face0,shift0]; ring
  simp only [eq,wt,Complex.normSq_ofReal,← Finset.sum_mul,← Finset.sum_div,total_weight]
  ring

theorem measured (q s) : actual q s = meter q s := by
  have e : path q s 3 = advance (hit q s) (after q s) := by
    rw [← release]; rfl
  rw [actual,e,release,bill,readP,readC,spring]
  simp only [after,show mark O s = s by simp [mark],wc,wpP,meter,well,Y]

end Dent.Inference

namespace Dent.Inference
open LeanEinstein LeanEinstein.V37Substrate Stage1Native Stage1Native.SharedAction
open LeanEinstein.Stage2 Filter
open scoped LeanEinstein.Stage2 BigOperators ComplexConjugate Topology

/-- Launch derivative of the displacement at zero. -/
def dx := 2*h^2*bath

/-- Launch derivative of the substrate intensity at zero. -/
def dy := r^2*(-2*b*dx)

/-- Launch derivative of the material difference coefficient at zero. -/
def du := -h^2*dy

/-- Launch derivative of the substrate difference coefficient at zero. -/
def dv := -h^2*Stage2.slope*dy

/-- Launch derivative of the spring-adjusted factor at zero. -/
def dj := (1-h^2*(bath+w (r^2))-48*h^2)*dx

/-- Unperturbed material coefficient. -/
def u₀ := 1-h^2*(r^2+bath)

/-- Unperturbed substrate coefficient. -/
def v₀ := 1-h^2*(bath+w (r^2))

/-- Slope of the squared material increment. -/
def pRate (q : ℝ) := bath*(2*(u₀*a-1)*(du*a-1)+j*2*u₀*(du-q))

/-- Slope of the squared substrate increment. -/
def cRate := r^2*(2*v₀*dv-2*(dv+v₀*dj)*b+2*dj)

/-- Slope of the independent central energy reading. -/
def eRate (q : ℝ) := (pRate q+cRate)/(2*h^2) +
  (6*(r^2-361)^5*dy/(4*19^8)+dy*bath/2)

/-- Slope returned by the static estimator. -/
def inferredRate := 48*D*b*dx

theorem dShift (q) : HasDerivAt (shift q) dx 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have k := ((((t.const_add 1).pow 2).add ((t.pow 2).const_mul (j*q^2))).sub_const 1).const_mul
    (h^2*bath)
  convert k using 1
  · rfl
  unfold dx; ring

theorem dRatio (q) : HasDerivAt (fun s => ratio (shift q s)) (-2*b*dx) 0 := by
  have t := dShift q
  convert ((t.const_mul (2*b)).const_sub 1).add (t.pow 2) using 1
  · rfl
  rw [shift0]; ring

theorem dDecode (q) :
    HasDerivAt (fun s => decode (observed q s) O) inferredRate 0 := by
  have z : ratio (shift q 0) = 1 := by rw [shift0]; unfold ratio; ring
  have k := ((dRatio q).sqrt (by rw [z]; norm_num) |>.const_sub 1).const_mul (48*D)
  simp only [central]
  convert k using 1
  rw [z,Real.sqrt_one]; unfold inferredRate; ring

theorem dY (q) : HasDerivAt (fun s => Y (shift q s)) dy 0 :=
  (dRatio q).const_mul _

theorem dU (q) : HasDerivAt (fun s => U (shift q s)) du 0 := by
  convert (((dY q).add_const bath).const_mul (h^2)).const_sub 1 using 1
  · rfl
  unfold du; ring

theorem yZero (q) : Y (shift q 0) = r^2 := by rw [shift0]; unfold Y ratio; ring

theorem dV (q) : HasDerivAt (fun s => V (shift q s)) dv 0 := by
  have m := ((((dY q).sub_const (19^2)).pow 5).const_mul 3).div_const (19^8)
  convert ((m.const_add bath).const_mul (h^2)).const_sub 1 using 1
  · rfl
  rw [yZero]; unfold dv Stage2.slope r; ring

theorem dJ (q) : HasDerivAt (fun s => J (shift q s)) dj 0 := by
  convert (((dV q).sub_const (48*h^2)).mul (dShift q)).const_add 1 using 1
  · rfl
  rw [V,yZero,shift0,dj]; ring

end Dent.Inference
