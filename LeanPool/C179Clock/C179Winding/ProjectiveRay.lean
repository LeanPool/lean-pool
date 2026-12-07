/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import Mathlib.Tactic.LinearCombination

/-! # Projective Ray

Support for the physical clock synchronization theorem. -/

@[expose] public section
noncomputable section
namespace C179Winding.ProjectiveRay
open A62U5.Deck Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
/-- Two-by-two matrices over the entry type. -/
abbrev Mat2 (F : Type*) := Matrix (Fin 2) (Fin 2) F
/-- The numerator of the port-distance cosh in the projective-ray variables. -/
def topQ {A : Type*} [CommRing A] (a b c d x h y k : A) : A :=
  (a*y+b-x*(c*y+d))^2 + k^2*(a-x*c)^2 + h^2*((c*y+d)^2+(c*k)^2)

private theorem ratio_identity (a b c d x h y k : ℝ) (hn : (a * d - b * c) ^ 2 = 1)
    (hh : h ≠ 0) (hk : k ≠ 0) (ht : (c * y + d) ^ 2 + (c * k) ^ 2 ≠ 0) :
    let m := (c*y+d)^2+(c*k)^2
    let l := (a*y+b)*(c*y+d)+a*c*k^2
    ((x-l/m)^2+h^2+(k/m)^2)/(2*h*(k/m)) = topQ a b c d x h y k/(2*h*k) := by
  dsimp only
  generalize heM : (c*y+d)^2+(c*k)^2 = m at ht ⊢
  generalize heL : (a*y+b)*(c*y+d)+a*c*k^2 = l
  have he : (x*m-l)^2+h^2*m^2+k^2 = topQ a b c d x h y k*m := by
    rw [←heM,←heL]; unfold topQ; linear_combination -k^2 * hn
  calc
    _ = ((x*m-l)^2+h^2*m^2+k^2)/(2*h*k*m) := by field_simp [hh,hk,ht]
    _ = _ := by rw [he]; field_simp [hh,hk,ht]

theorem actual_port_ratio (g : GL (Fin 2) ℝ) (hn : |g.det.val| = 1) (u v : ℍ) :
    Real.cosh (dist u (g • v)) =
      topQ (g 0 0) (g 0 1) (g 1 0) (g 1 1) u.re u.im v.re v.im / (2*u.im*v.im) := by
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  have hdet : (a*d-b*c)^2=1 := by
    have h := congrArg (·^2) hn
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,a,b,c,d] using h
  have hm : Complex.normSq (denom g v)=(c*v.re+d)^2+(c*v.im)^2 := by
    simp [denom,c,d,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hn0 := normSq_denom_ne_zero g (show (v:ℂ).im ≠ 0 from v.im_ne_zero)
  have hreal : (g • v).re = ((a*v.re+b)*(c*v.re+d)+a*c*v.im^2)/((c*v.re+d)^2+(c*v.im)^2) := by
    rw [re_smul,Complex.div_re,hm]
    simp [num,denom,a,b,c,d,Complex.mul_re,Complex.mul_im]
    ring
  rw [cosh_dist',hreal,im_smul_eq_div_normSq,hn,one_mul,hm]
  exact ratio_identity a b c d _ _ _ _ hdet u.im_ne_zero v.im_ne_zero (hm ▸ hn0)
/-- View a real two-by-two matrix as a complex matrix by coercing each entry. -/
def complexify : Mat2 ℝ →ₗ[ℝ] Mat2 ℂ where
  toFun G i j := (G i j : ℂ)
  map_add' G H := by ext i j; exact Complex.ofReal_add _ _
  map_smul' r G := by ext i j; exact Complex.ofReal_mul _ _

@[simp] theorem complexify_apply (G : Mat2 ℝ) (i j : Fin 2) : complexify G i j = (G i j : ℂ) := rfl
theorem discr_pos (a d : ℝ) (hd : d ^ 2 = 1)
    (noRoot : ∀ z : ℂ, Complex.normSq z=1 → z^2-(a:ℂ)*z+(d:ℂ)≠0) :
    0<a^2-4*d := by
  by_contra! h
  have he : d=1 := by
    have hfac : (d-1)*(d+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with s|s
    · linarith
    · nlinarith [sq_nonneg a]
  subst d
  let z : ℂ := ⟨a/2, Real.sqrt (1-(a/2)^2)⟩
  have hr : 0≤1-(a/2)^2 := by nlinarith
  have hsq := Real.sq_sqrt hr
  apply noRoot z
  · change a/2*(a/2) + Real.sqrt (1-(a/2)^2)*Real.sqrt (1-(a/2)^2)=1
    nlinarith
  · simp only [pow_two] at hsq
    apply Complex.ext <;> simp [z,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
theorem unit_root_trace {t d : ℝ} (hd : |d| = 1) {z : ℂ} (hz : Complex.normSq z = 1)
    (hp : z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0) : |t^2-4*d|+t^2=4 := by
  have H : z + (d:ℂ)*starRingEnd ℂ z = (t:ℂ) := by
    have hz' : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj,hz]; norm_num
    linear_combination (starRingEnd ℂ z)*hp - (z-t)*(hz' : z * starRingEnd ℂ z = 1)
  have hre : z.re + d * z.re = t := by
    simpa [Complex.mul_re] using congrArg Complex.re H
  have hs : z.re^2 + z.im^2 = 1 := by simpa [Complex.normSq_apply,pow_two] using hz
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hd with he|he
  · rw [he] at hre ⊢
    have ht : t=2*z.re := by linarith
    rw [ht]
    rw [abs_of_nonpos (by nlinarith [sq_nonneg z.im] : (2*z.re)^2 - 4*1 ≤ 0)]
    ring
  · rw [he] at hre ⊢
    have ht : t=0 := by linarith
    norm_num [ht]

private theorem center_identity (a b c d v : ℝ) (hc : c ≠ 0) (hv : v ≠ 0) :
    let x := (a-d)/(2*c)
    let y := v/(2*|c|)
    let D := (a+d)^2-4*(a*d-b*c)
    8*v^2*(topQ a b c d x y x y/(2*y*y)) =
      D^2+2*(a+d)^2*v^2+v^4 := by
  dsimp only
  rcases lt_or_gt_of_ne hc with h|h <;> simp only [abs_of_neg, abs_of_pos, h,topQ] <;>
    field_simp [hc,hv] <;> ring

/-- At a root of unit modulus there is no strictly positive uniform
lower bound on the hyperbolic displacement of the matrix. -/
theorem not_gap_of_unit_root (g : RGL) (hn : |g.det.val| = 1) {z : ℂ} (hz : Complex.normSq z = 1)
    (hroot : (complexify g.val - z • (1 : Mat2 ℂ)).det = 0)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ w : ℍ, ε ≤ dist w (g • w)) : False := by
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  let t := a+d; let D := t^2-4*(a*d-b*c)
  have hd : |a*d-b*c|=1 := by simpa
    [a,b,c,d,Matrix.GeneralLinearGroup.val_det_apply,Matrix.det_fin_two] using hn
  have charEq : z^2-(t:ℂ)*z+((a*d-b*c:ℝ):ℂ)=0 := by
    simp [Matrix.det_fin_two] at hroot
    dsimp [t,a,b,c,d]; push_cast
    linear_combination hroot
  have rootId : |D|+t^2=4 := unit_root_trace hd hz charEq
  let C := Real.cosh ε
  have Cgt : 1<C := Real.one_lt_cosh.mpr hε.ne'
  have lower (x y : ℝ) (hy : 0<y) : C ≤ topQ a b c d x y x y/(2*y*y) := by
    let w : ℍ := ⟨⟨x,y⟩,hy⟩
    have ge := Real.cosh_le_cosh.mpr (show |ε| ≤ |dist w (g • w)| by
      rw [abs_of_pos hε,abs_of_nonneg dist_nonneg]; exact hg w)
    rw [actual_port_ratio g hn] at ge
    exact ge
  by_cases hc : c=0
  · have hD : D=(a-d)^2 := by dsimp [D,t]; rw [hc]; ring
    rw [hD,abs_of_nonneg (sq_nonneg _)] at rootId
    have had : a^2+d^2=2 := by dsimp [t] at rootId; linarith only [rootId,show
      (a-d)^2+(a+d)^2=2*(a^2+d^2) by ring]
    let s := Real.sqrt (C-1)
    have hs : 0<s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s^2=C-1 := Real.sq_sqrt (by linarith)
    let y := (|b|+1)/s
    have hy : 0<y := by dsimp [y]; positivity
    have hsy : s*y=|b|+1 := by dsimp [y]; field_simp
    have hy2 : (C-1)*y^2=(|b|+1)^2 := by rw [←hs2,←mul_pow,hsy]
    have H := (le_div_iff₀ (by positivity : 0<2*y*y)).mp (lower 0 y hy)
    simp [topQ,hc] at H
    have R : b^2 < (|b|+1)^2 := by nlinarith [sq_abs b,abs_nonneg b]
    nlinarith [congrArg (·* y^2) had,show 0 < (C-1)*y^2 by positivity]
  · have centered (v : ℝ) (hv : 0<v) : 8*v^2*C ≤ D^2+2*t^2*v^2+v^4 := by
      rw [←center_identity a b c d v hc hv.ne']
      exact mul_le_mul_of_nonneg_left (lower _ _ (by positivity)) (by positivity)
    by_cases hD : D=0
    · rw [hD,abs_zero,zero_add] at rootId
      let v := Real.sqrt (C-1)
      have hv : 0<v := Real.sqrt_pos.mpr (by linarith)
      have hv2 : v^2=C-1 := Real.sq_sqrt (by linarith)
      have H := centered v hv
      rw [hD,rootId,show v^4=(v^2)^2 by ring,hv2] at H
      nlinarith [sq_pos_of_pos (sub_pos.mpr Cgt)]
    · let v := Real.sqrt |D|
      have hv : 0<v := Real.sqrt_pos.mpr (abs_pos.mpr hD)
      have hv2 : v^2=|D| := Real.sq_sqrt (abs_nonneg _)
      have H := centered v hv
      rw [show v^4=(v^2)^2 by ring,hv2,←sq_abs D] at H
      nlinarith [mul_pos (abs_pos.mpr hD) (sub_pos.mpr Cgt),congrArg (·*|D|) rootId]
private def q (u v : ℍ) (A : Mat2 ℝ) := topQ (A 0 0) (A 0 1) (A 1 0) (A 1 1) u.re u.im v.re v.im

private theorem square_identity (u v : ℍ) (A B : Mat2 ℝ) (t : ℝ) :
    q u v ((t^2-1) • A-t • B)-q u v B =
      (t^2-1)*(q u v (t • A-B)-q u v A) := by
  simp only [q,topQ,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem cayley_two (g : RGL) (hg : g.det.val = 1) :
    (g^2).val=g.val.trace • g.val-1 := by
  have h : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa [GeneralLinearGroup.val_det_apply,det_fin_two]
    using hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two]
    <;> linarith

private theorem cayley_three (g : RGL) (hg : g.det.val = 1) :
    (g^3).val=(g.val.trace^2-1) • g.val-g.val.trace • (1:Mat2 ℝ) := by
  rw [show 3=2+1 by decide,pow_succ,Units.val_mul,cayley_two g hg,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,←Units.val_mul,←pow_two,cayley_two g hg,smul_sub,smul_smul]
  rw [sub_smul,one_smul,pow_two]
  abel

/-- The trace coefficient is tr(g)^2-1. No eigenbasis, axis, or distinctness
premise enters this recurrence, which even holds for parabolic or elliptic g. -/
theorem powers_fourpoint (g : RGL) (hg : g.det.val = 1) (u v : ℍ) (k : ℕ) :
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
    (g.val.trace^2-1)*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) := by
  let w : ℍ := g^k • v
  have ep (i : ℕ) : g^(k+i) • v=g^i • w := by rw [Nat.add_comm,pow_add,mul_smul]
  have valAt (i : ℕ) : Real.cosh (dist u (g^i • w))=q u w (g^i).val/(2*u.im*w.im) :=
    actual_port_ratio _ (by simp only [map_pow,Units.val_pow_eq_pow_val,hg,one_pow,abs_one]) _ _
  rw [ep 3,ep 2,ep 1]
  change _- Real.cosh (dist u w)=_
  have at0 : Real.cosh (dist u w)=q u w (1:Mat2 ℝ)/(2*u.im*w.im) := by simpa using valAt 0
  rw [valAt,valAt,valAt,at0,pow_one,cayley_two g hg,cayley_three g hg]
  linear_combination (1/(2*u.im*w.im)) * square_identity u w g.val 1 g.val.trace

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- An arbitrary positive PGL guest, not assumed normalized and not necessarily
fixed before the host ports. -/
theorem guest_trace (g : PGL(2,ℝ)) (hg : ProjGenLinGroup.signDet g=1) :
    ∃ τ : ℝ, ∀ u v : ℍ, ∀ k : ℕ,
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
      τ*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) := by
  obtain ⟨G,hn,hG⟩ := exists_normalized g
  have hs := congrArg Units.val hg
  rw [←hG,ProjGenLinGroup.val_signDet_mk] at hs
  have hd : G.det.val=1 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hn with h|h
    · exact h
    · rw [h] at hs; norm_num at hs
  refine ⟨G.val.trace^2-1,?_⟩
  intro u v k
  simp only [←hG,←map_pow,pglMk_smul]
  exact powers_fourpoint G hd u v k

end C179Winding.ProjectiveRay
