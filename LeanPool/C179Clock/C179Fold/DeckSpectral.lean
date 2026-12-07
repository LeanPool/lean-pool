/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.PhysicalFold

/-! The all-unit-circle test is a consequence of metric displacement. A
centered upper-half-plane chart treats elliptics, reflections and both
parabolic charts; in the parabolic case no fixed point in H² is assumed. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- A normalized real characteristic polynomial with a unit complex root.
The identity treats reflections and orientation-preserving roots together. -/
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

end
end A62U5.Deck
