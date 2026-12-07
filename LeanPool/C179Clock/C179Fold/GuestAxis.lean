/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.GuestPowers

/-! Construct an actual real projective change of axis (not a hypothesized
diagonalizer), and transfer strict monotonicity from the dilation calculation. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem ordered_roots (t : ℝ) (h : 4 < t ^ 2) :
    ∃ l m : ℝ, l+m=t ∧ l*m=1 ∧ l≠m ∧ 1<l/m := by
  let s := Real.sqrt (t^2-4)
  have hs : 0<s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s^2=t^2-4 := Real.sq_sqrt (by linarith)
  let l := (t+s)/2; let m := (t-s)/2
  have sum : l+m=t := by dsimp [l,m]; ring
  have prod : l*m=1 := by dsimp [l,m]; nlinarith
  have ne : l≠m := by dsimp [l,m]; linarith
  have hmn : m≠0 := by intro he; simp [he] at prod
  have hln : l≠0 := by intro he; simp [he] at prod
  have hrat : 0 < l / m := by
    rw [div_eq_mul_inv, show m⁻¹ = l from (eq_inv_of_mul_eq_one_left prod).symm]
    exact mul_self_pos.mpr hln
  rcases lt_or_gt_of_ne (show l/m≠1 by simpa [div_eq_iff hmn] using ne) with hl|hr
  · refine ⟨m,l,by rwa [add_comm],by rwa [mul_comm],ne.symm,?_⟩
    simpa using (one_lt_inv₀ hrat).mpr hl
  · exact ⟨l,m,sum,prod,ne,hr⟩

private theorem cyclic_vector (a b c d : ℝ) (hd : a * d - b * c = 1) (ht : 4 < (a + d) ^ 2) :
    ∃ x y : ℝ, x * (c * x + d * y) - y * (a * x + b * y) ≠ 0 := by
  by_cases hc : c=0
  · by_cases hb : b=0
    · have hne : d ≠ a := by
        intro he
        rw [he] at ht hd
        rw [hb, hc] at hd
        nlinarith
      exact ⟨1, 1, by simpa [hb, hc] using sub_ne_zero.mpr hne⟩
    · use 0,1; simpa using hb
  · use 1,0; simpa using hc

private theorem intertwining (a b c d x y l m : ℝ) (hd : a * d - b * c = 1)
    (hs : l + m = a + d) (hp : l * m = 1) :
    let X := a*x+b*y
    let Y := c*x+d*y
    !![a,b;c,d] * !![X-m*x,X-l*x;Y-m*y,Y-l*y] =
      !![X-m*x,X-l*x;Y-m*y,Y-l*y] * !![l,0;0,m] := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (a*x+b*y)*(-hs) + x*(hp-hd)
  · linear_combination (a*x+b*y)*(-hs) + x*(hp-hd)
  · linear_combination (c*x+d*y)*(-hs) + y*(hp-hd)
  · linear_combination (c*x+d*y)*(-hs) + y*(hp-hd)

private theorem diag_scale (l m : ℝ) (hp : l * m = 1) (hr : 0 < l / m) (z : ℍ) :
    let D : RGL := GeneralLinearGroup.mkOfDetNeZero !![l,0;0,m] (by simp [Matrix.det_fin_two,hp])
    D • z=scalePt (l/m) hr z := by
  dsimp only
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by simp [GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,hp])]
  have value : (l : ℂ) * (z : ℂ) / (m : ℂ) = ⟨l / m * z.re, l / m * z.im⟩ := by
    apply Complex.ext <;> simp
      [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    all_goals field_simp [show m ≠ 0 by intro he; simp [he] at hp]
  simpa [num, denom, scalePt] using value

/-- From a positive displacement gap and a determinant-one representative,
construct the two real eigenlines and a coordinate change with multiplier r>1. -/
theorem axis_of_gap (g : RGL) (hd : g.det.val = 1)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ z : ℍ, ε≤dist z (g • z)) :
    ∃ (P : RGL) (r : ℝ) (hr : 0<r), 1<r ∧ ∀ z : ℍ, g • (P • z)=P • (scalePt r hr z) := by
  let a := g 0 0; let b := g 0 1; let c := g 1 0; let d := g 1 1
  have detg : a*d-b*c=1 := by simpa [GeneralLinearGroup.val_det_apply,Matrix.det_fin_two,a,b,c,d]
    using hd
  have H := A62U5.MatrixJoin.discr_pos (a+d) 1 (by norm_num) (by
    intro z hz he
    apply not_gap_of_unit_root g (by simp [hd]) hz _ hε hg
    simp [Matrix.det_fin_two]
    dsimp [a,d] at he; push_cast at he
    have det' := congrArg (fun r : ℝ => (r:ℂ)) detg
    dsimp [a,b,c,d] at det'; push_cast at det'
    linear_combination he+det')
  have tpos : 4<(a+d)^2 := by linarith
  obtain ⟨l,m,hs,hp,hne,hr⟩ := ordered_roots (a+d) tpos
  obtain ⟨x,y,hcyc⟩ := cyclic_vector a b c d detg tpos
  let X := a*x+b*y
  let Y := c*x+d*y
  let M : Mat2 ℝ := !![X-m*x,X-l*x;Y-m*y,Y-l*y]
  have dm : M.det≠0 := by
    have H : M.det=(l-m)*(x*Y-y*X) := by simp [M,Matrix.det_fin_two]; ring
    rw [H]; exact mul_ne_zero (sub_ne_zero.mpr hne) hcyc
  let P : RGL := GeneralLinearGroup.mkOfDetNeZero M dm
  let D : RGL := GeneralLinearGroup.mkOfDetNeZero !![l,0;0,m] (by simp [Matrix.det_fin_two,hp])
  have GM : g.val=!![a,b;c,d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have GD : g*P=P*D := by
    apply Units.ext
    change g.val*M=M*!![l,0;0,m]
    rw [GM]; exact intertwining a b c d x y l m detg hs hp
  refine ⟨P,l/m,by linarith,hr,?_⟩
  intro z; rw [←mul_smul,GD,mul_smul,diag_scale l m hp (by linarith)]

end
end A62U5.Deck
