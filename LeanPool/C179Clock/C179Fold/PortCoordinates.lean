/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.PoleFactors
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Actual normalized Poincaré cosh in the four physical port coordinates,
followed by a denominator-cleared Chebyshev recurrence. -/

@[expose] public section

namespace A62U5.Verify
open scoped UpperHalfPlane MatrixGroups
open UpperHalfPlane
noncomputable section

/-- The polynomial numerator for the cosh distance after a normalized matrix action. -/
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

/-- The denominator-cleared Chebyshev recurrence starting from `1` and `u`. -/
def clearedT {A : Type*} [CommRing A] (u d : A) : ℕ → A
  | 0 => 1
  | 1 => u
  | n+2 => 2*u*clearedT u d (n+1) - d^2*clearedT u d n

theorem map_clearedT {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (u d : A) (j : ℕ) : f (clearedT u d j) = clearedT (f u) (f d) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [clearedT]
  | one => rfl
  | more n h0 h1 => simp [clearedT,h0,h1,map_ofNat]

theorem clearedT_zero_den {A : Type*} [CommRing A] (u : A) (n : ℕ) :
    clearedT u 0 (n+1) = 2^n*u^(n+1) := by
  induction n with
  | zero => simp [clearedT]
  | succ n ih =>
    change clearedT u 0 (n+2) = _
    rw [clearedT,ih]; simp only
      [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_zero]
    ring

theorem clearedT_cosh (u d x : ℝ) (hu : u = d * Real.cosh x) (j : ℕ) :
    clearedT u d j = d^j * Real.cosh (j*x) := by
  subst u
  induction j using Nat.twoStepInduction with
  | zero => simp [clearedT]
  | one => simp [clearedT]
  | more n h0 h1 =>
    have hrec := congrArg (Polynomial.eval (Real.cosh x)) (Polynomial.Chebyshev.T_add_two ℝ (n:ℤ))
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
      Polynomial.Chebyshev.T_real_cosh] at hrec
    push_cast at hrec ⊢
    rw [clearedT,h0,h1]
    push_cast
    rw [hrec]; simp only [pow_succ]; ring

end


end A62U5.Verify
