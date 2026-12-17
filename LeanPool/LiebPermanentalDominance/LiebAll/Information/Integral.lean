/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Square
import Mathlib.Tactic.LinearCombination

/-! # Integrating the completed square along the interpolation path -/

public section
namespace Lieb.Information
open Matrix Finset MeasureTheory
open scoped ComplexOrder

variable {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {c t : ℝ}

theorem expansion {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (ha : A.IsHermitian) (hd : ∀ i, A i i = 1) (i : Fin (n + 1)) (t : ℝ) :
    (pathMat A t).permanent = (delMat i (pathMat A t)).permanent +
      (t : ℂ) * ∑ j, star (offCol A i j) * permHessian (pathMat A t) (i.succAbove j) i := by
  rw [permanent_eq_sum_minor _ i, Fin.sum_univ_succAbove _ i, pathMat_apply_self hd, one_mul,
    mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pathMat_apply_ne _ _ (Fin.succAbove_ne i j).symm, offCol, ha.apply, mul_assoc]
  rfl

namespace Model

omit [DecidableEq κ] in
theorem mixed_integral {b : Matrix (Fin (n + 1)) κ ℂ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : Model c b (pathMat A t)) (hc : 0 < c)
    (ha : A.IsHermitian) (hd : ∀ i, A i i = 1) (i : Fin (n + 1)) :
    Integrable (fun z => (mixed c (b *ᵥ z) i (offCol A i)).re) (stdComplexGaussian κ) ∧
    t * (∫ z, (mixed c (b *ᵥ z) i (offCol A i)).re ∂stdComplexGaussian κ) =
      (pathMat A t).permanent.re - (delMat i (pathMat A t)).permanent.re := by
  have hi (j : Fin n) := (h.minor hc (i.succAbove j) i).1.const_mul (star (offCol A i j))
  have hs : Integrable (fun z => mixed c (b *ᵥ z) i (offCol A i)) (stdComplexGaussian κ) :=
    integrable_finsetSum _ fun j _ => hi j
  have he : (∫ z, mixed c (b *ᵥ z) i (offCol A i) ∂stdComplexGaussian κ) =
      ∑ j, star (offCol A i j) * permHessian (pathMat A t) (i.succAbove j) i := by
    unfold mixed
    rw [integral_finsetSum _ fun j _ => hi j]
    exact sum_congr rfl fun j _ => by rw [integral_const_mul, (h.minor hc _ _).2]
  have hr : (∫ z, (mixed c (b *ᵥ z) i (offCol A i)).re ∂stdComplexGaussian κ) =
      (∫ z, mixed c (b *ᵥ z) i (offCol A i) ∂stdComplexGaussian κ).re := integral_re hs
  refine ⟨hs.re, ?_⟩
  rw [hr, he, expansion ha hd i, Complex.add_re, Complex.re_ofReal_mul, add_sub_cancel_left]

variable {b : Matrix (Fin (n + 2)) κ ℂ} {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ}

omit [DecidableEq κ] in
theorem square_integral (h : Model c b (pathMat A t)) (hc : 0 < c)
    (ha : A.IsHermitian) (hd : ∀ i, A i i = 1) (i : Fin (n + 2))
    (hf : Integrable (fun z => correction c (erase b i *ᵥ z) (offCol A i))
      (stdComplexGaussian κ)) (a : ℝ) :
    t^2 * (∫ z, correction c (erase b i *ᵥ z) (offCol A i) ∂stdComplexGaussian κ) ≤
      (1 - 2*(t*a)) * ((pathMat A t).permanent.re - (delMat i (pathMat A t)).permanent.re) +
      (t*a)^2 * ((pathMat A t).permanent.re - c * (delMat i (pathMat A t)).permanent.re) := by
  obtain ⟨hq,eq⟩ := (h.drop i).quadratic hc (offCol A i)
  obtain ⟨hm,em⟩ := h.mixed_integral hc ha hd i
  obtain ⟨hw,ew⟩ := h.weigh hc
  obtain ⟨hdw,ed⟩ := (h.drop i).weigh hc
  have hs := integral_mono hf
    ((hq.sub (hm.const_mul (2*a))).add ((hw.sub (hdw.const_mul c)).const_mul (a^2)))
    (fun z => correction_le hc (b *ᵥ z) i (offCol A i) a)
  have hq' := hq.sub (hm.const_mul (2*a))
  have hw' := (hw.sub (hdw.const_mul c)).const_mul (a^2)
  simp only [Pi.sub_apply, Pi.add_apply] at hs
  simp only [Pi.sub_def] at hq' hw'
  rw [integral_add hq' hw', integral_sub hq (hm.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hw (hdw.const_mul _), integral_const_mul, ew, ed, eq] at hs
  have he := congrArg Complex.re (permanent_pathMat_eq_hessian ha hd t i)
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at he
  linear_combination t^2 * hs - he - 2*(t*a)*em

end Model
end Lieb.Information
