/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import LeanPool.LiYau.Book.Glued
public import LeanPool.LiYau.Book.Optimal

/-! # Intrinsic page gradients on the glued space -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}

/-- Differentiate on the Euclidean page selected by the point index. -/
def grad (f : Point N d → ℝ) (x : Point N d) := gradient (f ∘ fold x.idx) x.flat

theorem grad_fold (f : Point N d → ℝ) (i : Fin N) (a : u ∈ upper d) :
    grad f (fold i u) = gradient (f ∘ fold i) u := by
  rw [grad,fold_open i a,fold_mem i (show 0 < u.snd from a).le]

private theorem apply_chain {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → ℝ} {a : E} {b : F}
    {L : E →L[ℝ] F} {K : F →L[ℝ] ℝ} (h : HasFDerivAt g K b) (t : HasFDerivAt f L a)
    (e : f a = b) : HasFDerivAt (g ∘ f) (K.comp L) a := by
  subst b
  exact h.comp a t

theorem energy_gradient {f : Flat d → ℝ} (h : DifferentiableAt ℝ f u) :
    energy (fun z => f (toLp 2 z)) u.ofLp = ‖gradient f u‖^2 := by
  let L := (prodContinuousLinearEquiv 2 ℝ (Base d) ℝ).symm.toContinuousLinearMap
  have g : HasGradientAt f (gradient f u) u := h.hasFDerivAt.hasGradientAt
  have a : HasFDerivAt (fun z : Base d => f (toLp 2 (z,u.snd)))
      (innerSL ℝ (gradient f u).fst) u.fst := by
    let J := L.comp (ContinuousLinearMap.inl ℝ (Base d) ℝ)
    have t : HasFDerivAt (fun z => toLp 2 (z,u.snd)) J u.fst := by
      convert! J.hasFDerivAt.add_const (toLp 2 ((0:Base d),u.snd)) using 1
      ext1 z
      apply WithLp.ofLp_injective
      exact Prod.ext (add_zero z).symm (zero_add u.snd).symm
    have b := apply_chain g.hasFDerivAt t (by apply WithLp.ofLp_injective; rfl)
    convert! b using 1
    ext z
    rw [ContinuousLinearMap.comp_apply,InnerProductSpace.toDual_apply_apply,prod_inner_apply]
    change inner ℝ (gradient f u).fst z = inner ℝ (gradient f u).fst z +
      inner ℝ (gradient f u).snd 0
    simp
  have b : HasDerivAt (fun t => f (toLp 2 (u.fst,t))) (gradient f u).snd u.snd := by
    let J := L.comp (ContinuousLinearMap.inr ℝ (Base d) ℝ)
    have t : HasFDerivAt (fun z => toLp 2 (u.fst,z)) J u.snd := by
      convert! J.hasFDerivAt.add_const (toLp 2 (u.fst,(0:ℝ))) using 1
      ext1 z
      apply WithLp.ofLp_injective
      exact Prod.ext (zero_add u.fst).symm (add_zero z).symm
    have l := (apply_chain g.hasFDerivAt t (by apply WithLp.ofLp_injective; rfl)).hasDerivAt
    apply l.congr_deriv
    rw [ContinuousLinearMap.comp_apply,InnerProductSpace.toDual_apply_apply,prod_inner_apply]
    change inner ℝ (gradient f u).fst 0 + inner ℝ (gradient f u).snd 1 = _
    simp
  change ‖fderiv ℝ (fun z => f (toLp 2 (z,u.snd))) u.fst‖^2 +
    deriv (fun t => f (toLp 2 (u.fst,t))) u.snd ^ 2 = _
  rw [a.fderiv,b.deriv,innerSL_apply_norm,prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]

end
end LiYau.Book
