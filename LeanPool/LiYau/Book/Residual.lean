/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.PairTest

/-! # The weak heat equation tested across the spine -/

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
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem dt_page (h : 0 < t) (x : Point N d) (j : Fin N) (a : v ∈ upper d) :
    dt t x (fold j v) =
      eye x.idx j * rate d t (dist v x.flat ^ 2) +
        R x.idx j * rate d t (dist v (mirror x.flat) ^ 2) := by
  have e (s : ℝ) : heat s x (fold j v) = eye x.idx j * bell s x.flat v +
      R x.idx j * bell s (mirror x.flat) v := by
    rw [row_image s x j (show 0 < v.snd from a).le]
    by_cases q : x.idx = j <;> simp [eye,imageSum,q]
  apply (dt_deriv h x (fold j v)).unique
  simp_rw [e]
  exact ((gauss_deriv d h _).const_mul _).add ((gauss_deriv d h _).const_mul _)

theorem residual_flip (l : LipschitzWith K f) (t : ℝ) (u : Flat d) (i j : Fin N) :
    ∀ᵐ v ∂half d, residual t u (f ∘ pair i j) (mirror v) =
      residual t (mirror u) (f ∘ pair j i) v := by
  have b : bell t u ∘ mirror = bell t (mirror u) := funext (bell_flip t u)
  have e : (f ∘ pair i j) ∘ mirror = f ∘ pair j i :=
    funext fun v => congrArg f (pair_flip i j v)
  filter_upwards [ae_restrict_of_ae (mirror_preserves.quasiMeasurePreserving.ae
    (l.comp (pair_lip i j)).ae_differentiableAt)] with v hv
  rw [residual,residual,mirror_swap,mirror_inner
    ((bell_smooth t u).differentiable (by simp) (mirror v)) hv,b,e,
    Function.comp_apply,pair_flip,Function.comp_apply]

/-- The time-derivative and energy terms in the weak heat equation for a book row. -/
def errorTerm (t : ℝ) (x : Point N d) (f : Point N d → ℝ) (y : Point N d) :=
  dt t x y * f y + inner ℝ (grad (heat t x) y) (grad f y)

theorem error_page (h : 0 < t) (x : Point N d) (l : LipschitzWith K f) (j : Fin N) :
    ∀ᵐ v ∂half d, errorTerm t x f (fold j v) =
      (if x.idx = j then residual t x.flat (f ∘ fold x.idx) v else 0) +
      R x.idx j * residual t x.flat (f ∘ pair x.idx j) (mirror v) := by
  filter_upwards [residual_flip l t x.flat x.idx j,
    ae_restrict_mem (upper_open d).measurableSet] with v hv a
  rw [errorTerm,dt_page h x j a,row_grad t x j a,hv,residual,residual,
    pair_gradient f j x.idx a,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have z := (pair_germ f j x.idx a).eq_of_nhds
  rw [z]
  by_cases e : x.idx = j
  · subst j
    rw [ite_eq_left rfl,← grad_fold f x.idx a]
    simp only [eye,ite_true,Function.comp_apply]
    ring
  simp only [eye,e,ite_false,Function.comp_apply]
  ring

theorem weak_equation (p : 2 ≤ N) (h : 0 < t) (x : Point N d)
    (l : LipschitzWith K f) (k : HasCompactSupport f) :
    (∫ y, errorTerm t x f y ∂μ N d) = 0 := by
  obtain ⟨a,_,j⟩ := lip_mem l k
  have m : MemLp (grad f) 2 (μ N d) := (Lp.memLp _).ae_eq j
  have y : Integrable (errorTerm t x f) (μ N d) :=
    ((dt_mem p h x).integrable_mul (l.continuous.memLp_of_hasCompactSupport k (p := 2))).add
      (inner_int (row_grad_mem h x) m)
  have c (i j : Fin N) := residual_int h x.flat (l.comp (pair_lip i j)) (pair_compact i j k)
  rw [unfold_integral x.idx y (c x.idx x.idx).integrableOn (c x.idx) _ (error_page h x l)]
  · apply Finset.sum_eq_zero
    intro j _
    rw [euclid_heat h x.flat (l.comp (pair_lip x.idx j)) (pair_compact _ _ k),mul_zero]
  intro j
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet] with v hv
  have e := pair_germ f x.idx j hv
  rw [residual,residual,e.eq_of_nhds,e.gradient_eq]

end
end LiYau.Book
