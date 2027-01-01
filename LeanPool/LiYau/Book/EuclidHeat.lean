/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.EuclidParts
public import LeanPool.LiYau.Book.Laplacian

/-! # Weak heat equation for compact Lipschitz tests on Euclidean space -/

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

theorem inner_int {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F G : X → E}
    (a : MemLp F 2 ν) (b : MemLp G 2 ν) :
    Integrable (fun x => inner ℝ (F x) (G x)) ν := by
  refine (a.norm.integrable_mul b.norm).mono'
    (a.aestronglyMeasurable.inner b.aestronglyMeasurable) ?_
  exact ae_of_all _ (fun x => norm_inner_le_norm _ _)

/-- The Euclidean heat-equation residual paired against a spatial test function. -/
def residual (t : ℝ) (u : Flat d) (F : Flat d → ℝ) (v : Flat d) :=
  rate d t (dist v u ^ 2) * F v + inner ℝ (gradient (bell t u) v) (gradient F v)

variable {F : Flat d → ℝ}

theorem residual_int (h : 0 < t) (u : Flat d) (l : LipschitzWith K F)
    (k : HasCompactSupport F) : Integrable (residual t u F) := by
  have b : Continuous (rate d t) := by unfold rate gaussian; fun_prop
  exact (((b.comp ((continuous_id.dist continuous_const).pow 2)).mul l.continuous
    ).integrable_of_hasCompactSupport k.mul_left).add
      (inner_int (bell_gradient_mem h u) (Euclidean.gradient_mem l k))

theorem euclid_heat (h : 0 < t) (u : Flat d) (l : LipschitzWith K F)
    (k : HasCompactSupport F) : (∫ v, residual t u F v) = 0 := by
  let A (w : Flat d) (v : Flat d) := lineDeriv ℝ (flux t u w) v w * F v
  let B (w : Flat d) (v : Flat d) := flux t u w v * inner ℝ w (gradient F v)
  have a (w : Flat d) : Integrable (A w) := by
    have e : Continuous (fun v => lineDeriv ℝ (flux t u w) v w) := by
      convert ((flux_smooth t u w).continuous_fderiv (by simp)).clm_apply (continuous_const (y :=
        w)) using 1
      funext v
      exact ((flux_smooth t u w).differentiable one_ne_zero v).lineDeriv_eq_fderiv
    exact (e.mul l.continuous).integrable_of_hasCompactSupport k.mul_left
  have b (w : Flat d) : Integrable (B w) :=
    ((bell_gradient_mem h u).inner_const (𝕜 := ℝ) w).integrable_mul
      (MemLp.const_inner (𝕜 := ℝ) w (Euclidean.gradient_mem l k))
  have e (v : Flat d) : residual t u F v = ∑ i, (A (axes d i) v + B (axes d i) v) := by
    rw [residual,← laplace,Finset.sum_add_distrib,Finset.sum_mul,
      ← (axes d).sum_inner_mul_inner (gradient (bell t u) v) (gradient F v)]
    rfl
  simp_rw [e]
  rw [integral_finsetSum (f := fun i v => A (axes d i) v + B (axes d i) v) _ (fun i _ => (a
    (axes d i)).add (b (axes d i)))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_add (a _) (b _)]
  exact eq_neg_iff_add_eq_zero.mp (Euclidean.parts l k (flux_smooth t u _) _)

end
end LiYau.Book
