/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Smooth
public import LeanPool.LiYau.Form.KernelJet
public import LeanPool.LiYau.PowerRowLimit

/-! # Continuous L² rows obtained by smoothing the original kernel in the new space -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] {s t : ℝ}
open ContinuousLinearMap
variable [OpensMeasurableSpace X] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
open PowerControl


/-- Smooth a kernel row of time s using the weighted smoothing operator at time t. -/
def approx (t s : ℝ) (x : X) := w.smooth H t (K.row s x)

theorem step (U : Set X) : Step (w.approx H K) U := by
  intro t ht
  refine ⟨w.b^2/(t/2),by positivity,fun x _ s hs => ?_⟩
  have a : HasDerivAt (fun r => K.row r x) (K.rowD 1 s x) s := by
    simpa using K.rowD_deriv 0 hs.1 x
  have e : D.HasOperator (K.row s x) (-K.rowD 1 s x) := by
    simpa using K.rowD_operator 0 hs.1 x
  have l : ∀ᵐ y ∂μ, 0 ≤ K.row s x y := by
    filter_upwards [K.row_ae hs.1 x] with y hy
    exact (K.pos _ hs.1 x y).le.trans_eq hy.symm
  refine ⟨_,(w.smooth H t).hasFDerivAt.comp_hasDerivAt s a,?_⟩
  have g := w.smooth_bound H ht l e
  rw [map_neg,norm_neg] at g
  exact g

/-- Local polynomial control of the L² norm of a kernel row at small times. -/
def LocalGrowth : Prop := ∀ x : X, ∃ U ∈ 𝓝 x, ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
  ∀ y ∈ U, ∀ s ∈ Ioc (0:ℝ) 1, ‖K.row s y‖ ≤ C * s ^ (-(1/2:ℝ) - n)

/-- The weighted kernel row obtained as a limit of the regularized rows. -/
def row (t : ℝ) (x : X) := limUnder atTop (fun k => w.approx H K t (times k) x)

theorem uniform (l : LocalGrowth H K) (ht : 0 < t) (x : X) :
    ∃ U ∈ 𝓝 x, TendstoUniformlyOn (fun k => w.approx H K t (times k))
      (w.row H K t) atTop U := by
  obtain ⟨U,m,n,C,c,j⟩ := l x
  refine ⟨U,m,convergence _ _ (w.step H K U) (n := n) ?_ ht⟩
  intro u _
  refine ⟨‖w.smooth H u‖*C,by positivity,fun y hy r hr => ?_⟩
  rw [mul_assoc]
  exact ((w.smooth H u).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (j y hy r hr) (norm_nonneg _))

theorem row_continuous (l : LocalGrowth H K) (ht : 0 < t) : Continuous (w.row H K t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U,m,h⟩ := w.uniform H K l ht x
  have c (k : ℕ) : Continuous (w.approx H K t (times k)) :=
    (w.smooth H t).continuous.comp (K.row_continuous (times_mem k).1)
  exact (h.continuousOn (Frequently.of_forall fun k => (c k).continuousOn)).continuousAt m

theorem limit (l : LocalGrowth H K) (ht : 0 < t) (x : X) :
    Tendsto (fun k => w.approx H K t (times k) x) atTop (𝓝 (w.row H K t x)) := by
  obtain ⟨U,m,h⟩ := w.uniform H K l ht x
  exact h.tendsto_at (mem_of_mem_nhds m)

end Weight
end
end LiYau
