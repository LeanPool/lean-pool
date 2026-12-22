/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.LiftMetric

/-! # The lifted heat equation and horizontal derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E F ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → Field 𝓘(ℝ, E) E} {D : β → F}
local notation "J" => 𝓘(ℝ,E)
local notation "P" => 𝓘(ℝ,E × F)
variable {f : E → ℝ} {z : E × F} {u : ℝ → E → ℝ} {t : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem lift_horizontal (V : ι → Field J E) (D : β → F) (h : ContDiffAt ℝ ∞ f z.1) :
    (∀ i, horizontal (liftSystem V D (.inl i)) (f ∘ Prod.fst) z =
      horizontal (V i) f z.1) ∧
    ∀ j, horizontal (liftSystem V D (.inr j)) (f ∘ Prod.fst) z = 0 := by
  have g := ((h.differentiableAt (by simp)).hasFDerivAt.comp z hasFDerivAt_fst).fderiv
  constructor
  · intro i
    rw [horizontal,horizontal,mvfderiv_eq_fderiv,mvfderiv_eq_fderiv,g]
    rfl
  intro i
  rw [horizontal,mvfderiv_eq_fderiv,g]
  exact map_zero (fderiv ℝ f z.1)

variable [Fintype ι] [Fintype β]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem lift_first (V : ι → Field J E) (D : β → F) (h : ContDiffAt ℝ ∞ f z.1) :
    ∑ i, |horizontal (liftSystem V D i) (f ∘ Prod.fst) z| =
      ∑ i, |horizontal (V i) f z.1| := by
  obtain ⟨a,b⟩ := lift_horizontal V D h
  simp [Fintype.sum_sum_type,a,b]

theorem lift_laplace (V : ι → Field J E) (D : β → F) (h : Joint J u t z.1) :
    laplace (liftSystem V D) (euclideanCorrection (liftSystem V D)) (u t ∘ Prod.fst) z =
      laplace V (euclideanCorrection V) (u t) z.1 := by
  obtain ⟨a,b⟩ := lift_horizontal V D (z:=z) h.space.contDiffAt
  have g : ∀ᶠ y : E × F in 𝓝 z, ContDiffAt ℝ ∞ (u t) y.1 := by
    have e : Continuous (fun y : E × F => (t,y.1)) := continuous_const.prodMk continuous_fst
    filter_upwards [(e.tendsto z).eventually h] with y i
    exact (show ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (u t) y.1 from
      i.comp y.1 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt
  have m (i : ι) : horizontal (liftSystem V D (.inl i)) (u t ∘ Prod.fst) =ᶠ[𝓝 z]
      horizontal (V i) (u t) ∘ Prod.fst := g.mono fun y j => (lift_horizontal V D (z:=y) j).1 i
  have n (j : β) : horizontal (liftSystem V D (.inr j)) (u t ∘ Prod.fst) =ᶠ[𝓝 z]
      fun _ => 0 := g.mono fun y k => (lift_horizontal V D (z:=y) k).2 j
  unfold laplace
  rw [Fintype.sum_sum_type]
  have r (j : β) : horizontal (liftSystem V D (.inr j))
      (horizontal (liftSystem V D (.inr j)) (u t ∘ Prod.fst)) z = 0 := by
    rw [horizontal_congr _ (n j),horizontal,mvfderiv_eq_fderiv]
    simp
  simp only [r,b,mul_zero,sub_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [horizontal_congr _ (m i),lift_correction,a]
  exact congrArg (fun w => w - _) ((lift_horizontal V D (z:=z)
    (f:=horizontal (V i) (u t)) (h.diff (V i)).space.contDiffAt).1 i)

end
end LiYau.VectorForm
