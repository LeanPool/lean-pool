/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Symbol.Lower

/-! # Smooth scalar contractions and Markov truncation on the test space -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
open VectorForm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace DiffusionSymbol
variable {f g : X → ℝ} {x : X} (A : DiffusionSymbol I X)
variable [MeasurableSpace X] {μ : Measure X}
variable {A} [BorelSpace X] [IsFiniteMeasureOnCompacts μ]
open UniformSpace
namespace Test

theorem smooth_contract (a : A.Test μ) {b : ℝ → ℝ} (c : ContDiff ℝ ∞ b)
    (e : b 0 = 0) (j : ∀ t, ‖deriv b t‖ ≤ 1) :
    ∃ v : A.Test μ, (∀ᵐ x ∂μ, (A.form μ).j v x = b ((A.form μ).j a x)) ∧
      (A.form μ).energy v v ≤ (A.form μ).energy a a := by
  have l : HasCompactSupport (b ∘ a.val) :=
    HasCompactSupport.of_support_subset_isCompact a.compact.isCompact fun x hx =>
      by_contra fun i => hx (by simp [Function.comp_apply,image_eq_zero_of_notMem_tsupport i,e])
  let v : A.Test μ := (⟨b ∘ a.val,c.contMDiff.comp a.smooth,l⟩ : ↥(A.tests μ))
  refine ⟨v,?_,?_⟩
  · filter_upwards [a.ae,v.ae] with x hx hy
    rw [hx,hy]
    rfl
  rw [energy_eq,energy_eq]
  apply integral_mono (v.integrable v) (a.integrable a)
  intro x
  have t : A.pair v.val v.val x = A.pair a.val a.val x * deriv b (a.val x) ^ 2 := by
    change VectorForm.horizontal (A.grad v.smooth) (b ∘ a.val) x = _
    rw [VectorForm.chain _ a.smooth c]
    change A.pair v.val a.val x * _ = _
    rw [A.pair_comm]
    change VectorForm.horizontal (A.grad a.smooth) (b ∘ a.val) x * _ = _
    rw [VectorForm.chain _ a.smooth c,sq,mul_assoc]
    rfl
  rw [t]
  exact mul_le_of_le_one_right (A.pair_nonneg _ _) (by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (j (a.val x)) 2)

theorem core_contract (a : A.Test μ) :
    ∃ b : A.Space μ, (∀ᵐ x ∂μ, (A.form μ).j b x = min 1 (max 0 ((A.form μ).j a x))) ∧
      (A.form μ).energy b b ≤ (A.form μ).energy a a := by
  choose u e h using fun n => smooth_contract a (Horizontal.smoothClamp_smooth n)
    (Horizontal.smoothClamp_zero n) (Horizontal.smoothClamp_bound n)
  obtain ⟨v,r,t⟩ := FormData.dominated_L2 (v:=fun n => (A.form μ).j (u n))
    (f:=fun x => min 1 (max 0 ((A.form μ).j a x))) (Lp.memLp ((A.form μ).j a)).norm
    (by
      intro n
      filter_upwards [e n] with x hx
      rw [hx]
      exact Horizontal.smoothClamp_le n _)
    (by
      filter_upwards [ae_all_iff.mpr e] with x hx
      exact (Horizontal.smoothClamp_limit _).congr (fun n => (hx n).symm))
  obtain ⟨b,j,l⟩ := lower (u:=fun n => (u n : A.Space μ)) t h tendsto_const_nhds
  exact ⟨b,by rw [j]; exact r,l⟩

end Test
end DiffusionSymbol
end
end LiYau
