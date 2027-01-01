/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Pull

/-! # Interior integration by parts on each page -/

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
variable {φ : Flat d → ℝ}

theorem grad_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {a : E} (h : DifferentiableAt ℝ F a) (v : E) :
    inner ℝ (gradient F a) v = lineDeriv ℝ F a v := by
  rw [h.lineDeriv_eq_fderiv,← InnerProductSpace.toDual_apply_apply,gradient,
    LinearIsometryEquiv.apply_symm_apply]

theorem lip_parts {F : Flat d → ℝ} (l : LipschitzWith K F)
    (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (s : tsupport φ ⊆ upper d) (v : Flat d) :
    (∫ u, φ u * inner ℝ (gradient F u) v ∂half d) =
      ∫ u, fderiv ℝ φ u (-v) * F u ∂half d := by
  obtain ⟨L,h⟩ := ContDiff.lipschitzWith_of_hasCompactSupport k c (by simp)
  unfold half
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@s x) hx),zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@s x) hx)];simp)]
  refine Eq.trans ?_ ((l.integral_lineDeriv_mul_eq (μ := volume) h k v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [l.ae_differentiableAt] with x hx
    rw [grad_line hx,mul_comm]
  apply integral_congr_ae
  filter_upwards with x
  rw [(c.differentiable (by simp) x).lineDeriv_eq_fderiv]

theorem test_mem (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (v : Flat d) :
    MemLp (fun u => fderiv ℝ φ u v) 2 (half d) := by
  apply ((c.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro u hu
  by_contra e
  exact hu (by simp [fderiv_of_notMem_tsupport ℝ e])


private theorem smul_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Continuous φ) (k : HasCompactSupport φ) (v : E) :
    MemLp (fun u => φ u • v) 2 (half d) :=
  (c.smul continuous_const).memLp_of_hasCompactSupport k.smul_right

theorem weak_parts (a : Space N d) (i : Fin N)
    (c : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (s : tsupport φ ⊆ upper d) (v : Flat d) :
    (∫ u, φ u * inner ℝ (slopeL N d a (fold i u)) v ∂half d) =
      ∫ u, fderiv ℝ φ u (-v) * (form N d).j a (fold i u) ∂half d := by
  have p : MemLp (fun u => φ u • v) 2 (half d) :=
    smul_test c.continuous k v
  have q := test_mem c k (-v)
  let A (b : Space N d) := inner ℝ (pull i (slopeL N d b)) (p.toLp _)
  let B (b : Space N d) := inner ℝ (pull i ((form N d).j b)) (q.toLp _)
  have e (b : Space N d) : A b =
      ∫ u, φ u * inner ℝ (slopeL N d b (fold i u)) v ∂half d := by
    unfold A
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pull_ae i (slopeL N d b),p.coeFn_toLp] with u hu hv
    simp only [Function.comp_apply] at hu; rw [hu,hv,real_inner_smul_right]
  have h (b : Space N d) : B b =
      ∫ u, fderiv ℝ φ u (-v) * (form N d).j b (fold i u) ∂half d := by
    unfold B
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pull_ae i ((form N d).j b),q.coeFn_toLp] with u hu hv
    rw [hu,hv,Real.inner_apply,Function.comp_apply,mul_comm]
  rw [← e,← h]
  obtain ⟨w,m,t⟩ := seq a
  have ca : Continuous A := ((pull i).continuous.comp
    (slopeL N d).continuous).inner continuous_const
  have cb : Continuous B := ((pull i).continuous.comp
    (form N d).j.continuous).inner continuous_const
  apply tendsto_nhds_unique_of_eventuallyEq ((ca.tendsto a).comp t) ((cb.tendsto a).comp t)
  filter_upwards with n
  obtain ⟨f,⟨K,l⟩,_,(j : ⇑((form N d).j (w n)) =ᵐ[μ N d] f),
    (z : ⇑(slopeL N d (w n)) =ᵐ[μ N d] grad f)⟩ := m n
  change A (w n) = B (w n)
  rw [e,h]
  refine Eq.trans ?_ ((lip_parts (l.comp (pair_lip i i)) c k s v).trans ?_)
  · apply integral_congr_ae
    filter_upwards [pages_ae.mp z i,ae_restrict_mem (upper_open d).measurableSet] with u hu hv
    rw [hu,grad_fold f i hv]
  apply integral_congr_ae
  filter_upwards [pages_ae.mp j i] with u hu
  rw [hu];rfl

end
end LiYau.Book
