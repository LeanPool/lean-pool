/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.WeakGradient

/-! # Compactly supported approximation of smooth functions in the Sobolev norm -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal ContDiff
namespace LiYau.Book.Sobolev
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
variable {u : E → ℝ} {G : E → E} {η : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem smooth_cutoffs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (C : ℝ≥0) (φ : ℕ → E → ℝ),
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧ LipschitzWith C (φ n) ∧
        ∀ x, ‖φ n x‖ ≤ 1) ∧ ∀ x, ∀ᶠ n in atTop, φ n =ᶠ[𝓝 x] 1 := by
  let B : ContDiffBump (0:E) := ⟨1,2,one_pos,by norm_num⟩
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have p (n) : 0 < r n := by unfold r; positivity
  have b : ContDiff ℝ ∞ B := B.contDiff
  obtain ⟨K,k⟩ := b.lipschitzWith_of_hasCompactSupport B.hasCompactSupport (by simp)
  have l (n) : LipschitzWith 1 (fun x : E => r n • x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_smul₀,Real.norm_of_nonneg (p n).le,NNReal.coe_one]
    exact mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by simp) (by positivity)) dist_nonneg
  refine ⟨K*1,fun n x => B (r n • x),fun n => ⟨b.comp (contDiff_const.smul contDiff_id),
    B.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (p n).ne'),
    k.comp (l n),fun x => by rw [Real.norm_of_nonneg B.nonneg];exact B.le_one⟩,?_⟩
  intro x
  have t : Tendsto (fun n => r n • x) atTop (𝓝 0) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).smul
      (tendsto_const_nhds (x:=x))
  filter_upwards [t.eventually B.eventuallyEq_one.eventuallyEq_nhds] with n i
  exact i.comp_tendsto ((l n).continuous.tendsto x)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cut_bound {K : ℝ≥0} (b : LipschitzWith K η) (p : ∀ x, ‖η x‖ ≤ 1)
    (c : ContDiff ℝ ∞ u) (k : ContDiff ℝ ∞ η) (x : E) :
    ‖gradient (η*u) x‖ ≤ ‖gradient u x‖ + K * ‖u x‖ := by
  simp only [gradient,LinearIsometryEquiv.norm_map]
  rw [fderiv_mul (k.differentiable (by simp) x) (c.differentiable (by simp) x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,mul_comm (‖u x‖)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (p x))
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ b) (norm_nonneg _))


theorem gradient_mem (c : ContDiff ℝ ∞ u) (k : HasCompactSupport u) :
    MemLp (gradient u) 2 volume := by
  have p : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (c.continuous_fderiv (by simp))
  apply p.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x i
  by_contra v
  exact i (by simp [gradient,fderiv_of_notMem_tsupport ℝ v])

theorem approx_smooth (c : ContDiff ℝ ∞ u) (a : MemLp u 2 volume)
    (b : MemLp (gradient u) 2 volume) :
    (a.toLp _,b.toLp _) ∈ closure (TestPairs E) := by
  obtain ⟨K,φ,p,q⟩ := smooth_cutoffs E
  let f := fun n => φ n * u
  have g (n) : ContDiff ℝ ∞ (f n) := (p n).1.mul c
  have k (n) : HasCompactSupport (f n) := (p n).2.1.mul_right
  have m (n) : MemLp (f n) 2 volume := (g n).continuous.memLp_of_hasCompactSupport (k n)
  have l (n) := gradient_mem (g n) (k n)
  have j (x) : ∀ᶠ n in atTop, f n =ᶠ[𝓝 x] u := by
    filter_upwards [q x] with n i
    simpa using i.mul (EventuallyEq.refl (𝓝 x) u)
  have i : Tendsto (fun n => (m n).toLp _) atTop (𝓝 (a.toLp _)) := by
    apply dominated a.norm (Eventually.of_forall fun n => (m n).coeFn_toLp) a.coeFn_toLp
    · filter_upwards with n
      filter_upwards with x
      rw [show f n x = φ n x * u x from rfl,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((p n).2.2.2 x)
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((j x).mono fun n e => e.self_of_nhds.symm)
  have r : Tendsto (fun n => (l n).toLp _) atTop (𝓝 (b.toLp _)) := by
    apply dominated (b.norm.add (a.norm.const_smul (K:ℝ)))
      (Eventually.of_forall fun n => (l n).coeFn_toLp) b.coeFn_toLp
    · filter_upwards with n
      filter_upwards with x
      exact cut_bound (p n).2.2.1 (p n).2.2.2 c (p n).1 _
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((j x).mono fun n e => e.gradient_eq.symm)
  exact mem_closure_of_tendsto (i.prodMk_nhds r)
    (Eventually.of_forall fun n => ⟨f n,g n,k n,(m n).coeFn_toLp,(l n).coeFn_toLp⟩)


theorem WeakGradient.approx (h : WeakGradient u G)
    (a : MemLp u 2 volume) (b : MemLp G 2 volume) :
    (a.toLp _,b.toLp _) ∈ closure (TestPairs E) := by
  let B : ℕ → ContDiffBump (0:E) := fun n =>
    ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity,half_lt_self (by positivity)⟩
  have t : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply isClosed_closure.mem_of_tendsto
    ((average_limit B t a).prodMk_nhds (average_limit B t b))
  filter_upwards with n
  have c : ContDiff ℝ ∞ (bumpFn B n) := (B n).contDiff_normed
  have k : HasCompactSupport (bumpFn B n) := (B n).hasCompactSupport_normed
  have e := h.smooth a b c k
  have m : MemLp (gradient (average u (bumpFn B n))) 2 volume := e.symm ▸ average_mem B b n
  have l := approx_smooth (average_smooth a k c) (average_mem B a n) m
  have j := Lp.ext (m.coeFn_toLp.trans
    ((EventuallyEq.of_eq e).trans (average_mem B b n).coeFn_toLp.symm))
  rwa [j] at l

end
end LiYau.Book.Sobolev
