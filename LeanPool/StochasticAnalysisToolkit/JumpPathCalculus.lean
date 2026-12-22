/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The change of variables formula along a path with finitely many jumps

Let `V` be a Banach space and `x` a path with an integrable velocity `b` and finitely many jumps
`j_i` at the times `t_0 < t_1 < ⋯` of `[0, τ]`. Its left limits are

`x(s-) = x₀ + ∑_{t_i < s} j_i + ∫_0^s b`.

The terminal value `x(τ) = x₀ + ∑_{t_i ≤ τ} j_i + ∫_0^τ b` includes a jump at `τ`.

For `f : V → ℝ` of class `C¹` on an open set that contains the path,

`f(x(τ)) = f(x₀) + ∑_i [f(x(t_i-) + j_i) - f(x(t_i-))] + ∫_0^τ f'(x(s-)) b(s) ds`.

This is the pathwise form of Itô's formula for processes of finite variation with finitely many
jumps. The velocity is integrable only, so the path is not differentiable everywhere between the
jumps. For a function that depends on time, take `V = ℝ × W` and a first coordinate with velocity
`1` and no jumps.

## Main results

* `MeasureTheory.sub_eq_integral_fderiv_comp_primitive`: the formula without jumps.
* `MeasureTheory.apply_eq_add_sum_jump_add_integral`: the formula with jumps.

## References

* P. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Springer 2005,
  Chapter II, Theorem 31, doi:10.1007/978-3-662-10061-5.
-/

public section

open Set Filter Topology

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {f : V → ℝ} {f' : V → V →L[ℝ] ℝ} {U : Set V}

omit [CompleteSpace V] in
private theorem continuousOn_path {b : ℝ → V} {τ : ℝ} (hb : IntervalIntegrable b volume 0 τ)
    (x₀ : V) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ τ) :
    ContinuousOn (fun s => x₀ + ∫ r in 0..s, b r) (uIcc y z) := by
  refine continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval' hb
    (by simp)).mono ?_)
  rw [uIcc_of_le hyz, uIcc_of_le (hy.trans (hyz.trans hz))]
  exact Icc_subset_Icc hy hz

omit [CompleteSpace V] in
/-- The velocity of `f` along a continuous path is integrable. -/
theorem intervalIntegrable_fderiv_comp_primitive (hf' : ContinuousOn f' U) {b : ℝ → V} {τ : ℝ}
    (hb : IntervalIntegrable b volume 0 τ) (x₀ : V) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ τ) (hU : ∀ s ∈ Icc y z, x₀ + ∫ r in 0..s, b r ∈ U) :
    IntervalIntegrable (fun s => f' (x₀ + ∫ r in 0..s, b r) (b s)) volume y z := by
  have hsub : uIcc y z ⊆ uIcc 0 τ := by
    rw [uIcc_of_le hyz, uIcc_of_le (hy.trans (hyz.trans hz))]
    exact Icc_subset_Icc hy hz
  have hc : ContinuousOn (fun s => f' (x₀ + ∫ r in 0..s, b r)) (uIcc y z) :=
    hf'.comp (continuousOn_path hb x₀ hy hyz hz) fun s hs => hU s (by rwa [uIcc_of_le hyz] at hs)
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hb' := (hb.mono_set hsub).def'
  refine intervalIntegrable_iff.2 ((hb'.norm.const_mul C).mono' ?_ ?_)
  · exact (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      ((hc.aestronglyMeasurable_of_isCompact isCompact_uIcc
        measurableSet_uIcc).mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
      hb'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC s (uIoc_subset_uIcc hs)) (norm_nonneg _))

/-- **The fundamental theorem of calculus along a path with an integrable velocity.** -/
theorem sub_eq_integral_fderiv_comp_primitive (hU : IsOpen U)
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hf' : ContinuousOn f' U) {b : ℝ → V} {τ : ℝ}
    (hb : IntervalIntegrable b volume 0 τ) (x₀ : V) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ τ) (hx : ∀ s ∈ Icc y z, x₀ + ∫ r in 0..s, b r ∈ U) :
    f (x₀ + ∫ r in 0..z, b r) - f (x₀ + ∫ r in 0..y, b r) =
      ∫ s in y..z, f' (x₀ + ∫ r in 0..s, b r) (b s) := by
  set q : ℝ → V := fun s => x₀ + ∫ r in 0..s, b r with hq
  have h0τ : 0 ≤ τ := hy.trans (hyz.trans hz)
  have hsub : uIcc y z ⊆ uIcc 0 τ := by
    rw [uIcc_of_le hyz, uIcc_of_le h0τ]
    exact Icc_subset_Icc hy hz
  have hxu : ∀ s ∈ uIcc y z, q s ∈ U := fun s hs => hx s (by rwa [uIcc_of_le hyz] at hs)
  -- the path is absolutely continuous and `f` is Lipschitz along it
  have acq : AbsolutelyContinuousOnInterval q y z := by
    have h := (hb.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by simp)).mono hsub
    refine squeeze_zero' (.of_forall fun E => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ h
    refine eventually_inf_principal.2 (.of_forall fun E hE => Finset.sum_le_sum fun i hi => ?_)
    have h1 := uIcc_subset_uIcc_left (hsub (hE.1 i hi).1)
    have h2 := uIcc_subset_uIcc_left (hsub (hE.1 i hi).2)
    rw [dist_eq_norm, Real.dist_eq, hq]
    simp only [add_sub_add_left_eq_sub]
    rw [intervalIntegral.integral_interval_sub_left (hb.mono_set h1) (hb.mono_set h2),
      intervalIntegral.integral_interval_sub_left (hb.norm.mono_set h1) (hb.norm.mono_set h2)]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hK : IsCompact (q '' uIcc y z) :=
    isCompact_uIcc.image_of_continuousOn (continuousOn_path hb x₀ hy hyz hz)
  have hloc : LocallyLipschitzOn (q '' uIcc y z) f := by
    rintro - ⟨s, hs, rfl⟩
    have hn : U ∈ 𝓝 (q s) := hU.mem_nhds (hxu s hs)
    obtain ⟨K, t, ht, hLt⟩ := (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (by filter_upwards [hn] with p hp using hf p hp)
      (hf'.continuousAt hn)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hLt⟩
  obtain ⟨K, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have ac : AbsolutelyContinuousOnInterval (f ∘ q) y z :=
    hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) acq
  change (f ∘ q) z - (f ∘ q) y = _
  rw [← ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hb.ae_hasDerivAt_integral] with s h hs
  have hs' := uIoc_subset_uIcc hs
  exact ((hf _ (hxu s hs')).comp_hasDerivAt s
    ((h (hsub hs') 0 (by simp)).const_add x₀)).deriv

/-- **Change of variables along a path with finitely many jumps.** On `[0, τ]`, the argument `x s`
represents the left-limit expression `x₀ + ∑_{t_i < s} j_i + ∫_0^s b`. The terminal value
`x₀ + ∑_{t_i ≤ τ} j_i + ∫_0^τ b` includes any jump at `τ`. If `f` is of class `C¹` on
an open set `U` containing the left limits and the values after the jumps, the change in
`f` up to that terminal value is the sum of its jump differences plus the integral of
`f'(x s) b(s)`. -/
theorem apply_eq_add_sum_jump_add_integral (hU : IsOpen U)
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hf' : ContinuousOn f' U) {b : ℝ → V} {τ : ℝ}
    (hb : IntervalIntegrable b volume 0 τ) (h0τ : 0 ≤ τ) (x₀ : V) (t : ℕ → ℝ) (j : ℕ → V) (N : ℕ)
    (ht0 : ∀ i < N, 0 ≤ t i) (htτ : ∀ i < N, t i ≤ τ) (hmono : ∀ i k, i < k → k < N → t i < t k)
    {x : ℝ → V}
    (hx : ∀ s ∈ Icc 0 τ,
      x s = x₀ + ∑ i ∈ Finset.range N, (if t i < s then j i else 0) + ∫ r in 0..s, b r)
    (hxU : ∀ s ∈ Icc 0 τ, x s ∈ U) (hjU : ∀ i < N, x (t i) + j i ∈ U) :
    IntervalIntegrable (fun s => f' (x s) (b s)) volume 0 τ ∧
    f (x₀ + ∑ i ∈ Finset.range N, j i + ∫ r in 0..τ, b r) =
      f x₀ + ∑ i ∈ Finset.range N, (f (x (t i) + j i) - f (x (t i))) +
        ∫ s in 0..τ, f' (x s) (b s) := by
  -- after the jump `M - 1` and up to the next one, the path is `S M + ∫ b`
  set S : ℕ → V := fun M => x₀ + ∑ i ∈ Finset.range M, j i with hS
  have xeq : ∀ M ≤ N, ∀ s ∈ Icc 0 τ, (∀ i < M, t i < s) →
      (∀ i, M ≤ i → i < N → s ≤ t i) → x s = S M + ∫ r in 0..s, b r := fun M hM s hs h1 h2 => by
    rw [hx s hs, hS]
    congr 2
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hM) fun i hi hi' => ite_eq_right
      (not_lt.2 (h2 i (by simpa using hi') (by simpa using hi)))]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (h1 i (Finset.mem_range.1 hi))
  have key : ∀ M ≤ N, ∀ u, 0 ≤ u → u ≤ τ → (∀ i < M, t i ≤ u) →
      (∀ i, M ≤ i → i < N → u ≤ t i) →
      IntervalIntegrable (fun s => f' (x s) (b s)) volume 0 u ∧
      f (S M + ∫ r in 0..u, b r) = f x₀ +
        ∑ i ∈ Finset.range M, (f (x (t i) + j i) - f (x (t i))) + ∫ s in 0..u, f' (x s) (b s) := by
    intro M
    induction M with
    | zero =>
      intro _ u h0 hu _ hu'
      have e : ∀ s ∈ Icc 0 u, x s = S 0 + ∫ r in 0..s, b r := fun s hs =>
        xeq 0 (Nat.zero_le _) s ⟨hs.1, hs.2.trans hu⟩ (by simp) fun i h hi =>
          hs.2.trans (hu' i h hi)
      have hq : ∀ s ∈ Icc 0 u, S 0 + ∫ r in 0..s, b r ∈ U := fun s hs =>
        e s hs ▸ hxU s ⟨hs.1, hs.2.trans hu⟩
      have hE : EqOn (fun s => f' (S 0 + ∫ r in 0..s, b r) (b s)) (fun s => f' (x s) (b s))
          (uIoc 0 u) := fun s hs => by
        rw [uIoc_of_le h0] at hs
        simp only [e s (Ioc_subset_Icc_self hs)]
      refine ⟨(intervalIntegrable_fderiv_comp_primitive hf' hb _ le_rfl h0 hu hq).congr hE, ?_⟩
      have h := sub_eq_integral_fderiv_comp_primitive hU hf hf' hb _ le_rfl h0 hu hq
      rw [intervalIntegral.integral_congr_ae (.of_forall hE)] at h
      have h00 : S 0 = x₀ := by simp [hS]
      rw [intervalIntegral.integral_same, add_zero, h00] at h
      rw [h00, Finset.sum_range_zero, add_zero, ← h]
      ring
    | succ M ih =>
      intro hM u h0 hu htu hu'
      have hMN : M < N := hM
      have hr0 := ht0 M hMN
      have hru := htu M M.lt_succ_self
      have hlt : ∀ i < M, t i < t M := fun i hi => hmono i M hi hMN
      have hge : ∀ i, M ≤ i → i < N → t M ≤ t i := fun i hi hiN => by
        rcases hi.eq_or_lt with rfl | h
        · exact le_rfl
        · exact (hmono M i h hiN).le
      obtain ⟨i1, e1⟩ := ih hMN.le (t M) hr0 (hru.trans hu) (fun i hi => (hlt i hi).le) hge
      have xM : x (t M) = S M + ∫ r in 0..t M, b r := xeq M hMN.le _ ⟨hr0, hru.trans hu⟩ hlt hge
      have hSM : S (M + 1) = S M + j M := by simp [hS, Finset.sum_range_succ, add_assoc]
      have eM : x (t M) + j M = S (M + 1) + ∫ r in 0..t M, b r := by
        rw [xM, hSM]
        abel
      have e : ∀ s, t M < s → s ≤ u → x s = S (M + 1) + ∫ r in 0..s, b r := fun s h1 h2 =>
        xeq (M + 1) hM s ⟨hr0.trans h1.le, h2.trans hu⟩ (fun i hi => by
          rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | h
          · exact h1
          · exact (hlt i h).trans h1) fun i h hi => h2.trans (hu' i h hi)
      have hq : ∀ s ∈ Icc (t M) u, S (M + 1) + ∫ r in 0..s, b r ∈ U := fun s hs => by
        rcases hs.1.eq_or_lt with rfl | h
        · exact eM ▸ hjU M hMN
        · exact e s h hs.2 ▸ hxU s ⟨hr0.trans hs.1, hs.2.trans hu⟩
      have hE : EqOn (fun s => f' (S (M + 1) + ∫ r in 0..s, b r) (b s))
          (fun s => f' (x s) (b s)) (uIoc (t M) u) := fun s hs => by
        rw [uIoc_of_le hru] at hs
        simp only [e s hs.1 hs.2]
      have i2 := (intervalIntegrable_fderiv_comp_primitive hf' hb _ hr0 hru hu hq).congr hE
      have h := sub_eq_integral_fderiv_comp_primitive hU hf hf' hb _ hr0 hru hu hq
      rw [intervalIntegral.integral_congr_ae (.of_forall hE), ← eM] at h
      refine ⟨i1.trans i2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, Finset.sum_range_succ, ← h]
      rw [← xM] at e1
      linarith
  exact key N le_rfl τ h0τ le_rfl htτ fun i h hi => absurd hi (not_lt.2 h)

end MeasureTheory
