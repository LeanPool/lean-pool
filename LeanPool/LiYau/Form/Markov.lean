/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatWeak

/-! # Sub-Markov property by Poisson averages of the scaled resolvents -/

@[expose] public section

open MeasureTheory DirichletForms Filter Topology NormedSpace
namespace LiYau
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem ae_bounds_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → Lp ℝ 2 μ} {f : Lp ℝ 2 μ} {b : ι → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 f))
    (hb : Tendsto b l (𝓝 a)) (he : ∀ᶠ n in l, ∀ᵐ x ∂μ, 0 ≤ u n x ∧ u n x ≤ b n) :
    ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ a := by
  obtain ⟨p,hp⟩ := exists_seq_tendsto l
  obtain ⟨q,hq,h⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hp)).exists_seq_tendsto_ae
  have t := hp.comp hq.tendsto_atTop
  have e : ∀ᵐ x ∂μ, ∀ n : ℕ, (∀ᵐ y ∂μ, 0 ≤ u (p (q n)) y ∧ u (p (q n)) y ≤ b (p (q n))) →
      0 ≤ u (p (q n)) x ∧ u (p (q n)) x ≤ b (p (q n)) := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : ∀ᵐ y ∂μ, 0 ≤ u (p (q n)) y ∧ u (p (q n)) y ≤ b (p (q n))
    · exact hn.mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ h' => (hn h').elim
  filter_upwards [h,e] with x hx ex
  exact ⟨ge_of_tendsto hx ((t.eventually he).mono fun n hn => (ex n hn).1),
    le_of_tendsto_of_tendsto hx (hb.comp t) ((t.eventually he).mono fun n hn => (ex n hn).2)⟩

private theorem smul_power {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) (x : R) (n : ℕ) :
    (r • x)^n = r^n • x^n := smul_pow r x n

private theorem exp_split {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (J : R) (r : ℝ) : exp (r • (J - 1)) = Real.exp (-r) • exp (r • J) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℝ _
  have eq : exp (r • (J - 1)) = Real.exp (-r) • exp (r • J) := by
    have e := map_exp (algebraMap ℝ R)
      (continuous_algebraMap _ _) (-r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at e
    rw [smul_sub, sub_eq_neg_add, ← neg_smul, exp_add_of_commute
      (((Commute.one_left J).smul_left (-r)).smul_right r), ← e, smul_mul_assoc, one_mul,
      Real.exp_eq_exp_ℝ]
  exact eq

private theorem exp_bounds {J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hj : IsSubMarkovOperator μ J)
    {r : ℝ} (hr : 0 ≤ r) (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ᵐ x ∂μ, 0 ≤ exp (r • J) f x ∧ exp (r • J) f x ≤ Real.exp r := by
  have a (k : ℕ) : ∀ᵐ x ∂μ, 0 ≤ (J^k) f x ∧ (J^k) f x ≤ 1 := by
    induction k with
    | zero => rw [pow_zero]; exact hf
    | succ k ih => rw [pow_succ']; exact hj _ ih
  let c (k : ℕ) := (k.factorial : ℝ)⁻¹ * r^k
  have b : HasSum c (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact exp_series_hasSum_exp' (𝕂 := ℝ) r
  let v (k : ℕ) := c k • (J^k) f
  have d : HasSum v (exp (r • J) f) := by
    have e := (exp_series_hasSum_exp' (𝕂 := ℝ) (r • J)).mapL
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f)
    apply e.congr_fun
    intro k
    erw [smul_power r J, smul_smul]
    rfl
  apply ae_bounds_limit d.tendsto_sum_nat b.tendsto_sum_nat
  refine Eventually.of_forall fun n => ?_
  have e : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v k x ∧ v k x ≤ c k := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [a k,Lp.coeFn_smul (c k) ((J^k) f)] with x hx he
    unfold v
    rw [he, Pi.smul_apply, smul_eq_mul]
    have hc : 0 ≤ c k := by unfold c; positivity
    exact ⟨mul_nonneg hc hx.1, mul_le_of_le_one_right hc hx.2⟩
  filter_upwards [e, Lp.coeFn_finsetSum (Finset.range n) v] with x hx he
  rw [he, Finset.sum_apply]
  exact ⟨Finset.sum_nonneg fun k _ => (hx k).1, Finset.sum_le_sum fun k _ => (hx k).2⟩


theorem poisson_subMarkov {J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hj : IsSubMarkovOperator μ J)
    {r : ℝ} (hr : 0 ≤ r) : IsSubMarkovOperator μ (exp (r • (J - 1))) := by
  have eq := exp_split J r
  rw [eq]
  intro f hf
  change ∀ᵐ x ∂μ, 0 ≤ (Real.exp (-r) • exp (r • J) f : Lp ℝ 2 μ) x ∧
    (Real.exp (-r) • exp (r • J) f : Lp ℝ 2 μ) x ≤ 1
  filter_upwards [exp_bounds hj hr f hf,Lp.coeFn_smul (Real.exp (-r)) (exp (r • J) f)]
    with x hx he
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg (Real.exp_pos _).le hx.1,
    (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos (-r)).le).trans (by rw [← Real.exp_add]; simp)⟩

end
end LiYau

open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem heat_subMarkov {t : ℝ} (ht : 0 ≤ t) : IsSubMarkovOperator μ (h.heatMap t) := by
  intro f hf
  apply ae_bounds_limit (h.flow_tendsto ht f) (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let : Fact (0 < r) := ⟨hr⟩
  have b := h.transported.scaledResolventMap_isSubMarkov μ r h.transported_closed h.transported_unit
  rw [flow, approxGen, dite_eq_left hr, smul_smul]
  exact poisson_subMarkov b (mul_nonneg ht hr.le) f hf


theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∀ᵐ x ∂μ, 0 ≤ h.heat t f x := by
  rcases ht.eq_or_lt with rfl|ht
  · rwa [h.heat_zero]
  obtain ⟨b,hb,_⟩ := h.markov (-h.heatLift f t)
  rw [map_neg, h.j_heatLift f ht] at hb
  have e : ∀ᵐ x ∂μ, D.j b x = min 1 (max 0 (-h.heat t f x)) := by
    filter_upwards [hb,Lp.coeFn_neg (h.heat t f)] with x hx he
    rw [hx, he, Pi.neg_apply]
  have u := h.heat_subMarkov ht.le (D.j b) (by
    filter_upwards [e] with x hx
    rw [hx]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
  have a : 0 ≤ inner ℝ (h.heat t f) (D.j b) := by
    rw [h.heat_symm ht.le, L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf,u] with x hx hu
    exact mul_nonneg hu.1 hx
  have k : inner ℝ (D.j b) (D.j b) ≤ inner ℝ (-h.heat t f) (D.j b) := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (D.j b) (D.j b))
      (L2.integrable_inner (𝕜 := ℝ) (-h.heat t f) (D.j b)) ?_
    filter_upwards [e,Lp.coeFn_neg (h.heat t f)] with x hx he
    rw [he, Pi.neg_apply]
    change D.j b x * D.j b x ≤ D.j b x * (-h.heat t f x)
    rw [hx]
    rcases le_total 0 (-h.heat t f x) with h1|h1
    · rw [max_eq_right h1]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (le_min zero_le_one h1)
    simp [max_eq_left h1]
  rw [real_inner_self_eq_norm_sq, inner_neg_left] at k
  have z : D.j b = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (D.j b)])
  rw [z] at e
  filter_upwards [e,Lp.coeFn_zero ℝ 2 μ] with x hx he
  rw [he,Pi.zero_apply] at hx
  by_contra! hneg
  exact (ne_of_lt (lt_min zero_lt_one (lt_max_of_lt_right (neg_pos.mpr hneg)))) hx

theorem heat_weak_nonneg (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    ∃ u : ℝ → X → ℝ, D.Weak (Set.Ioi 0) Set.univ u ∧
      (∀ t, ∀ x, 0 ≤ u t x) ∧ (∀ t, 0 ≤ t → ⇑(h.heat t f) =ᵐ[μ] u t) := by
  obtain ⟨v,hm,hv⟩ := continuous_L2_version (h.heat_continuous f)
  let u := fun t x => max 0 (v t x)
  have e (t : ℝ) (ht : 0 ≤ t) : ⇑(h.heat t f) =ᵐ[μ] u t := by
    filter_upwards [hv t,h.heat_nonneg ht f hf] with x hx he
    exact (max_eq_right he).symm.trans (congrArg (max 0) hx)
  exact ⟨u,h.heat_weak_of_version f u (measurable_const.max hm) (fun t ht => e t ht.le),
    fun _ _ => le_max_left _ _,e⟩

end
end LiYau.FormData.IsDirichlet
