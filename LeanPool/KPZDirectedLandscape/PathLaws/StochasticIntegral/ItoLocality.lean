/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoBounded

/-! # Ito locality -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Left-endpoint Brownian sums on a shorter interval converge to the
original continuous integral at its endpoint, using deterministic
horizon compatibility; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_restricted_leftEndpointSum
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (H : Set.Iic T → Ω → ℝ)
    (hadapted : ∀ v, Measurable[ℱ v.val] (H v))
    (hcontinuous : ∀ᵐ ω ∂P, Continuous (fun v => H v ω))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂P, ∀ v, |H v ω| ≤ C)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      f.val z = H ⟨z.1, hz⟩ z.2)
    (u : Set.Iic T) (p : ℕ → TimePartition u.val)
    (hmesh : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) :
    let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      H (inc ((p n).point k.castSucc)) ω *
        (B (inc ((p n).point k.succ)) ω i - B (inc ((p n).point k.castSucc)) ω i))
      atTop (I u) := by
  have : IsProbabilityMeasure P := hB.probability
  let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  have hf' : ∀ᵐ z ∂timeProbabilityMeasure u.val P, ∀ hz : z.1 ≤ u.val,
      (restrictClosedElementaryDomain u f).val z = H (inc ⟨z.1, hz⟩) z.2 := by
    filter_upwards [restrictElementaryDomain_ae u f,
      ae_mono (timeProbabilityMeasure_mono (P := P) u.property) hf] with z hz hfz
    exact fun hzu => hz.trans (hfz (hzu.trans u.property))
  exact (hI.restrictHorizon u).tendsto_leftEndpointSum
    (fun v => H (inc v)) (fun v => hadapted (inc v))
    (hcontinuous.mono (fun ω hc => hc.comp hi)) C hC
    (hbound.mono (fun ω hb v => hb (inc v))) hf' p hmesh

/-- For bounded continuous adapted inputs, equality along a whole path
implies equality of their continuous Brownian integrals along that path,
outside one common null set. This elementary-sum consistency is used in
the spatial cutoff localization of [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.pathwise_locality_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f g : elementaryIntegralDomain ℱ T P} {I J : Set.Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hJ : IsContinuousBrownianIntegral hB i g J)
    (H K : Set.Iic T → Ω → ℝ)
    (hHa : ∀ v, Measurable[ℱ v.val] (H v))
    (hKa : ∀ v, Measurable[ℱ v.val] (K v))
    (hHc : ∀ᵐ ω ∂P, Continuous (fun v => H v ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun v => K v ω))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hHb : ∀ᵐ ω ∂P, ∀ v, |H v ω| ≤ C)
    (hKb : ∀ᵐ ω ∂P, ∀ v, |K v ω| ≤ D)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, g.val z = K ⟨z.1, hz⟩ z.2) :
    ∀ᵐ ω ∂P, (∀ v, H v ω = K v ω) → ∀ v, I v ω = J v ω := by
  have hfixed (u : Set.Iic T) : ∀ᵐ ω ∂P, (∀ v, H v ω = K v ω) → I u ω = J u ω := by
    let p := TimePartition.uniform u.val
    have hp := TimePartition.tendsto_mesh_uniform u.val
    have hlimI := hI.tendsto_restricted_leftEndpointSum H hHa hHc C hC hHb hf u p hp
    have hlimJ := hJ.tendsto_restricted_leftEndpointSum K hKa hKc D hD hKb hg u p hp
    obtain ⟨r, hr, hIr⟩ := hlimI.exists_seq_tendsto_ae
    obtain ⟨q, hq, hJq⟩ := (hlimJ.comp hr.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hIr, hJq] with ω hi hj he
    have heq (n : ℕ) :
        (∑ k : Fin (p (r (q n))).count,
          H ⟨((p (r (q n))).point k.castSucc).val,
              ((p (r (q n))).point k.castSucc).property.trans u.property⟩ ω *
            (B ⟨((p (r (q n))).point k.succ).val,
                ((p (r (q n))).point k.succ).property.trans u.property⟩ ω i -
              B ⟨((p (r (q n))).point k.castSucc).val,
                ((p (r (q n))).point k.castSucc).property.trans u.property⟩ ω i)) =
        (∑ k : Fin (p (r (q n))).count,
          K ⟨((p (r (q n))).point k.castSucc).val,
              ((p (r (q n))).point k.castSucc).property.trans u.property⟩ ω *
            (B ⟨((p (r (q n))).point k.succ).val,
                ((p (r (q n))).point k.succ).property.trans u.property⟩ ω i -
              B ⟨((p (r (q n))).point k.castSucc).val,
                ((p (r (q n))).point k.castSucc).property.trans u.property⟩ ω i)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [he]
    exact tendsto_nhds_unique ((hi.comp hq.tendsto_atTop).congr'
      (Filter.Eventually.of_forall heq)) hj
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  filter_upwards [ae_all_iff.2 (fun n => hfixed (d n)), hI.2.1, hJ.2.1] with ω he hic hjc hpath u
  exact congrFun (hd.equalizer hic hjc (funext (fun n => he n hpath))) u

/-- Symmetric clipping keeps a scalar inside the prescribed interval
and does not increase its absolute value; [BI-3.4a]. -/
theorem abs_symmetric_clip (R x : ℝ) (hR : 0 ≤ R) :
    |max (-R) (min x R)| ≤ R ∧ |max (-R) (min x R)| ≤ |x| := by
  refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hR]) (min_le_right _ _)⟩, ?_⟩
  by_cases hx : x ≤ R
  · rw [min_eq_left hx]
    by_cases hx' : -R ≤ x
    · rw [max_eq_right hx']
    · rw [max_eq_left (not_le.mp hx').le, abs_neg, abs_of_nonneg hR]
      have hn : R ≤ -x := by linarith only [not_le.mp hx']
      exact hn.trans (neg_le_abs x)
  · rw [min_eq_right (not_le.mp hx).le, max_eq_right (by linarith only [hR]), abs_of_nonneg hR]
    exact (not_le.mp hx).le.trans (le_abs_self x)

/-- Symmetric clips eventually equal any fixed scalar as their radii
increase through the positive integers; [BI-3.4a]. -/
theorem eventually_symmetric_clip_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, max (-(n + 1 : ℝ)) (min x (n + 1 : ℝ)) = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : |x| ≤ n + 1 := hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  rw [min_eq_left ((le_abs_self x).trans hle),
    max_eq_right (by linarith only [neg_abs_le x, hle])]

/-- Domination by one L2 input upgrades almost-everywhere convergence
of completed inputs to convergence in L2; [BI-3.4a]. -/
theorem tendsto_L2_of_dominated_ae
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hb : ∀ n, ∀ᵐ z ∂μ, |f n z| ≤ |g z|)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto f atTop (𝓝 g) := by
  have hui : UnifIntegrable (fun n => (f n : Z → ℝ)) 2 μ :=
    (unifIntegrable_const (ι := ℕ) (p := 2) (by norm_num) (by norm_num) (Lp.memLp g)).ae_mono
      (fun n => (Lp.memLp (f n)).aestronglyMeasurable)
      (fun n => (hb n).mono (fun z hz => by
        simpa only [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hz))
  simpa only [Lp.toLp_coeFn] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g (Lp.memLp g)).mpr
    (tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun n => (Lp.memLp (f n)).aestronglyMeasurable)
      (Lp.memLp g) hui hl)

/-- A continuous local integral agrees pathwise with a bounded-input
continuous integral wherever their integrands agree along the whole path.
Clipping followed by L2 convergence of the stopped inputs supplies the
cutoff consistency in [BI-3.4a], without additional filtration assumptions. -/
theorem IsLocalBrownianIntegral.pathwise_locality_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {H I K J : Set.Iic T → Ω → ℝ} {g : elementaryIntegralDomain ℱ T P}
    (hI : IsLocalBrownianIntegral hB i H I)
    (hJ : IsContinuousBrownianIntegral hB i g J)
    (hHa : ∀ v, Measurable[ℱ v.val] (H v))
    (hKa : ∀ v, Measurable[ℱ v.val] (K v))
    (hHc : ∀ᵐ ω ∂P, Continuous (fun v => H v ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun v => K v ω))
    (D : ℝ) (hD : 0 ≤ D) (hKb : ∀ᵐ ω ∂P, ∀ v, |K v ω| ≤ D)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, g.val z = K ⟨z.1, hz⟩ z.2) :
    ∀ᵐ ω ∂P, (∀ v, H v ω = K v ω) → ∀ v, I v ω = J v ω := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let μ := timeProbabilityMeasure T P
  have : IsFiniteMeasure μ := by unfold μ timeProbabilityMeasure; infer_instance
  let HM := fun (m : ℕ) v ω => max (-(m + 1 : ℝ)) (min (H v ω) (m + 1 : ℝ))
  have hMa m v : Measurable[ℱ v.val] (HM m v) := measurable_const.max ((hHa v).min measurable_const)
  have hMc m : ∀ᵐ ω ∂P, Continuous (fun v => HM m v ω) := by
    filter_upwards [hHc] with ω hc
    exact continuous_const.max (hc.min continuous_const)
  have hMb m : ∀ᵐ ω ∂P, ∀ v, |HM m v ω| ≤ (m + 1 : ℝ) :=
    Filter.Eventually.of_forall (fun ω v => (abs_symmetric_clip _ _ (by positivity)).1)
  choose M hMlocal using fun m => exists_localBrownianIntegral_of_continuous_adapted_provider
    hB i (HM m) (hMa m) (hMc m)
  choose fm hfm hM _ using fun m => (hMlocal m).of_integrable_sq_provider (hMa m) (hMc m)
    (integrable_sq_of_bounded_continuous_adapted (HM m) (hMa m) (hMc m)
      (m + 1 : ℝ) (by positivity) (hMb m))
  have hmatch m := (hM m).pathwise_locality_bounded hJ (HM m) K
    (hMa m) hKa (hMc m) hKc (m + 1 : ℝ) D (by positivity) hD (hMb m) hKb (hfm m) hg
  have hMzero m := (hM m).memLp_and_zero_provider.2
  obtain ⟨ρ, hρ, _, htop, hlocal⟩ := hI.2.2
  choose f U hf hU hUI using hlocal
  choose q V hq hV hVM using fun n m => (hM m).stopped_interval_provider
    (fun _ => ⟨0, T.val_nonneg⟩) (ρ n) (isStoppingTime_const ℱ 0) (hρ n)
    (fun ω => show (0 : ℝ≥0) ≤ (ρ n ω).val from zero_le)
  have hVeq n m : ∀ᵐ ω ∂P, ∀ u, V n m u ω = M m (min u (ρ n ω)) ω := by
    filter_upwards [hVM n m, hMzero m] with ω he hz u
    have hzero : min u (⟨0, T.val_nonneg⟩ : Set.Iic T) = ⟨0, T.val_nonneg⟩ :=
      min_eq_right (show (0 : ℝ≥0) ≤ u.val from zero_le)
    simpa only [hzero, hz, sub_zero] using he u
  -- The stopped clipped inputs are dominated by the actual localized input.
  have hqn n : Tendsto (fun m => (q n m).val) atTop (𝓝 (f n).val) := by
    apply tendsto_L2_of_dominated_ae
    · intro m
      filter_upwards [hf n, hq n m, hfm m, ae_timeProbabilityMeasure_mem_Ioc T P]
        with z hfz hqz hfmz hzt
      rw [hqz]
      dsimp only [stoppedIntervalIntegrand]
      simp only [hzt.1, true_and]
      rw [hfz hzt.2]
      split
      · rw [hfmz hzt.2]
        exact (abs_symmetric_clip _ _ (by positivity)).2
      · exact le_rfl
    · filter_upwards [hf n, ae_all_iff.2 (hq n), ae_all_iff.2 hfm,
        ae_timeProbabilityMeasure_mem_Ioc T P] with z hfz hqz hfmz hzt
      have heq : ∀ᶠ m in atTop, (q n m).val z = (f n).val z := by
        filter_upwards [eventually_symmetric_clip_eq (H ⟨z.1, hzt.2⟩ z.2)] with m hm
        rw [hqz m]
        dsimp only [stoppedIntervalIntegrand]
        simp only [hzt.1, true_and]
        rw [hfz hzt.2]
        split
        · rw [hfmz m hzt.2]
          exact hm
        · rfl
      exact tendsto_const_nhds.congr' (heq.mono (fun _ he => he.symm))
  have hqN n : Tendsto (q n) atTop (𝓝 (f n)) := tendsto_subtype_rng.mpr (hqn n)
  have hVlim n u : TendstoInMeasure P (fun m => V n m u) atTop (U n u) := by
    have ht := tendstoInMeasure_of_tendsto_Lp
      (tendsto_brownianIntegralL2_provider hB i u (q n) (f n) (hqN n))
    exact ht.congr (fun m => ((hV n m).2.2 u).symm) ((hU n).2.2 u).symm
  have hfixed n u : ∀ᵐ ω ∂P, (∀ v, H v ω = K v ω) →
      U n u ω = J (min u (ρ n ω)) ω := by
    obtain ⟨r, hr, hlim⟩ := (hVlim n u).exists_seq_tendsto_ae
    filter_upwards [hlim, ae_all_iff.2 hmatch, ae_all_iff.2 (hVeq n), hKb]
      with ω hl hm hv hb he
    have hevent : ∀ᶠ m in atTop, M m (min u (ρ n ω)) ω = J (min u (ρ n ω)) ω := by
      obtain ⟨N, hN⟩ := exists_nat_gt D
      filter_upwards [eventually_ge_atTop N] with m hNm
      apply hm m
      intro v
      dsimp only [HM]
      rw [he v, min_eq_left ((le_abs_self _).trans ((hb v).trans
        (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hNm)))),
        max_eq_right (by
          have hbv := (abs_le.mp (hb v)).1
          have hDm : D ≤ (m + 1 : ℝ) := hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hNm)
          linarith only [hbv, hDm])]
    have hconst : Tendsto (fun m => V n (r m) u ω) atTop (𝓝 (J (min u (ρ n ω)) ω)) :=
      tendsto_const_nhds.congr' ((hr.tendsto_atTop.eventually hevent).mono
        (fun m he => (hv (r m) u).trans he |>.symm))
    exact tendsto_nhds_unique hl hconst
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  filter_upwards [ae_all_iff.2 (fun n => ae_all_iff.2 (fun k => hfixed n (d k))),
    ae_all_iff.2 hUI, ae_all_iff.2 (fun n => (hU n).2.1), hJ.2.1, htop]
    with ω he hu huc hjc ht hpath u
  obtain ⟨n, hn⟩ := ht.exists
  have heall : (fun v => U n v ω) = (fun v => J (min v (ρ n ω)) ω) :=
    hd.equalizer (huc n) (hjc.comp (continuous_id.min continuous_const))
      (funext (fun k => he n k hpath))
  have h := (hu n u).symm.trans (congrFun heall u)
  simpa only [hn, min_eq_left (show u ≤ (⟨T, le_rfl⟩ : Set.Iic T) from u.property)] using h

end PathLaws

end
