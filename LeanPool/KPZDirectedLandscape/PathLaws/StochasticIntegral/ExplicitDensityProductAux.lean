/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito

/-! # Explicit density product aux -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A past-measurable square-integrable variable is orthogonal to a
square-integrable increment with zero conditional mean; [BI-3.4a]. -/
theorem integral_past_mul_condExp_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {ℳ : MeasurableSpace Ω} (hℳ : ℳ ≤ mΩ)
    {X Y : Ω → ℝ} (hmX : StronglyMeasurable[ℳ] X) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hzero : P[Y
      | ℳ] =ᵐ[P] fun _ => 0) : Integrable (fun ω => X ω
    * Y ω) P ∧ (∫ ω, X ω * Y ω ∂P) = 0 := by
  have hint := hX.integrable_mul hY
  have hpull := condExp_mul_of_stronglyMeasurable_left hmX hint (hY.integrable one_le_two)
  simp only [Pi.mul_def] at hpull
  refine ⟨hint, ?_⟩
  calc
    _ = ∫ ω, P[(fun ω => X ω * Y ω) | ℳ] ω ∂P := (integral_condExp hℳ).symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hpull, hzero] with ω hp hz
      change P[(fun ω => X ω * Y ω) | ℳ] ω = 0
      simpa only [hz, mul_zero] using hp

/-- An elementary Brownian sum is the continuous integral of its literal
step integrand. This identifies the frozen coefficients in [BI-3.4a]. -/
theorem PredictableElementary.exists_integral_version {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T :
    ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB :
      IsBrownianVectorOn ℱ a T B P) (i : ι) (H :
    PredictableElementary ℱ T P) : ∃ f : elementaryIntegralDomain ℱ T P, (∀ᵐ z
      ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2) ∧
    IsContinuousBrownianIntegral hB i f (H.brownianSum B i) := by
  have : IsProbabilityMeasure P := hB.probability
  have hmem := H.memLp_process_provider
  let f : elementaryIntegralDomain ℱ T P :=
    ⟨hmem.toLp _, elementaryClasses_le_domain ⟨H, hmem.coeFn_toLp⟩⟩
  have hf : ∀ᵐ z ∂timeProbabilityMeasure T P, f.val z = H.process z.1 z.2 := hmem.coeFn_toLp
  refine ⟨f, hf, fun u => H.measurable_brownianSum_provider hB i u,
    H.continuous_brownianSum hB i, fun u => ?_⟩
  exact (brownianIntegralL2_elementary_provider hB i u H f hf).symm

/-- The error of freezing a stochastic integrand at a left endpoint has
zero conditional mean and its exact Itô mean-square error. This is the
local error in the product-rule extension of [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.freezing_error
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I H : Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2)
    (s t : Iic T) (hst : s ≤ t) (hHs : Measurable[ℱ s.val] (H s)) (hH2 : MemLp (H s) 2 P) :
    let R := fun ω => I t ω - I s ω - H s ω * (B t ω i - B s ω i)
    let Z := fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      if s.val < z.1 ∧ z.1 ≤ t.val then (H ⟨z.1, hz⟩ z.2 - H s z.2) ^ 2 else 0 else 0
    MemLp R 2 P ∧ P[R | ℱ s.val] =ᵐ[P] (fun _ => 0) ∧ Integrable Z (timeProbabilityMeasure T P) ∧
      (∫ ω, R ω ^ 2 ∂P) = a i i * ∫ z, Z z ∂timeProbabilityMeasure T P := by
  have : IsProbabilityMeasure P := hB.probability
  let G : PredictableElementary ℱ T P := {
    count := 1
    left := fun _ => s
    right := fun _ => t
    left_le_right := fun _ => hst
    coeff := fun _ => H s
    measurable_coeff := fun _ => hHs
    memLp_coeff := fun _ => hH2 }
  obtain ⟨g, hg, hG⟩ := G.exists_integral_version hB i
  have hD : IsContinuousBrownianIntegral hB i (f - g)
      (fun u ω => I u ω - G.brownianSum B i u ω) := by
    have hh := hI.linear_provider hG 1 (-1)
    have hneg : (-1 : ℝ) • g = -g := neg_one_smul ℝ g
    rw [one_smul, hneg, ← sub_eq_add_neg] at hh
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using hh
  have hDt (ω : Ω) : G.brownianSum B i t ω = H s ω * (B t ω i - B s ω i) := by
    simp only [PredictableElementary.brownianSum, G, Fin.sum_univ_one,
      min_self, min_eq_left hst]
  have hDs (ω : Ω) : G.brownianSum B i s ω = 0 := by
    simp only [PredictableElementary.brownianSum, G, Fin.sum_univ_one,
      min_self, min_eq_right hst, sub_self, mul_zero]
  have he (ω : Ω) : (I t ω - G.brownianSum B i t ω) - (I s ω - G.brownianSum B i s ω) =
        I t ω - I s ω - H s ω * (B t ω i - B s ω i) := by
    rw [hDt, hDs]
    ring
  -- The error itself is an integral increment, hence has conditional mean zero.
  have hDm := hD.martingale_provider.1
  refine ⟨((hD.memLp_and_zero_provider.1 t).sub (hD.memLp_and_zero_provider.1 s)).ae_eq
    (Eventually.of_forall he), ?_, ?_⟩
  · have hh := condExp_sub (hDm.integrable t) (hDm.integrable s) (ℱ s.val)
    have hc := condExp_of_stronglyMeasurable (ℱ.le s.val) (hDm.stronglyMeasurable s) (hDm.integrable
      s)
    refine (condExp_congr_ae (Eventually.of_forall (fun ω => (he ω).symm))).trans ?_
    filter_upwards [hh, hDm.condExp_ae_eq hst] with ω hhω htω
    change P[(fun ω => I t ω - G.brownianSum B i t ω) -
      (fun ω => I s ω - G.brownianSum B i s ω) | ℱ s.val] ω = 0
    rw [hhω, Pi.sub_apply]
    exact (congrArg₂ (fun x y : ℝ => x - y) htω (congrFun hc ω)).trans (sub_self _)
  -- The stopped isometry gives precisely the squared coefficient error.
  let W := stoppedIntervalIntegrand (fun v ω => (f - g).val (v, ω)) (fun _ => s) (fun _ => t)
  have hsq := hD.stopped_cross_provider hD (fun _ => s) (fun _ => t)
    (fun _ => s) (fun _ => t) (isStoppingTime_const ℱ s.val) (isStoppingTime_const ℱ t.val)
    (isStoppingTime_const ℱ s.val) (isStoppingTime_const ℱ t.val) (fun _ => hst) (fun _ => hst)
  have hz : (fun z : ℝ≥0 × Ω => W z.1 z.2 * W z.1 z.2) =ᵐ[timeProbabilityMeasure T P]
      (fun z => if hzt : z.1 ≤ T then if s.val < z.1 ∧ z.1 ≤ t.val then
        (H ⟨z.1, hzt⟩ z.2 - H s z.2) ^ 2 else 0 else 0) := by
    filter_upwards [hf, hg, Lp.coeFn_sub f.val g.val, ae_timeProbabilityMeasure_mem_Ioc T P]
      with z hfz hgz hsub hzt
    dsimp only [W, stoppedIntervalIntegrand]
    rw [dite_eq_left hzt.2]
    by_cases hcell : s.val < z.1 ∧ z.1 ≤ t.val
    · change (if s.val < z.1 ∧ z.1 ≤ t.val then (f - g).val z else 0) *
        (if s.val < z.1 ∧ z.1 ≤ t.val then (f - g).val z else 0) =
          if s.val < z.1 ∧ z.1 ≤ t.val then (H ⟨z.1, hzt.2⟩ z.2 - H s z.2) ^ 2 else 0
      rw [ite_eq_left hcell, ite_eq_left hcell]
      have hd : (f - g).val z = f.val z - g.val z := hsub
      rw [hd, hfz hzt.2, hgz]
      simp only [PredictableElementary.process, G, Fin.sum_univ_one, ite_eq_left hcell, pow_two]
    · simp only [hcell, ite_false, mul_zero]
  refine ⟨hsq.2.1.congr hz, ?_⟩
  calc
    _ = ∫ ω, ((I t ω - G.brownianSum B i t ω) - (I s ω - G.brownianSum B i s ω)) *
        ((I t ω - G.brownianSum B i t ω) - (I s ω - G.brownianSum B i s ω)) ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by
        change (I t ω - I s ω - H s ω * (B t ω i - B s ω i)) ^ 2 = _
        exact (congrArg (fun x : ℝ => x ^ 2) (he ω).symm).trans (pow_two _))
    _ = _ := hsq.2.2.trans (congrArg (fun r : ℝ => a i i * r) (integral_congr_ae hz))

/-- Exactly one partition cell contributes to the squared coefficient
error at a positive time; [BI-3.4a]. -/
theorem TimePartition.sum_cell_sq_error {T : ℝ≥0} (p : TimePartition T) (H : Iic T → ℝ) (v : Iic T)
  (hv : 0 < v.val) : (∑ k : Fin p.count, if p.point
    k.castSucc < v ∧ v ≤ p.point k.succ then (H v - H (p.point k.castSucc)) ^ 2 else 0) = (H v -
      p.leftStep H v) ^ 2 := by
  obtain ⟨k, hk⟩ := p.exists_cell v hv
  rw [p.leftStep_eq H v k hk]
  simpa only [indicator_apply, mem_Ioc] using
    p.cellSum_fun_eq (fun j w => (H w - H (p.point j.castSucc)) ^ 2) v k hk

/-- The sum of the mean-square freezing errors tends to zero for a
bounded continuous adapted integrand. This is the approximation step in
the extension of the product rule from [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_sum_freezing_error_sq {Ω ι : Type*} {mΩ :
  MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration
    ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB :
      IsBrownianVectorOn ℱ a T B P} {i : ι} {f :
    elementaryIntegralDomain ℱ T P} {I H : Iic T → Ω → ℝ} (hI : IsContinuousBrownianIntegral hB i f
      I) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz :
    z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hHc : ∀ᵐ ω ∂P,
      Continuous (fun u => H u ω)) (C : ℝ) (hC : 0 ≤ C) (hHb : ∀ᵐ
    ω ∂P, ∀ u, |H u ω| ≤ C) (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝
      0)) : (∀ n, Integrable (fun ω => ∑ k : Fin (p
    n).count, (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω - H ((p n).point k.castSucc)
      ω * (B ((p n).point k.succ) ω i - B ((p n).point
    k.castSucc) ω i)) ^ 2) P) ∧ Tendsto (fun n => ∫ ω, ∑ k : Fin (p n).count, (I ((p n).point
      k.succ) ω - I ((p n).point k.castSucc) ω - H ((p
    n).point k.castSucc) ω * (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let R := fun n (k : Fin (p n).count) ω =>
    I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω -
      H ((p n).point k.castSucc) ω *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)
  let Z := fun n (k : Fin (p n).count) (z : ℝ≥0 × Ω) => if hz : z.1 ≤ T then
    if ((p n).point k.castSucc).val < z.1 ∧ z.1 ≤ ((p n).point k.succ).val then
      (H ⟨z.1, hz⟩ z.2 - H ((p n).point k.castSucc) z.2) ^ 2 else 0 else 0
  have hH2 u : MemLp (H u) 2 P := MemLp.of_bound
    ((hHa u).mono (ℱ.le _) le_rfl).aestronglyMeasurable C
    (hHb.mono (fun ω h => by simpa only [Real.norm_eq_abs] using h u))
  have hcell n (k : Fin (p n).count) := hI.freezing_error hf
    ((p n).point k.castSucc) ((p n).point k.succ)
    ((p n).monotone_point (Fin.castSucc_le_succ k)) (hHa _) (hH2 _)
  have hRi n k : Integrable (fun ω => R n k ω ^ 2) P := (hcell n k).1.integrable_sq
  have hZi n k : Integrable (Z n k) (timeProbabilityMeasure T P) := (hcell n k).2.2.1
  have hsum n : Integrable (fun ω => ∑ k, R n k ω ^ 2) P :=
    integrable_finsetSum _ (fun k _ => hRi n k)
  refine ⟨hsum, ?_⟩
  let V := fun n z => ∑ k, Z n k z
  have hVi n : Integrable (V n) (timeProbabilityMeasure T P) :=
    integrable_finsetSum _ (fun k _ => hZi n k)
  have hVeq n (z : ℝ≥0 × Ω) (hzt : z.1 ∈ Ioc 0 T) :
      V n z = (H ⟨z.1, hzt.2⟩ z.2 - (p n).leftStep (fun u => H u z.2) ⟨z.1, hzt.2⟩) ^ 2 := by
    dsimp only [V, Z]
    simp only [dite_eq_left hzt.2]
    exact (p n).sum_cell_sq_error (fun u => H u z.2) ⟨z.1, hzt.2⟩ hzt.1
  -- Continuity controls the coefficient error along each path; boundedness dominates it.
  have hVb n : ∀ᵐ z ∂timeProbabilityMeasure T P, ‖V n z‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T P,
      Measure.quasiMeasurePreserving_snd.tendsto_ae hHb] with z hzt hb
    rw [hVeq n z hzt, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    obtain ⟨k, hk⟩ := (p n).exists_cell ⟨z.1, hzt.2⟩ hzt.1
    rw [(p n).leftStep_eq _ _ k hk]
    have ha : |H ⟨z.1, hzt.2⟩ z.2 - H ((p n).point k.castSucc) z.2| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith only [hb ⟨z.1, hzt.2⟩, hb ((p n).point k.castSucc)])
    calc
      _ = |H ⟨z.1, hzt.2⟩ z.2 - H ((p n).point k.castSucc) z.2| ^ 2 := (sq_abs _).symm
      _ ≤ _ := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) hC)).mpr ha
  have hVlim : ∀ᵐ z ∂timeProbabilityMeasure T P,
      Tendsto (fun n => V n z) atTop (𝓝 0) := by
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T P,
      Measure.quasiMeasurePreserving_snd.tendsto_ae hHc] with z hzt hc
    have hh := ((TimePartition.tendsto_leftStep p hp (fun u => H u z.2) hc
      ⟨z.1, hzt.2⟩ hzt.1).const_sub (H ⟨z.1, hzt.2⟩ z.2)).pow 2
    have hh' : Tendsto (fun n => (H ⟨z.1, hzt.2⟩ z.2 -
        (p n).leftStep (fun u => H u z.2) ⟨z.1, hzt.2⟩) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using hh
    exact hh'.congr' (Eventually.of_forall (fun n => (hVeq n z hzt).symm))
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (2 * C) ^ 2)
    (fun n => (hVi n).aestronglyMeasurable) (integrable_const _) hVb hVlim
  have hsum_eq n : (∫ ω, ∑ k, R n k ω ^ 2 ∂P) =
      a i i * ∫ z, V n z ∂timeProbabilityMeasure T P := by
    calc
      _ = ∑ k, ∫ ω, R n k ω ^ 2 ∂P := integral_finsetSum _ (fun k _ => hRi n k)
      _ = ∑ k, a i i * ∫ z, Z n k z ∂timeProbabilityMeasure T P :=
        Finset.sum_congr rfl (fun k _ => (hcell n k).2.2.2)
      _ = _ := by rw [← Finset.mul_sum, integral_finsetSum _ (fun k _ => hZi n k)]
  have ht' : Tendsto (fun n => a i i * ∫ z, V n z ∂timeProbabilityMeasure T P) atTop (𝓝 0) := by
    simpa only [integral_zero, mul_zero] using ht.const_mul (a i i)
  exact ht'.congr' (Eventually.of_forall (fun n => (hsum_eq n).symm))

/-- Bounded adapted left weights preserve the vanishing freezing error
in probability. Orthogonality of different cells is the stochastic
Riemann-sum step of the product rule in [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_weighted_freezing_error {Ω ι : Type*} {mΩ :
  MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ :
    Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace
      ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {I H : Iic T → Ω → ℝ} (hI : IsContinuousBrownianIntegral hB
      i f I) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀
    hz : z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hHc : ∀ᵐ ω ∂P,
      Continuous (fun u => H u ω)) (C : ℝ) (hC : 0 ≤ C) (hHb
    : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) (F : Iic T → Ω → ℝ) (hFa : ∀ u, Measurable[ℱ u.val] (F u)) (D : ℝ)
      (hD : 0 ≤ D) (hFb : ∀ᵐ ω ∂P, ∀ u, |F u ω| ≤ D) (p :
    ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) : TendstoInMeasure P (fun
      n ω => ∑ k : Fin (p n).count, F ((p n).point
    k.castSucc) ω * (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω - H ((p n).point
      k.castSucc) ω * (B ((p n).point k.succ) ω i - B ((p
    n).point k.castSucc) ω i))) atTop (fun _ => 0) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let R := fun n (k : Fin (p n).count) ω =>
    I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω - H ((p n).point k.castSucc) ω *
      (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)
  let Q := fun n (k : Fin (p n).count) ω => F ((p n).point k.castSucc) ω * R n k ω
  have hH2 u : MemLp (H u) 2 P := MemLp.of_bound
    ((hHa u).mono (ℱ.le _) le_rfl).aestronglyMeasurable C
    (hHb.mono (fun ω h => by simpa only [Real.norm_eq_abs] using h u))
  have hFtop u : MemLp (F u) ∞ P := MemLp.of_bound
    ((hFa u).mono (ℱ.le _) le_rfl).aestronglyMeasurable D
    (hFb.mono (fun ω h => by simpa only [Real.norm_eq_abs] using h u))
  have hr n (k : Fin (p n).count) := hI.freezing_error hf
    ((p n).point k.castSucc) ((p n).point k.succ)
    ((p n).monotone_point (Fin.castSucc_le_succ k)) (hHa _) (hH2 _)
  have hQ2 n k : MemLp (Q n k) 2 P := (hFtop _).mul (hr n k).1
  have hQB n k : Measurable[ℱ ((p n).point k.succ).val] (Q n k) := by
    have hst := (p n).monotone_point (Fin.castSucc_le_succ k)
    have hBi u : Measurable[ℱ u.val] (fun ω => B u ω i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB.adapted u)
    exact ((hFa _).mono (ℱ.mono hst) le_rfl).mul
      (((hI.1 _).sub ((hI.1 _).mono (ℱ.mono hst) le_rfl)).sub
        (((hHa _).mono (ℱ.mono hst) le_rfl).mul
          ((hBi _).sub ((hBi _).mono (ℱ.mono hst) le_rfl))))
  have hQzero n k : P[Q n k | ℱ ((p n).point k.castSucc).val] =ᵐ[P] (fun _ => 0) := by
    have hh := condExp_mul_of_stronglyMeasurable_left (hFa _).stronglyMeasurable
      ((hQ2 n k).integrable one_le_two) ((hr n k).1.integrable one_le_two)
    simp only [Pi.mul_def] at hh
    filter_upwards [hh, (hr n k).2.1] with ω he hz
    change P[(fun ω => F ((p n).point k.castSucc) ω * R n k ω) | ℱ ((p n).point k.castSucc).val] ω =
        0
    have hz' : P[R n k | ℱ ((p n).point k.castSucc).val] ω = 0 := hz
    exact he.trans ((congrArg (fun x : ℝ => F ((p n).point k.castSucc) ω * x) hz').trans (mul_zero
      _))
  -- Distinct cell errors are orthogonal after multiplication by their past weights.
  have hforward n (k l : Fin (p n).count) (hkl : k < l) :
      (∫ ω, Q n k ω * Q n l ω ∂P) = 0 := by
    have ho : (p n).point k.succ ≤ (p n).point l.castSucc :=
      (p n).monotone_point (show k.succ ≤ l.castSucc from Nat.succ_le_of_lt hkl)
    exact (integral_past_mul_condExp_zero (ℱ.le _) ((hQB n k).mono (ℱ.mono ho)
      le_rfl).stronglyMeasurable
      (hQ2 n k) (hQ2 n l) (hQzero n l)).2
  have horth n (k l : Fin (p n).count) (hkl : k ≠ l) :
      (∫ ω, Q n k ω * Q n l ω ∂P) = 0 := by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hforward n k l h
    · exact (integral_congr_ae (Eventually.of_forall (fun ω => mul_comm (Q n k ω) (Q n l ω)))).trans
        (hforward n l k h)
  have hsum2 n : MemLp (fun ω => ∑ k, Q n k ω) 2 P :=
    memLp_finsetSum _ (fun k _ => hQ2 n k)
  have hbound n : (∫ ω, (∑ k, Q n k ω) ^ 2 ∂P) ≤ D ^ 2 * ∫ ω, ∑ k, R n k ω ^ 2 ∂P := by
    calc
      _ = ∑ k, ∫ ω, Q n k ω ^ 2 ∂P :=
        (integral_sq_sum_of_orthogonal (Q n) (hQ2 n) (horth n)).2
      _ ≤ ∑ k, D ^ 2 * ∫ ω, R n k ω ^ 2 ∂P := by
        apply Finset.sum_le_sum
        intro k _
        rw [← integral_const_mul]
        apply integral_mono_ae (hQ2 n k).integrable_sq ((hr n k).1.integrable_sq.const_mul _)
        filter_upwards [hFb] with ω hb
        change (F ((p n).point k.castSucc) ω * R n k ω) ^ 2 ≤ D ^ 2 * R n k ω ^ 2
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hD).mpr (hb _)) (sq_nonneg _)
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact (integral_finsetSum _ (fun k _ => (hr n k).1.integrable_sq)).symm
  have hlimit := (hI.tendsto_sum_freezing_error_sq hf hHa hHc C hC hHb p hp).2
  have hs : Tendsto (fun n => ∫ ω, (∑ k, Q n k ω) ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hbound
      (by simpa only [mul_zero] using hlimit.const_mul (D ^ 2))
  -- Convert the mean-square estimate to convergence in probability.
  let q := fun n => (hsum2 n).toLp (fun ω => ∑ k, Q n k ω)
  have hnorm n : Real.sqrt (∫ ω, (∑ k, Q n k ω) ^ 2 ∂P) = ‖q n‖ := by
    calc
      _ = Real.sqrt (∫ ω, (q n ω) ^ 2 ∂P) := congrArg Real.sqrt
        (integral_congr_ae (((hsum2 n).coeFn_toLp).fun_comp (fun x : ℝ => x ^ 2)).symm)
      _ = _ := by rw [(integral_sq_eq_norm_sq (q n)).2, Real.sqrt_sq (norm_nonneg _)]
  have hn : Tendsto (fun n => ‖q n‖) atTop (𝓝 0) := by
    simpa only [hnorm, Real.sqrt_zero] using hs.sqrt
  have hq : Tendsto q atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  exact (tendstoInMeasure_of_tendsto_Lp hq).congr (fun n => (hsum2 n).coeFn_toLp)
    (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P))

/-- A real error bounded in absolute value by an error tending to zero
in probability also tends to zero; [BI-3.4a]. -/
theorem tendstoInMeasure_real_zero_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {F G : ℕ → Ω → ℝ} (hm : ∀ n,
    Measurable (F n)) (hG : TendstoInMeasure P G atTop (fun _ => 0)) (hb : ∀ n, ∀ᵐ ω ∂P, |F n ω|
      ≤ G n ω) : TendstoInMeasure P F atTop (fun _ => 0) :=
    by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro ns hns
  obtain ⟨r, hr, hg⟩ := (hG.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r, hr, ?_⟩
  filter_upwards [hg, ae_all_iff.mpr hb] with ω hgω hbω
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hbω (ns (r n))) hgω)

/-- Cauchy--Schwarz makes an increment-product error negligible when one
sum of squared increments vanishes and the other converges in probability.
This is the covariation stability step in [BI-3.4a]. -/
theorem tendstoInMeasure_sum_mul_zero_of_sum_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] (m : ℕ → ℕ) (X Y : (n : ℕ) →
    Fin (m n) → Ω → ℝ) (hXm : ∀ n k, Measurable (X n k)) (hYm : ∀ n k, Measurable (Y n k)) (Y₀ : Ω
      → ℝ) (hX : TendstoInMeasure P (fun n ω => ∑ k, X n
    k ω ^ 2) atTop (fun _ => 0)) (hY : TendstoInMeasure P (fun n ω => ∑ k, Y n k ω ^ 2) atTop Y₀) :
      TendstoInMeasure P (fun n ω => ∑ k, X n k ω * Y n
    k ω) atTop (fun _ => 0) := by
  have hh := tendstoInMeasure_real_binary
    (fun n ω => ∑ k, X n k ω ^ 2) (fun n ω => ∑ k, Y n k ω ^ 2)
    (fun _ => 0) Y₀
    (fun n => Finset.measurable_sum _ (fun k _ => (hXm n k).pow_const 2))
    (fun n => Finset.measurable_sum _ (fun k _ => (hYm n k).pow_const 2))
    hX hY (fun z => Real.sqrt z.1 * Real.sqrt z.2) (by fun_prop)
  apply tendstoInMeasure_real_zero_of_abs_le
    (fun n => Finset.measurable_sum _ (fun k _ => (hXm n k).mul (hYm n k)))
    (by simpa only [Real.sqrt_zero, zero_mul] using hh)
  intro n
  exact Eventually.of_forall (fun ω => by
    calc
      _ ≤ ∑ k, |X n k ω * Y n k ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |X n k ω| * |Y n k ω| := by simp only [abs_mul]
      _ ≤ Real.sqrt (∑ k, |X n k ω| ^ 2) * Real.sqrt (∑ k, |Y n k ω| ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = _ := by simp only [sq_abs])

/-- Vanishing mean absolute error implies convergence in probability;
the integrability guards are explicit in the product approximation of
[BI-3.4a]. -/
theorem tendstoInMeasure_zero_of_integral_norm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : ℕ → Ω → ℝ} (hF : ∀ n, Integrable (F n) P)
    (hlim : Tendsto (fun n => ∫ ω, ‖F n ω‖ ∂P) atTop (𝓝 0)) : TendstoInMeasure P F atTop (fun _
      => 0) := by
  let q := fun n => (memLp_one_iff_integrable.mpr (hF n)).toLp (F n)
  have he n : ‖q n‖ = ∫ ω, ‖F n ω‖ ∂P :=
    (L1.norm_eq_integral_norm (q n)).trans
      (integral_congr_ae ((memLp_one_iff_integrable.mpr (hF n)).coeFn_toLp.fun_comp (fun x : ℝ
        => ‖x‖)))
  have hn : Tendsto (fun n => ‖q n‖) atTop (𝓝 0) := by
    simpa only [he] using hlim
  exact (tendstoInMeasure_of_tendsto_Lp (tendsto_zero_iff_norm_tendsto_zero.mpr hn)).congr
    (fun n => (memLp_one_iff_integrable.mpr (hF n)).coeFn_toLp) (Lp.coeFn_zero (E := ℝ) (p := 1) (μ
      := P))

/-- The total squared freezing error vanishes in probability for bounded
continuous adapted coefficients; [BI-3.4a]. -/
theorem IsContinuousBrownianIntegral.tendsto_freezing_error_energy {Ω ι : Type*} {mΩ :
  MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration
    ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB :
      IsBrownianVectorOn ℱ a T B P} {i : ι} {f :
    elementaryIntegralDomain ℱ T P} {I H : Iic T → Ω → ℝ} (hI : IsContinuousBrownianIntegral hB i f
      I) (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz :
    z.1 ≤ T, f.val z = H ⟨z.1, hz⟩ z.2) (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hHc : ∀ᵐ ω ∂P,
      Continuous (fun u => H u ω)) (C : ℝ) (hC : 0 ≤ C) (hHb : ∀ᵐ
    ω ∂P, ∀ u, |H u ω| ≤ C) (p : ℕ → TimePartition T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝
      0)) : TendstoInMeasure P (fun n ω => ∑ k : Fin (p
    n).count, (I ((p n).point k.succ) ω - I ((p n).point k.castSucc) ω - H ((p n).point k.castSucc)
      ω * (B ((p n).point k.succ) ω i - B ((p n).point
    k.castSucc) ω i)) ^ 2) atTop (fun _ => 0) := by
  have he := hI.tendsto_sum_freezing_error_sq hf hHa hHc C hC hHb p hp
  apply tendstoInMeasure_zero_of_integral_norm he.1
  convert he.2 using 1
  funext n
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω => Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg
    _)))

/-- The energy of frozen stochastic increments converges to its ordinary
quadratic-variation integral, using the merged Brownian quadratic-sum
result of [BI-3.4a]. -/
theorem IsBrownianVectorOn.tendsto_frozen_integrand_energy {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB :
      IsBrownianVectorOn ℱ a T B P) (i : ι) (H : Iic T → Ω → ℝ)
    (hHa : ∀ u, Measurable[ℱ u.val] (H u)) (hHc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) (C : ℝ)
        (hHb :
      ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) (p : ℕ → TimePartition
    T) (hp : Tendsto (fun n => (p n).mesh) atTop (𝓝 0)) : (∀ᵐ ω ∂P, Integrable (fun u => a i i * H u
      ω ^ 2) (occupationTimeMeasure T)) ∧
    TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count, (H ((p n).point k.castSucc) ω * (B ((p
      n).point k.succ) ω i - B ((p n).point k.castSucc) ω
    i)) ^ 2) atTop (fun ω => ∫ u, a i i * H u ω ^ 2 ∂occupationTimeMeasure T) := by
  have hb : ∀ᵐ ω ∂P, ∀ u, |H u ω ^ 2| ≤ C ^ 2 := by
    filter_upwards [hHb] with ω hb u
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg (H u ω)).trans (hb u))).mpr (hb u)
  have hh := hB.tendsto_weighted_increment_product (fun u ω => H u ω ^ 2)
    (fun u => (hHa u).pow_const 2) (hHc.mono (fun _ hc => hc.pow 2))
    (C ^ 2) (sq_nonneg _) hb p hp i i
  refine ⟨hh.1, hh.2.congr (fun n => Eventually.of_forall (fun ω => ?_)) EventuallyEq.rfl⟩
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Convergence in probability localizes on events whose complements
vanish in measure. This passes the bounded product rule to continuous
coefficients in [BI-3.4a], [BI-4.5]. -/
theorem tendstoInMeasure_of_localization {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : ℕ
  → Ω → ℝ} {G : Ω → ℝ} (A : ℕ → Set Ω) (F' : ℕ → ℕ
    → Ω → ℝ) (G' : ℕ → Ω → ℝ) (hcover : Tendsto (fun k => P (A k)ᶜ) atTop (𝓝 0)) (hlim : ∀ k,
      TendstoInMeasure P (F' k) atTop (G' k)) (heq : ∀ k, ∀ᵐ
    ω ∂P, ω ∈ A k → (∀ n, F n ω = F' k n ω) ∧ G ω = G' k ω) : TendstoInMeasure P F atTop G := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hcover (δ / 2) (ENNReal.half_pos hδ.ne')).exists
  have hb n : P {ω | ε ≤ edist (F n ω) (G ω)} ≤
      P {ω | ε ≤ edist (F' k n ω) (G' k ω)} + P (A k)ᶜ := by
    apply le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [heq k] with ω he hω
    by_cases ha : ω ∈ A k
    · left
      change ε ≤ edist (F' k n ω) (G' k ω)
      rwa [← (he ha).1 n, ← (he ha).2]
    · exact Or.inr ha
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hlim k ε hε) (δ / 2) (ENNReal.half_pos hδ.ne')]
    with n hn
  exact (hb n).trans ((add_le_add hn hk).trans_eq (ENNReal.add_halves δ))

/-- Measurable path bounds exhaust every continuous path; [BI-3.4a]. -/
theorem exists_measurable_path_bound_events {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {T : ℝ≥0} (H : Iic T → Ω → ℝ) (hm
    : ∀ u, Measurable (H u)) (hc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω)) : ∃ A : ℕ → Set Ω, (∀ n,
      MeasurableSet (A n)) ∧ Tendsto (fun n => P (A n)ᶜ)
    atTop (𝓝 0) ∧ ∀ᵐ ω ∂P, ∀ n, ω ∈ A n → ∀ u, ‖H u ω‖ ≤ (n + 1 : ℝ) := by
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense (Iic T)
  let A := fun n : ℕ => {ω | ∀ u ∈ D, ‖H u ω‖ ≤ (n + 1 : ℝ)}
  have hAm n : MeasurableSet (A n) := by
    have he : A n = ⋂ u ∈ D, {ω | ‖H u ω‖ ≤ (n + 1 : ℝ)} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact MeasurableSet.biInter hD (fun u _ => measurableSet_le (hm u).norm measurable_const)
  have hmono : Monotone A := by
    intro n m hnm ω hω u hu
    exact (hω u hu).trans (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcover : ∀ᵐ ω ∂P, ∃ n, ω ∈ A n := by
    filter_upwards [hc] with ω hω
    obtain ⟨C, _, hb⟩ := (isCompact_range hω).isBounded.exists_pos_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact ⟨n, fun u _ => (hb _ ⟨u, rfl⟩).trans (hn.le.trans (by linarith))⟩
  have hnull : P (⋂ n, (A n)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcover] with ω hω hbad
    obtain ⟨n, hn⟩ := hω
    exact (mem_iInter.mp hbad n) hn
  have ht := tendsto_measure_iInter_atTop (fun n => (hAm n).compl.nullMeasurableSet)
    (fun n m hnm => compl_subset_compl.mpr (hmono hnm)) ⟨0, measure_ne_top P _⟩
  refine ⟨A, hAm, ?_, ?_⟩
  · rwa [hnull] at ht
  · filter_upwards [hc] with ω hω n hn u
    exact closure_minimal hn (isClosed_le hω.norm continuous_const) (hdense u)


end PathLaws
end
