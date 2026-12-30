/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoPartitions
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ItoHorizon

/-! # The bounded-derivative Itô formula

Construct the Brownian integrals in L², telescope the Taylor expansion,
and extend the identity to every endpoint on one event; [BI-3.4a].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A bounded continuous adapted process has finite time-probability
square integral. The guard preserves the actual horizon; [BI-3.4a]. -/
theorem integrable_sq_of_bounded_continuous_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Set.Iic T → Ω → ℝ)
    (hadapted : ∀ u, Measurable[ℱ u.val] (H u))
    (hcontinuous : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) :
    Integrable (fun z : ℝ≥0 × Ω =>
      if hz : z.1 ≤ T then (H ⟨z.1, hz⟩ z.2) ^ 2 else 0)
        (timeProbabilityMeasure T P) := by
  let K := fun v ω => if hv : v ≤ T then H ⟨v, hv⟩ ω else 0
  have hKu (u : Set.Iic T) : K u.val = H u := by
    funext ω
    dsimp only [K]
    split
    · rfl
    · rename_i hu
      exact (hu u.property).elim
  have hK : IsContinuousAdaptedOn ℱ T P K := by
    constructor
    · intro u
      rw [hKu]
      exact hadapted u
    · simpa only [hKu] using hcontinuous
  have hm := aestronglyMeasurable_predictable_of_continuous_adapted hK
  have hm' : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => K z.1 z.2)
      (timeProbabilityMeasure T P) :=
    hm.mono (predictable_le_product ℱ)
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  have hb : ∀ᵐ z ∂timeProbabilityMeasure T P, |K z.1 z.2| ≤ C := by
    have hp : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ u, |H u z.2| ≤ C :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hbound
    filter_upwards [hp] with z hz
    dsimp only [K]
    split
    · exact hz _
    · simpa only [abs_zero] using hC
  have hi : Integrable (fun z : ℝ≥0 × Ω => (K z.1 z.2) ^ 2)
      (timeProbabilityMeasure T P) := by
    apply Integrable.of_bound (hm'.pow 2) (C ^ 2)
    filter_upwards [hb] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (K z.1 z.2) ^ 2 ≤ C ^ 2
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr hz
  convert hi using 1
  funext z
  dsimp only [K]
  split <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- A bounded continuous adapted input has a continuous L² Brownian integral
of its closed-domain representative; [BI-3.4a]. -/
theorem exists_integral_of_bounded_continuous_adapted
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P) (i : ι) (H : Iic T → Ω → ℝ)
    (ha : ∀ u, Measurable[ℱ u.val] (H u))
    (hc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) :
    ∃ (f : elementaryIntegralDomain ℱ T P) (I : Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.val z = H ⟨z.1, hz⟩ z.2) ∧
      IsContinuousBrownianIntegral hB i f I := by
  have : IsProbabilityMeasure P := hB.probability
  -- Construct the L² input first, then take its continuous integral.
  obtain ⟨f, hf⟩ := exists_elementaryIntegralDomain_of_continuous_adapted H ha hc
    (integrable_sq_of_bounded_continuous_adapted H ha hc C hC hb)
  obtain ⟨I, hI⟩ := exists_continuousBrownianIntegral_provider hB i f
  exact ⟨f, I, hf, hI⟩

/-- Coordinate expansion of a continuous real linear functional for
the Brownian first-order sum in [BI-3.4a]. -/
theorem linear_eq_sum_coordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] ℝ) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i, L (EuclideanSpace.single i 1) * v i := by
  conv_lhs => rw [euclidean_eq_sum_single v]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The terminal Itô identity for bounded spatial derivatives, with
the continuous L2 integrals specified as objects. This is the partition
argument before the spatial cutoffs in [BI-3.4a]. -/
theorem C12Function.ito_terminal_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgrad : ∀ u x, ‖F.gradient u x‖ ≤ C)
    (hhess : ∀ u x, ‖spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D)
    (f : ι → elementaryIntegralDomain ℱ T P)
    (I : ι → Set.Iic T → Ω → ℝ)
    (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f i).val z = F.gradient ⟨z.1, hz⟩ (B ⟨z.1, hz⟩ z.2 + A ⟨z.1, hz⟩ z.2)
        (EuclideanSpace.single i 1))
    (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) :
    let X := fun u ω => B u ω + A u ω
    ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
      hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
      Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
      F.toFun (T : ℝ) (X ⟨T, le_rfl⟩ ω) - F.toFun 0 (X ⟨0, T.val_nonneg⟩ ω) =
        (∑ i, I i ⟨T, le_rfl⟩ ω) +
        (∫ᵛ v, F.gradient v (X v ω)
          ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
        ∫ v, F.generator a v (X v ω) ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let X := fun u ω => B u ω + A u ω
  let L := fun u ω => F.gradient u (X u ω)
  let H := fun u ω => spatialHessian
    ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u (X u ω)
  have hXm u : Measurable[ℱ u.val] (X u) := (hB.adapted u).add (hAadapted u)
  have hXm' u : Measurable (X u) := (hXm u).mono (ℱ.le _) le_rfl
  have hBm u : Measurable (B u) := (hB.adapted u).mono (ℱ.le _) le_rfl
  have hLa u : Measurable[ℱ u.val] (L u) := by
    have hc : Continuous (fun x => F.gradient u x) :=
      F.continuous_gradient.comp (continuous_const.prodMk continuous_id)
    exact hc.measurable.comp (hXm u)
  have hHa u : Measurable[ℱ u.val] (H u) := by
    have hc : Continuous (fun x => spatialHessian
        ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x) :=
      F.spatialC2.2.comp (continuous_const.prodMk continuous_id)
    exact hc.measurable.comp (hXm u)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun u => X u ω) := by
    filter_upwards [hB.continuous, hA.2.1] with ω hb ha
    exact hb.add ha
  have hLc : ∀ᵐ ω ∂P, Continuous (fun u => L u ω) := by
    filter_upwards [hXc] with ω hc
    exact F.continuous_gradient.comp (continuous_id.prodMk hc)
  have hHc : ∀ᵐ ω ∂P, Continuous (fun u => H u ω) := by
    filter_upwards [hXc] with ω hc
    exact F.spatialC2.2.comp (continuous_id.prodMk hc)
  let p := TimePartition.uniform T
  have hp := TimePartition.tendsto_mesh_uniform T
  let S := fun n ω => ∑ i, ∑ k : Fin (p n).count,
    L ((p n).point k.castSucc) ω (EuclideanSpace.single i 1) *
      (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)
  let Q := fun n ω => ∑ k : Fin (p n).count, H ((p n).point k.castSucc) ω
    (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)
    (B ((p n).point k.succ) ω - B ((p n).point k.castSucc) ω)
  -- The first-order Brownian sums converge by the L2 completion.
  have hSi i : TendstoInMeasure P (fun n ω => ∑ k : Fin (p n).count,
      L ((p n).point k.castSucc) ω (EuclideanSpace.single i 1) *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i))
        atTop (I i ⟨T, le_rfl⟩) := by
    apply (hI i).tendsto_leftEndpointSum _
      (fun u => (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i
        1)).continuous.measurable.comp (hLa u))
      (hLc.mono (fun ω hc =>
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hc))
      C hC _ (hf i) p hp
    exact Filter.Eventually.of_forall (fun ω u => (F.gradient u (X u ω)).le_opNorm _ |>.trans
      (by simpa only [PiLp.norm_single, norm_one, mul_one] using hgrad u (X u ω)))
  have hmSi i n : Measurable (fun ω => ∑ k : Fin (p n).count,
      L ((p n).point k.castSucc) ω (EuclideanSpace.single i 1) *
        (B ((p n).point k.succ) ω i - B ((p n).point k.castSucc) ω i)) := by
    have hmL u := (hLa u).mono (ℱ.le _) le_rfl
    fun_prop
  have hS : TendstoInMeasure P S atTop (fun ω => ∑ i, I i ⟨T, le_rfl⟩ ω) :=
    tendstoInMeasure_real_sum _ _ hmSi hSi
  -- Centered quadratic sums give the Hessian covariance contraction.
  have hQ := hB.tendsto_bilinear_quadraticSum H hHa hHc D hD
    (Filter.Eventually.of_forall (fun ω u => hhess u (X u ω))) p hp
  -- P15 supplies the actual Taylor remainder, without a substitute bound.
  have hR := hB.tendsto_sum_abs_spatialTaylorRemainder_provider p hp A hA
    (fun u => F.toFun (u.val : ℝ)) F.spatialC2
  -- Extract one subsequence on which all stochastic limits hold pathwise.
  obtain ⟨r, hr, hSr⟩ := hS.exists_seq_tendsto_ae
  obtain ⟨q, hq, hQq⟩ := (hQ.2.comp hr.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨z, hz, hRz⟩ := (hR.comp (hr.comp hq).tendsto_atTop).exists_seq_tendsto_ae
  let N := r ∘ q ∘ z
  have hN : Tendsto N atTop atTop := (hr.comp (hq.comp hz)).tendsto_atTop
  let ps := fun n => p (N n)
  have hps : Tendsto (fun n => (ps n).mesh) atTop (𝓝 0) := hp.comp hN
  filter_upwards [hSr, hQq, hRz, hXc, hB.continuous, hA.2.1, hA.2.2, hLc, hQ.1]
    with ω hs hqω hrω hxc hbc hac hvar hlc hqi
  have hs' : Tendsto (fun n => S (N n) ω) atTop (𝓝 (∑ i, I i ⟨T, le_rfl⟩ ω)) :=
    hs.comp (hq.comp hz).tendsto_atTop
  have hq' : Tendsto (fun n => Q (N n) ω) atTop
      (𝓝 (∫ u, ∑ i, ∑ j, a i j * H u ω (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) ∂occupationTimeMeasure T)) := hqω.comp hz.tendsto_atTop
  -- The time and Stieltjes sums converge; finite-variation quadratic terms vanish.
  have ht := F.tendsto_time_increments ps hps (fun u => X u ω) hxc
  have hv := TimePartition.tendsto_stieltjesSum ps hps (fun u => A u ω) hac hvar
    (fun u => L u ω) hlc
  have he := TimePartition.tendsto_bilinear_finiteVariation_error ps hps
    (fun u => B u ω) (fun u => A u ω) hbc hac hvar
    (fun u => H u ω) D (fun u => hhess u (X u ω))
  let R := fun n => ∑ k : Fin (ps n).count, spatialTaylorRemainder
    ⟨fun u : Set.Iic T => F.toFun (u.val : ℝ), F.spatialC2⟩
    ((ps n).point k.castSucc) (X ((ps n).point k.castSucc) ω)
    (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω)
  have hr' : Tendsto R atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (norm_sum_le _ _).trans (le_refl _))
    exact hrω
  have hgen : Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) := by
    change Integrable (fun u => F.timeDeriv (u.val : ℝ) (X u ω) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, a i j * H u ω (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) _
    exact ht.1.add (hqi.const_mul _)
  refine ⟨hvar, hv.1, hgen, ?_⟩
  have hlim := ((ht.2.add (hs'.add hv.2)).add ((hq'.add he).const_mul (1 / 2 : ℝ))).add hr'
  -- The exact Taylor telescope combines the stochastic and deterministic sums.
  have htotal (n : ℕ) :
      (∑ k : Fin (ps n).count,
        (F.toFun (((ps n).point k.succ).val : ℝ) (X ((ps n).point k.succ) ω) -
          F.toFun (((ps n).point k.castSucc).val : ℝ) (X ((ps n).point k.succ) ω))) +
      (S (N n) ω + ∑ k : Fin (ps n).count, L ((ps n).point k.castSucc) ω
        (A ((ps n).point k.succ) ω - A ((ps n).point k.castSucc) ω)) +
      (1 / 2 : ℝ) * (Q (N n) ω + ∑ k : Fin (ps n).count,
        (H ((ps n).point k.castSucc) ω
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω)
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω) -
        H ((ps n).point k.castSucc) ω
          (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω)
          (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω))) + R n =
      F.toFun (T : ℝ) (X ⟨T, le_rfl⟩ ω) - F.toFun 0 (X ⟨0, T.val_nonneg⟩ ω) := by
    rw [F.partition_telescope (ps n) (fun u => X u ω)]
    have hScoord : S (N n) ω = ∑ k : Fin (ps n).count,
        L ((ps n).point k.castSucc) ω
          (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [linear_eq_sum_coordinates]
      rfl
    have hQcoord : Q (N n) ω + (∑ k : Fin (ps n).count,
        (H ((ps n).point k.castSucc) ω
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω)
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω) -
        H ((ps n).point k.castSucc) ω
          (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω)
          (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω))) =
        ∑ k : Fin (ps n).count, H ((ps n).point k.castSucc) ω
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω)
          (X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω) := by
      dsimp only [Q]
      rw [Finset.sum_sub_distrib]
      abel
    rw [hScoord, hQcoord]
    dsimp only [R]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hx : X ((ps n).point k.succ) ω - X ((ps n).point k.castSucc) ω =
        (B ((ps n).point k.succ) ω - B ((ps n).point k.castSucc) ω) +
        (A ((ps n).point k.succ) ω - A ((ps n).point k.castSucc) ω) := by
      dsimp only [X]
      abel
    dsimp only [L, H]
    simp only [hx, map_add]
  -- Uniqueness of the limit identifies the telescoped increment.
  have hequal := tendsto_nhds_unique (hlim.congr' (Filter.Eventually.of_forall htotal))
    tendsto_const_nhds
  rw [add_zero, add_zero] at hequal
  have hgi : (∫ u, F.generator a u (X u ω) ∂occupationTimeMeasure T) =
      (∫ u, F.timeDeriv (u.val : ℝ) (X u ω) ∂occupationTimeMeasure T) +
      (1 / 2 : ℝ) * (∫ u, ∑ i, ∑ j, a i j * H u ω (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) ∂occupationTimeMeasure T) := by
    exact (integral_add ht.1 (hqi.const_mul _)).trans
      (congrArg _ (integral_const_mul _ _))
  rw [hgi]
  linarith only [hequal]

/-- The real generator is jointly continuous on its actual time-state
domain, as required for the pathwise time integrals of [BI-3.4a]. -/
theorem C12Function.continuous_generator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0}
    (F : C12Function ι T) (a : Matrix ι ι ℝ) :
    Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι => F.generator a z.1 z.2) := by
  have hH := F.spatialC2.2
  have ht := F.continuous_timeDeriv
  change Continuous (fun z : Set.Iic T × EuclideanSpace ℝ ι =>
    F.timeDeriv (z.1.val : ℝ) z.2 + (1 / 2 : ℝ) * ∑ i, ∑ j,
      a i j * (fderiv ℝ (fderiv ℝ (F.toFun (z.1.val : ℝ))) z.2)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  fun_prop

/-- The bounded-derivative Itô identity at one deterministic endpoint,
using the same continuous integral witnesses as on the full horizon;
[BI-3.4a]. -/
theorem C12Function.ito_endpoint_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgrad : ∀ u x, ‖F.gradient u x‖ ≤ C)
    (hhess : ∀ u x, ‖spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D)
    (f : ι → elementaryIntegralDomain ℱ T P)
    (I : ι → Set.Iic T → Ω → ℝ)
    (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f i).val z = F.gradient ⟨z.1, hz⟩ (B ⟨z.1, hz⟩ z.2 + A ⟨z.1, hz⟩ z.2)
        (EuclideanSpace.single i 1))
    (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) (u : Set.Iic T) :
    let X := fun u ω => B u ω + A u ω
    ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
      hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
      Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
      F.toFun (u.val : ℝ) (X u ω) - F.toFun 0 (X ⟨0, T.val_nonneg⟩ ω) =
        (∑ i, I i u ω) +
        (∫ᵛ v in Set.Iic u, F.gradient v (X v ω)
          ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
        ∫ v in Set.Iic u, F.generator a v (X v ω) ∂occupationTimeMeasure T := by
  have : IsProbabilityMeasure P := hB.probability
  let inc := fun v : Set.Iic u.val => (⟨v.val, v.property.trans u.property⟩ : Set.Iic T)
  have hi : Continuous inc := continuous_subtypeVal.subtype_mk _
  let A' := fun v : Set.Iic u.val => A (inc v)
  have hA' : IsContinuousFiniteVariationProcess A' P := by
    refine ⟨fun v => hA.1 (inc v), ?_, ?_⟩
    · exact hA.2.1.mono (fun ω hc => hc.comp hi)
    · exact hA.2.2.mono (fun ω hv => boundedVariation_restrictHorizon hv u)
  have hf' i : ∀ᵐ z ∂timeProbabilityMeasure u.val P, ∀ hz : z.1 ≤ u.val,
      (restrictClosedElementaryDomain u (f i)).val z =
        (F.restrictHorizon u).gradient ⟨z.1, hz⟩
          (B (inc ⟨z.1, hz⟩) z.2 + A' ⟨z.1, hz⟩ z.2) (EuclideanSpace.single i 1) := by
    filter_upwards [restrictElementaryDomain_ae u (f i),
      ae_mono (timeProbabilityMeasure_mono (P := P) u.property) (hf i)] with z hz hfz
    exact fun hzu => hz.trans (hfz (hzu.trans u.property))
  have hu := (F.restrictHorizon u).ito_terminal_bounded (hB.restrict_provider u.property) A' hA'
    (fun v => hAadapted (inc v)) C D hC hD (fun v x => hgrad (inc v) x)
    (fun v x => hhess (inc v) x) (fun i => restrictClosedElementaryDomain u (f i))
    (fun i v ω => I i (inc v) ω) hf' (fun i => (hI i).restrictHorizon u)
  filter_upwards [hu, hA.2.2, hA.2.1, hB.continuous] with ω huω hv hac hbc
  obtain ⟨hv', _, _, he⟩ := huω
  have hevar : hv' = boundedVariation_restrictHorizon hv u := Subsingleton.elim _ _
  subst hv'
  have hlc := F.continuous_gradient.comp (continuous_id.prodMk (hbc.add hac))
  have hgc := (F.continuous_generator a).comp (continuous_id.prodMk (hbc.add hac))
  have hs := stieltjes_integral_restrictHorizon hv hac u
    (fun v => F.gradient v (B v ω + A v ω)) hlc
  have ht := time_integral_restrictHorizon u (fun v => F.generator a v (B v ω + A v ω)) hgc
  refine ⟨hv, hs.1, ht.1, ?_⟩
  rw [← hs.2.2, ← ht.2.2]
  exact he

/-- Bounded spatial derivatives give one event for every ordered pair
of endpoints. Equality on a countable dense set extends by continuity
of all three integrals, as in [BI-3.4a]. -/
theorem C12Function.ito_all_endpoints_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgrad : ∀ u x, ‖F.gradient u x‖ ≤ C)
    (hhess : ∀ u x, ‖spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D)
    (f : ι → elementaryIntegralDomain ℱ T P)
    (I : ι → Set.Iic T → Ω → ℝ)
    (hf : ∀ i, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (f i).val z = F.gradient ⟨z.1, hz⟩ (B ⟨z.1, hz⟩ z.2 + A ⟨z.1, hz⟩ z.2)
        (EuclideanSpace.single i 1))
    (hI : ∀ i, IsContinuousBrownianIntegral hB i (f i) (I i)) :
    let X := fun u ω => B u ω + A u ω
    ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
      hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
      Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
      ∀ s u : Set.Iic T, s ≤ u →
        F.toFun (u.val : ℝ) (X u ω) - F.toFun (s.val : ℝ) (X s ω) =
          (∑ i, (I i u ω - I i s ω)) +
          (∫ᵛ v in Set.Ioc s u, F.gradient v (X v ω)
            ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
          ∫ v in Set.Ioc s u, F.generator a v (X v ω) ∂occupationTimeMeasure T := by
  classical
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  have hfixed := fun n => F.ito_endpoint_bounded hB A hA hAadapted C D hC hD hgrad hhess f I hf hI
    (d n)
  filter_upwards [ae_all_iff.2 hfixed, hA.2.2, hA.2.1, hB.continuous,
    ae_all_iff.2 (fun i => (hI i).2.1)] with ω he hv hac hbc hic
  let X := fun v => B v ω + A v ω
  let L := fun v => F.gradient v (X v)
  let g := fun v => F.generator a v (X v)
  have hLc : Continuous L := F.continuous_gradient.comp (continuous_id.prodMk (hbc.add hac))
  have hgc : Continuous g := (F.continuous_generator a).comp (continuous_id.prodMk (hbc.add hac))
  have hs := continuous_stieltjes_cumulative hv hac L hLc
  have ht := continuous_time_cumulative g hgc
  have hall : ∀ u : Set.Iic T, F.toFun (u.val : ℝ) (X u) - F.toFun 0 (X ⟨0, T.val_nonneg⟩) =
      (∑ i, I i u ω) +
      (∫ᵛ v in Set.Iic u, L v ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hv.vectorMeasure]) +
      ∫ v in Set.Iic u, g v ∂occupationTimeMeasure T := by
    have hleft : Continuous (fun u => F.toFun (u.val : ℝ) (X u) - F.toFun 0 (X ⟨0,
        T.val_nonneg⟩)) :=
      (F.continuous.comp (continuous_id.prodMk (hbc.add hac))).sub continuous_const
    have hright : Continuous (fun u => (∑ i, I i u ω) +
        (∫ᵛ v in Set.Iic u, L v ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hv.vectorMeasure]) +
        ∫ v in Set.Iic u, g v ∂occupationTimeMeasure T) :=
      ((continuous_finsetSum _ (fun i _ => hic i)).add hs.2).add ht.2
    intro u
    apply congrFun (hd.equalizer hleft hright ?_) u
    funext n
    obtain ⟨hv', _, _, heq⟩ := he n
    have hevar : hv' = hv := Subsingleton.elim _ _
    subst hv'
    exact heq
  refine ⟨hv, hs.1, ht.1, ?_⟩
  intro s u hsu
  have hset : Set.Iic u \ Set.Iic s = Set.Ioc s u := by
    ext v
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact and_comm
  have hsv := VectorMeasure.setIntegral_sdiff (B := (ContinuousLinearMap.apply ℝ ℝ).flip)
    measurableSet_Iic measurableSet_Iic hs.1.integrableOn (Set.Iic_subset_Iic.mpr hsu)
  have htv := setIntegral_sdiff measurableSet_Iic ht.1.integrableOn (Set.Iic_subset_Iic.mpr hsu)
  rw [hset] at hsv htv
  rw [hsv, htv, Finset.sum_sub_distrib]
  linarith only [hall s, hall u]

/-- Bounded spatial derivatives give the real Itô formula with local
integral witnesses and all endpoint identities on one event. This is
the compact-support stage of [BI-3.4a]. -/
theorem C12Function.exists_ito_all_endpoints_bounded
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ a T B P)
    (A : Set.Iic T → Ω → EuclideanSpace ℝ ι)
    (hA : IsContinuousFiniteVariationProcess A P)
    (hAadapted : ∀ u, Measurable[ℱ u.val] (A u))
    (F : C12Function ι T) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgrad : ∀ u x, ‖F.gradient u x‖ ≤ C)
    (hhess : ∀ u x, ‖spatialHessian
      ⟨fun v : Set.Iic T => F.toFun (v.val : ℝ), F.spatialC2⟩ u x‖ ≤ D) :
    let X := fun u ω => B u ω + A u ω
    ∃ I : ι → Set.Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i
        (fun u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ ω ∂P, ∃ hvar : BoundedVariationOn (fun u => A u ω) Set.univ,
        hvar.vectorMeasure.Integrable (fun u => F.gradient u (X u ω)) ∧
        Integrable (fun u => F.generator a u (X u ω)) (occupationTimeMeasure T) ∧
        ∀ s u : Set.Iic T, s ≤ u →
          F.toFun (u.val : ℝ) (X u ω) - F.toFun (s.val : ℝ) (X s ω) =
            (∑ i, (I i u ω - I i s ω)) +
            (∫ᵛ v in Set.Ioc s u, F.gradient v (X v ω)
              ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hvar.vectorMeasure]) +
            ∫ v in Set.Ioc s u, F.generator a v (X v ω)
              ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let X := fun u ω => B u ω + A u ω
  let H := fun i u ω => F.gradient u (X u ω) (EuclideanSpace.single i 1)
  have hXm u : Measurable[ℱ u.val] (X u) := (hB.adapted u).add (hAadapted u)
  have hLm u : Measurable[ℱ u.val] (fun ω => F.gradient u (X u ω)) :=
    (F.continuous_gradient.comp (continuous_const.prodMk continuous_id)).measurable.comp (hXm u)
  have hHa i u : Measurable[ℱ u.val] (H i u) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.measurable.comp (hLm u)
  have hHc i : ∀ᵐ ω ∂P, Continuous (fun u => H i u ω) := by
    filter_upwards [hB.continuous, hA.2.1] with ω hb ha
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (F.continuous_gradient.comp (continuous_id.prodMk (hb.add ha)))
  -- Use one family of continuous L² versions throughout the endpoint proof.
  choose f I hf hI using fun i => exists_integral_of_bounded_continuous_adapted
    hB i (H i) (hHa i) (hHc i) C hC
    (Filter.Eventually.of_forall (fun ω u => (F.gradient u (X u ω)).le_opNorm _ |>.trans
      (by simpa only [PiLp.norm_single, norm_one, mul_one] using hgrad u (X u ω))))
  exact ⟨I, fun i => (hI i).isLocal (hf i),
    F.ito_all_endpoints_bounded hB A hA hAadapted C D hC hD hgrad hhess f I hf hI⟩

end PathLaws

end
