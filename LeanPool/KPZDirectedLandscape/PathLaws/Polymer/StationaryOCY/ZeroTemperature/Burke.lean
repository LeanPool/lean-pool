/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.ProcessLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.ZeroTemperature.LogGammaLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Burke -/

@[expose] public section

/-!
# Burke's theorem at zero temperature

Z, `cor:BLPP-Burke`: use the common stationary environment, pass the finite
mesh transforms to the limit, obtain continuity on one event, and transfer
the resulting law to the given last-passage realization.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY

open BLPP

private theorem brownian_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {T : Ω → E} (hT : Measurable T) {B : E → C(ℝ, ℝ)}
    (hB : Measurable B) (h : IsTwoSidedBrownianReal (fun ω => B (T ω)) P) :
    IsTwoSidedBrownianReal B (P.map T) :=
  h.of_identDistrib ⟨(hB.comp hT).aemeasurable, hB.aemeasurable,
    (Measure.map_map hB hT).symm⟩

private theorem hasLaw_push {Ω E D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace D] (P : Measure Ω)
    {T : Ω → E} (hT : Measurable T) {f : E → D} (hf : Measurable f)
    {μ : Measure D} (h : HasLaw (fun ω => f (T ω)) μ P) :
    HasLaw f μ (P.map T) :=
  ⟨hf.aemeasurable, (Measure.map_map hf hT).trans h.map_eq⟩

private theorem brownian_on_comp {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    {I : Set ℝ≥0} {X : I → E → ℝ} (hX : ∀ t, Measurable (X t))
    (h : is_standard_brownian_on I X (P.map T)) :
    is_standard_brownian_on I (fun t ω => X t (T ω)) P := by
  refine ⟨h.1, fun t => (h.2.1 t).fun_comp (hasLaw_map hT.aemeasurable), ?_,
    ae_of_ae_map hT.aemeasurable h.2.2.2⟩
  intro m t ht
  obtain ⟨hi, hl⟩ := h.2.2.1 m t ht
  exact ⟨(independent_map_iff P hT _ (fun j => (hX _).sub (hX _))).2 hi,
    fun j => (hl j).fun_comp (hasLaw_map hT.aemeasurable)⟩

private theorem brownian_on_push {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    {I : Set ℝ≥0} {X : I → E → ℝ} (hX : ∀ t, Measurable (X t))
    (h : is_standard_brownian_on I (fun t ω => X t (T ω)) P)
    (hc : ∀ᵐ ω ∂P.map T, Continuous (fun t => X t ω)) :
    is_standard_brownian_on I X (P.map T) := by
  refine ⟨h.1, fun t => hasLaw_push P hT (hX t) (h.2.1 t), ?_, hc⟩
  intro m t ht
  obtain ⟨hi, hl⟩ := h.2.2.1 m t ht
  exact ⟨(independent_map_iff P hT _ (fun j => (hX _).sub (hX _))).1 hi,
    fun j => hasLaw_push P hT ((hX _).sub (hX _)) (hl j)⟩

/-- The stationary Brownian last-passage Burke property follows from
positive-temperature Burke, the shifted uniform moment limit, and the
scaled log-Gamma transform; Z, `cor:BLPP-Burke`.
The dependency statements are the exact parallel-mode contracts. -/
theorem blpp_burke_of_deps
    (hfull : ∀ (n : ℕ+) (β : PositiveReal)
      (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
      (x : DownRightPath n),
      iIndepFun (freeEnergyOutput x) P ∧
        (∀ k, is_standard_brownian_on (horizontalInterval x k)
          (fun s M => horizontal M x k s) P) ∧
        (∀ i, HasLaw (fun M => V M (x.val i) i) (scaledLogGammaLaw β) P) ∧
        (∀ᵐ M ∂P, (∀ k, Continuous (horizontal M x k)) ∧
          ∀ i, 0 < G M (x.val i) i ∧
            V M (x.val i) i = β.val⁻¹ * Real.log (G M (x.val i) i)))
    (hshift : ∀ (n : ℕ+)
      (P : Measure (R.Model 1 n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : R.Model 1 n.val => M.val i) P)
      (k : Fin (n.val + 1)) (J : Set ℝ) (_ : IsCompact J) (p : ℝ) (_ : 0 < p),
      (∀ β : PositiveReal,
        AEMeasurable (fun M => R.uniformError M β k J ^ p) P ∧
          (∫⁻ M, R.uniformError M β k J ^ p ∂P) < ∞) ∧
        Tendsto (fun β : PositiveReal => ∫⁻ M, R.uniformError M β k J ^ p ∂P)
          R.zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (P : Measure (LastPassageModel n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : LastPassageModel n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (lppOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k)
        (fun s M => horizontalAlong (fun k u => L M u k) x k s) P) ∧
      (∀ i, HasLaw (fun M => -lppVertical M (x.val i) i) (expMeasure 1) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => L M u k) x k)) := by
  -- Realize the given environment on the common R domain.
  let μ := P.map (Subtype.val : LastPassageModel n.val → Environment n.val)
  have hμB (i : Fin (n.val + 1)) : IsTwoSidedBrownianReal (fun B => B i) μ :=
    brownian_map P measurable_subtype_coe (measurable_pi_apply i) (hB i)
  have hμind : iIndepFun (fun i => fun B : Environment n.val => B i) μ :=
    (independent_map_iff P measurable_subtype_coe _ (fun i => measurable_pi_apply i)).1 hind
  obtain ⟨ν, ⟨hνprob, hνmap⟩, _⟩ := R.model_law_provider n.val 1 μ hμB
  let : IsProbabilityMeasure ν := hνprob
  have hνB (i : Fin (n.val + 1)) : IsTwoSidedBrownianReal (fun M => M.val i) ν := by
    exact (hμB i).comp_measurePreserving ⟨measurable_subtype_coe, hνmap⟩
  have hνind : iIndepFun (fun i => fun M : R.Model 1 n.val => M.val i) ν := by
    apply (independent_map_iff ν measurable_subtype_coe _
      (fun i => measurable_pi_apply i)).2
    exact hνmap.symm ▸ hμind
  -- Apply positive-temperature Burke to each realization of this same environment.
  have htemp (β : PositiveReal) :
      iIndepFun (fun j M => freeEnergyOutput x j (R.atTemperature M β)) ν ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k)
        (fun s M => horizontal (R.atTemperature M β) x k s) ν) ∧
      (∀ i, HasLaw (fun M => V (R.atTemperature M β) (x.val i) i)
        (scaledLogGammaLaw β) ν) ∧
      (∀ᵐ M ∂ν, ∀ k, Continuous (horizontal (R.atTemperature M β) x k)) := by
    let Q := ν.map (fun M => R.atTemperature M β)
    have hT := measurable_atTemperature (n := n.val) β
    have hcoord (i : Fin (n.val + 1)) : Measurable (fun M : Model β n.val => M.val i) :=
      (measurable_pi_apply i).comp measurable_subtype_coe
    have hQB (i : Fin (n.val + 1)) : IsTwoSidedBrownianReal (fun M => M.val i) Q := by
      apply brownian_map ν hT (hcoord i)
      simpa only [R.atTemperature, terminalEnvironment_one] using hνB i
    have hQI : iIndepFun (fun i => fun M : Model β n.val => M.val i) Q := by
      apply (independent_map_iff ν hT _ hcoord).1
      simpa only [R.atTemperature, terminalEnvironment_one] using hνind
    obtain ⟨hi, hb, hv, hc⟩ := hfull n β Q hQB hQI x
    refine ⟨(independent_map_iff ν hT _ (measurable_freeEnergyOutput x)).2 hi,
      fun k => brownian_on_comp ν hT
        (fun s => (measurable_pi_apply s).comp (measurable_freeEnergyOutput x (Sum.inl k)))
        (hb k),
      fun i => (hv i).fun_comp (hasLaw_map hT.aemeasurable), ?_⟩
    filter_upwards [ae_of_ae_map hT.aemeasurable hc] with M hM
    exact hM.1
  -- A cofinal temperature sequence suffices for the limiting laws.
  let b : ℕ → PositiveReal := fun a => ⟨(a : ℝ) + 1, by positivity⟩
  have hb : Tendsto b atTop R.zeroTemperatureLimit := by
    apply tendsto_comap_iff.mpr
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have herror (k : Fin (n.val + 1)) (J : Set ℝ) (hJ : IsCompact J) :
      (∀ a, AEMeasurable (fun M => R.uniformError M (b a) k J) ν ∧
        (∫⁻ M, R.uniformError M (b a) k J ∂ν) < ∞) ∧
      Tendsto (fun a => ∫⁻ M, R.uniformError M (b a) k J ∂ν) atTop (𝓝 0) := by
    have h := hshift n ν hνB hνind k J hJ 1 zero_lt_one
    simp only [ENNReal.rpow_one] at h
    exact ⟨fun a => h.1 (b a), h.2.comp hb⟩
  have hconv (k : Fin (n.val + 1)) (u : ℝ) : TendstoInMeasure ν
      (fun a M => F (R.atTemperature M (b a)) u k) atTop
      (fun M => L (R.atZero M) u k) := by
    have h := hshift n ν hνB hνind k {u} isCompact_singleton 1 zero_lt_one
    simp only [ENNReal.rpow_one] at h
    exact (point_tendstoInMeasure ν k (mem_singleton u) h.2).comp hb
  have hhor := horizontal_tendstoInMeasure ν b hconv x
  have hver := vertical_tendstoInMeasure ν b hconv
  -- The log-Gamma transform identifies each limiting negative exponential.
  have hv (i : Fin n.val) :
      HasLaw (fun M => -lppVertical (R.atZero M) (x.val i) i) (expMeasure 1) ν :=
    vertical_law_limit ν b _ _
      ((measurable_lppOutput x (Sum.inr i)).comp measurable_atZero)
      (hver (x.val i) i) (fun a => (htemp (b a)).2.2.1 i)
      (fun r => ⟨fun a => ((scaled_log_gamma_transform_limit r).1 (b a)).1,
        (scaled_log_gamma_transform_limit r).2.comp hb⟩)
  -- Factor and pass the finite transforms to the limit, then use cylinders.
  have hi : iIndepFun (fun j M => lppOutput x j (R.atZero M)) ν :=
    mixed_output_limit ν x _ _
      (fun a j => (measurable_freeEnergyOutput x j).comp (measurable_atTemperature (b a)))
      (fun j => (measurable_lppOutput x j).comp measurable_atZero)
      hhor (fun i => hver (x.val i) i) (fun a => (htemp (b a)).1)
  -- On each compact time window a subsequence converges uniformly almost surely.
  let A : ℝ := (∑ i : Fin n.val, |x.val i|) + 1
  have hA (i : Fin n.val) : |x.val i| ≤ A :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (x.val j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hwindow (k : Fin (n.val + 1)) (N : ℕ) : ∀ᵐ M ∂ν,
      ContinuousOn (horizontalAlong (fun k u => L (R.atZero M) u k) x k)
        {s : horizontalInterval x k | s.val.val ≤ N} := by
    let J : Set ℝ := Icc (-(A + N)) (A + N)
    obtain ⟨he, ht⟩ := herror k J isCompact_Icc
    let e (a : ℕ) (M : R.Model 1 n.val) :=
      R.uniformError M (b a) k J + R.uniformError M (b a) k J
    apply ae_continuousOn_of_integral_error ν _
      (fun a M => horizontal (R.atTemperature M (b a)) x k)
      (fun M => horizontalAlong (fun k u => L (R.atZero M) u k) x k) e
      (fun a => (he a).1.add (he a).1)
    · intro a
      change (∫⁻ M, R.uniformError M (b a) k J + R.uniformError M (b a) k J ∂ν) < ∞
      rw [lintegral_add_left' (he a).1]
      exact ENNReal.add_lt_top.mpr ⟨(he a).2, (he a).2⟩
    · have ht' := ht.add ht
      simpa only [e, lintegral_add_left' (he _).1, add_zero] using ht'
    · intro a
      filter_upwards [(htemp (b a)).2.2.2] with M hM
      exact (hM k).continuousOn
    · intro a M s hs
      refine horizontal_error_le x k _ _ A N hA (Nat.cast_nonneg N) _ ?_ s hs
      intro u hu
      rw [eDist_eq_eNorm_sub]
      exact point_error_le M (b a) k hu
  -- Intersect the countably many windows and the finitely many levels.
  have hc : ∀ᵐ M ∂ν, ∀ k,
      Continuous (horizontalAlong (fun k u => L (R.atZero M) u k) x k) := by
    filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (hwindow k))] with M hM
    intro k
    apply continuous_iff_continuousAt.mpr
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s.val.val
    have hnhds : {t : horizontalInterval x k | t.val.val ≤ N} ∈ 𝓝 s := by
      have hopen := isOpen_lt
        (NNReal.continuous_coe.comp continuous_subtype_val :
          Continuous (fun t : horizontalInterval x k => t.val.val))
        (continuous_const (y := (N : ℝ)))
      exact Filter.mem_of_superset (hopen.mem_nhds hN) (fun _ ht => ht.le)
    exact (hM k N s hN.le).continuousAt hnhds
  -- The fixed Gaussian finite-mesh laws and common continuity give Brownian paths.
  have hbm (k : Fin (n.val + 1)) : is_standard_brownian_on (horizontalInterval x k)
      (fun s M => horizontalAlong (fun k u => L (R.atZero M) u k) x k s) ν :=
    standard_brownian_on_limit ν _ _ _
      (fun a s => (measurable_pi_apply s).comp
        ((measurable_freeEnergyOutput x (Sum.inl k)).comp (measurable_atTemperature (b a))))
      (fun s => (measurable_pi_apply s).comp
        ((measurable_lppOutput x (Sum.inl k)).comp measurable_atZero))
      (hhor k) (fun a => (htemp (b a)).2.1 k)
      (by filter_upwards [hc] with M hM; exact hM k)
  -- Uniqueness of the last-passage realization identifies its pushed law with P.
  have hzero : ν.map (R.atZero : R.Model 1 n.val → LastPassageModel n.val) = P := by
    obtain ⟨Q, _, huniq⟩ := last_passage_model_law_provider n.val μ hμB
    have hmap : (ν.map (R.atZero : R.Model 1 n.val → LastPassageModel n.val)).map
        Subtype.val = μ := by
      rw [Measure.map_map measurable_subtype_coe measurable_atZero]
      have heq : (Subtype.val : LastPassageModel n.val → Environment n.val) ∘ R.atZero =
          (Subtype.val : R.Model 1 n.val → Environment n.val) := by
        funext M
        exact terminalEnvironment_one M.val
      rw [heq, hνmap]
    exact (huniq _ ⟨inferInstance, hmap⟩).trans (huniq P ⟨inferInstance, rfl⟩).symm
  have hcP : ∀ᵐ M ∂P, ∀ k, Continuous (horizontalAlong (fun k u => L M u k) x k) :=
    ae_transfer_subtype {B : Environment n.val | R.zero_temperature_domain 1 B}
      {B : Environment n.val | last_passage_domain B} P ν
      (R.zero_temperature_domain_ae_provider n.val 1 μ hμB)
      hνmap R.atZero (fun M => terminalEnvironment_one M.val) _ hc
  refine ⟨?_, ?_, ?_, hcP⟩
  · have h := (independent_map_iff ν measurable_atZero _ (measurable_lppOutput x)).1 hi
    exact hzero ▸ h
  · intro k
    have hcont : ∀ᵐ M ∂ν.map (R.atZero : R.Model 1 n.val → LastPassageModel n.val),
        Continuous (horizontalAlong (fun k u => L M u k) x k) := by
      rw [hzero]
      filter_upwards [hcP] with M hM
      exact hM k
    have h := brownian_on_push ν measurable_atZero
      (fun s => (measurable_pi_apply s).comp (measurable_lppOutput x (Sum.inl k)))
      (hbm k) hcont
    exact hzero ▸ h
  · intro i
    have hm : Measurable (fun M : LastPassageModel n.val => lppVertical M (x.val i) i) :=
      measurable_lppOutput x (Sum.inr i)
    have h := hasLaw_push ν measurable_atZero hm.neg (hv i)
    exact hzero ▸ h

end PathLaws.StationaryOCY

end
