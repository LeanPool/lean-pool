/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.RatioOscillation

/-! `ratiop#density-test`. Testing on shrinking balls. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper.ratiop

variable {n : ℕ} {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
  {p : ℝ} {hp : 2 < p} {hpn : p < n}
  {b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
  {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
  {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
  {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
  {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}

private theorem gradient_bound {η : (Fin n → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ y z, |η y - η z| ≤ K * len (y - z)) (y : Fin n → ℝ) :
    len (WithLp.ofLp (smoothGradient η y)) ≤ K := by
  let v := WithLp.ofLp (smoothGradient η y)
  let L := fderiv ℝ η y
  have he : L v = dot v v := by
    have hu : ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = L (∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ)) := congrArg L hu.symm
      _ = _ := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dot, v, ofLp_smoothGradient, L]
  have hb : ‖L v‖ ≤ K * len v := by
    by_cases h : DifferentiableAt ℝ η y
    · have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
      have hd : HasFDerivAt η L (y + (0 : ℝ) • v) := by simpa using h.hasFDerivAt
      apply (hd.comp_hasDerivAt 0 hline).le_of_lip' (mul_nonneg hK (len_nonneg _))
      filter_upwards with s
      simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
      refine (hl _ _).trans ?_
      rw [add_sub_cancel_left, len_smul]
      exact le_of_eq (by ring)
    · unfold L
      rw [fderiv_zero_of_not_differentiableAt h, zero_apply, norm_zero]
      exact mul_nonneg hK (len_nonneg _)
  rw [he, Real.norm_eq_abs, abs_of_nonneg (dot_self_nonneg _),
    ← Real.sq_sqrt (dot_self_nonneg v)] at hb
  change len v ^ 2 ≤ K * len v at hb
  change len v ≤ K
  nlinarith [len_nonneg v]

private theorem cutoff (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (h26 : (euclidBall x (26 * r) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ))) :
    let η := fun y => min 1 (max (2 - len (y - x) / r) 0)
    (∃ L, LipschitzWith L η) ∧ HasCompactSupport η ∧ tsupport η ⊆ (Q' : Set (Fin n → ℝ)) ∧
    (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧ (∀ y, len (y - x) ≤ r → η y = 1) ∧
    (∀ y, len (WithLp.ofLp (smoothGradient η y)) ≤ 1 / r) ∧
    ∀ y ∉ (euclidBall x (2 * r) : Set (Fin n → ℝ)),
      η y = 0 ∧ WithLp.ofLp (smoothGradient η y) = 0 := by
  intro η
  have hb : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := fun _ =>
    ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  have hz : ∀ y ∉ (euclidBall x (2 * r) : Set (Fin n → ℝ)), η y = 0 := by
    intro y hy
    have h : 2 ≤ len (y - x) / r := (le_div_iff₀ hr).mpr (le_of_not_gt hy)
    exact (congrArg (min (1 : ℝ)) (max_eq_right (sub_nonpos.mpr h))).trans
      (min_eq_right zero_le_one)
  have hl : ∀ y z, |η y - η z| ≤ 1 / r * len (y - z) := by
    intro y z
    have hmin (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
      rw [abs_le]
      constructor <;> cases le_total a 1 <;> cases le_total b 1 <;>
        grind [le_abs_self, neg_le_abs]
    refine (hmin _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div,
      one_mul]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [abs_le]
    constructor
    · linarith [len_sub_le y z x]
    · linarith [len_sub_le z y x, len_sub_comm z y]
  let K := {y | len (y - x) ≤ 2 * r}
  have hc : IsClosed K := isClosed_le (continuous_len.comp
    (continuous_id.sub continuous_const)) continuous_const
  have hs : tsupport η ⊆ K := by
    apply closure_minimal _ hc
    exact fun y hy => (show len (y - x) < 2 * r from by
      by_contra hn
      exact hy (hz y hn)).le
  have hk : IsCompact K := by
    apply (isCompact_closedBall x (2 * r)).of_isClosed_subset hc
    exact fun y hy => by rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_le_len _).trans hy
  refine ⟨⟨⟨1 / r * Real.sqrt n, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩,
    hk.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hb, ?_,
    gradient_bound (by positivity) hl, ?_⟩
  · intro y z
    rw [Real.dist_eq, dist_eq_norm]
    exact (hl _ _).trans ((mul_le_mul_of_nonneg_left (len_le_sqrt_mul_norm _) (by
        positivity)).trans_eq
      (mul_assoc _ _ _).symm)
  · exact fun y hy => h26 (show len (y - x) < 26 * r from lt_of_le_of_lt (hs hy) (by linarith))
  · intro y hy
    exact min_eq_left ((show 1 ≤ 2 - len (y - x) / r by
      linarith [(div_le_one hr).mpr hy]).trans (le_max_left _ _))
  · intro y hy
    have hmin : IsLocalMin η y := Eventually.of_forall fun z => (hz y hy).le.trans (hb z).1
    refine ⟨hz y hy, ?_⟩
    rw [ofLp_smoothGradient, hmin.fderiv_eq_zero]
    rfl

private theorem mem_of_power {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ y, 0 ≤ f y) (hp : 0 < p)
    (hi : Integrable (fun y => f y ^ p) μ) : MemLp f (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable f μ :=
    ((hi.aemeasurable.pow_const p⁻¹).congr (Eventually.of_forall fun y =>
      Real.rpow_rpow_inv (hf y) hp.ne')).aestronglyMeasurable
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  apply (memLp_norm_rpow_iff hm hn ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self hn ENNReal.ofReal_ne_top, memLp_one_iff_integrable]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _), ENNReal.toReal_ofReal hp.le] using hi

private theorem one_flux {q C M r : ℝ} (hp : 2 < p) (hpn : p < n) (hq : 1 < q)
    (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) (hC : 0 < C) (hM : 0 < M) (hr : 0 < r)
    (x : Fin n → ℝ) (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) :
    let D := (euclidBall x (2 * r) : Set (Fin n → ℝ))
    (∀ᵐ y ∂volume.restrict D, f y ≤ 1) →
    IntegrableOn (fun y => f y ^ p) D →
    IntegrableOn (fun y => g y ^ q) D →
    (⨍ y in D, g y ^ q) ^ (1 / q) ≤ C * M / r ^ ((n : ℝ) - 1) →
    IntegrableOn (fun y => 1 / r * (f y * g y)) D ∧
    (∫ y in D, 1 / r * (f y * g y)) ≤
      4 ^ n * C * M * (⨍ y in D, f y ^ p) ^ (1 / q.conjExponent) := by
  intro D hf1 hi hj hbound
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hcon := (Real.HolderConjugate.conjExponent hq).symm
  have hq' := hcon.pos
  have hle : p ≤ q.conjExponent := by
    have hh := (lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)).mp hqn
    apply hpn.le.trans
    change (n : ℝ) ≤ q / (q - 1)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (volume_euclidBall_ne_top _ _)
  have hv : 0 < volume.real D := ENNReal.toReal_pos (volume_euclidBall_ne_zero _ (by positivity))
    (volume_euclidBall_ne_top _ _)
  have hfm := mem_of_power hf hp0 hi
  have hgm := mem_of_power hg hq0 hj
  have hf' : MemLp f (ENNReal.ofReal q.conjExponent) (volume.restrict D) := by
    refine MemLp.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards [hf1] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf y)] using hy
  have : (ENNReal.ofReal q.conjExponent).HolderConjugate (ENNReal.ofReal q) :=
    hcon.ennrealOfReal
  refine ⟨(hf'.integrable_mul hgm).const_mul _, ?_⟩
  have hpow : (fun y => f y ^ q.conjExponent) ≤ᵐ[volume.restrict D] fun y => f y ^ p := by
    filter_upwards [hf1] with y hy
    rcases (hf y).eq_or_lt with hz | hz
    · simp [← hz, Real.zero_rpow hq'.ne', Real.zero_rpow hp0.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hz hy hle
  have hfint := hf'.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq').ne' ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hq'.le, Real.norm_eq_abs, abs_of_nonneg (hf _)] at hfint
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hcon
    (Eventually.of_forall hf) (Eventually.of_forall hg) hf' hgm
  let F := ⨍ y in D, f y ^ p
  let G := ⨍ y in D, g y ^ q
  have hav (u : (Fin n → ℝ) → ℝ) : (∫ y in D, u y) = volume.real D * ⨍ y in D, u y := by
    rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hv.ne']
  have hF : 0 ≤ F := by
    unfold F
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => Real.rpow_nonneg (hf _) _)
  have hG : 0 ≤ G := by
    unfold G
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (by positivity) (integral_nonneg fun y => Real.rpow_nonneg (hg _) _)
  have hv' : volume.real D ≤ 4 ^ n * r ^ n := by
    rw [← mul_pow, show 4 * r = 2 * (2 * r) by ring]
    exact real_volume_euclidBall_le x (by positivity)
  have hs : 1 / q.conjExponent + 1 / q = 1 := by simpa using hcon.inv_add_inv_eq_one
  rw [integral_const_mul]
  calc
    _ ≤ 1 / r * ((∫ y in D, f y ^ q.conjExponent) ^ (1 / q.conjExponent) *
        (∫ y in D, g y ^ q) ^ (1 / q)) := mul_le_mul_of_nonneg_left hholder (by positivity)
    _ ≤ 1 / r * ((∫ y in D, f y ^ p) ^ (1 / q.conjExponent) *
        (∫ y in D, g y ^ q) ^ (1 / q)) := by
      have h0 : 0 ≤ ∫ y in D, f y ^ q.conjExponent :=
        integral_nonneg fun y => Real.rpow_nonneg (hf _) _
      have h1 : 0 ≤ ∫ y in D, g y ^ q := integral_nonneg fun y => Real.rpow_nonneg (hg _) _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow h0 (integral_mono_ae hfint hi hpow) (by positivity))
        (by positivity)) (by positivity)
    _ = 1 / r * (volume.real D * F ^ (1 / q.conjExponent) * G ^ (1 / q)) := by
      rw [hav (fun y => f y ^ p), hav (fun y => g y ^ q),
        Real.mul_rpow hv.le hF, Real.mul_rpow hv.le hG, mul_mul_mul_comm,
        ← Real.rpow_add hv, hs, Real.rpow_one, mul_assoc (volume.real D)]
    _ ≤ 1 / r * (4 ^ n * r ^ n * F ^ (1 / q.conjExponent) *
        (C * M / r ^ ((n : ℝ) - 1))) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub_one hr.ne', Real.rpow_natCast]
      unfold F
      field_simp

private theorem weighted_mass {P : Measure (↥Q' × unitInterval)} (t₀ : unitInterval)
    (x : Q') (r : ℝ) (η : (Fin n → ℝ) → ℝ)
    (hη : ∀ y, 0 ≤ η y) (hone : ∀ y, len (y - (x : Fin n → ℝ)) ≤ r → η y = 1)
    (hi : Integrable (fun z => η z.1 * ratioJ p hp t₀ z.2) P) :
    ballMass (marginal P (ratioJ p hp t₀)) x r ≤ ∫ z, η z.1 * ratioJ p hp t₀ z.2 ∂P := by
  have hm : MeasurableSet (Radon.closedBallIn Q' x r) := measurable_subtypeVal
    (isClosed_le (continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  have hf : Measurable (bandProjection Q') := measurable_fst
  have hn : 0 ≤ᵐ[P] (fun z => η z.1 * ratioJ p hp t₀ z.2) :=
    Eventually.of_forall fun z => mul_nonneg (hη _) (lem_jc p hp _ _).2.1.1
  unfold ballMass marginal
  rw [measureReal_def, Measure.map_apply hf hm, withDensity_apply _ (hf hm),
    ← lintegral_indicator (hf hm), ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply ENNReal.toReal_mono (by rw [← ofReal_integral_eq_lintegral_ofReal hi hn]; exact
    ENNReal.ofReal_ne_top)
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ bandProjection Q' ⁻¹' Radon.closedBallIn Q' x r
  · simp only [Set.indicator_of_mem hz, hone z.1 hz, one_mul, le_refl]
  · rw [Set.indicator_of_notMem hz]
    exact bot_le

private theorem localize {D U : Set (Fin n → ℝ)} (hs : D ⊆ U)
    (f : (Fin n → ℝ) → ℝ) (hz : ∀ y ∉ D, f y = 0) :
    (∫ y in U, f y) = ∫ y in D, f y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := f)
    (fun y hy => hz y (mt (@hs y) hy)), setIntegral_eq_integral_of_forall_compl_eq_zero hz]

private theorem test_bound
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {P : Measure (↥Q' × unitInterval)}
    (hid :
      ∀ (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ), (∃ L, LipschitzWith L η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      Integrable (fun z => η z.1 * ratioJ p hp t₀ z.2) P ∧
      IntegrableOn (fun x => η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
        (Q' : Set (Fin n → ℝ)) ∧
      IntegrableOn (fun x => dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
        (WithLp.ofLp (smoothGradient η x))) (Q' : Set (Fin n → ℝ)) ∧
      (∫ z, η z.1 * ratioJ p hp t₀ z.2 ∂P) =
        (∫ x in (Q' : Set (Fin n → ℝ)), η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
        ∫ x in (Q' : Set (Fin n → ℝ)), dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
          (WithLp.ofLp (smoothGradient η x)))
    (x : Q') {r q κ θ C : ℝ} (hr : 0 < r) (hq : 1 < q)
    (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) (hC : 0 < C)
    (h26 : (euclidBall (x : Fin n → ℝ) (26 * r) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ))) :
    let μ := localMass hset m
    let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
    let D := (euclidBall (x : Fin n → ℝ) (2 * r) : Set (Fin n → ℝ))
    let t := ratioT v₁ v₂ cStar
    let a := ballMean t x r
    let e := ratioEnergy p hp b v₁ v₂ cStar H₁ H₂
    0 < ballMass μ x r → RecordEstimates μ x r q κ θ C b H₁ H₂ →
    ∀ ha : a ∈ Set.Icc (0 : ℝ) 1, IntegrableOn (fun y => |t y - a| ^ p) D →
    IntegrableOn (fun y => |e y|) D → (∫ y in D, |e y|) ≤ ballMass ρ x (2 * r) →
    ballMass (marginal P (ratioJ p hp ⟨a, ha⟩)) x r ≤ ballMass ρ x (2 * r) +
      2 * 4 ^ n * C * ballMass μ x r * oscillation p t x r ^ (1 / q.conjExponent) := by
  intro μ ρ D t a e hM hrec ha hi he he'
  let t₀ : unitInterval := ⟨a, ha⟩
  let η := fun y => min 1 (max (2 - len (y - (x : Fin n → ℝ)) / r) 0)
  obtain ⟨hl, hk, hs, hb, ho, hd, hz⟩ := cutoff x.val hr h26
  obtain ⟨hP, hie, hiJ, heq⟩ := hid t₀ η hl hk hs
  have hsub : D ⊆ (Q' : Set (Fin n → ℝ)) :=
    (euclidBall_mono _ (show 2 * r ≤ 26 * r by linarith)).trans h26
  refine (weighted_mass t₀ x r η (fun y => (hb y).1) ho hP).trans ?_
  rw [heq]
  apply add_le_add
  · rw [localize hsub (fun y => η y * e y) (fun y hy => by rw [show η y = 0 from (hz y hy).1,
      zero_mul])]
    refine le_trans (integral_mono_ae (hie.mono_set hsub) he ?_) he'
    filter_upwards with y
    exact (mul_le_mul_of_nonneg_left (le_abs_self (e y)) (hb y).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hb y).2)
  let J := ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀
  let dη := fun y => WithLp.ofLp (smoothGradient η y)
  rw [localize hsub (fun y => dot (J y) (dη y))
    (fun y hy => by rw [show dη y = 0 from (hz y hy).2, dot_zero])]
  let f := fun y => |t y - a|
  have hf1 : ∀ᵐ y ∂volume.restrict D, f y ≤ 1 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hset.ae_bounds] with y hy
    have hu : 0 < t y ∧ t y < 1 := hy.2.2.2
    exact abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  let u := fun (H : (Fin n → ℝ) → (Fin n → ℝ)) y => 1 / r * (f y * len (b y (H y)))
  have hflux (H) (hH : H = H₁ ∨ H = H₂) :
      IntegrableOn (u H) D ∧ (∫ y in D, u H y) ≤
        4 ^ n * C * ballMass μ x r * oscillation p t x r ^ (1 / q.conjExponent) :=
    one_flux hp hpn hq hqn hC hM hr x f (fun y => len (b y (H y)))
      (fun _ => abs_nonneg _) (fun _ => len_nonneg _) hf1 hi
      (hrec.1 H hH).1 (hrec.1 H hH).2
  obtain ⟨hi₁, hb₁⟩ := hflux H₁ (.inl rfl)
  obtain ⟨hi₂, hb₂⟩ := hflux H₂ (.inr rfl)
  refine le_trans (integral_mono_ae (hiJ.mono_set hsub) (hi₁.add hi₂) ?_) ?_
  · obtain ⟨ν, Λ, hν, hνΛ, hb', _, _, _, _, hA, _⟩ := id hAE
    obtain ⟨_, hrid⟩ := lem_ratio_id p hp ν hν
    have hj := (hrid hpn Q Λ hνΛ b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
      hset hb' hA hAE m hm hpol).2
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hsub) hj] with y hy
    change dot (J y) (dη y) ≤ u H₁ y + u H₂ y
    refine (dot_le _ _).trans ((mul_le_mul (hy.2 t₀).1 (hd y) (len_nonneg _)
      ((len_nonneg _).trans (hy.2 t₀).1)).trans ?_)
    change f y * (len (b y (H₁ y)) + len (b y (H₂ y))) * (1 / r) ≤ _
    unfold u
    exact le_of_eq (by ring)
  · simp only [Pi.add_apply, integral_add hi₁ hi₂]
    exact (add_le_add hb₁ hb₂).trans_eq (by ring)

/-- `ratiop#density-test`. The normalized mass with the
moving mean as parameter satisfies (key-density) and tends to zero along records.
Projection into the unit interval only extends the parameter off the good radii.
The constant is explicit in the common flux bound C. -/
theorem density_test
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.property (Pi N))
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {P : Measure (↥Q' × unitInterval)} [IsLocallyFiniteMeasure P]
    (hv : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P)))
    (q κ θ C : ℝ) (hq : 1 < q) (hqn : q < (n : ℝ) / ((n : ℝ) - 1)) (hC : 0 < C) :
      let μ := localMass hset m
      let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
      let t := ratioT v₁ v₂ cStar
      ∀ (x : Q') (l : Filter ℕ) (r : ℕ → ℝ), Tendsto r l (𝓝[>] 0) →
      (∀ s : ℝ, 0 < s → 0 < ballMass μ x s) →
      Tendsto (fun s => ballMass ρ x s / ballMass μ x s) (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ i in l,
        (euclidBall (x : Fin n → ℝ) (26 * r i) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ)) ∧
        RecordEstimates μ x (r i) q κ θ C b H₁ H₂) →
    let d := fun i =>
      ballMass (marginal P (ratioJ p hp (Set.projIcc 0 1 zero_le_one (ballMean t x (r i)))))
        x (r i) / ballMass μ x (r i)
    (∀ᶠ i in l, ballMean t x (r i) ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ d i ∧ d i ≤ θ ^ (-κ) * (ballMass ρ x (2 * r i) / ballMass μ x (2 * r i)) +
        2 * 4 ^ n * C * oscillation p t x (r i) ^ (1 / q.conjExponent)) ∧
    Tendsto d l (𝓝 0) := by
  intro μ ρ t x l r hr hM hd hrec d
  obtain ⟨ν, Λ, _, _, hb, _⟩ := id hAE
  obtain ⟨_, _, hosc⟩ := ratio_oscillation n p hp hpn ν Λ
  obtain ⟨ho, hd2, ht⟩ := hosc hset hAE hm hpol hb q κ θ C x l r hr hM hd hrec
  have hid := (step3 hset hAE hm hpol hPi hs hv).2.1
  suffices h : (∀ᶠ i in l, ballMean t x (r i) ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ d i ∧ d i ≤ θ ^ (-κ) * (ballMass ρ x (2 * r i) / ballMass μ x (2 * r i)) +
        2 * 4 ^ n * C * oscillation p t x (r i) ^ (1 / q.conjExponent)) by
    have hq' := (Real.HolderConjugate.conjExponent hq).symm.pos
    have ht' : Tendsto (fun i => oscillation p t x (r i) ^ (1 / q.conjExponent)) l (𝓝 0) := by
      have hh := ht.rpow_const (p := 1 / q.conjExponent) (.inr (by positivity))
      rwa [Real.zero_rpow (by positivity : 1 / q.conjExponent ≠ 0)] at hh
    have hup := (hd2.const_mul (θ ^ (-κ))).add (ht'.const_mul (2 * (4 : ℝ) ^ n * C))
    simp only [mul_zero, add_zero] at hup
    exact ⟨h, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (h.mono fun _ hi => hi.2.1) (h.mono fun _ hi => hi.2.2)⟩
  have hr' : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  filter_upwards [hr', hrec, ho] with i hi hri hoi
  obtain ⟨ha, hi', he, he', _⟩ := hoi
  have h1 := hM _ hi
  have h2 := hM (2 * r i) (by positivity)
  have hmass := test_bound hset hAE hm hpol hid x hi hq hqn hC hri.1 h1 hri.2 ha hi' he he'
  refine ⟨ha, div_nonneg ENNReal.toReal_nonneg h1.le, ?_⟩
  unfold d
  rw [Set.projIcc_of_mem zero_le_one ha]
  refine (div_le_div_of_nonneg_right hmass h1.le).trans ?_
  rw [add_div]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ h1 h2]
    exact (mul_le_mul_of_nonneg_left hri.2.2 (show 0 ≤ ballMass ρ x (2 * r i) from
      ENNReal.toReal_nonneg)).trans_eq (by ring)
  · exact le_of_eq (by field_simp; rfl)

end PLaplace.Paper.ratiop

end
