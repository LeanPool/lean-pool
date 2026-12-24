/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.SumLower
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.MeanPoincare

/-! `ratiop#ratio-oscillation`. Mean oscillation at record radii. -/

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

/-- The spatial mean on the ball of radius 2r. -/
noncomputable def ballMean (t : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), t y

/-- Mean p-oscillation about the mean on the ball of radius 2r. -/
noncomputable def oscillation (p : ℝ) (t : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  ⨍ y in (euclidBall x (2 * r) : Set (Fin n → ℝ)), |t y - ballMean t x r| ^ p

private theorem mean_poincare (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      ∀ (f : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev (euclidBall x (2 * r)) p (by linarith) f G →
      let D := (euclidBall x (2 * r) : Set (Fin n → ℝ))
      IntegrableOn (fun y => |f y - ballMean f x r| ^ p) D ∧
      IntegrableOn (fun y => len (G y) ^ p) D ∧
      (∫ y in D, |f y - ballMean f x r| ^ p) ≤ (B * r) ^ p * ∫ y in D, len (G y) ^ p := by
  have hn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨C, hc, hC⟩ := poincare_ball_mean hn p
  refine ⟨C * 2, by positivity, ?_⟩
  intro x r hr f G hf D
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (volume_euclidBall_ne_top _ _)
  let a := fun y => f y - ballMean f x r
  let g := fun y => len (G y)
  have ha : MemLp a (ENNReal.ofReal p) (volume.restrict D) :=
    hf.1.sub (memLp_const (ballMean f x r))
  have hg : MemLp g (ENNReal.ofReal p) (volume.restrict D) := memLp_len hf.2.1
  have hpnz := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ha' := ha.integrable_norm_rpow hpnz ENNReal.ofReal_ne_top
  have hg' := hg.integrable_norm_rpow hpnz ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, a] at ha'
  simp only [ENNReal.toReal_ofReal hp0.le, g, norm_len] at hg'
  refine ⟨ha', hg', ?_⟩
  obtain ⟨w, hw, hwg⟩ := exists_sobolev_of_memSobolev_fact hf
  have hpoin : eLpNorm a (ENNReal.ofReal p) (volume.restrict D) ≤
      ENNReal.ofReal (C * 2 * r) * eLpNorm g (ENNReal.ofReal p) (volume.restrict D) := by
    rw [mul_assoc]
    refine le_trans ?_ ((hC x _ (by positivity : 0 < 2 * r) w).trans ?_)
    · apply le_of_eq
      apply eLpNorm_congr_ae
      have hfi := integral_congr_ae hw
      filter_upwards [hw] with z hz
      unfold a ballMean
      rw [setAverage_eq, smul_eq_mul, hz, hfi]
    · apply mul_le_mul_right
      rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable w.grad)]
      apply le_of_eq
      apply eLpNorm_congr_ae
      filter_upwards [hwg] with z hz
      rw [norm_ofLp_eq_len, hz]
  rw [ha.eLpNorm_eq_integral_rpow_norm hpnz ENNReal.ofReal_ne_top,
    hg.eLpNorm_eq_integral_rpow_norm hpnz ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.ofReal_mul (by positivity)] at hpoin
  simp only [g, a, Real.norm_eq_abs, abs_of_nonneg (len_nonneg _)] at hpoin
  have ha0 : 0 ≤ ∫ y in D, |f y - ballMean f x r| ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hg0 : 0 ≤ ∫ y in D, len (G y) ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (len_nonneg _) _
  have h := Real.rpow_le_rpow (Real.rpow_nonneg ha0 _)
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpoin) hp0.le
  rwa [Real.rpow_inv_rpow ha0 hp0.ne', Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow hg0 hp0.ne'] at h

private theorem mass_bounds
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    (x : Q') (r : ℝ) (hr : 0 < r)
    (h26 : (euclidBall (x : Fin n → ℝ) (26 * r) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ))) :
    let D := (euclidBall (x : Fin n → ℝ) (2 * r) : Set (Fin n → ℝ))
    let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
    let F := fun y => len (ratioZ v₁ v₂ cStar H₁ H₂ y) ^ p / ratioS v₁ v₂ cStar y
    let e := ratioEnergy p hp b v₁ v₂ cStar H₁ H₂
    IntegrableOn F D ∧ IntegrableOn (fun y => |e y|) D ∧
    (∫ y in D, F y) ≤ ballMass ρ x (2 * r) ∧
    (∫ y in D, |e y|) ≤ ballMass ρ x (2 * r) := by
  intro D ρ F e
  let K := {y | len (y - (x : Fin n → ℝ)) ≤ 2 * r}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (x : Fin n → ℝ) (2 * r)).of_isClosed_subset
      (isClosed_le (continuous_len.comp (continuous_id.sub continuous_const)) continuous_const)
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_len _).trans hy
  have hs : K ⊆ (Q' : Set (Fin n → ℝ)) := fun y hy =>
    h26 (show len (y - (x : Fin n → ℝ)) < 26 * r from lt_of_le_of_lt hy (by linarith))
  have hd : D ⊆ K := fun y hy => (show len (y - (x : Fin n → ℝ)) < 2 * r from hy).le
  have hi := lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol
  have hf : IntegrableOn F K := integrableOn_of_isCompact hi.2.2.1 hK hs
  have he : IntegrableOn (fun y => |e y|) K := (integrableOn_of_isCompact hi.2.1 hK hs).abs
  have h0 : 0 ≤ᵐ[volume.restrict K] F := by
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hs) hset.ae_bounds] with y hy
    exact div_nonneg (Real.rpow_nonneg (len_nonneg _) _) (by linarith [hy.2.2.1])
  have hj : ballMass ρ x (2 * r) = (∫ y in K, F y) + ∫ y in K, |e y| := by
    have him : (Subtype.val : Q' → Fin n → ℝ) '' Radon.closedBallIn Q' x (2 * r) = K :=
      Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, hs hy⟩, rfl⟩
    have hme : MeasurableEmbedding (Subtype.val : Q' → Fin n → ℝ) :=
      MeasurableEmbedding.subtype_coe Q'.isOpen.measurableSet
    unfold ballMass ρ energyMeasure
    rw [measureReal_def, hme.comap_apply, him, withDensity_apply _ hK.measurableSet,
      ← integral_add hf he]
    have hn : 0 ≤ᵐ[volume.restrict K] (fun y => F y + |e y|) :=
      h0.mono fun y hy => add_nonneg hy (abs_nonneg _)
    exact (congrArg ENNReal.toReal (ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun y => F y + |e y|) _ from hf.add he) hn).symm).trans
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hn))
  rw [hj]
  have hl := Measure.restrict_mono_set volume hd
  exact ⟨hf.mono_set hd, he.mono_set hd, (integral_mono_measure hl h0 hf).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)),
    (integral_mono_measure hl (Eventually.of_forall fun _ => abs_nonneg _) he).trans
      (le_add_of_nonneg_left (integral_nonneg_of_ae h0))⟩

private theorem normalize {B L r M M' V a d e w : ℝ} (hB : 0 < B) (hL : 0 < L)
    (hn : 0 < (n : ℝ)) (hr : 0 < r) (hM : 0 < M) (hM' : 0 < M')
    (hV : (4 / (n : ℝ)) ^ n * r ^ n ≤ V)
    (ha : 0 ≤ a) (he : 0 ≤ e)
    (hpoin : a ≤ (B * r) ^ p * d)
    (hgrad : 1 / L * r ^ (p - (n : ℝ)) * M * d ≤ e)
    (hdouble : M' ≤ w * M) :
    V⁻¹ * a ≤ B ^ p * L / (4 / (n : ℝ)) ^ n * w * (e / M') := by
  let c := B ^ p * L / (4 / (n : ℝ)) ^ n
  have hc : 0 < c := by unfold c; positivity
  calc
    _ ≤ ((4 / (n : ℝ)) ^ n * r ^ n)⁻¹ * ((B * r) ^ p * d) :=
      mul_le_mul (inv_anti₀ (by positivity) hV) hpoin ha (by positivity)
    _ = c * (1 / L * r ^ (p - (n : ℝ)) * M * d) / M := by
      unfold c
      rw [Real.mul_rpow hB.le hr.le, Real.rpow_sub hr, Real.rpow_natCast]
      field_simp
    _ ≤ c * e / M := by gcongr
    _ = c * e * (1 / M) := by ring
    _ ≤ c * e * (w / M') := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ hM hM', one_mul]
      exact hdouble
    _ = _ := by unfold c; ring

/-- `ratiop#ratio-oscillation`. On any family of shrinking
record balls, the mean lies in the unit interval and the mean p-oscillation is
bounded by the doubled-ball density times the structural and doubling constants. -/
theorem ratio_oscillation (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀
      {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
      {b A E : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
      {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
      {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
      {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
      {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0),
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (q κ θ C : ℝ),
      let μ := localMass hset m
      let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
      let t := ratioT v₁ v₂ cStar
      ∀ (x : Q') (l : Filter ℕ) (r : ℕ → ℝ), Tendsto r l (𝓝[>] 0) →
      (∀ s : ℝ, 0 < s → 0 < ballMass μ x s) →
      Tendsto (fun s => ballMass ρ x s / ballMass μ x s) (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ i in l,
        (euclidBall (x : Fin n → ℝ) (26 * r i) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ)) ∧
        RecordEstimates μ x (r i) q κ θ C b H₁ H₂) →
      (∀ᶠ i in l,
        let D := (euclidBall (x : Fin n → ℝ) (2 * r i) : Set (Fin n → ℝ))
        let a := ballMean t x (r i)
        a ∈ Set.Icc (0 : ℝ) 1 ∧ IntegrableOn (fun y => |t y - a| ^ p) D ∧
        IntegrableOn (fun y => |ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ y|) D ∧
        (∫ y in D, |ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ y|) ≤ ballMass ρ x (2 * r i) ∧
        0 ≤ oscillation p t x (r i) ∧ oscillation p t x (r i) ≤
          c * θ ^ (-κ) * (ballMass ρ x (2 * r i) / ballMass μ x (2 * r i))) ∧
      Tendsto (fun i => ballMass ρ x (2 * r i) / ballMass μ x (2 * r i)) l (𝓝 0) ∧
      Tendsto (fun i => oscillation p t x (r i)) l (𝓝 0) := by
  obtain ⟨B, hB, hpoi⟩ := mean_poincare n p hp hpn
  obtain ⟨L, hL, hsum⟩ := sum_lower n p hp hpn ν Λ
  have hn : 0 < (n : ℝ) := by linarith
  let c := B ^ p * L / (4 / (n : ℝ)) ^ n
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro Q Q' b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ u₁ u₂ cStar m hset hAE hm hpol hb
    q κ θ C μ ρ t x l r hr hM hd hrec
  have hr' : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  have hr2 : Tendsto (fun i => 2 * r i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hr'.mono fun i hi => mul_pos (by norm_num) hi⟩
    simpa using (hr.mono_right nhdsWithin_le_nhds).const_mul 2
  have hd2 : Tendsto (fun i => ballMass ρ x (2 * r i) / ballMass μ x (2 * r i)) l (𝓝 0) :=
    hd.comp hr2
  suffices h : (∀ᶠ i in l,
        let D := (euclidBall (x : Fin n → ℝ) (2 * r i) : Set (Fin n → ℝ))
        let a := ballMean t x (r i)
        a ∈ Set.Icc (0 : ℝ) 1 ∧ IntegrableOn (fun y => |t y - a| ^ p) D ∧
        IntegrableOn (fun y => |ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ y|) D ∧
        (∫ y in D, |ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ y|) ≤ ballMass ρ x (2 * r i) ∧
        0 ≤ oscillation p t x (r i) ∧ oscillation p t x (r i) ≤
          c * θ ^ (-κ) * (ballMass ρ x (2 * r i) / ballMass μ x (2 * r i))) by
    refine ⟨h, hd2, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hd2.const_mul (c * θ ^ (-κ))) (h.mono fun _ hi => hi.2.2.2.2.1)
      (h.mono fun _ hi => hi.2.2.2.2.2)⟩
  filter_upwards [hr', hrec] with i hi hri
  obtain ⟨h26, hest⟩ := hri
  intro D a
  let U := euclidBall (x : Fin n → ℝ) (2 * r i)
  have hc : IsCompact (closure D) :=
    ((Metric.isBounded_ball (x := (x : Fin n → ℝ)) (r := 2 * r i)).subset
      (euclidBall_subset_ball _ _)).isCompact_closure
  have hq : closure D ⊆ (Q' : Set (Fin n → ℝ)) := by
    have hu : closure D ⊆ {y | len (y - (x : Fin n → ℝ)) ≤ 2 * r i} :=
      closure_minimal (fun y hy => (show len (y - (x : Fin n → ℝ)) < 2 * r i from hy).le)
        (isClosed_le (continuous_len.comp (continuous_id.sub continuous_const)) continuous_const)
    exact fun y hy => h26 (show len (y - (x : Fin n → ℝ)) < 26 * r i from
      lt_of_le_of_lt (hu hy) (by linarith))
  have hs : U ≤ Q' := subset_closure.trans hq
  have hint := lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol
  have ht := hint.2.2.2.2.1
  let G := fun y => (ratioS v₁ v₂ cStar y)⁻¹ • ratioZ v₁ v₂ cStar H₁ H₂ y
  have hw : MemSobolev U p (by linarith) t G :=
    ⟨ht.1 U hc hq, ht.2.1 U hc hq, (PC1_memSobolevLoc_mono hs ht).2.2⟩
  obtain ⟨ha, hg, hpoin⟩ := hpoi x _ hi t G hw
  obtain ⟨hf, he, hf', he'⟩ := mass_bounds hset hAE hm hpol x _ hi h26
  have hv : 0 < volume.real D := ENNReal.toReal_pos
    (volume_euclidBall_ne_zero _ (by positivity)) (volume_euclidBall_ne_top _ _)
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (volume_euclidBall_ne_top _ _)
  have hmean : a ∈ Set.Icc (0 : ℝ) 1 := by
    have hbound : ∀ᵐ y ∂volume.restrict D, 0 ≤ t y ∧ t y ≤ 1 := by
      filter_upwards [ae_mono (Measure.restrict_mono_set volume hs) hset.ae_bounds] with y hy
      exact ⟨hy.2.2.2.1.le, hy.2.2.2.2.le⟩
    unfold a ballMean
    rw [setAverage_eq, smul_eq_mul]
    refine ⟨mul_nonneg (inv_nonneg.mpr hv.le)
      (integral_nonneg_of_ae (hbound.mono fun _ hy => hy.1)), ?_⟩
    have ht' : IntegrableOn t D := hw.1.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
    have hj := integral_mono_ae ht' (integrable_const (1 : ℝ))
      (hbound.mono fun _ hy => hy.2)
    rw [setIntegral_const, smul_eq_mul, mul_one] at hj
    exact (inv_mul_le_iff₀ hv).mpr (by rwa [mul_one])
  refine ⟨hmean, ha, he, he', ?_⟩
  have ha0 : 0 ≤ ∫ y in D, |t y - a| ^ p := integral_nonneg fun _ => by positivity
  unfold oscillation
  rw [setAverage_eq, smul_eq_mul]
  refine ⟨mul_nonneg (inv_nonneg.mpr hv.le) ha0, ?_⟩
  have hv' : (4 / (n : ℝ)) ^ n * r i ^ n ≤ volume.real D := by
    rw [← mul_pow, show 4 / (n : ℝ) * r i = 2 * (2 * r i / n) by ring]
    exact real_volume_euclidBall_ge (by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)) _
      (by positivity)
  refine normalize hB hL hn hi (hM _ hi) (hM (2 * r i) (by positivity)) hv' ha0
    ENNReal.toReal_nonneg hpoin ?_ hest.2
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae (hg.const_mul _) hf ?_) hf'
  filter_upwards [hsum hset hm hb x _ hi h26,
    ae_mono (Measure.restrict_mono_set _ hs) hint.2.2.2.1] with y hy hy'
  rw [hy']
  exact mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (len_nonneg _) _)

end PLaplace.Paper.ratiop

end
