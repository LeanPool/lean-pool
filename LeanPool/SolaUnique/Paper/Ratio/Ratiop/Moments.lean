/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step2
public import LeanPool.SolaUnique.Paper.Prelim.Ramps.Spec
public import LeanPool.SolaUnique.Paper.Ratio.Setup.PolarTest
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Ext
public import LeanPool.SolaUnique.Paper.Flux.Super

/-! `ratiop#moments`. The two projected moments. -/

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

/-- The spatial projection of a measure weighted by a nonnegative function of τ. -/
noncomputable def marginal (P : Measure (↥Q' × unitInterval)) (w : unitInterval → ℝ) :
    Measure Q' :=
  (P.withDensity (fun z => ENNReal.ofReal (w z.2))).map (bandProjection Q')

/-- The restriction to the relatively compact open set in the ratio setting. -/
noncomputable def localMass
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (m : Radon.LocalSigned Q) : Measure Q' :=
  m.pos.comap (Set.inclusion (show (Q' : Set (Fin n → ℝ)) ⊆ Q from
    subset_closure.trans hset.closure_subset))

/-- A product of compactly supported tests on the two factors gives a compactly supported test. -/
theorem product_test {η : (Fin n → ℝ) → ℝ} (hc : Continuous η)
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Q' : Set (Fin n → ℝ)))
    {w : unitInterval → ℝ} (hw : Continuous w) :
    ∃ φ : C_c(↥Q' × unitInterval, ℝ), ∀ z, φ z = η z.1 * w z.2 := by
  have hK : IsCompact ((Subtype.val : Q' → Fin n → ℝ) ⁻¹' tsupport η) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)]
    exact hk
  refine ⟨⟨⟨fun z => η z.1 * w z.2,
    (hc.comp (continuous_subtypeVal.comp continuous_fst)).mul (hw.comp continuous_snd)⟩,
    HasCompactSupport.of_support_subset_isCompact (hK.prod (isCompact_univ (X := unitInterval)))
      ?_⟩, fun _ => rfl⟩
  intro z hz
  refine ⟨subset_tsupport _ ?_, Set.mem_univ _⟩
  exact fun h => hz (show η z.1 * w z.2 = 0 by rw [h, zero_mul])

/-- The scalar cutoffs at admissible heights take values between zero and one. -/
theorem cutoff_bound (N : Set.Ici (1 : ℝ)) (s : ℝ) :
    ‖evenCutoffN N (zero_lt_one.trans_le N.property) s‖ ≤ 1 := by
  have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
  have h (x : ℝ) : 0 ≤ ramp N N hN x ∧ ramp N N hN x ≤ 1 :=
    ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hN.le), min_le_left _ _⟩
  rw [Real.norm_eq_abs, abs_le]
  unfold evenCutoffN evenCutoff
  constructor <;> linarith [(h s).1, (h s).2, (h (-s)).1, (h (-s)).2]

/-- The cutoff integrals converge to the corresponding uncut integral. -/
theorem cutoff_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {f S : α → ℝ} (hi : Integrable f μ)
    (hχ : ∀ j, AEStronglyMeasurable
      (fun x => evenCutoffN (s j) (zero_lt_one.trans_le (s j).property) (S x) * f x) μ) :
    Tendsto (fun j => ∫ x, evenCutoffN (s j) (zero_lt_one.trans_le (s j).property) (S x) * f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall hχ) _ hi.norm
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.eventually (eventually_ge_atTop
      (⟨max 1 |S x|, le_max_left _ _⟩ : Set.Ici (1 : ℝ)))] with j hj
    have hu : |S x| ≤ (s j : ℝ) := (le_max_right _ _).trans hj
    rw [evenCutoffN, (evenCutoff_spec _ _ _ _).2.1 _ hu, one_mul]
  · exact Eventually.of_forall fun j => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bound _ _)

/-- The dot product is homogeneous in its first argument. -/
theorem smul_dot (a : ℝ) (u v : Fin n → ℝ) : dot (a • u) v = a * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem cutoff_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : Set α} (hd : NullMeasurableSet D μ)
    {f g : α → ℝ} {a : ℝ} (hf : Integrable f μ)
    (hi : Integrable (fun x => f x - D.indicator (fun y => a * g y) x) μ)
    (he : ∫ x, f x - D.indicator (fun y => a * g y) x ∂μ = 0) :
    (∫ x, f x ∂μ) = a * ∫ x in D, g x ∂μ := by
  have hj : Integrable (D.indicator (fun y => a * g y)) μ := by
    exact (hf.sub hi).congr (Eventually.of_forall fun x => sub_sub_cancel _ _)
  rw [integral_sub hf hj, integral_indicator₀ hd, integral_const_mul, sub_eq_zero] at he
  exact he

private theorem marginal_ext {P : Measure (↥Q' × unitInterval)} [IsLocallyFiniteMeasure P]
    {w : unitInterval → ℝ} (hw : Continuous w) (h0 : ∀ t, 0 ≤ w t)
    {μ : Measure Q'} [IsLocallyFiniteMeasure μ]
    (he : ∀ η : (Fin n → ℝ) → ℝ, (∃ L, LipschitzWith L η) → HasCompactSupport η →
      tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      (∫ z, η z.1 * w z.2 ∂P) = ∫ y : Q', η y ∂μ) :
    marginal P w = μ := by
  let d := fun z : ↥Q' × unitInterval => ENNReal.ofReal (w z.2)
  have hd : Measurable d := (hw.comp continuous_snd).measurable.ennreal_ofReal
  have hdt : ∀ᵐ z ∂P, d z < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hf : Measurable (bandProjection Q') := measurable_fst
  have : IsFiniteMeasureOnCompacts (marginal P w) := by
    constructor
    intro K hK
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hw.continuousOn
    unfold marginal
    rw [Measure.map_apply hf hK.measurableSet, withDensity_apply _ (hf hK.measurableSet)]
    have hk : IsCompact (bandProjection Q' ⁻¹' K) := by
      simpa only [Set.prod_univ, bandProjection] using hK.prod (isCompact_univ (X := unitInterval))
    apply lt_of_le_of_lt (lintegral_mono (f := d) (g := fun _ => ENNReal.ofReal C)
      (fun z => ENNReal.ofReal_le_ofReal (hC (Set.mem_image_of_mem w (Set.mem_univ z.2)))))
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top
  apply Positive.measure_ext_of_smoothTests Q' _ _ (by infer_instance) (by infer_instance)
  intro η hη hk hs
  rw [← he η (ContDiff.lipschitzWith_of_hasCompactSupport hk hη (by simp)) hk hs]
  change (∫ y : Q', η y ∂(P.withDensity d).map (bandProjection Q')) = _
  rw [integral_map hf.aemeasurable
    (show AEStronglyMeasurable (fun y : Q' => η y) _ from
      (hη.continuous.comp continuous_subtypeVal).aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul hd hdt]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [d, ENNReal.toReal_ofReal (h0 _), smul_eq_mul, bandProjection, mul_comm]

private theorem flux_band
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {s : ℕ → Set.Ici (1 : ℝ)} (hs : Tendsto s atTop atTop)
    {η : (Fin n → ℝ) → ℝ} (hlip : ∃ L, LipschitzWith L η)
    (hk : HasCompactSupport η) (hsupp : tsupport η ⊆ (Q' : Set (Fin n → ℝ)))
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hH : H = H₁ ∨ H = H₂) :
    Tendsto (fun j => 1 / (s j : ℝ) *
      ∫ x in ratioBand Q' v₁ v₂ cStar (s j) (s j).property,
        η x * dot (b x (H x)) (H₁ x + H₂ x)) atTop
      (𝓝 ((∫ x : Q, η x ∂m.pos) - ∫ x : Q, η x ∂m.neg)) := by
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  let S := ratioS v₁ v₂ cStar
  let f := fun x => dot (b x (H x)) (WithLp.ofLp (smoothGradient η x))
  let g := fun x => η x * dot (b x (H x)) (H₁ x + H₂ x)
  have hq : (Q' : Set (Fin n → ℝ)) ⊆ Q := subset_closure.trans hset.closure_subset
  have hcv : IntegrableOn f (Q : Set (Fin n → ℝ)) ∧
      (∫ x in (Q : Set (Fin n → ℝ)), f x) = (∫ x : Q, η x ∂m.pos) - ∫ x : Q, η x ∂m.neg := by
    have hc := lem_cv_local Q p hp hpn b I (by omega) mSeq vSeq hset.localFlux hset.nonneg
      hset.recession m hm
    rcases hH with rfl | rfl
    · exact (hc _ _ _ hset.limit₁).2.1 η hlip hk (hsupp.trans hq)
    · exact (hc _ _ _ hset.limit₂).2.1 η hlip hk (hsupp.trans hq)
  have hi : Integrable f μ := hcv.1.mono_set hq
  have he : (∫ x, f x ∂μ) = (∫ x : Q, η x ∂m.pos) - ∫ x : Q, η x ∂m.neg := by
    have hzero (x) (hx : x ∉ (Q' : Set (Fin n → ℝ))) : f x = 0 := by
      have hh := fderiv_of_notMem_tsupport ℝ (mt (@hsupp x) hx)
      simp [f, ofLp_smoothGradient, hh, dot]
    unfold μ
    rw [← hcv.2, setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Q : Set (Fin n → ℝ)))
        (fun x hx => hzero x (mt (@hq x) hx))]
  obtain ⟨hu, hv⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hS : AEMeasurable S μ :=
    (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable.add
      (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  let χ := fun (N : Set.Ici (1 : ℝ)) x => evenCutoffN N (zero_lt_one.trans_le N.property) (S x)
  have hχ (N) : Integrable (fun x => χ N x * f x) μ := by
    have hc : Continuous (evenCutoffN N (zero_lt_one.trans_le N.property)) := by
      unfold evenCutoffN evenCutoff ramp
      fun_prop
    exact hi.bdd_mul (hc.measurable.comp_aemeasurable hS).aestronglyMeasurable
      (Eventually.of_forall fun x => cutoff_bound N (S x))
  rw [← he]
  apply (cutoff_limit (S := S) hs hi (fun j => (hχ (s j)).aestronglyMeasurable)).congr
  intro j
  let N := s j
  let D := ratioBand Q' v₁ v₂ cStar N N.property
  have hd : NullMeasurableSet D μ := Q'.isOpen.measurableSet.nullMeasurableSet.inter
    ((nullMeasurableSet_lt aemeasurable_const hS).inter
      (nullMeasurableSet_lt hS aemeasurable_const))
  have hl : ∃ K : NNReal, LipschitzWith K (fun _ : ℝ => (1 : ℝ)) :=
    ⟨0, LipschitzWith.const _⟩
  have ht := lem_setup.polar_test Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset N N.property η hlip hk hsupp (fun _ => 1) (hl.imp fun _ h => h.lipschitzOnWith)
    (fun _ => 1) hl m hm hpol
  simp only [deriv_const, mul_one, one_mul, smul_zero, zero_smul, add_zero, ← dot_sub_right,
    dot_smul] at ht
  have hh (B : (Fin n → ℝ) → (Fin n → ℝ)) :
      (fun x => 1 / (N : ℝ) * D.indicator (fun _ => (1 : ℝ)) x * η x *
        dot (b x (B x)) (H₁ x + H₂ x)) =
      D.indicator (fun x => 1 / (N : ℝ) * (η x * dot (b x (B x)) (H₁ x + H₂ x))) := by
    funext x
    by_cases h : x ∈ D <;> simp [h, mul_assoc]
  have hi' : Integrable (fun x => χ N x * f x - D.indicator (fun y => 1 / (N : ℝ) * g y) x) μ ∧
      (∫ x, χ N x * f x - D.indicator (fun y => 1 / (N : ℝ) * g y) x ∂μ) = 0 := by
    unfold g
    rw [← hh]
    rcases hH with rfl | rfl
    · exact ht.1
    · exact ht.2
  have heq := cutoff_eq hd (hχ N) hi'.1 hi'.2
  rw [show μ.restrict D = volume.restrict D from
    Measure.restrict_restrict_of_subset (fun _ h => h.1)] at heq
  exact heq

private theorem moment_test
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
    {P : Measure (↥Q' × unitInterval)}
    (hv : ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P)))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) (a : (Fin n → ℝ) → ℝ)
    (hpair : (H = H₁ ∧ a = ratioT v₁ v₂ cStar) ∨
      (H = H₂ ∧ a = fun x => 1 - ratioT v₁ v₂ cStar x))
    {w : unitInterval → ℝ} (hw : Continuous w)
    (hwa : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      w (Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x)) = a x ^ (p - 1))
    (η : (Fin n → ℝ) → ℝ) (hlip : ∃ L, LipschitzWith L η)
    (hk : HasCompactSupport η) (hsupp : tsupport η ⊆ (Q' : Set (Fin n → ℝ))) :
    (∫ z, η z.1 * w z.2 ∂P) = (∫ x : Q, η x ∂m.pos) - ∫ x : Q, η x ∂m.neg := by
  obtain ⟨L, hl⟩ := hlip
  obtain ⟨φ, hφ⟩ := product_test hl.continuous hk hsupp hw
  obtain ⟨M, hM⟩ := hl.continuous.bounded_above_of_compact_support hk
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hθ (x) : |η x| ≤ (tsupport η).indicator (fun _ => M) x := by
    by_cases h : x ∈ tsupport η
    · simpa only [Real.norm_eq_abs, Set.indicator_of_mem h] using hM x
    · simp [h, image_eq_zero_of_notMem_tsupport h]
  obtain ⟨_, _, _, _, _, _, _, _, _, hA, _⟩ := id hAE
  obtain ⟨hi, he⟩ := (step2 hset hAE hm hpol hA hk hsupp H a hpair).2.2 M hM0
    (fun _ => η) (fun _ => hl.continuous.aemeasurable) (fun _ => Eventually.of_forall hθ)
  have hf := flux_band hset hm hpol hs ⟨L, hl⟩ hk hsupp (H := H)
    (hpair.imp And.left And.left)
  have hlim := (hv φ).add (he.comp hs)
  rw [add_zero] at hlim
  have hh : (∫ z, η z.1 * w z.2 ∂P) = ∫ z, φ z ∂P :=
    integral_congr_ae (Eventually.of_forall fun z => (hφ z).symm)
  rw [hh]
  apply tendsto_nhds_unique _ hf
  apply hlim.congr'
  filter_upwards [hs.eventually hi] with j hj
  let N := s j
  have hd : volume.restrict (ratioBand Q' v₁ v₂ cStar N N.property) ≤
      volume.restrict (Q' : Set (Fin n → ℝ)) :=
    Measure.restrict_mono_set _ (fun _ h => h.1)
  dsimp only [Function.comp_apply]
  rw [(hPi (s j)).action φ, ← mul_add, ← integral_add ((hPi (s j)).integrableOn φ) hj]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mono hd (ae_restrict_mem Q'.isOpen.measurableSet), ae_mono hd hwa]
    with x hx hax
  simp only [bandIntegrand, dite_eq_left hx, hφ, hax, ratioXi, ratioZeta, dot_sub_left, smul_dot]
  ring

/-- `ratiop#moments`. Both moments of the same vague
limit give the restriction of the common nonnegative datum. -/
theorem moments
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
      Tendsto (fun j => ∫ z, φ z ∂Pi (s j)) atTop (𝓝 (∫ z, φ z ∂P))) :
    marginal P (fun t => (t : ℝ) ^ (p - 1)) = localMass hset m ∧
    localMass hset m = marginal P (fun t => (1 - (t : ℝ)) ^ (p - 1)) ∧ m.neg = 0 := by
  obtain ⟨_, _, _, hn, _⟩ := (lem_super Q p hp hpn b I (by omega) mSeq vSeq
    hset.localFlux hset.nonneg m hm _ _ _ hset.limit₁).2.2
  have hq : Q' ≤ Q := subset_closure.trans hset.closure_subset
  have hi := TopologicalSpace.Opens.isOpenEmbedding_of_le hq
  have := m.pos_lf
  have : IsFiniteMeasureOnCompacts (localMass hset m) :=
    IsFiniteMeasureOnCompacts.comap' m.pos hi.continuous hi.measurableEmbedding
  have href (η : (Fin n → ℝ) → ℝ) (hη : tsupport η ⊆ (Q' : Set (Fin n → ℝ))) :
      (∫ x : Q', η x ∂localMass hset m) =
        (∫ x : Q, η x ∂m.pos) - ∫ x : Q, η x ∂m.neg := by
    rw [hn, integral_zero_measure, sub_zero]
    have h := hi.measurableEmbedding.integral_map (μ := localMass hset m) (fun x : Q => η x)
    rw [show (localMass hset m).map (Set.inclusion hq) = _ from
      hi.measurableEmbedding.map_comap m.pos] at h
    rw [← show _ = (∫ x : Q', η x ∂localMass hset m) from h]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hs => hx ⟨⟨x, hη hs⟩, rfl⟩)
  have ht : ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
      ((Set.projIcc 0 1 zero_le_one (ratioT v₁ v₂ cStar x) : unitInterval) : ℝ) =
        ratioT v₁ v₂ cStar x := by
    filter_upwards [hset.ae_bounds] with x hx
    rw [Set.projIcc_of_mem _ ⟨hx.2.2.2.1.le, hx.2.2.2.2.le⟩]
  have hc : Continuous (fun x : ℝ => x ^ (p - 1)) := Real.continuous_rpow_const (by linarith)
  refine ⟨marginal_ext (hc.comp continuous_subtypeVal)
    (fun t => Real.rpow_nonneg t.property.1 _) ?_, Eq.symm (marginal_ext
      (hc.comp (continuous_const.sub continuous_subtypeVal))
      (fun t => Real.rpow_nonneg (sub_nonneg.mpr t.property.2) _) ?_), hn⟩
  · intro η hl hk hη
    rw [href η hη]
    exact moment_test hset hAE hm hpol hPi hs hv H₁ _ (.inl ⟨rfl, rfl⟩)
      (w := fun t => (t : ℝ) ^ (p - 1)) (hc.comp continuous_subtypeVal)
      (ht.mono fun _ h => congrArg (fun x => x ^ (p - 1)) h) η hl hk hη
  · intro η hl hk hη
    rw [href η hη]
    exact moment_test hset hAE hm hpol hPi hs hv H₂ _ (.inr ⟨rfl, rfl⟩)
      (w := fun t => (1 - (t : ℝ)) ^ (p - 1)) (hc.comp (continuous_const.sub
          continuous_subtypeVal))
      (ht.mono fun _ h => congrArg (fun x => (1 - x) ^ (p - 1)) h) η hl hk hη

end PLaplace.Paper.ratiop

end
