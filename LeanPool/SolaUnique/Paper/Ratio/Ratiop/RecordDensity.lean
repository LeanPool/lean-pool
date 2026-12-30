/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step3
public import LeanPool.SolaUnique.Paper.Flux.Radilem
public import LeanPool.SolaUnique.Paper.Prelim.Diff
public import LeanPool.SolaUnique.Paper.Prelim.CapEquiv

/-! `ratiop#record-density`. Typical centers and common record radii. -/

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

/-- The absolutely continuous measure ϖ₁ of Step 4 of the proof of Proposition `ratiop`. -/
noncomputable def energyMeasure (Q' : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) (hp : 2 < p)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v₁ v₂ : (Fin n → ℝ) → ℝ) (cStar : ℝ)
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : Measure Q' :=
  (volume.withDensity fun x => ENNReal.ofReal
    (len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p / ratioS v₁ v₂ cStar x +
      |ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x|)).comap Subtype.val

/-- Relative closed-ball masses, used only with finite mass on the ball in question. -/
noncomputable def ballMass (μ : Measure Q') (x : Q') (r : ℝ) : ℝ :=
  μ.real (Radon.closedBallIn Q' x r)

/-- The simultaneous estimates (eq:record-est) on a radius of the two limits. -/
def RecordEstimates (μ : Measure Q') (x : Q') (r q κ θ C : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ H : (Fin n → ℝ) → (Fin n → ℝ), H = H₁ ∨ H = H₂ →
    IntegrableOn (fun y => len (b y (H y)) ^ q)
      (euclidBall (x : Fin n → ℝ) (2 * r) : Set (Fin n → ℝ)) ∧
    (⨍ y in (euclidBall (x : Fin n → ℝ) (2 * r) : Set (Fin n → ℝ)),
      len (b y (H y)) ^ q) ^ (1 / q) ≤ C * ballMass μ x r / r ^ ((n : ℝ) - 1)) ∧
  ballMass μ x (2 * r) ≤ θ ^ (-κ) * ballMass μ x r

private theorem all_radii {μ ρ : Measure Q'} {x : Q'} {a : ℝ}
    (hgood : ∀ᶠ r in 𝓝[>] (0 : ℝ), Radon.GoodClosedBallRadius Q' μ ρ x r)
    (ht : Tendsto (Radon.closedBallRatio Q' μ ρ x) (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 a)) :
    Tendsto (fun r => ballMass ρ x r / ballMass μ x r) (𝓝[>] 0) (𝓝 a) := by
  let G := {r : ℝ // Radon.GoodClosedBallRadius Q' μ ρ x r}
  have hr : Set.range (Subtype.val : G → ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    hgood.mono fun r h => ⟨⟨r, h⟩, rfl⟩
  rw [← map_comap_of_mem hr, tendsto_map'_iff]
  exact ht

private theorem singular
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) :
    let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
    IsLocallyFiniteMeasure ρ ∧
    ρ ≪ volume.comap (Subtype.val : Q' → Fin n → ℝ) ∧ ρ ⟂ₘ localMass hset m := by
  intro ρ
  have he : MeasurableEmbedding (Subtype.val : Q' → Fin n → ℝ) :=
    MeasurableEmbedding.subtypeVal Q'.isOpen.measurableSet
  have hac : ρ ≪ volume.comap (Subtype.val : Q' → Fin n → ℝ) := by
    intro S h
    unfold ρ energyMeasure
    rw [he.comap_apply] at h ⊢
    exact withDensity_absolutelyContinuous _ _ h
  have hi := lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol
  have : IsFiniteMeasureOnCompacts ρ := by
    constructor
    intro K hK
    have hc : IsCompact ((Subtype.val : Q' → Fin n → ℝ) '' K) :=
      hK.image continuous_subtypeVal
    have hs : Subtype.val '' K ⊆ (Q' : Set (Fin n → ℝ)) := by rintro _ ⟨z, _, rfl⟩; exact z.property
    have h₁ := integrableOn_of_isCompact hi.2.2.1 hc hs
    have h₂ := integrableOn_of_isCompact hi.2.1 hc hs
    unfold ρ energyMeasure
    rw [he.comap_apply, withDensity_apply _ hc.measurableSet]
    apply lt_of_le_of_lt _ (hasFiniteIntegral_iff_eNorm.mp (h₁.add h₂.abs).hasFiniteIntegral)
    exact lintegral_mono fun x => Real.ofReal_le_eNorm _
  refine ⟨inferInstance, hac, ?_⟩
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨N, _, hpN, hN, _⟩ := hpol
  have hz : volume (Subtype.val '' N) = 0 :=
    nonpos_iff_eq_zero.mp (((lem_cap_equiv.{0} p hp hpn).1.2.2.1 _).trans hpN.le)
  have hq : Q' ≤ Q := subset_closure.trans hset.closure_subset
  let S := (Set.inclusion hq) ⁻¹' N
  have hρ : ρ S = 0 := by
    apply hac
    rw [he.comap_apply]
    apply measure_mono_null _ hz
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Set.inclusion hq x, hx, rfl⟩
  have hm' : localMass hset m Sᶜ = 0 := by
    unfold localMass
    rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hq).measurableEmbedding.comap_apply]
    apply measure_mono_null _ hN
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact Measure.MutuallySingular.mk hρ hm' (by simp)

private theorem j_bound (hp : 2 < p) (t : unitInterval) :
    ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) t ≤ 1 := by
  let h := (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
  have h1 : |(t : ℝ) - h| ≤ 1 := abs_le.mpr
    ⟨by linarith [t.property.1, h.property.2], by linarith [t.property.2, h.property.1]⟩
  have h2 (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (g : ℝ) (hg : |g| ≤ |(t : ℝ) - h|) :
      a ^ (p - 1) * g ≤ a := by
    exact (mul_le_of_le_one_right (Real.rpow_nonneg ha _)
      ((le_abs_self g).trans (hg.trans h1))).trans (by
        rcases ha.eq_or_lt with rfl | ha
        · rw [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        simpa using Real.rpow_le_rpow_of_exponent_ge ha ha' (by linarith : 1 ≤ p - 1))
  have hg := h2 t t.property.1 t.property.2 _ (lem_jc p hp h t).1.1
  have hh := h2 (1 - (t : ℝ)) (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1) _
    (lem_jc p hp h t).1.2
  exact (add_le_add hg hh).trans (by linarith)

private theorem densities (hp : 2 < p)
    {μ ρ : Measure Q'} [IsFiniteMeasure μ] [IsLocallyFiniteMeasure ρ]
    (hs : ρ ⟂ₘ μ) {P : Measure (↥Q' × unitInterval)} (hub : P.map (bandProjection Q') ≤
        ENNReal.ofReal (2 ^ (p - 1)) • μ) :
    let σ := marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
    σ ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ ∧
    ∃ f : Q' → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 2 ^ (p - 1)) ∧
      μ.withDensity (fun x => ENNReal.ofReal (f x)) = σ ∧
      ∀ᵐ x ∂μ, (∀ r : ℝ, 0 < r → 0 < ballMass μ x r) ∧
        Tendsto (fun r => ballMass ρ x r / ballMass μ x r) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r => ballMass σ x r / ballMass μ x r) (𝓝[>] 0) (𝓝 (f x)) := by
  intro σ
  have hσ : σ ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ := by
    apply le_trans _ hub
    apply Measure.map_mono _ (show Measurable (bandProjection Q') from measurable_fst)
    conv_rhs => rw [← withDensity_one (μ := P)]
    apply withDensity_mono
    exact Eventually.of_forall fun z => by simpa using ENNReal.ofReal_le_ofReal (j_bound hp z.2)
  have hc : IsFiniteMeasure (ENNReal.ofReal (2 ^ (p - 1)) • μ) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have := isFiniteMeasure_of_le _ hσ
  let c : NNReal := ⟨2 ^ (p - 1), by positivity⟩
  have hσ' : σ ≤ c • μ := by
    have hc' : ENNReal.ofReal (2 ^ (p - 1)) = (c : ℝ≥0∞) := by
      exact ENNReal.ofReal_coe_nnreal (p := c)
    rw [hc'] at hσ
    exact hσ
  obtain ⟨f, hf, hb, he, hd⟩ := (lem_diff Q' μ σ).2 c hσ'
  refine ⟨hσ, f, hf, hb, he, ?_⟩
  filter_upwards [(lem_diff Q' μ ρ).1 hs, hd, Radon.ae_small_closedBall Q' μ ρ] with x h₁ h₂ hx
  obtain ⟨r₀, hr₀, hr⟩ := hx
  have hg : ∀ᶠ r in 𝓝[>] (0 : ℝ), Radon.GoodClosedBallRadius Q' μ ρ x r := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr'
    exact ⟨hr'.1, (hr r hr').2⟩
  refine ⟨?_, all_radii hg h₁, all_radii (hg.mono fun r h =>
    ⟨h.1, h.2.1, h.2.2.1, measure_lt_top _ _⟩) h₂⟩
  intro r hr'
  have ha := hr (min r (r₀ / 2)) ⟨lt_min hr' (by positivity),
    (min_le_right _ _).trans_lt (by linarith)⟩
  apply ENNReal.toReal_pos _ (measure_ne_top μ _)
  exact (ha.2.1.trans_le (measure_mono (Set.preimage_mono
    (fun _ h => le_trans h (min_le_left r (r₀ / 2)))))).ne'

private theorem limits
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar) :
    ∃ (v : Fin I → (Fin n → ℝ) → ℝ) (G : Fin I → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ i, IsLocalFluxLimit Q p hp hpn (vSeq i) (v i) (G i)) ∧
      G ⟨0, by omega⟩ = H₁ ∧ G ⟨1, by omega⟩ = H₂ := by
  obtain ⟨_, F, hF, _, _, v, G, h⟩ := hset.localFlux
  let i : Fin I := ⟨0, by omega⟩
  let j : Fin I := ⟨1, by omega⟩
  have hne : j ≠ i := by simp [i, j]
  refine ⟨fun l => if l = i then v₁ else if l = j then v₂ else v l,
    fun l => if l = i then H₁ else if l = j then H₂ else G l, ?_, ite_eq_left rfl, ?_⟩
  · intro l
    by_cases hli : l = i
    · subst l; simpa only [ite_true] using hset.limit₁
    by_cases hlj : l = j
    · subst l; simpa only [ite_eq_right hne, ite_true] using hset.limit₂
    simp only [ite_eq_right hli, ite_eq_right hlj]
    exact ⟨F l, hF l, h l⟩
  · exact (ite_eq_right hne).trans (ite_eq_left rfl)

/-- `ratiop#record-density`. The two full density limits
and positivity of all denominators hold at the same centers as the simultaneous
record estimates. The constants are those supplied by `radilem`. -/
theorem record_density (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ (κ θ : ℝ) (hκ : (n : ℝ) - p < κ) (hθ : 0 < θ) (hθ' : θ < 1 / 4) (C : ℝ → ℝ),
      ∀ (q : ℝ), 1 < q → q < (n : ℝ) / ((n : ℝ) - 1) → 0 < C q ∧ ∀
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
      ∀ P : Measure (↥Q' × unitInterval),
      let μ := localMass hset m
      let ρ := energyMeasure Q' p hp b v₁ v₂ cStar H₁ H₂
      let σ := marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
      (P.map (bandProjection Q') ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ) →
      IsLocallyFiniteMeasure ρ ∧ ρ ≪ volume.comap (Subtype.val : Q' → Fin n → ℝ) ∧
      ρ ⟂ₘ μ ∧ σ ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ ∧
      ∃ f : Q' → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 2 ^ (p - 1)) ∧
        μ.withDensity (fun x => ENNReal.ofReal (f x)) = σ ∧
        ∀ᵐ x ∂μ, (∀ r : ℝ, 0 < r → 0 < ballMass μ x r) ∧
          Tendsto (fun r => ballMass ρ x r / ballMass μ x r) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun r => ballMass σ x r / ballMass μ x r) (𝓝[>] 0) (𝓝 (f x)) ∧
          ∃ (R : ℝ) (hR : 0 < R)
            (ha : {y | len (y - (x : Fin n → ℝ)) ≤ 3 * R} ⊆ (Q : Set (Fin n → ℝ))),
            {y | len (y - (x : Fin n → ℝ)) ≤ 26 * R} ⊆ (Q' : Set (Fin n → ℝ)) ∧
            let records := {k | IsRecordRadius Q m p hp hpn
              ⟨x, hset.closure_subset (subset_closure x.property)⟩ R hR ha κ hκ θ hθ hθ' k}
            records.Infinite ∧
            ∀ᶠ k in atTop ⊓ 𝓟 records,
              RecordEstimates μ x (θ ^ k * R) q κ θ (C q) b H₁ H₂ := by
  obtain ⟨κ, θ, hκ, hθ, hθ', C, hc, hr⟩ := radilem n p hp hpn ν Λ
  refine ⟨κ, θ, hκ, hθ, hθ', C, fun q hq₁ hq₂ => ⟨hc q hq₁ hq₂, ?_⟩⟩
  intro Q Q' b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ u₁ u₂ cStar m hset hAE hm hpol hb P μ ρ σ hub
  have hq : Q' ≤ Q := subset_closure.trans hset.closure_subset
  have hi := TopologicalSpace.Opens.isOpenEmbedding_of_le hq
  have := m.pos_lf
  have hfin : IsFiniteMeasure μ := by
    constructor
    change (m.pos.comap (Set.inclusion hq)) Set.univ < ∞
    rw [hi.measurableEmbedding.comap_apply]
    have hK : IsCompact ((Subtype.val : Q → Fin n → ℝ) ⁻¹' closure (Q' : Set (Fin n → ℝ))) := by
      rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
        (fun x hx => ⟨⟨x, hset.closure_subset hx⟩, rfl⟩)]
      exact hset.compact_closure
    apply lt_of_le_of_lt (measure_mono _) hK.measure_lt_top
    rintro _ ⟨x, _, rfl⟩
    exact subset_closure x.property
  obtain ⟨hρ, hac, hs⟩ := singular hset hAE hm hpol
  obtain ⟨hσ, f, hf, hbnd, he, hd⟩ := densities hp hs hub
  refine ⟨hρ, hac, hs, hσ, f, hf, hbnd, he, ?_⟩
  obtain ⟨v, G, hG, h₁, h₂⟩ := limits hset
  obtain ⟨_, _, _, hn, _⟩ := (lem_super Q p hp hpn b I (by omega) mSeq vSeq
    hset.localFlux hset.nonneg m hm _ _ _ hset.limit₁).2.2
  obtain ⟨N, _, hpN, hN, hN'⟩ := hpol
  have ht := hr Q b hb I (by omega) mSeq vSeq hset.localFlux hset.nonneg m hm
    ⟨N, hpN, hN, hN'⟩ v G hG
  have hmap : μ.map (Set.inclusion hq) ≤ m.pos + m.neg := by
    rw [show μ.map (Set.inclusion hq) = _ from hi.measurableEmbedding.map_comap m.pos]
    rw [hn, add_zero]
    exact Measure.restrict_le_self
  filter_upwards [hd, ae_of_ae_map hi.continuous.aemeasurable (ae_mono hmap ht),
    Radon.ae_small_closedBall Q' μ μ] with x hx hx' hsmall
  obtain ⟨R₀, hR₀, hR₀'⟩ := hsmall
  let R := R₀ / 27
  have hR : 0 < R := by unfold R; positivity
  have hs26 := (hR₀' (26 * R) ⟨by positivity, by unfold R; linarith⟩).1
  have ha : {y | len (y - (x : Fin n → ℝ)) ≤ 3 * R} ⊆ (Q : Set (Fin n → ℝ)) :=
    fun y hy => hq (hs26 (show len (y - (x : Fin n → ℝ)) ≤ 26 * R from
      le_trans hy (by linarith)))
  have hh := hx' R hR ha
  refine ⟨hx.1, hx.2.1, hx.2.2, R, hR, ha, hs26, hh.1.1, ?_⟩
  have hball (r : ℝ) (hr : r ≤ 26 * R) :
      m.pos.real (Radon.closedBallIn Q (Set.inclusion hq x) r) -
        m.neg.real (Radon.closedBallIn Q (Set.inclusion hq x) r) = ballMass μ x r := by
    have him : Set.inclusion hq '' Radon.closedBallIn Q' x r =
        Radon.closedBallIn Q (Set.inclusion hq x) r := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy
        exact ⟨⟨y, hs26 (le_trans hy hr)⟩, hy, rfl⟩
    unfold ballMass μ localMass
    simp only [hn, measureReal_def, hi.measurableEmbedding.comap_apply, him,
      FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
  apply eventually_inf_principal.mpr
  filter_upwards [hh.2 q hq₁ hq₂] with k hk hrec
  obtain ⟨hflux, hdouble⟩ := hk hrec
  have hkR : θ ^ k * R ≤ R :=
    mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le (by linarith))
  have hr1 := hball (θ ^ k * R) (by linarith)
  have hr2 := hball (2 * (θ ^ k * R)) (by linarith)
  rw [hr1, hr2] at hdouble
  refine ⟨?_, hdouble⟩
  intro H hH
  rw [← hr1]
  rcases hH with rfl | rfl
  · rw [← h₁]; exact hflux _
  · rw [← h₂]; exact hflux _

end PLaplace.Paper.ratiop

end
