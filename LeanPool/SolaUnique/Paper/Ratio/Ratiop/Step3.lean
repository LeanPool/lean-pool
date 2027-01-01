/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.LimitTest
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! `ratiop#step3`. Moments, limit identity and comparisons. -/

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

private theorem convex_pair {r : ℝ} (hr : 1 ≤ r) (t : unitInterval) :
    (2 : ℝ) ^ (1 - r) ≤ (t : ℝ) ^ r + (1 - (t : ℝ)) ^ r := by
  have h := (convexOn_rpow hr).2 (show (t : ℝ) ∈ Set.Ici 0 from t.property.1)
    (show 1 - (t : ℝ) ∈ Set.Ici 0 from sub_nonneg.mpr t.property.2)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * (t : ℝ) + 1 / 2 * (1 - (t : ℝ)) = 1 / 2 by ring,
    A2_half_rpow] at h
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  linarith

private theorem shift (P : Measure (↥Q' × unitInterval))
    (f g : unitInterval → ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hgm : Measurable g) (a : ℝ) (ha : 0 ≤ a) :
    marginal P (fun t => f t + a * g t) = marginal P f + ENNReal.ofReal a • marginal P g := by
  have hm : Measurable (bandProjection Q') := measurable_fst
  have hg' : Measurable (fun z : ↥Q' × unitInterval => ENNReal.ofReal (g z.2)) :=
    (hgm.comp measurable_snd).ennreal_ofReal
  unfold marginal
  rw [← Measure.map_smul _ hm.aemeasurable, ← Measure.map_add _ _ hm,
    ← withDensity_smul _ hg',
    ← withDensity_add_right _ (hg'.const_smul (ENNReal.ofReal a))]
  congr 2
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ENNReal.ofReal_add (hf _) (mul_nonneg ha (hg _)), ENNReal.ofReal_mul ha]

private theorem comparisons {P : Measure (↥Q' × unitInterval)}
    {μ : Measure Q'} [IsFiniteMeasure μ] (hp : 2 < p)
    (hu : marginal P (fun t => (t : ℝ) ^ (p - 1)) = μ)
    (hv : μ = marginal P (fun t => (1 - (t : ℝ)) ^ (p - 1))) :
    P.map (bandProjection Q') ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ ∧
    ∀ t : unitInterval,
      0 ≤ ((t : ℝ) ^ p + (1 - (t : ℝ)) ^ p - 2 ^ (1 - p)) / p ∧
      marginal P (ratioJ p hp t) = marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ :
          unitInterval)) +
        ENNReal.ofReal (((t : ℝ) ^ p + (1 - (t : ℝ)) ^ p - 2 ^ (1 - p)) / p) • μ := by
  let u := fun t : unitInterval => (t : ℝ) ^ (p - 1)
  let v := fun t : unitInterval => (1 - (t : ℝ)) ^ (p - 1)
  have hu0 (t) : 0 ≤ u t := Real.rpow_nonneg t.property.1 _
  have hv0 (t) : 0 ≤ v t := Real.rpow_nonneg (sub_nonneg.mpr t.property.2) _
  have hum : Measurable u := measurable_subtypeVal.pow_const _
  have hvm : Measurable v := (measurable_const.sub measurable_subtypeVal).pow_const _
  have add (f : unitInterval → ℝ) (hf : ∀ t, 0 ≤ f t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      marginal P (fun t => f t + a * u t + b * v t) =
        marginal P f + ENNReal.ofReal (a + b) • μ := by
    rw [shift P _ v (fun t => add_nonneg (hf _) (mul_nonneg ha (hu0 t))) hv0 hvm b hb,
      shift P f u hf hu0 hum a ha]
    change marginal P f + ENNReal.ofReal a • marginal P (fun t => (t : ℝ) ^ (p - 1)) +
      ENNReal.ofReal b • marginal P (fun t => (1 - (t : ℝ)) ^ (p - 1)) = _
    rw [hu, ← hv, add_assoc, ← add_smul, ENNReal.ofReal_add ha hb]
  constructor
  · let c := (2 : ℝ) ^ (p - 2)
    have hc : 0 < c := by unfold c; positivity
    have hc' : c + c = 2 ^ (p - 1) := by
      unfold c
      rw [← two_mul, mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      ring_nf
    have hb (t) : 1 ≤ 0 + c * u t + c * v t := by
      rw [zero_add, ← mul_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left (convex_pair (by linarith : 1 ≤ p - 1) t) hc.le)
      unfold c
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show p - 2 + (1 - (p - 1)) = 0 by ring,
        Real.rpow_zero]
    have hz : marginal P (fun _ => 0) = 0 := by simp [marginal]
    rw [← hc', ← zero_add (ENNReal.ofReal (c + c) • μ), ← hz,
      ← add (fun _ => 0) (fun _ => le_rfl) hc.le hc.le]
    apply Measure.map_mono _ (show Measurable (bandProjection Q') from measurable_fst)
    conv_lhs => rw [← withDensity_one (μ := P)]
    apply withDensity_mono
    exact Eventually.of_forall fun z => by simpa using ENNReal.ofReal_le_ofReal (hb z.2)
  · intro t
    let a := (2 : ℝ) ^ (-p) / p
    let b := (1 - (t : ℝ)) ^ p / p
    let d := (t : ℝ) ^ p / p
    let k := ((t : ℝ) ^ p + (1 - (t : ℝ)) ^ p - 2 ^ (1 - p)) / p
    let h : unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
    have hp0 : 0 < p := by linarith
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : 0 ≤ b := div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr t.property.2) _) hp0.le
    have hd : 0 ≤ d := div_nonneg (Real.rpow_nonneg t.property.1 _) hp0.le
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (convex_pair (by linarith : 1 ≤ p) t)) hp0.le
    have hsum : b + d = k + (a + a) := by
      unfold b d k a
      rw [show (2 : ℝ) ^ (1 - p) = 2 * 2 ^ (-p) by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]
      ring
    have he : (fun y => ratioJ p hp t y + a * u y + a * v y) =
        (fun y => ratioJ p hp h y + b * u y + d * v y) := by
      funext y
      unfold a b d u v h
      field_simp
      linarith only [(lem_jc p hp t y).2.2.2]
    have hx := congrArg (marginal P) he
    rw [add _ (fun y => (lem_jc p hp t y).2.1.1) ha ha,
      add _ (fun y => (lem_jc p hp h y).2.1.1) hb hd, hsum,
      ENNReal.ofReal_add hk (add_nonneg ha ha), add_smul, ← add_assoc] at hx
    have : IsFiniteMeasure (ENNReal.ofReal (a + a) • μ) :=
      ⟨by rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    exact ⟨hk, (Measure.add_left_inj _ _ _).mp hx⟩

/-- `ratiop#step3`. Both moments, the ratio identity,
the projection bound and the comparison of j-marginals, in additive form. -/
theorem step3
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
    let μ := localMass hset m
    (marginal P (fun t => (t : ℝ) ^ (p - 1)) = μ ∧
      μ = marginal P (fun t => (1 - (t : ℝ)) ^ (p - 1))) ∧
    (∀ (t₀ : unitInterval) (η : (Fin n → ℝ) → ℝ), (∃ L, LipschitzWith L η) →
      HasCompactSupport η → tsupport η ⊆ (Q' : Set (Fin n → ℝ)) →
      Integrable (fun z => η z.1 * ratioJ p hp t₀ z.2) P ∧
      IntegrableOn (fun x => η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x)
        (Q' : Set (Fin n → ℝ)) ∧
      IntegrableOn (fun x => dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
        (WithLp.ofLp (smoothGradient η x))) (Q' : Set (Fin n → ℝ)) ∧
      (∫ z, η z.1 * ratioJ p hp t₀ z.2 ∂P) =
        (∫ x in (Q' : Set (Fin n → ℝ)), η x * ratioEnergy p hp b v₁ v₂ cStar H₁ H₂ x) +
        ∫ x in (Q' : Set (Fin n → ℝ)), dot (ratioFluxJ p hp b v₁ v₂ cStar H₁ H₂ t₀ x)
          (WithLp.ofLp (smoothGradient η x))) ∧
    (P.map (bandProjection Q') ≤ ENNReal.ofReal (2 ^ (p - 1)) • μ) ∧
    (∀ t : unitInterval,
      0 ≤ ((t : ℝ) ^ p + (1 - (t : ℝ)) ^ p - 2 ^ (1 - p)) / p ∧
      marginal P (ratioJ p hp t) = marginal P (ratioJ p hp (⟨1 / 2, by norm_num, by norm_num⟩ :
          unitInterval)) +
        ENNReal.ofReal (((t : ℝ) ^ p + (1 - (t : ℝ)) ^ p - 2 ^ (1 - p)) / p) • μ) ∧
    m.neg = 0 ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure P := by
  intro μ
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
  obtain ⟨h₁, h₂, hn⟩ := moments hset hAE hm hpol hPi hs hv
  obtain ⟨hub, hj⟩ := comparisons (μ := μ) hp h₁ h₂
  refine ⟨⟨h₁, h₂⟩, limit_test hset hAE hm hpol hPi hs hv, hub, hj, hn, hfin, ⟨?_⟩⟩
  have ht := hub Set.univ
  rw [Measure.map_apply (show Measurable (bandProjection Q') from measurable_fst)
    MeasurableSet.univ, Set.preimage_univ, smul_apply, smul_eq_mul] at ht
  exact ht.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

end PLaplace.Paper.ratiop

end
