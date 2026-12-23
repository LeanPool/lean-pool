/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.RecordDensity
public import LeanPool.SolaUnique.Paper.Prelim.Potential
public import LeanPool.SolaUnique.Library.Potential.PolarCarrier.Energy
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.Approximation

/-! `ratiop#sum-lower`. A lower bound for the shifted sum. -/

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

private theorem riesz
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hm : IsLocalFluxLimitMeasure Q mSeq m) : Positive.IsRieszMeasure Q b u₁ m.pos := by
  obtain ⟨u, _, hu, _, ⟨hf, hr, hl, G, hG, hg⟩, _⟩ := (lem_super Q p hp hpn b I
    (by omega) mSeq vSeq hset.localFlux hset.nonneg m hm _ _ _ hset.limit₁).2.2
  have he : u =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u₁ := by
    filter_upwards [hu, hset.ae_eq₁] with x hx hx'
    exact hx.trans hx'.symm
  refine ⟨?_, hr, hl, G, PC1_memSobolevLoc_congr ?_ hG, hg⟩
  · filter_upwards [hf, he] with x hx h
    rwa [← h]
  · filter_upwards [he] with x hx
    rw [hx]

private theorem shifted {hb : IsCenteredField Q p hp hpn b}
    (hu : IsSuperharmonic Q p hp hpn b hb u₁) (hr : Positive.IsRieszMeasure Q b u₁ m.pos)
    {y : Fin n → ℝ} {r : ℝ} (hr0 : 0 < r)
    (hB : (euclidBall y r : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) (c : ℝ) :
    IsSuperharmonic (euclidBall y r) p hp hpn b (hb.mono hB)
      (fun z => u₁ z - (c : EReal)) := by
  have hc : Continuous fun z : EReal => z - (c : EReal) := by
    simp only [sub_eq_add_neg]
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun w : EReal => (w, -(c : EReal))) (x := z)
      (EReal.continuousAt_add (p := (z, -(c : EReal))) (Or.inr (by simp))
        (Or.inr (by simp))) (continuous_id.prodMk continuous_const).continuousAt
  have hmono : Monotone fun z : EReal => z - (c : EReal) :=
    fun _ _ h => EReal.sub_le_sub h le_rfl
  have hle (a : ℝ) (z : EReal) : (a : EReal) ≤ z - (c : EReal) ↔ ((a + c : ℝ) : EReal) ≤ z := by
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
      EReal.coe_add]
  refine ⟨fun z hz => PC1_sub_ne_bot (hu.1 z (hB hz)) _,
    hc.comp_lowerSemicontinuousOn (hu.2.1.mono hB) hmono, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hw'⟩ := exists_mem_euclidBall_of_ae (z := y) hr0
      ((ae_restrict_mem (euclidBall y r).isOpen.measurableSet).and
        (ae_mono (Measure.restrict_mono_set _ hB) hr.1))
    exact ⟨w, (OA4_isPreconnected_euclidBall y r).subset_connectedComponentIn hz
      subset_rfl hw, PC1_sub_ne_top hw'.2 c⟩
  · intro D hD hsub f hf hsol hfr z hz
    obtain ⟨G, hG, ht⟩ := hsol
    apply (hle _ _).mpr
    exact hu.2.2.2 D hD (hsub.trans hB) (fun x => f x + c) (hf.add continuousOn_const)
      ⟨G, PC1_memSobolevLoc_add_const hG c, ht⟩
      (fun x hx => (hle _ _).mp (hfr x hx)) z hz

private theorem annulus {T : TopologicalSpace.Opens (Fin n → ℝ)}
    (μ : Measure T) [IsLocallyFiniteMeasure μ] (hp : 2 < p) (hpn : p < n) (y : T)
    {r : ℝ} (hr : 0 < r)
    (hB : (euclidBall (y : Fin n → ℝ) (8 * r) : Set (Fin n → ℝ)) ⊆ T)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ s ∈ Set.Ioo (4 * r) (8 * r),
      ENNReal.ofReal M ≤ μ (Subtype.val ⁻¹' (euclidBall (y : Fin n → ℝ) s : Set (Fin n → ℝ)))) :
    ENNReal.ofReal ((M / (8 * r) ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) / 2) ≤
      wolffPotential T p hp hpn μ y (8 * r) (by positivity) hB := by
  let a := (M / (8 * r) ^ ((n : ℝ) - p)) ^ (1 / (p - 1))
  have ha : 0 ≤ a := by unfold a; positivity
  have he : ENNReal.ofReal (a / 2) =
      ∫⁻ _ in Set.Ioo (4 * r) (8 * r), ENNReal.ofReal (a / (8 * r)) := by
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  unfold wolffPotential
  apply he.le.trans
  apply le_trans _ (lintegral_mono_set (Set.Ioo_subset_Ioo (by positivity : 0 ≤ 4 * r) le_rfl))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  unfold a
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr (by linarith)),
    ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_div (ENNReal.rpow_le_rpow
    (ENNReal.div_le_div (hm s hs) (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs0.le hs.2.le
      (sub_nonneg.mpr hpn.le)))) (one_div_nonneg.mpr (by linarith)))
    (ENNReal.ofReal_le_ofReal hs.2.le)

private theorem power_lower {c r S M : ℝ} (hp : 2 < p) (_hpn : p < n)
    (hc : 0 < c) (hr : 0 < r) (hM : 0 ≤ M)
    (h : c⁻¹ * ((M / (8 * r) ^ ((n : ℝ) - p)) ^ (1 / (p - 1)) / 2) ≤ S) :
    1 / ((2 * c) ^ (p - 1) * 8 ^ ((n : ℝ) - p)) * r ^ (p - (n : ℝ)) * M ≤ S ^ (p - 1) := by
  have he : (2 * c)⁻¹ * (M / (8 * r) ^ ((n : ℝ) - p)) ^ (p - 1)⁻¹ ≤ S := by
    rw [one_div] at h
    convert h using 1
    ring
  apply le_trans _ (Real.rpow_le_rpow (by positivity) he (by linarith : 0 ≤ p - 1))
  rw [Real.mul_rpow (by positivity : 0 ≤ (2 * c)⁻¹) (by positivity), Real.inv_rpow (by positivity),
    Real.rpow_inv_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) hr.le,
    show p - (n : ℝ) = -((n : ℝ) - p) by ring, Real.rpow_neg hr.le]
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- `ratiop#sum-lower`. The bound holds on any
sufficiently interior ball, without needing the record property. -/
theorem sum_lower (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀
      {Q Q' : TopologicalSpace.Opens (Fin n → ℝ)}
      {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
      {I : ℕ} {hI : 2 ≤ I} {mSeq : Fin I → ℕ → Radon.LocalSigned Q}
      {vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ}
      {v₁ v₂ : (Fin n → ℝ) → ℝ} {H₁ H₂ : (Fin n → ℝ) → (Fin n → ℝ)}
      {u₁ u₂ : (Fin n → ℝ) → EReal} {cStar : ℝ} {m : Radon.LocalSigned Q}
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (_hm : IsLocalFluxLimitMeasure Q mSeq m),
      SatisfiesCenteredStructure Q p hp hpn ν Λ b →
      ∀ (x : Q') (r : ℝ), 0 < r →
      (euclidBall (x : Fin n → ℝ) (26 * r) : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ)) →
      ∀ᵐ y ∂volume.restrict (euclidBall (x : Fin n → ℝ) (2 * r) : Set (Fin n → ℝ)),
        1 / C * r ^ (p - (n : ℝ)) * ballMass (localMass hset m) x r ≤
          ratioS v₁ v₂ cStar y ^ (p - 1) := by
  obtain ⟨c, hc, hw⟩ := thm_potential n p hp hpn ν Λ
  have hc0 : 0 < c := by linarith
  refine ⟨(2 * c) ^ (p - 1) * 8 ^ ((n : ℝ) - p), by positivity, ?_⟩
  intro Q Q' b I hI mSeq vSeq v₁ v₂ H₁ H₂ u₁ u₂ cStar m hset hm hb x r hr h26
  have hq : Q' ≤ Q := subset_closure.trans hset.closure_subset
  have hsmall := (euclidBall_mono (x : Fin n → ℝ) (show 2 * r ≤ 26 * r by linarith)).trans h26
  have hriesz := riesz hset hm
  let M := ballMass (localMass hset m) x r
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  filter_upwards [ae_restrict_mem (euclidBall (x : Fin n → ℝ) (2 * r)).isOpen.measurableSet,
    ae_mono (Measure.restrict_mono_set _ hsmall) hset.ae_bounds,
    ae_mono (Measure.restrict_mono_set _ (hsmall.trans hq)) hset.ae_eq₁] with y hy hbounds hyu
  let T := euclidBall y (3 * (8 * r))
  have hT : (T : Set (Fin n → ℝ)) ⊆ (Q' : Set (Fin n → ℝ)) :=
    (euclidBall_sub hy (show 2 * r + 3 * (8 * r) ≤ 26 * r by linarith)).trans h26
  have hTQ : T ≤ Q := hT.trans hq
  let μ := (m.pos.map (Subtype.val : Q → Fin n → ℝ)).comap (Subtype.val : T → Fin n → ℝ)
  have hμ := PC1_isRieszMeasure_restrict hTQ hriesz (-cStar)
  have : IsLocallyFiniteMeasure μ := hμ.2.2.1
  let y' : T := ⟨y, mem_euclidBall_self y (by positivity)⟩
  have hnonneg (z : Fin n → ℝ) (hz : z ∈ (T : Set (Fin n → ℝ))) :
      0 ≤ u₁ z - ((-cStar : ℝ) : EReal) := by
    rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
    exact zero_le_one.trans (hset.shift z (subset_closure (hT hz))).1
  have hu := shifted hset.superharmonic₁ hriesz (by positivity : 0 < 3 * (8 * r))
    (y := y) hTQ (-cStar)
  have hl := ((hw Q b hb).2.2.2.1 y (8 * r) (by positivity) hTQ _ hu hnonneg μ hμ).1
  have hmass (s : ℝ) (hs : s ∈ Set.Ioo (4 * r) (8 * r)) :
      ENNReal.ofReal M ≤ μ (Subtype.val ⁻¹' (euclidBall y s : Set (Fin n → ℝ))) := by
    have hsub : (euclidBall y s : Set (Fin n → ℝ)) ⊆ T := euclidBall_mono y (by linarith [hs.2])
    unfold M ballMass localMass μ
    rw [measureReal_def, PC1_comap_val_apply, Set.image_preimage_eq_of_subset
      (fun z hz => ⟨⟨z, hsub hz⟩, rfl⟩),
      Measure.map_apply (show Measurable (Subtype.val : Q → Fin n → ℝ) from measurable_subtype_coe)
        (euclidBall y s).isOpen.measurableSet,
      (TopologicalSpace.Opens.isOpenEmbedding_of_le hq).measurableEmbedding.comap_apply]
    apply ENNReal.ofReal_toReal_le.trans
    apply measure_mono
    rintro _ ⟨z, hz, rfl⟩
    have hzx : len ((z : Fin n → ℝ) - (x : Fin n → ℝ)) ≤ r := hz
    have hyx : len (y - (x : Fin n → ℝ)) < 2 * r := hy
    change len ((z : Fin n → ℝ) - y) < s
    apply (len_sub_le _ (x : Fin n → ℝ) _).trans_lt
    rw [len_sub_comm (x : Fin n → ℝ) y]
    linarith [hs.1]
  have hpot := annulus μ hp hpn y' hr (euclidBall_mono y (by linarith)) hM hmass
  have hle := (mul_le_mul_of_nonneg_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpot)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc0.le))).trans hl
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_mul,
    hyu, EReal.coe_neg, sub_eq_add_neg (v₁ y : EReal), neg_neg, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
  apply power_lower hp hpn hc0 hr hM
  exact hle.trans (le_add_of_nonneg_right (zero_le_one.trans hbounds.2.1))

end PLaplace.Paper.ratiop

end
