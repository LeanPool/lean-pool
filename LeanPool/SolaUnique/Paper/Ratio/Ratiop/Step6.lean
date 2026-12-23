/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step5
public import Mathlib.Topology.UrysohnsLemma

/-! `ratiop#step6`. Vanishing gradient difference. -/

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

private theorem product_test {η : (Fin n → ℝ) → ℝ} (hc : Continuous η)
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ (Q' : Set (Fin n → ℝ)))
    {w : unitInterval → ℝ} (hw : Continuous w) :
    ∃ φ : C_c(↥Q' × unitInterval, ℝ), ∀ z, φ z = η z.1 * w z.2 := by
  have hK : IsCompact ((Subtype.val : Q' → Fin n → ℝ) ⁻¹' tsupport η) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
      (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)]
    exact hk
  refine ⟨⟨⟨fun z => η z.1 * w z.2,
    (hc.comp (continuous_subtype_val.comp continuous_fst)).mul (hw.comp continuous_snd)⟩,
    HasCompactSupport.of_support_subset_isCompact (hK.prod (isCompact_univ (X := unitInterval)))
      ?_⟩, fun _ => rfl⟩
  intro z hz
  refine ⟨subset_tsupport _ ?_, Set.mem_univ _⟩
  exact fun h => hz (show η z.1 * w z.2 = 0 by rw [h, zero_mul])


private theorem difference_bound (hp : 2 < p) (u v : Fin n → ℝ) (t : ℝ) :
    len (u - v) ^ p ≤ 2 ^ (p - 1) *
      (2 ^ p * len ((1 - t) • u - t • v) ^ p + |2 * t - 1| ^ p * len (u + v) ^ p) := by
  let Z := (1 - t) • u - t • v
  let W := u + v
  let a := (2 : ℝ) • Z
  let b := (2 * t - 1) • W
  have he : u - v = a + b := by
    unfold a b Z W
    module
  have ha := len_nonneg a
  have hb := len_nonneg b
  have h := (convexOn_rpow (by linarith : 1 ≤ p)).2
    (show len a ∈ Set.Ici 0 from ha) (show len b ∈ Set.Ici 0 from hb)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, ← mul_add, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (add_nonneg ha hb)] at h
  have h' : (len a + len b) ^ p ≤ 2 ^ (p - 1) * (len a ^ p + len b ^ p) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_mul_le_iff₀
      (by positivity : 0 < (2 : ℝ) ^ p)] at h
    rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  rw [he]
  apply (Real.rpow_le_rpow (len_nonneg _) (len_add_le a b) (by linarith : 0 ≤ p)).trans
  unfold a b at h' ⊢
  rw [len_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), len_smul]
  rw [len_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), len_smul,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (len_nonneg _),
    Real.mul_rpow (abs_nonneg _) (len_nonneg _)] at h'
  exact h'

open Classical in
private theorem weighted
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    {m : Radon.LocalSigned Q}
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.2 (Pi N))
    (hcv :
    ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun N : Set.Ici (1 : ℝ) => ∫ z, φ z ∂(Pi N)) atTop
        (𝓝 ((2 : ℝ) ^ (p - 1) *
          ((∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.pos) -
            ∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.neg))))
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hq : K ⊆ (Q' : Set (Fin n → ℝ))) :
      Tendsto (fun N : Set.Ici (1 : ℝ) =>
          ENNReal.ofReal (1 / (N : ℝ)) *
            ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.2,
              ENNReal.ofReal (|2 * ratioT v₁ v₂ cStar x - 1| ^ p * len (H₁ x + H₂ x) ^ p))
        atTop (𝓝 0) := by
  obtain ⟨η, hη, hk, hs, hval⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK Q'.isOpen hq
  let w := fun t : unitInterval => |2 * (t : ℝ) - 1| ^ p
  have hw : Continuous w :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)
  obtain ⟨φ, hφ⟩ := product_test η.continuous hk hs hw
  have h0 (x : Q') : φ (x, Set.projIcc 0 1 zero_le_one (1 / 2)) = 0 := by
    rw [hφ]
    simp only [w, Set.projIcc_of_mem zero_le_one
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)]
    norm_num [Real.zero_rpow (by linarith : p ≠ 0)]
  have ht := hcv φ
  simp only [h0, dite_eq_ite, ite_self, integral_zero, sub_zero, mul_zero] at ht
  obtain ⟨ν, _, hν, _, _, _, _, _, _, hA, _⟩ := id hAE
  have hu := (ENNReal.continuous_ofReal.tendsto _).comp
    (ht.const_mul (ν⁻¹))
  simp only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
  intro N
  let D := ratioBand Q' v₁ v₂ cStar N N.2
  let F := bandIntegrand Q' A v₁ v₂ cStar H₁ H₂ φ
  let W := fun x => H₁ x + H₂ x
  have hN : 0 < (N : ℝ) := zero_lt_one.trans_le N.2
  have hd : volume.restrict D ≤ volume.restrict (Q' : Set (Fin n → ℝ)) :=
    Measure.restrict_mono_set _ (fun _ h => h.1)
  have he : ∀ᵐ x ∂volume.restrict D,
      0 ≤ F x ∧ (x ∈ K →
        |2 * ratioT v₁ v₂ cStar x - 1| ^ p * len (W x) ^ p ≤ ν⁻¹ * F x) := by
    apply ae_mono hd
    have hl := Measure.restrict_mono_set volume
      (show (Q' : Set (Fin n → ℝ)) ⊆ Q from subset_closure.trans hset.closure_subset)
    filter_upwards [ae_mono hl hA, hset.ae_bounds, ae_restrict_mem Q'.isOpen.measurableSet]
      with x hx htx hxq
    obtain ⟨hl, hz, _⟩ := hx (W x) (W x) 0 0 le_rfl
    rw [zero_smul, Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_smul] at hz
    rw [hz, sub_zero, sub_zero] at hl
    have hd0 := (mul_nonneg hν.le (Real.rpow_nonneg (len_nonneg _) _)).trans hl
    have hf : F x = η x * |2 * ratioT v₁ v₂ cStar x - 1| ^ p * dot (A x (W x)) (W x) := by
      simp only [F, bandIntegrand, dite_eq_left hxq, hφ, w, Set.projIcc_of_mem zero_le_one
        (show ratioT v₁ v₂ cStar x ∈ Set.Icc 0 1 from ⟨htx.2.2.2.1.le, htx.2.2.2.2.le⟩)]
      rfl
    rw [hf]
    refine ⟨mul_nonneg (mul_nonneg (hval x).1 (Real.rpow_nonneg (abs_nonneg _) _)) hd0, ?_⟩
    intro hxK
    rw [show η x = 1 from hη hxK, one_mul, le_inv_mul_iff₀ hν, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg (abs_nonneg _) _)
  dsimp only
  rw [(hPi N).action φ, mul_left_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      ((hPi N).integrableOn φ) (he.mono fun _ h => h.1),
    ← lintegral_const_mul' (ENNReal.ofReal ν⁻¹) _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  apply le_trans _ (lintegral_mono_set (show K ∩ D ⊆ D from Set.inter_subset_right))
  apply lintegral_mono_ae
  filter_upwards [ae_mono (Measure.restrict_mono_set volume (Set.inter_subset_right (s := K))) he,
    ae_mono (Measure.restrict_mono_set volume Set.inter_subset_left)
      (ae_restrict_mem hK.measurableSet)] with x hx hxk
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hx.2 hxk)

open Classical in
/-- `ratiop#step6`. The weighted energy and the
normalized gradient difference vanish on every interior compact set. -/
theorem step6
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {Pi : Set.Ici (1 : ℝ) → Measure (↥Q' × unitInterval)}
    (hPi : ∀ N : Set.Ici (1 : ℝ), IsBandMeasure Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂
        cStar hset A E hAE
      N N.2 (Pi N))
    (hcv :
    ∀ φ : C_c(↥Q' × unitInterval, ℝ),
      Tendsto (fun N : Set.Ici (1 : ℝ) => ∫ z, φ z ∂(Pi N)) atTop
        (𝓝 ((2 : ℝ) ^ (p - 1) *
          ((∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.pos) -
            ∫ x : Q, (if hx : (x : Fin n → ℝ) ∈ (Q' : Set (Fin n → ℝ)) then
                φ (⟨x, hx⟩, Set.projIcc 0 1 zero_le_one (1 / 2)) else 0) ∂m.neg)))) :
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q' : Set (Fin n → ℝ)) →
      Tendsto (fun N : Set.Ici (1 : ℝ) =>
          ENNReal.ofReal (1 / (N : ℝ)) *
            ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.2,
              ENNReal.ofReal (|2 * ratioT v₁ v₂ cStar x - 1| ^ p * len (H₁ x + H₂ x) ^ p))
        atTop (𝓝 0) ∧
      Tendsto (fun N : Set.Ici (1 : ℝ) =>
          ENNReal.ofReal (1 / (N : ℝ)) *
            ∫⁻ x in K ∩ ratioBand Q' v₁ v₂ cStar N N.2,
              ENNReal.ofReal (len (ratioXi H₁ x - ratioZeta H₂ x) ^ p))
        atTop (𝓝 0) := by
  intro K hK hq
  have hw := weighted hset hAE (m := m) hPi hcv hK hq
  refine ⟨hw, ?_⟩
  let Z := ratioZ v₁ v₂ cStar H₁ H₂
  let D := fun N : Set.Ici (1 : ℝ) => K ∩ ratioBand Q' v₁ v₂ cStar N N.2
  have hsmall := (lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol).2.2.2.2.2 K hK hq
  have hz : Tendsto (fun N : Set.Ici (1 : ℝ) => ENNReal.ofReal (1 / (N : ℝ)) *
      ∫⁻ x in D N, ENNReal.ofReal (len (Z x) ^ p)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall (fun _ => zero_le)
    intro N
    apply mul_le_mul_right
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
      (Real.rpow_nonneg (len_nonneg _) _)).trans (le_add_of_nonneg_right
        (Real.rpow_nonneg (len_nonneg _) _)))
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ (p - 1)))
    ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 ^ p)) hz
      (.inr ENNReal.ofReal_ne_top)).add hw) (.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero, add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro N
  obtain ⟨hu, hv⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hV := (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have h₁ := (hu.2.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have h₂ := (hv.2.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hT : AEMeasurable (ratioT v₁ v₂ cStar) (volume.restrict (Q' : Set (Fin n → ℝ))) :=
    hU.div (hU.add hV)
  have hZ : AEMeasurable Z (volume.restrict (D N)) :=
    (((aemeasurable_const.sub hT).smul h₁).sub (hT.smul h₂)).mono_measure
      (Measure.restrict_mono_set _ (Set.inter_subset_left.trans hq))
  have hm : AEMeasurable (fun x => ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (len (Z x) ^ p))
      (volume.restrict (D N)) :=
    aemeasurable_const.mul ((continuous_len.measurable.comp_aemeasurable hZ).pow_const
        p).ennreal_ofReal
  dsimp only
  rw [mul_left_comm (ENNReal.ofReal (2 ^ p)), ← mul_add, mul_left_comm (ENNReal.ofReal (2 ^ (p-1)))]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' (ENNReal.ofReal (2 ^ p)) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  apply (ENNReal.ofReal_le_ofReal (difference_bound hp (H₁ x) (H₂ x)
    (ratioT v₁ v₂ cStar x))).trans
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
    (mul_nonneg (by positivity) (Real.rpow_nonneg (len_nonneg _) _))
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (len_nonneg _) _)),
    ENNReal.ofReal_mul (by positivity)]
  exact le_rfl

end PLaplace.Paper.ratiop

end
