/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Ratio.Ratiop.Step1

/-! `ratiop#step2`. Flux replacement on the bands. -/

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

private theorem holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    {q : ℝ} (hq : p.HolderConjugate q) (c : ℝ≥0∞) :
    c * (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) ≤
      (c * ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ) ^ (1 / p) *
      (c * ∫⁻ x, ENNReal.ofReal (g x ^ q) ∂μ) ^ (1 / q) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (c • μ) hq
    (hf.ennreal_ofReal.smul_measure c) (hg.ennreal_ofReal.smul_measure c)
  simp only [Pi.mul_apply, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (hf0 _) hq.nonneg,
    ENNReal.ofReal_rpow_of_nonneg (hg0 _) hq.symm.nonneg] at h
  simpa only [ENNReal.ofReal_mul (hf0 _)] using h

private theorem abs_estimate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Z G e F : α → ℝ} (hz : AEMeasurable Z μ) (hg : AEMeasurable G μ)
    (he : AEMeasurable e μ) (hz0 : ∀ x, 0 ≤ Z x) (hg0 : ∀ x, 0 ≤ G x) (he0 : ∀ x, 0 ≤ e x)
    {q B : ℝ} (hq : p.HolderConjugate q) (hB : 0 ≤ B)
    (hF : ∀ᵐ x ∂μ, F x ≤ B * (Z x * G x ^ (p - 1)) + e x * G x) (c : ℝ≥0∞) :
    c * (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤
      ENNReal.ofReal B * ((c * ∫⁻ x, ENNReal.ofReal (Z x ^ p) ∂μ) ^ (1 / p) *
        (c * ∫⁻ x, ENNReal.ofReal (G x ^ p) ∂μ) ^ (1 / q)) +
      (c * ∫⁻ x, ENNReal.ofReal (e x ^ q) ∂μ) ^ (1 / q) *
        (c * ∫⁻ x, ENNReal.ofReal (G x ^ p) ∂μ) ^ (1 / p) := by
  have hx : (p - 1) * q = p := by
    rw [← hq.conjExponent_eq, Real.conjExponent]
    have := hq.lt
    field_simp
  have h1 := holder hz (hg.pow_const (p - 1)) hz0
    (fun x => Real.rpow_nonneg (hg0 x) _) hq c
  simp only [← Real.rpow_mul (hg0 _), hx] at h1
  have h2 := holder he hg he0 hg0 hq.symm c
  apply le_trans _ (add_le_add (mul_le_mul_right h1 (ENNReal.ofReal B)) h2)
  rw [mul_left_comm, ← mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (g := fun x => ENNReal.ofReal (e x * G x)) (he.mul hg).ennreal_ofReal]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [hF] with x h
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_add (mul_nonneg hB (mul_nonneg (hz0 x) (Real.rpow_nonneg (hg0 x) _)))
      (mul_nonneg (he0 x) (hg0 x)), ENNReal.ofReal_mul hB]

private theorem vanish {α : Type*} {l : Filter α} {Z G E F : α → ℝ≥0∞}
    {q B C : ℝ} (hp0 : 0 < p) (hq : 0 < q)
    (hz : Tendsto Z l (𝓝 0)) (he : Tendsto E l (𝓝 0))
    (hg : ∀ x, G x ≤ ENNReal.ofReal C)
    (h : ∀ x, F x ≤ ENNReal.ofReal B * (Z x ^ (1 / p) * G x ^ (1 / q)) +
      E x ^ (1 / q) * G x ^ (1 / p)) : Tendsto F l (𝓝 0) := by
  have hp' : 0 < 1 / p := by positivity
  have hq' : 0 < 1 / q := by positivity
  have h1 := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hz
  have h2 := (ENNReal.continuous_rpow_const (y := 1 / q)).continuousAt.tendsto.comp he
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos hp', ENNReal.zero_rpow_of_pos hq'] at h1 h2
  have h3 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C ^ (1 / q)) h1
    (.inr (ENNReal.rpow_ne_top_of_nonneg hq'.le ENNReal.ofReal_ne_top))
  have h4 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C ^ (1 / p)) h2
    (.inr (ENNReal.rpow_ne_top_of_nonneg hp'.le ENNReal.ofReal_ne_top))
  have h5 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B)
    h3 (.inr ENNReal.ofReal_ne_top)).add h4
  simp only [zero_mul, mul_zero, add_zero] at h5
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
  intro x
  exact (h x).trans (add_le_add (mul_le_mul_right
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hg x) hq'.le) _) _)
    (mul_le_mul_right (ENNReal.rpow_le_rpow (hg x) hp'.le) _))

private theorem signed {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {D : Set.Ici (1 : ℝ) → Set α} {K : Set α} (hk : MeasurableSet K)
    {F f : α → ℝ} (hf : ∀ x, |f x| ≤ F x)
    (hF : Tendsto (fun N : Set.Ici (1 : ℝ) => ENNReal.ofReal (1 / (N : ℝ)) *
      ∫⁻ x in K ∩ D N, ENNReal.ofReal (F x) ∂μ) atTop (𝓝 0))
    {M : ℝ} (hM : 0 ≤ M) {θ : Set.Ici (1 : ℝ) → α → ℝ}
    (hm : ∀ N, AEStronglyMeasurable (fun x => θ N x * f x) (μ.restrict (D N)))
    (ht : ∀ N, ∀ᵐ x ∂μ.restrict (D N), |θ N x| ≤ K.indicator (fun _ => M) x) :
    (∀ᶠ N in atTop, IntegrableOn (fun x => θ N x * f x) (D N) μ) ∧
    Tendsto (fun N : Set.Ici (1 : ℝ) => 1 / (N : ℝ) *
      ∫ x in D N, θ N x * f x ∂μ) atTop (𝓝 0) := by
  have hb (N : Set.Ici (1 : ℝ)) :
      (∫⁻ x in D N, ‖θ N x * f x‖ₑ ∂μ) ≤
        ENNReal.ofReal M * ∫⁻ x in K ∩ D N, ENNReal.ofReal (F x) ∂μ := by
    rw [← Measure.restrict_restrict hk, ← lintegral_indicator hk,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ht N] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_mul]
    by_cases h : x ∈ K
    · rw [Set.indicator_of_mem h] at hx ⊢
      rw [← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hx (hf x) (abs_nonneg _) hM)
    · rw [Set.indicator_of_notMem h] at hx ⊢
      simp [abs_nonpos_iff.mp hx]
  have hl := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hF (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hl
  constructor
  · filter_upwards [hl.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with N hN
    refine ⟨hm N, hasFiniteIntegral_iff_eNorm.mpr ((hb N).trans_lt ?_)⟩
    rw [mul_left_comm] at hN
    rcases ENNReal.mul_lt_top_iff.mp hN with h | h | h
    · exact h.2
    · exact ((ENNReal.ofReal_pos.mpr (one_div_pos.mpr (zero_lt_one.trans_le N.property))).ne'
          h).elim
    · rw [h]; exact ENNReal.zero_lt_top
  · apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
    intro N
    dsimp only
    rw [eNorm_mul, Real.eNorm_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans_le N.property).le),
      mul_left_comm (ENNReal.ofReal M)]
    exact mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans (hb N)) _

private theorem pointwise (hp : 2 < p) {ν Λ : ℝ} (hν : 0 < ν) (hνΛ : ν < Λ)
    {x : Fin n → ℝ}
    (ha : ∀ (z z₁ z₂ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      ν * len (z₁ - z₂) ^ p ≤ dot (A x z₁ - A x z₂) (z₁ - z₂) ∧
      A x (t • z) = t ^ (p - 1) • A x z ∧
      len (A x z₁ - A x z₂) ≤ Λ * (len z₁ + len z₂) ^ (p - 2) * len (z₁ - z₂))
    (hdec : ∀ z, b x z = A x z + E x z)
    (H W Z : Fin n → ℝ) (a G : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hw : len W ≤ G)
    (hh : len H ≤ G) (hz : len (H - a • W) = len Z) :
    len (b x H - a ^ (p - 1) • A x W) * len W ≤
      (2 ^ (p - 2) * Λ) * (len Z * G ^ (p - 1)) + len (E x H) * G := by
  have hΛ := hν.trans hνΛ
  have hg := (len_nonneg W).trans hw
  obtain ⟨_, he, hl⟩ := ha W H (a • W) a ha0
  have ht : len H + len (a • W) ≤ 2 * G := by
    rw [len_smul_of_nonneg ha0, two_mul]
    exact add_le_add hh ((mul_le_of_le_one_left (len_nonneg _) ha1).trans hw)
  rw [hdec, ← he, add_sub_right_comm]
  apply (mul_le_mul (len_add_le _ _) hw (len_nonneg _)
    (add_nonneg (len_nonneg _) (len_nonneg _))).trans
  rw [add_mul]
  apply add_le_add_left
  rw [hz] at hl
  have hb := Real.rpow_le_rpow (add_nonneg (len_nonneg _) (len_nonneg _)) ht
    (by linarith : 0 ≤ p - 2)
  apply (mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hΛ.le) (len_nonneg _))) hg).trans
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hg,
    show G ^ (p - 1) = G ^ (p - 2) * G by
      rw [← Real.rpow_add_one' hg (by linarith : p - 2 + 1 ≠ 0)]
      ring_nf]
  exact le_of_eq (by ring)

/-- `ratiop#step2`. The two choices of `(H,a)` give
the two absolute Hölder estimates and the signed replacements. The envelope
is allowed a fixed multiplier, including the unit multiplier of (eq:replace). -/
theorem step2
    (hset : IsRatioSetting Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar)
    (hAE : IsRecessionDecomposition Q p hp hpn b A E)
    (hm : IsLocalFluxLimitMeasure Q mSeq m)
    (hpol : letI : Fact (1 ≤ p) := ⟨by linarith⟩
      ∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
        m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0)
    {ν Λ : ℝ} {hν : 0 < ν} {hνΛ : ν < Λ}
    (hA : SatisfiesHomogeneity Q p hp hpn ν Λ hν hνΛ A)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKQ : K ⊆ (Q' : Set (Fin n → ℝ)))
    (H : (Fin n → ℝ) → (Fin n → ℝ)) (a : (Fin n → ℝ) → ℝ)
    (hpair : (H = H₁ ∧ a = ratioT v₁ v₂ cStar) ∨
      (H = H₂ ∧ a = fun x => 1 - ratioT v₁ v₂ cStar x)) :
    let q := conjExponent n p hp hpn
    let W := fun x => H₁ x + H₂ x
    let F := fun x => b x (H x) - a x ^ (p - 1) • A x (W x)
    let D := fun N : Set.Ici (1 : ℝ) => ratioBand Q' v₁ v₂ cStar N N.property
    let avg := fun (f : (Fin n → ℝ) → ℝ) (N : Set.Ici (1 : ℝ)) =>
      ENNReal.ofReal (1 / (N : ℝ)) * ∫⁻ x in K ∩ D N, ENNReal.ofReal (f x)
    let err := avg (fun x => len (F x) * len (W x))
    let g := avg (fun x => ratioGradSum H₁ H₂ x ^ p)
    let z := avg (fun x => len (ratioZ v₁ v₂ cStar H₁ H₂ x) ^ p)
    let e := avg (fun x => len (E x (H x)) ^ q)
    (∀ N, err N ≤ ENNReal.ofReal (2 ^ (p - 2) * Λ) *
        (z N ^ (1 / p) * g N ^ (1 / q)) + e N ^ (1 / q) * g N ^ (1 / p)) ∧
    Tendsto err atTop (𝓝 0) ∧
    ∀ (M : ℝ), 0 ≤ M → ∀ θ : Set.Ici (1 : ℝ) → (Fin n → ℝ) → ℝ,
      (∀ N, AEMeasurable (θ N) (volume.restrict (Q' : Set (Fin n → ℝ)))) →
      (∀ N, ∀ᵐ x ∂volume.restrict (Q' : Set (Fin n → ℝ)),
        |θ N x| ≤ K.indicator (fun _ => M) x) →
      (∀ᶠ N in atTop, IntegrableOn (fun x => θ N x * dot (F x) (W x)) (D N)) ∧
      Tendsto (fun N : Set.Ici (1 : ℝ) => 1 / (N : ℝ) *
        ∫ x in D N, θ N x * dot (F x) (W x)) atTop (𝓝 0) := by
  intro q W F D avg err g z e
  have hp0 : 0 < p := by linarith
  have hΛ := hν.trans hνΛ
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let μ := volume.restrict (Q' : Set (Fin n → ℝ))
  have hl : μ ≤ volume.restrict (Q : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (subset_closure.trans hset.closure_subset) le_rfl
  have hd (N) : volume.restrict (D N) ≤ μ :=
    Measure.restrict_mono (show D N ⊆ (Q' : Set (Fin n → ℝ)) from fun _ h => h.1) le_rfl
  have hkd (N) : volume.restrict (K ∩ D N) ≤ μ :=
    (Measure.restrict_mono Set.inter_subset_right le_rfl).trans (hd N)
  obtain ⟨hu, hv⟩ := hset.gradients (p-1) (by linarith) (sStar_spec n p hp hpn).1
  have hU := (hu.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hV := (hv.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have h₁ : AEMeasurable H₁ μ :=
    (hu.2.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have h₂ : AEMeasurable H₂ μ :=
    (hv.2.1 Q' hset.compact_closure hset.closure_subset).aemeasurable
  have hW : AEMeasurable W μ := h₁.add h₂
  have ht : AEMeasurable (ratioT v₁ v₂ cStar) μ := hU.div (hU.add hV)
  have hh : AEMeasurable H μ ∧ AEMeasurable a μ := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₁, ht⟩
    · exact ⟨h₂, aemeasurable_const.sub ht⟩
  have hZ : AEMeasurable (ratioZ v₁ v₂ cStar H₁ H₂) μ :=
    ((aemeasurable_const.sub ht).smul h₁).sub (ht.smul h₂)
  have hG : AEMeasurable (ratioGradSum H₁ H₂) μ :=
    (continuous_len.measurable.comp_aemeasurable h₁).add
      (continuous_len.measurable.comp_aemeasurable h₂)
  have hfield {B : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hc : IsCaratheodory Q B)
      {Y : (Fin n → ℝ) → (Fin n → ℝ)} (hy : AEMeasurable Y μ) :
      AEMeasurable (fun x => B x (Y x)) μ :=
    (aestronglyMeasurable_comp_of_caratheodory (fun z => (hc.1 z).mono_measure hl)
      (ae_mono hl hc.2) hy.aestronglyMeasurable).aemeasurable
  have hsmall := (lem_integr Q p hp hpn b A E I hI mSeq vSeq v₁ v₂ H₁ H₂ Q' u₁ u₂ cStar
    hset hAE m hm hpol).2.2.2.2.2 K hK hKQ
  obtain ⟨_, _, _, _, hb, _, hdec, hcA, hcE, _⟩ := hAE
  have hbound (N) : err N ≤ ENNReal.ofReal (2 ^ (p - 2) * Λ) *
      (z N ^ (1 / p) * g N ^ (1 / q)) + e N ^ (1 / q) * g N ^ (1 / p) := by
    refine abs_estimate ((continuous_len.measurable.comp_aemeasurable hZ).mono_measure (hkd N))
      (hG.mono_measure (hkd N))
      ((continuous_len.measurable.comp_aemeasurable (hfield hcE hh.1)).mono_measure (hkd N))
      (fun _ => len_nonneg _) (fun _ => add_nonneg (len_nonneg _) (len_nonneg _))
      (fun _ => len_nonneg _) hq (by positivity) ?_ _
    apply ae_mono (hkd N)
    filter_upwards [ae_mono hl hA, ae_mono hl (ae_restrict_mem Q.isOpen.measurableSet),
      hset.ae_bounds] with x hx hxq htx
    obtain ⟨_, _, _, ht0, ht1⟩ := htx
    have haux : 0 ≤ a x ∧ a x ≤ 1 ∧ len (H x) ≤ ratioGradSum H₁ H₂ x ∧
        len (H x - a x • W x) = len (ratioZ v₁ v₂ cStar H₁ H₂ x) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨ht0.le, ht1.le, le_add_of_nonneg_right (len_nonneg _), ?_⟩
        simp only [W, ratioZ, ratioXi, ratioZeta, sub_smul, one_smul, smul_add, sub_add_eq_sub_sub]
      · refine ⟨sub_nonneg.mpr ht1.le, sub_le_self _ ht0.le,
          le_add_of_nonneg_left (len_nonneg _), ?_⟩
        rw [← len_neg (ratioZ _ _ _ _ _ _)]
        congr 1
        simp only [W, ratioZ, ratioXi, ratioZeta, sub_smul, one_smul, smul_add]
        abel
    exact pointwise hp hν hνΛ hx (hdec x hxq) (H x) (W x) _ (a x) _
      haux.1 haux.2.1 (len_add_le _ _) haux.2.2.1 haux.2.2.2
  obtain ⟨C, hC⟩ := lem_setup.band_energy Q p hp hpn b I hI mSeq vSeq v₁ v₂ H₁ H₂
    Q' u₁ u₂ cStar hset K hK hKQ
  have hg (N) : g N ≤ ENNReal.ofReal C := by
    have hn : 0 < (N : ℝ) := zero_lt_one.trans_le N.property
    have hlk : K ∩ D N ⊆ K ∩ {x | ratioS v₁ v₂ cStar x < 2 * N} :=
      fun _ h => ⟨h.1, h.2.2.2⟩
    apply (mul_le_mul_right ((lintegral_mono_set hlk).trans (hC N N.property))
      (ENNReal.ofReal (1 / (N : ℝ)))).trans
    rw [← ENNReal.ofReal_mul (by positivity), show 1 / (N : ℝ) * (C * N) = C by field_simp]
  have hz : Tendsto z atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall (fun _ => zero_le)
    intro N
    apply mul_le_mul_right
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
      (Real.rpow_nonneg (len_nonneg _) _)).trans (le_add_of_nonneg_right
        (Real.rpow_nonneg (len_nonneg _) _)))
  have he : Tendsto e atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall (fun _ => zero_le)
    intro N
    apply mul_le_mul_right
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (le_add_of_nonneg_left (Real.rpow_nonneg (len_nonneg _) _)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (len_nonneg _) _))
    · exact le_add_of_nonneg_left (add_nonneg (Real.rpow_nonneg (len_nonneg _) _)
        (Real.rpow_nonneg (len_nonneg _) _))
  have herr := vanish hp0 hq.symm.pos hz he hg hbound
  refine ⟨hbound, herr, ?_⟩
  intro M hM θ hmθ htθ
  have hf : AEMeasurable F μ :=
    (hfield hb.1 hh.1).sub ((hh.2.pow_const _).smul (hfield hcA hW))
  exact signed hK.measurableSet (fun x => abs_dot_le (F x) (W x)) herr hM
    (θ := θ) (fun N => ((hmθ N).mul
      (continuous_dot.measurable.comp_aemeasurable (hf.prodMk
          hW))).aestronglyMeasurable.mono_measure
        (hd N)) (fun N => ae_mono (hd N) (htθ N))

end PLaplace.Paper.ratiop

end
