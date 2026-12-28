/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RdD

/-! # The comparison map V

Punctured disks of a chart, matching their lifts, and the squeeze in package B12.

* `ed_fin`, `ed_inf`: the punctured disk of a chart at a finite puncture and at `∞`; `lc_fin`,
  `lc_inf`: a quasiconformal map in these coordinates;
* `stay`: a path over the punctured disk stays in one lifted disk; `Mt.of`: one point decides that
  lifted disks are matched; `hom_end`: homotopic paths into a puncture end in the same lifted
  disk;
* `ends_eq`: homotopic paths have lifts with the same ends; `squeeze`: the same if the homotopy
  runs in the punctured plane and the paths in the region between the holes. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd

variable {B B' X X' : Set ℂ} {p p' : ℂ → ℂ} {r : ℝ}

/-! ## 1. The two kinds of punctured disks -/

/-- The punctured disk of radius `r` in the internal coordinate. -/
def Dn (χ : ℂ ≃ₜ ℂ) (r : ℝ) : Set ℂ := {z | χ z ≠ 0 ∧ ‖χ z‖ < r}
/-- The exterior in the coordinate of the distinguished outer disk. -/
def Di (χ : ℂ ≃ₜ ℂ) (r : ℝ) : Set ℂ := {z | 1 / r < ‖χ z‖}

theorem ed_fin {χ : ℂ ≃ₜ ℂ} (hχ : Qc χ) (hD : Dn χ r ⊆ X) (hX : ∀ z ∈ X, χ z ≠ 0) :
    Ed X r (Dn χ r) χ χ.symm
    where
  op :=
    (isOpen_ne_fun χ.continuous continuous_const).inter
      (isOpen_lt χ.continuous.norm continuous_const)
  sub := hD
  co_c := χ.continuous.continuousOn
  co_ne _ hz := hz.1
  co_lt _ hz := hz.2
  e_c := χ.symm.continuous.continuousOn
  e_m w h0
    hw := by simp only [Dn, mem_ofPred_eq, Homeomorph.apply_symm_apply]; exact ⟨h0, hw⟩
  co_e w _ _ := χ.apply_symm_apply w
  e_co z _ := χ.symm_apply_apply z
  cl r₁
    h :=
    ⟨{z | ‖χ z‖ ≤ r₁}, isClosed_le χ.continuous.norm continuous_const, fun z hz =>
      ⟨fun h1 => ⟨⟨hX z hz, lt_of_le_of_lt h1 h⟩, h1⟩, fun h1 => h1.2⟩⟩
  loc S hS h0 r₁ h
    hS1 :=
    ⟨(χ.trans S).trans χ.symm, (hχ.trans hS).trans hχ.symm, fun z _ => rfl, fun z hz =>
      by
      simp only [Homeomorph.trans_apply]
      by_cases h1 : χ z = 0
      · rw [h1, h0, ← h1, Homeomorph.symm_apply_apply]
      · rw [hS1 _ (h.le.trans (not_lt.1 fun h2 => hz ⟨h1, h2⟩)),
          Homeomorph.symm_apply_apply]⟩

theorem ed_inf {χ : ℂ ≃ₜ ℂ} (hχ : Qc χ) (hr : 0 < r) (hD : Di χ r ⊆ X) :
    Ed X r (Di χ r) (fun z => (χ z)⁻¹) (fun w => χ.symm w⁻¹)
    where
  op := isOpen_lt continuous_const χ.continuous.norm
  sub := hD
  co_c :=
    χ.continuous.continuousOn.inv₀ fun z hz h0 =>
      by
      have h1 : 1 / r < ‖χ z‖ := hz
      rw [h0, norm_zero] at h1; exact absurd h1 (not_lt.2 (by positivity))
  co_ne z
    hz :=
    inv_ne_zero fun h0 => by
      have h1 : 1 / r < ‖χ z‖ := hz
      rw [h0, norm_zero] at h1; exact absurd h1 (not_lt.2 (by positivity))
  co_lt z hz := by rw [norm_inv]; exact inv_lt_of_inv_lt₀ hr (by rw [← one_div]; exact hz)
  e_c := χ.symm.continuous.comp_continuousOn (continuousOn_id.inv₀ fun w hw => hw.1)
  e_m w h0
    hw :=
    by
    simp only [Di, mem_ofPred_eq, Homeomorph.apply_symm_apply, norm_inv, one_div]
    exact inv_strictAnti₀ (norm_pos_iff.2 h0) hw
  co_e w _ _ := by rw [Homeomorph.apply_symm_apply, inv_inv]
  e_co z _ := by rw [inv_inv, Homeomorph.symm_apply_apply]
  cl r₁
    h :=
    ⟨{z | 1 ≤ r₁ * ‖χ z‖},
      isClosed_le continuous_const (continuous_const.mul χ.continuous.norm), fun z _ =>
      by
      have h0 := norm_nonneg (χ z)
      constructor
      · intro h1
        have h1 : 1 ≤ r₁ * ‖χ z‖ := h1
        have h2 : 0 < ‖χ z‖ :=
          lt_of_le_of_ne h0 fun h3 => by rw [← h3, mul_zero] at h1; linarith
        refine ⟨?_, ?_⟩
        · change 1 / r < ‖χ z‖
          rw [div_lt_iff₀ hr]; nlinarith
        · rw [norm_inv, inv_le_iff_one_le_mul₀ h2]; exact h1
      · rintro ⟨h1, h2⟩
        have h3 : 0 < ‖χ z‖ := (one_div_pos.2 hr).trans h1
        rw [norm_inv, inv_le_iff_one_le_mul₀ h3] at h2; exact h2⟩
  loc S hS h0 r₁ h
    hS1 :=
    ⟨(χ.trans (Iv S h0)).trans χ.symm, (hχ.trans (iv_geo h0 hS)).trans hχ.symm, fun z _ =>
      rfl, fun z hz => by
      simp only [Homeomorph.trans_apply, iv_apply]
      have hz : ‖χ z‖ ≤ 1 / r := not_lt.1 hz
      by_cases h1 : χ z = 0
      · rw [h1, inv_zero, h0, inv_zero, ← h1, Homeomorph.symm_apply_apply]
      · rw [hS1, inv_inv, Homeomorph.symm_apply_apply]
        rw [norm_inv]
        refine h.le.trans ((le_inv_comm₀ hr (norm_pos_iff.2 h1)).2 (by rwa [← one_div]))⟩

/-- a map in the coordinates of two punctured disks -/
def Lc (r : ℝ) (e e' F : ℂ → ℂ) : Prop :=
  ∃ Δ : ℂ ≃ₜ ℂ,
    Qc Δ ∧ Δ 0 = 0 ∧ ∃ δ > 0, δ ≤ r ∧ ∀ w, w ≠ 0 → ‖w‖ < δ → ‖Δ w‖ < r ∧ F (e w) = e' (Δ w)

theorem lc_fin {χ χ' F : ℂ ≃ₜ ℂ} (hχ : Qc χ) (hχ' : Qc χ') (hF : Qc F) (hr : 0 < r)
    {a a' : ℂ} (h0 : χ a = 0) (h0' : χ' a' = 0) (hFa : F a = a') :
    Lc r χ.symm χ'.symm F :=
  by
  have e0 : ((χ.symm.trans F).trans χ') 0 = 0 := by
    simp only [Homeomorph.trans_apply];
    rw [← h0, Homeomorph.symm_apply_apply, hFa, h0', h0]
  obtain ⟨δ, hδ, h1⟩ :=
    Metric.continuousAt_iff.1
      (((χ.symm.trans F).trans χ').continuous.continuousAt (x := 0)) r hr
  rw [e0] at h1
  simp only [dist_zero_right] at h1
  exact
    ⟨_, (hχ.symm.trans hF).trans hχ', e0, min δ r, lt_min hδ hr, min_le_right _ _,
      fun w _ hw => ⟨h1 (hw.trans_le (min_le_left _ _)), by simp⟩⟩

theorem lc_inf {χ χ' F : ℂ ≃ₜ ℂ} (hχ : Qc χ) (hχ' : Qc χ') (hF : Qc F) (hr : 0 < r) :
    Lc r (fun w => χ.symm w⁻¹) (fun w => χ'.symm w⁻¹) F :=
  by
  set Φ := (χ.symm.trans F).trans χ' with hΦ
  have hΦq : Qc Φ := (hχ.symm.trans hF).trans hχ'
  have hb := norm_nonneg (Φ 0)
  obtain ⟨N, b, n1, -, n2, n3⟩ :=
    Dh.shift (ρ₂ := ‖Φ 0‖) (ρ₃ := 2 * ‖Φ 0‖ + 1) (τ := -Φ 0) (by linarith)
      (by rw [norm_neg]; linarith)
  have hN : Qc N := ⟨_, Str.geometric n1⟩
  have e0 : (Φ.trans N) 0 = 0 := by
    rw [Homeomorph.trans_apply, n2 _ le_rfl, add_neg_cancel]
      -- `Φ` is large at `∞`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z, R < ‖z‖ → max (2 * ‖Φ 0‖ + 1) (1 / r + 1) ≤ ‖Φ z‖ :=
    by
    have h1 :=
      (tendsto_norm_cocompact_atTop.comp
            Φ.isClosedEmbedding.tendsto_cocompact).eventually_ge_atTop
        (max (2 * ‖Φ 0‖ + 1) (1 / r + 1))
    obtain ⟨C, hC, h2⟩ := mem_cocompact.1 h1
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    exact ⟨R, fun z hz => h2 fun h3 => absurd (hR z h3) (not_le.2 hz)⟩
  have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine
    ⟨Iv _ e0, iv_geo e0 (hΦq.trans hN), iv_zero, min (max R 1)⁻¹ r,
      lt_min (inv_pos.2 hR0) hr, min_le_right _ _, fun w h0 hw => ?_⟩
  have h1 :=
    hR w⁻¹ ((le_max_left R 1).trans_lt (by
          rw [norm_inv]
          exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 h0) (hw.trans_le (min_le_left _ _))))
  have h2 : (Φ.trans N) w⁻¹ = Φ w⁻¹ := n3 _ ((le_max_left _ _).trans h1)
  have h3 := (le_max_right _ _).trans h1
  have h4 : 0 < 1 / r := by positivity
  rw [iv_apply, h2]
  refine ⟨?_, by simp [hΦ]⟩
  rw [norm_inv]; exact inv_lt_of_inv_lt₀ hr (by rw [← one_div]; linarith)

/-! ## 2. Matching -/

lemma Lh_convex {δ : ℝ} (hδ : 0 < δ) : Convex ℝ (Lh δ) :=
  by
  have : Lh δ = Complex.reLm ⁻¹' Iio (Real.log δ) := by ext ζ; simp [Lh, norm_exp,
      Real.lt_log_iff_exp_lt hδ]
  rw [this]; exact (convex_Iio _).linear_preimage _

lemma exists_lf {D : Set ℂ} {co e : ℂ → ℂ} (h : Cv B X p) (hX : IsOpen X) (hr : 0 < r)
    (P : Ed X r D co e) {ζ₀ b : ℂ} (hζ : ζ₀ ∈ Lh r) (hb : b ∈ B) (he : p b = e (exp ζ₀)) :
    ∃ E, Lf B p r e E ∧ E ζ₀ = b :=
  by
  obtain ⟨E, h1, h2, h3, h4⟩ :=
    h.lift_on hX (Lh_convex hr) (g := fun ζ => e (exp ζ))
      (P.e_c.comp continuous_exp.continuousOn fun ζ hζ => ⟨ez_ne, hζ⟩)
      (fun ζ hζ => P.sub (P.e_m _ ez_ne hζ)) hζ hb he
  exact ⟨E, ⟨h1, h2, h3⟩, h4⟩

/-- a path over the punctured disk stays in one lifted disk -/
lemma stay {D : Set ℂ} {co e E : ℂ → ℂ} (h : Cv B X p) (P : Ed X r D co e)
    (hE : Lf B p r e E) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ B ∧ p (c t) ∈ D) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h0 : ∃ ξ ∈ Lh r, c t₀ = E ξ) : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ξ ∈ Lh r, c t = E ξ :=
  by
  obtain ⟨ξ, h1, h2⟩ := h0
  obtain ⟨s, s1, s2, s3⟩ :=
    log_path (γ := fun t => co (p (c t)))
      (P.co_c.comp (h.diff.continuousOn.comp hc fun t ht => (hm t ht).1) fun t ht =>
        (hm t ht).2)
      (fun t ht => P.co_ne _ (hm t ht).2) ht₀ (ζ := ξ)
      (by rw [h2, hE.eq ξ h1, P.co_e _ ez_ne h1])
  have s4 : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Lh r := fun t ht => by
    change ‖exp (s t)‖ < r
    rw [s3 t ht]; exact P.co_lt _ (hm t ht).2
  intro t ht
  exact
    ⟨s t, s4 t ht,
      h.uniq isPreconnected_Icc hc (hE.cont.comp s1 s4) (fun t ht => (hm t ht).1)
        (fun t ht => by
          rw [Function.comp_apply, hE.eq _ (s4 t ht), s3 t ht, P.e_co _ (hm t ht).2])
        ht₀ (by rw [Function.comp_apply, h2, s2]) t ht⟩

/-- along a segment in the half-plane -/
lemma stay_seg {D' : Set ℂ} {co' e e' E E' F T : ℂ → ℂ} (h' : Cv B' X' p')
    (P' : Ed X' r D' co' e') (hE : Lf B p r e E) (hE' : Lf B' p' r e' E')
    (hT : Lft B B' p p' F T) {ζ₀ ζ : ℂ}
    (hs : ∀ x ∈ segment ℝ ζ₀ ζ, x ∈ Lh r ∧ F (e (exp x)) ∈ D')
    (h0 : ∃ ξ ∈ Lh r, T (E ζ₀) = E' ξ) : ∃ ξ ∈ Lh r, T (E ζ) = E' ξ :=
  by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap ζ₀ ζ t ∈ segment ℝ ζ₀ ζ := fun t ht => by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ ht
  have h2 :=
    stay h' P' hE' (c := fun t => T (E (AffineMap.lineMap ζ₀ ζ t)))
      (hT.cont.comp
        (hE.cont.comp (AffineMap.lineMap_continuous).continuousOn fun t ht =>
          (hs _ (h1 t ht)).1)
        fun t ht => hE.maps _ (hs _ (h1 t ht)).1)
      (fun t ht =>
        ⟨hT.maps (hE.maps _ (hs _ (h1 t ht)).1), by
          rw [hT.eq _ (hE.maps _ (hs _ (h1 t ht)).1), hE.eq _ (hs _ (h1 t ht)).1];
          exact (hs _ (h1 t ht)).2⟩)
      (t₀ := 0) ⟨le_rfl, zero_le_one⟩ (by simpa using h0) 1 ⟨zero_le_one, le_rfl⟩
  simpa using h2

theorem Mt.of {D' : Set ℂ} {co' e e' E E' F T : ℂ → ℂ} (h' : Cv B' X' p')
    (P' : Ed X' r D' co' e') (hE : Lf B p r e E) (hE' : Lf B' p' r e' E')
    (hT : Lft B B' p p' F T) (hL : Lc r e e' F)
    (h0 : ∀ δ > 0, ∃ ζ₀ ∈ Lh δ, ∃ ξ ∈ Lh r, T (E ζ₀) = E' ξ) : Mt r e e' E E' F T :=
  by
  obtain ⟨Δ, d1, d2, δ, d3, d4, d5⟩ := hL
  obtain ⟨ζ₀, h1, h2⟩ := h0 δ d3
  refine
    ⟨Δ, d1, d2, δ, d3, d4, d5, fun ζ hζ => stay_seg h' P' hE hE' hT (fun x hx => ?_) h2⟩
  have hx' : x ∈ Lh δ := (Lh_convex d3).segment_subset h1 hζ hx
  obtain ⟨d6, d7⟩ := d5 _ ez_ne hx'
  exact ⟨lt_of_lt_of_le hx' d4, by
    rw [d7]
    exact P'.e_m _ (fun h3 => ez_ne (Δ.injective (h3.trans d2.symm))) d6⟩

/-- **homotopic paths into a puncture end in the same lifted disk** -/
theorem hom_end {D : Set ℂ} {co e E : ℂ → ℂ} (h : Cv B X p) (hX : IsOpen X)
    (P : Ed X r D co e) (hE : Lf B p r e E) {W : Set ℂ} (hW : IsOpen W) (hWD : W ∩ X ⊆ D)
    {k : ℝ × ℝ → ℂ} (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1))
    (k0 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = k (0, 0)) (k1 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 1) ∈ W)
    (kX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, k (s, t) ∈ X) {c c' : ℝ → ℂ}
    (hc : ContinuousOn c (Ico 0 1)) (hc' : ContinuousOn c' (Ico 0 1))
    (mc : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ B ∧ p (c t) = k (0, t))
    (mc' : ∀ t ∈ Ico (0 : ℝ) 1, c' t ∈ B ∧ p (c' t) = k (1, t)) (h0 : c 0 = c' 0) :
    ∃ t₀ < (1 : ℝ),
      ∀ t ∈ Ico (0 : ℝ) 1, t₀ < t → (∃ ξ ∈ Lh r, c' t = E ξ) → ∃ ξ ∈ Lh r, c t = E ξ :=
  by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have j0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 :=
    ⟨le_rfl, zero_lt_one⟩
      -- near the end the homotopy is in `W`
  obtain ⟨t₀, ht₀, hk2⟩ :
    ∃ t₀ < (1 : ℝ), ∀ t ∈ Ico (0 : ℝ) 1, t₀ < t → ∀ s ∈ Icc (0 : ℝ) 1, k (s, t) ∈ W :=
    by
    have h1 :
      ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ᶠ q : ℝ × ℝ in 𝓝 1 ×ˢ 𝓝 s,
          q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Icc (0 : ℝ) 1 → k (q.2, q.1) ∈ W :=
      fun s hs =>
      by
      have h2 := (hk (s, 1) ⟨hs, i1⟩).eventually_mem (hW.mem_nhds (k1 s hs))
      rw [eventually_nhdsWithin_iff, nhds_prod_eq] at h2
      have h3 := h2.filter_mono (le_of_eq rfl)
      have h4 :=
        (tendsto_snd.prodMk tendsto_fst :
              Tendsto (fun q : ℝ × ℝ => (q.2, q.1)) (𝓝 1 ×ˢ 𝓝 s) (𝓝 s ×ˢ 𝓝 1)).eventually
          h3
      filter_upwards [h4] with q hq a1 a2 using hq ⟨a2, a1⟩
    have h5 :=
      isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (1 : ℝ)) (P := fun t s =>
        t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → k (s, t) ∈ W) fun s hs => by
        rw [nhds_prod_eq]; exact h1 s hs
    obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨1 - ε, by linarith, fun t ht h7 s hs => h6 (y := t) ?_ s hs ⟨ht.1, ht.2.le⟩ hs⟩
    rw [Real.dist_eq, abs_lt];
    constructor <;>
      linarith [ht.2]
        -- the lift of the homotopy
  have hK : Convex ℝ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1} :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ico (0 : ℝ) 1).linear_preimage Complex.imLm)
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    h.lift_on hX hK (g := fun z => k (z.re, z.im))
      (hk.comp (by fun_prop) fun z hz => ⟨hz.1, hz.2.1, hz.2.2.le⟩)
      (fun z hz => kX _ hz.1 _ hz.2) (y₀ := 0) (a := c 0) (by simp) (mc 0 j0).1
      (by simpa using (mc 0 j0).2)
  have mk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have mm :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ico (0 : ℝ) 1,
        (⟨s, t⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1} :=
    fun s hs t ht => ⟨hs, ht⟩
  have b0 : ∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 0⟩ = c 0 :=
    h.uniq isPreconnected_Icc
      (g1.comp (f := fun s : ℝ => (⟨s, 0⟩ : ℂ))
        (mk.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ)))).continuousOn
        fun s hs => mm s hs 0 j0)
      continuousOn_const (fun s hs => g2 (mm s hs 0 j0))
      (fun s hs => by rw [g3 _ (mm s hs 0 j0), (mc 0 j0).2]; exact k0 s hs) i0 g4
  have b1 : ∀ t ∈ Ico (0 : ℝ) 1, G ⟨0, t⟩ = c t :=
    h.uniq isPreconnected_Ico
      (g1.comp (f := fun t : ℝ => (⟨0, t⟩ : ℂ))
        (mk.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).continuousOn
        fun t ht => mm 0 i0 t ht)
      hc (fun t ht => g2 (mm 0 i0 t ht))
      (fun t ht => by rw [g3 _ (mm 0 i0 t ht), (mc t ht).2]) j0 g4
  have b2 : ∀ t ∈ Ico (0 : ℝ) 1, G ⟨1, t⟩ = c' t :=
    h.uniq isPreconnected_Ico
      (g1.comp (f := fun t : ℝ => (⟨1, t⟩ : ℂ))
        (mk.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t))).continuousOn
        fun t ht => mm 1 i1 t ht)
      hc' (fun t ht => g2 (mm 1 i1 t ht))
      (fun t ht => by rw [g3 _ (mm 1 i1 t ht), (mc' t ht).2]) j0 (by rw [b0 1 i1, h0])
  refine ⟨t₀, ht₀, fun t ht h1 h2 => ?_⟩
  have :=
    stay h P hE (c := fun s => G ⟨s, t⟩)
      (g1.comp (f := fun s : ℝ => (⟨s, t⟩ : ℂ))
        (mk.comp (by fun_prop : Continuous fun s : ℝ => (s, t))).continuousOn fun s hs =>
        mm s hs t ht)
      (fun s hs => ⟨g2 (mm s hs t ht), by
        rw [g3 _ (mm s hs t ht)]
        exact hWD ⟨hk2 t ht h1 s hs, kX s hs t ht⟩⟩)
      i1 (by rw [b2 t ht]; exact h2) 0 i0
  rwa [b1 t ht] at this

/-! ## 3. Ends of lifts, the squeeze -/

/-- homotopic paths have lifts with the same ends -/
theorem ends_eq (h : Cv B X p) (hX : IsOpen X) {k : ℝ × ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1))
    (kX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, k (s, t) ∈ X)
    (k0 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 0) = k (0, 0))
    (k1 : ∀ s ∈ Icc (0 : ℝ) 1, k (s, 1) = k (0, 1)) {c c' : ℝ → ℂ}
    (hc : ContinuousOn c (Icc 0 1)) (hc' : ContinuousOn c' (Icc 0 1))
    (mc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ B ∧ p (c t) = k (0, t))
    (mc' : ∀ t ∈ Icc (0 : ℝ) 1, c' t ∈ B ∧ p (c' t) = k (1, t)) (h0 : c 0 = c' 0) :
    c 1 = c' 1 :=
  by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hK : Convex ℝ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    h.lift_on hX hK (g := fun z => k (z.re, z.im)) (hk.comp (by fun_prop) fun z hz => hz)
      (fun z hz => kX _ hz.1 _ hz.2) (y₀ := 0) (a := c 0) (by simp) (mc 0 i0).1
      (by simpa using (mc 0 i0).2)
  have mk : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have mm :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1,
        (⟨s, t⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1} :=
    fun s hs t ht => ⟨hs, ht⟩
  have hor : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s : ℝ => G ⟨s, t⟩) (Icc 0 1) :=
    fun t ht =>
    g1.comp (f := fun s : ℝ => (⟨s, t⟩ : ℂ))
      (mk.comp (by fun_prop : Continuous fun s : ℝ => (s, t))).continuousOn fun s hs =>
      mm s hs t ht
  have ver : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t : ℝ => G ⟨s, t⟩) (Icc 0 1) :=
    fun s hs =>
    g1.comp (f := fun t : ℝ => (⟨s, t⟩ : ℂ))
      (mk.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).continuousOn fun t ht =>
      mm s hs t ht
  have b0 : ∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 0⟩ = c 0 :=
    h.uniq isPreconnected_Icc (hor 0 i0) continuousOn_const (fun s hs => g2 (mm s hs 0 i0))
      (fun s hs => by rw [g3 _ (mm s hs 0 i0), (mc 0 i0).2]; exact k0 s hs) i0 g4
  have b1 : ∀ t ∈ Icc (0 : ℝ) 1, G ⟨0, t⟩ = c t :=
    h.uniq isPreconnected_Icc (ver 0 i0) hc (fun t ht => g2 (mm 0 i0 t ht))
      (fun t ht => by rw [g3 _ (mm 0 i0 t ht), (mc t ht).2]) i0 g4
  have b2 : ∀ t ∈ Icc (0 : ℝ) 1, G ⟨1, t⟩ = c' t :=
    h.uniq isPreconnected_Icc (ver 1 i1) hc' (fun t ht => g2 (mm 1 i1 t ht))
      (fun t ht => by rw [g3 _ (mm 1 i1 t ht), (mc' t ht).2]) i0 (by rw [b0 1 i1, h0])
  have b3 : ∀ s ∈ Icc (0 : ℝ) 1, G ⟨s, 1⟩ = c 1 :=
    h.uniq isPreconnected_Icc (hor 1 i1) continuousOn_const (fun s hs => g2 (mm s hs 1 i1))
      (fun s hs => by rw [g3 _ (mm s hs 1 i1), (mc 1 i1).2]; exact k1 s hs) i0 (b1 1 i1)
  rw [← b3 1 i1, b2 1 i1]

end MLC.Rd
