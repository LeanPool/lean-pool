/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlK
public import LeanPool.MandelbrotLocalConnectivity.WdH
public import LeanPool.MandelbrotLocalConnectivity.CtI
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC

/-!
# The good leaves at the time `s p` (F1 of `WaveBd-blueprint.md`; `DL-bridge.md`, Lemma 1)

* **`im_rigid`**: an injective holomorphic map of the rectangle `(0,W) × (0,1)` into itself, whose
  vertical lines go from height 0 to height 1, does not change the height. (Equality in
  length-area.)
* **`rect_im`**: so for `Rect b W Φ`, where the boundary values are given along vertical lines
  only, the height of `Φ⁻¹` is that of the canonical map of the quadrilateral: it tends to 0 at
  the lower line and to 1 at the ideal
  interval of `b`, uniformly.
* `len_ge`: a curve that starts at a point of the base and leaves the rectangle only after a
  horizontal way `≥ 1`, or never, has length `≥ 1` in the rectangle.
* `bad_le`: the curves from the base to the roof of `(-1,W+1) × (0,1)` that do not start in `[1,
  W-1]` have width `≤ 6`.
* `Bf`, `Gd`, **`lem1`**: as in `BlueV` (`Lem1`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal

noncomputable section
namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Fl MLC.Tw MLC.Wd

/-! ## 1. Maps of the rectangle that keep the two horizontal sides -/

theorem im_rigid {W : ℝ} (hW : 0 < W) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G (Bx W))
    (hi : InjOn G (Bx W)) (hm : MapsTo G (Bx W) (Bx W))
    (h0 : ∀ x ∈ Ioo 0 W, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[>] 0) (𝓝 0))
        (h1 : ∀ x ∈ Ioo 0 W, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[<] 1) (𝓝 1)) :
    ∀ z ∈ Bx W, (G z).im = z.im := by
  have hB := isOpen_Bx W
  have hBc : IsPreconnected (Bx W) := (((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo
      _ _).linear_preimage imLm)).isPreconnected
  have hBv : volume (Bx W) = ENNReal.ofReal W := by rw [Bx, vol_Bx']; simp
  have fm : Measurable fun z => ENNReal.ofReal ‖deriv G z‖ := (measurable_deriv
      G).norm.ennreal_ofReal
  have A1 : ∫⁻ z in Bx W, ENNReal.ofReal ‖deriv G z‖ ^ 2 ≤ ENNReal.ofReal W := by
    rw [area_image hB hd hi hB.measurableSet Subset.rfl, ← hBv]; exact measure_mono hm.image_subset
  have A2 : ENNReal.ofReal W ≤ ∫⁻ z in Bx W, ENNReal.ofReal ‖deriv G z‖ := by
    rw [← lintegral_indicator hB.measurableSet, lint_prod (fm.indicator hB.measurableSet)]
    calc ENNReal.ofReal W = ∫⁻ x in Ioo 0 W, 1 := by simp
      _ ≤ ∫⁻ x in Ioo 0 W, ∫⁻ y : ℝ, (Bx W).indicator (fun z => ENNReal.ofReal ‖deriv G z‖)
          (x + y * I) := setLIntegral_mono' measurableSet_Ioo fun x hx => by
          have h2 := (vline x).im_le_len hB hd (vline_in hx) (h0 x hx) (h1 x hx)
          rw [sub_zero, ENNReal.ofReal_one] at h2
          refine h2.trans (le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (Ioo 0 1) _))
          refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
          simp only [indicator_of_mem (bx_pt hx hy)]; simp [vline]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have A3 : ∫⁻ z in Bx W, ENNReal.ofReal ((‖deriv G z‖ - 1) ^ 2) = 0 := by
    have e : (∫⁻ z in Bx W, ENNReal.ofReal ((‖deriv G z‖ - 1) ^ 2)) + 2 * (∫⁻ z in Bx W,
        ENNReal.ofReal ‖deriv G z‖) = (∫⁻ z in Bx W, ENNReal.ofReal ‖deriv G z‖ ^ 2)
        + ENNReal.ofReal W := by
      rw [← lintegral_const_mul _ fm, ← lintegral_add_right _ (fm.const_mul _), ← hBv,
          ← setLIntegral_one, ← lintegral_add_right _ measurable_const]
      refine lintegral_congr fun z => ?_
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_one, show (2 : ℝ≥0∞) =
          ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul two_pos.le,
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
            one_pos.le]
      congr 1; ring
    have h2 : (∫⁻ z in Bx W, ENNReal.ofReal ((‖deriv G z‖ - 1) ^ 2)) + 2 * ENNReal.ofReal W ≤ 0 +
        2 * ENNReal.ofReal W := by
      calc _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl A2)
        _ = _ := e
        _ ≤ ENNReal.ofReal W + ENNReal.ofReal W := add_le_add A1 le_rfl
        _ = _ := by rw [zero_add, two_mul]
    exact le_antisymm (ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp)
        ENNReal.ofReal_ne_top) h2) zero_le
  have hdd : DifferentiableOn ℂ (deriv G) (Bx W) := hd.deriv hB
  have A4 : ∀ z ∈ Bx W, ‖deriv G z‖ = 1 := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => (1 : ℝ)) ?_ hB
        hdd.continuousOn.norm continuousOn_const
    rw [lintegral_eq_zero_iff (((measurable_deriv G).norm.sub_const 1).pow_const
        2).ennreal_ofReal] at A3
    filter_upwards [A3] with z hz
    have h2 : (‖deriv G z‖ - 1) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    linarith
  have hc : ((W / 2 : ℝ) + (1 / 2 : ℝ) * I : ℂ) ∈ Bx W := bx_pt ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩
  set c : ℂ := (W / 2 : ℝ) + (1 / 2 : ℝ) * I
  set κ := deriv G c with hκ
  have A5 : ∀ z ∈ Bx W, deriv G z = κ := eqOn_of_isPreconnected_of_isMaxOn_norm hBc hB hdd hc fun
      z hz => by
    simp only [mem_ofPred_eq, comp_apply]; rw [A4 z hz, A4 c hc]
  have hdl : DifferentiableOn ℂ (fun z => G z - κ * z) (Bx W) := hd.sub (by fun_prop)
  have A6 : ∀ z ∈ Bx W, G z = κ * z + (G c - κ * c) := fun z hz => by
    have h2 := hB.is_const_of_deriv_eq_zero hBc hdl (fun w hw => by
      have h3 := ((hd.differentiableAt (hB.mem_nhds hw)).hasDerivAt.sub ((hasDerivAt_id
          w).const_mul κ)).deriv
      simp only [id, mul_one, A5 w hw, sub_self] at h3
      exact h3) hz hc
    linear_combination h2
  set d := G c - κ * c
  have A7 : ∀ x ∈ Ioo 0 W, ∀ y ∈ Ioo (0 : ℝ) 1, (G (x + y * I)).im = κ.re * y + (κ.im * x + d.im)
      := fun x hx y hy => by
    rw [A6 _ (bx_pt hx hy)]; simp; ring
  have A8 : ∀ (x : ℝ) (a : ℝ), Tendsto (fun y : ℝ => κ.re * y + (κ.im * x + d.im)) (𝓝 a)
      (𝓝 (κ.re * a + (κ.im * x + d.im))) := fun x a => (by fun_prop : Continuous fun y : ℝ => κ.re
      * y + (κ.im * x + d.im)).tendsto a
  have A9 : ∀ x ∈ Ioo 0 W, κ.im * x + d.im = 0 := fun x hx => by
    have h2 := tendsto_nhds_unique ((h0 x hx).congr' (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using
      A7 x hx y hy)) ((A8 x 0).mono_left nhdsWithin_le_nhds)
    simpa using h2.symm
  have A10 : κ.re = 1 := by
    have hx : W / 2 ∈ Ioo 0 W := ⟨by linarith, by linarith⟩
    have h2 := tendsto_nhds_unique ((h1 _ hx).congr' (by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using
      A7 _ hx y hy)) ((A8 _ 1).mono_left nhdsWithin_le_nhds)
    rw [A9 _ hx] at h2; linarith
  intro z hz
  have h2 := A7 z.re hz.1 z.im hz.2
  rw [re_add_im, A9 _ hz.1, A10] at h2; linarith

/-! ## 2. Curves in the rectangle -/

/-- a part of a curve -/
def part (c : Cv) {r s : ℝ} (hr : c.a ≤ r) (hrs : r < s) (hs : s ≤ c.b) : Cv where
  a := r
  b := s
  γ := c.γ
  γ' := c.γ'
  X := c.X
  lt := hrs
  cont := c.cont.mono (Ioo_subset_Ioo hr hs)
  cnt := c.cnt
  der t ht := c.der t ⟨Ioo_subset_Ioo hr hs ht.1, ht.2⟩

lemma part_part (c : Cv) {r s : ℝ} (hr : c.a ≤ r) (hrs : r < s) (hs : s ≤ c.b) :
    Part (part c hr hrs hs) c :=
  ⟨Ioo_subset_Ioo hr hs, fun _ _ => rfl⟩

/-- the length in `D` is at least the change of `Im (κ z)` -/
lemma lin_len {D : Set ℂ} (hD : IsOpen D) (c : Cv) (hc : In c D) {κ : ℂ} (hκ : ‖κ‖ = 1)
    {a b : ℝ} (h1 : Tendsto (fun t => (κ * c.γ t).im) (𝓝[>] c.a) (𝓝 a))
    (h2 : Tendsto (fun t => (κ * c.γ t).im) (𝓝[<] c.b) (𝓝 b)) :
    ENNReal.ofReal (b - a) ≤ c.len (D.indicator 1) :=
  by
  refine
    (c.im_le_len hD (F := fun z => κ * z) (by fun_prop) hc h1 h2).trans
      (c.len_mono fun t ht => ?_)
  rw [indicator_of_mem (hc t ht), show deriv (fun z => κ * z) (c.γ t) = κ by simp]
  simp [hκ]

/-- **Leaving the rectangle through a vertical side costs a horizontal way of length 1.** -/
theorem len_ge {α β ξ : ℝ} (c : Cv) (hc : Tendsto c.γ (𝓝[>] c.a) (𝓝 (ξ : ℂ)))
    (hi : ∀ t ∈ Ioo c.a c.b, (c.γ t).im ∈ Ioo 0 1)
    (hx : ∀ t ∈ Ioo c.a c.b, (c.γ t).re ∉ Ioo α β → 1 ≤ |(c.γ t).re - ξ|)
    (he :
      (∀ t ∈ Ioo c.a c.b, (c.γ t).re ∈ Ioo α β) →
        Tendsto (fun t => (c.γ t).im) (𝓝[<] c.b) (𝓝 1)) :
    1 ≤ c.len ((Ioo α β ×ℂ Ioo 0 1).indicator 1) :=
  by
  have hD : IsOpen (Ioo α β ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  by_cases hall : ∀ t ∈ Ioo c.a c.b, (c.γ t).re ∈ Ioo α β
  · have h1 :=
      lin_len hD c (fun t ht => ⟨hall t ht, hi t ht⟩) (κ := 1) (by simp) (a := 0) (b := 1)
        (by simpa [Function.comp_def] using (continuous_im.tendsto _).comp hc)
        (by simpa using he hall)
    simpa using h1
  push Not at hall
  obtain ⟨t₀, ht₀, h0⟩ := hall
  have hre : Tendsto (fun t => (c.γ t).re - ξ) (𝓝[>] c.a) (𝓝 0) := by
    simpa using ((continuous_re.tendsto _).comp hc).sub_const ξ
  obtain ⟨s, hs, h1⟩ : ∃ s ∈ Ioo c.a c.b, ∀ t ∈ Ioo c.a s, (c.γ t).re ∈ Ioo α β :=
    by
    have h2 : ∀ᶠ t in 𝓝[>] c.a, t ∈ Ioo c.a c.b ∧ |(c.γ t).re - ξ| < 1 := by
      filter_upwards [Ioo_mem_nhdsGT c.lt,
        hre.abs.eventually (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))] with t a1 a2 using
        ⟨a1, a2⟩
    obtain ⟨u, hu, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    refine
      ⟨min u ((c.a + c.b) / 2),
        ⟨lt_min hu (by linarith [c.lt]), (min_le_right _ _).trans_lt (by linarith [c.lt])⟩,
        fun t ht => ?_⟩
    obtain ⟨h4, h5⟩ := h3 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    by_contra h6; exact absurd (hx t h4 h6) (not_le.2 h5)
  have hst : s ≤ t₀ := by by_contra! h; exact h0 (h1 t₀ ⟨ht₀.1, h⟩)
  have hsub : Icc s t₀ ⊆ Ioo c.a c.b := fun t ht =>
    ⟨hs.1.trans_le ht.1, ht.2.trans_lt ht₀.2⟩
  have hcr : ContinuousOn (fun t => (c.γ t).re) (Icc s t₀) :=
    continuous_re.comp_continuousOn (c.cont.mono hsub)
  obtain ⟨e, ⟨he1, he2⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset
          (hcr.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl)
          inter_subset_left).exists_isLeast
      ⟨t₀, ⟨hst, le_rfl⟩, h0⟩
  have heI := hsub he1
  have hin : ∀ t ∈ Ioo c.a e, (c.γ t).re ∈ Ioo α β := fun t ht =>
    by
    rcases lt_or_ge t s with h3 | h3
    · exact h1 t ⟨ht.1, h3⟩
    · by_contra h4; exact absurd (hmin ⟨⟨h3, ht.2.le.trans he1.2⟩, h4⟩) (not_le.2 ht.2)
  have hce : Tendsto c.γ (𝓝[<] e) (𝓝 (c.γ e)) :=
    (c.cont.continuousAt (Ioo_mem_nhds heI.1 heI.2)).tendsto.mono_left nhdsWithin_le_nhds
  let k := part c le_rfl heI.1 heI.2.le
  have hk : In k (Ioo α β ×ℂ Ioo 0 1) := fun t ht =>
    ⟨hin t ht, hi t ⟨ht.1, ht.2.trans heI.2⟩⟩
  have key :
    ∀ κ : ℂ,
      ‖κ‖ = 1 →
        1 ≤ (κ * c.γ e).im - (κ * ξ).im → 1 ≤ c.len ((Ioo α β ×ℂ Ioo 0 1).indicator 1) :=
    fun κ hκ h3 =>
    by
    have hl : Continuous fun z : ℂ => (κ * z).im := by fun_prop
    have h4 := lin_len hD k hk hκ ((hl.tendsto _).comp hc) ((hl.tendsto _).comp hce)
    refine le_trans ?_ (h4.trans ((part_part c le_rfl heI.1 heI.2.le).len_le _))
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h3
  rcases le_abs'.1 (hx e heI he2) with h3 | h3
  · exact key (-I) (by simp) (by simp; linarith)
  · exact key I (by simp) (by simp; linarith)

lemma ind_area {D : Set ℂ} (hD : IsOpen D) :
    ∫⁻ z, (D.indicator 1 z : ℝ≥0∞) ^ 2 = volume D :=
  by
  have : ∀ z, (D.indicator 1 z : ℝ≥0∞) ^ 2 = D.indicator 1 z := fun z => by
    by_cases hz : z ∈ D <;> simp [hz]
  simp only [this]; exact lintegral_indicator_one hD.measurableSet

/-- the curves from the base to the roof of the large rectangle -/
def Cr (W : ℝ) : Set Cv :=
  {k |
    In k (Qd W) ∧
      Tendsto (fun t => (k.γ t).im) (𝓝[>] k.a) (𝓝 0) ∧
        Tendsto (fun t => (k.γ t).im) (𝓝[<] k.b) (𝓝 1)}

/-- **The curves that do not start in `[1, W-1]`** -/
theorem bad_le (W : ℝ) : pw {k ∈ Cr W | ¬ ∃ ξ ∈ Icc 1 (W - 1), Tendsto k.γ (𝓝[>] k.a) (𝓝 (ξ : ℂ))}
    ≤ ENNReal.ofReal 6 := by
  have hQ := isOpen_Qd W
  let A : Set Cv := {k ∈ Cr W | ∃ ξ < 1, Tendsto k.γ (𝓝[>] k.a) (𝓝 ((ξ : ℝ) : ℂ))}
  let B : Set Cv := {k ∈ Cr W | ∃ ξ > W - 1, Tendsto k.γ (𝓝[>] k.a) (𝓝 ((ξ : ℝ) : ℂ))}
  have three : ∀ (Γ : Set Cv) (α β : ℝ), β - α = 3 → (∀ k ∈ Γ, 1 ≤ k.len ((Ioo α β ×ℂ Ioo 0
      1).indicator 1)) → pw Γ ≤ ENNReal.ofReal 3 := fun Γ α β hαβ hΓ => by
    have hD : IsOpen (Ioo α β ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
    refine (pw_le ⟨measurable_one.indicator hD.measurableSet, hΓ⟩).trans (le_of_eq ?_)
    rw [ind_area hD, vol_Bx', hαβ]; simp
  have hA : pw A ≤ ENNReal.ofReal 3 := three A (-1) 2 (by norm_num) fun k ⟨⟨k1, k2, k3⟩, ξ, hξ,
      k4⟩ => len_ge k k4 (fun t ht => (k1 t ht).2) (fun t ht h => by
    have h1 := (k1 t ht).1.1
    have h2 : 2 ≤ (k.γ t).re := by by_contra! h3; exact h ⟨h1, h3⟩
    exact le_abs.2 (.inl (by linarith))) fun _ => k3
  have hB : pw B ≤ ENNReal.ofReal 3 := three B (W - 2) (W + 1) (by ring) fun k ⟨⟨k1, k2, k3⟩, ξ,
      hξ, k4⟩ => len_ge k k4 (fun t ht => (k1 t ht).2) (fun t ht h => by
    have h1 := (k1 t ht).1.2
    have h2 : (k.γ t).re ≤ W - 2 := by by_contra! h3; exact h ⟨h3, h1⟩
    exact le_abs.2 (.inr (by linarith))) fun _ => k3
  refine (pw_le_of_finite (ρ := (Qd W).indicator 1) (Γ' := A ∪ B) (measurable_one.indicator
      hQ.measurableSet) ?_ ?_).trans ((pw_union_le _ _).trans ?_)
  · rw [ind_area hQ, Qd, vol_Bx']; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top
  · rintro k ⟨hk, h2⟩ h3
    have h4 : k.len (fun _ => 1) ≠ ⊤ := fun h => h3 (top_le_iff.1 (h ▸ k.len_mono fun t ht => by
        rw [indicator_of_mem (hk.1 t ht)]; rfl))
    obtain ⟨⟨ζ, hζ⟩, -⟩ := k.lands h4
    have := left_nhdsWithin_Ioo_neBot k.lt
    have h5 : ζ.im = 0 := tendsto_nhds_unique ((continuous_im.tendsto _).comp hζ) hk.2.1
    have h6 : ζ = ((ζ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [h5]
    rw [h6] at hζ
    rcases lt_or_ge ζ.re 1 with h7 | h7
    · exact .inl ⟨hk, _, h7, hζ⟩
    · refine .inr ⟨hk, ζ.re, ?_, hζ⟩
      by_contra! h8; exact h2 ⟨ζ.re, ⟨h7, h8⟩, hζ⟩
  · refine (add_le_add hA hB).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-! ## 3. Curves of infinite length -/

/--
one metric of finite area, for which the bounded curves of infinite length have infinite length
-/
lemma exists_wt :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ z, ρ z ^ 2 ≠ ⊤ ∧
          ∀ g : Cv,
            Bornology.IsBounded (g.γ '' Ioo g.a g.b) →
              g.len ρ ≠ ⊤ → g.len (fun _ => 1) ≠ ⊤ :=
  by
  refine
    ⟨fun z => ENNReal.ofReal ((1 + ‖z‖) ^ (-2 : ℝ)), by fun_prop, ?_, fun g hg hl h1 => ?_⟩
  · have h1 :=
      finite_integral_one_add_norm (E := ℂ) (μ := volume) (r := 4)
        (by rw [Complex.finrank_real_complex]; norm_num)
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) h1)
    have h2 : 0 ≤ 1 + ‖z‖ := by positivity
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h2];
    norm_num
  · obtain ⟨M, hM⟩ := hg.exists_norm_le
    have hM0 : 0 ≤ M :=
      (norm_nonneg _).trans
        (hM _
          (mem_image_of_mem _
            (show (g.a + g.b) / 2 ∈ Ioo g.a g.b from
              ⟨by linarith [g.lt], by linarith [g.lt]⟩)))
    have hp : 0 < (1 + M) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h2 :
      ENNReal.ofReal ((1 + M) ^ (-2 : ℝ)) * g.len (fun _ => 1) ≤
        g.len fun z => ENNReal.ofReal ((1 + ‖z‖) ^ (-2 : ℝ)) :=
      by
      unfold Cv.len
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      rw [one_mul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact
        Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith [hM _ (mem_image_of_mem _ ht)]) (by norm_num)
    rw [h1, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne'] at h2
    exact hl (top_le_iff.1 h2)

lemma bdd_of (g : Cv) {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (h1 : Tendsto g.γ (𝓝[>] g.a) (𝓝ˢ A)) (h2 : Tendsto g.γ (𝓝[<] g.b) (𝓝ˢ B)) :
    Bornology.IsBounded (g.γ '' Ioo g.a g.b) :=
  by
  have nb : ∀ A : Set ℂ, IsCompact A → ∃ O ∈ 𝓝ˢ A, Bornology.IsBounded O := fun A hA =>
    by
    obtain ⟨r, hr⟩ := hA.isBounded.subset_ball 0
    exact ⟨ball 0 r, isOpen_ball.mem_nhdsSet.2 hr, isBounded_ball⟩
  obtain ⟨O, o1, o2⟩ := nb A hA
  obtain ⟨O', o1', o2'⟩ := nb B hB
  obtain ⟨u, hu, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1 o1)
  obtain ⟨v, hv, h4⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h2 o1')
  have h5 : Bornology.IsBounded (g.γ '' (Icc u v ∩ Ioo g.a g.b)) := by
    refine
      (isCompact_Icc.image_of_continuousOn
            (g.cont.mono fun t (ht : t ∈ Icc u v) =>
              ⟨lt_of_lt_of_le hu ht.1, lt_of_le_of_lt ht.2 hv⟩)).isBounded.subset
        (image_mono inter_subset_left)
  refine ((o2.union o2').union h5).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases lt_or_ge t u with h6 | h6
  · exact .inl (.inl (h3 ⟨ht.1, h6⟩))
  rcases lt_or_ge v t with h7 | h7
  · exact .inl (.inr (h4 ⟨h7, ht.2⟩))
  · exact .inr ⟨t, ⟨⟨h6, h7⟩, ht⟩, rfl⟩

/-! ## 4. The height of `Φ⁻¹` -/

section
variable {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} (H : CanonProof.Holes U K)
  (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i))
include H hA

/--
**`Im Φ⁻¹` is the height of the canonical map of the quadrilateral**, which is uniformly 0 at the
lower line and 1 at the ideal interval of `b`.
-/
theorem rect_im {b : Arc P h} {W : ℝ} {Φ : ℂ → ℂ} (R : Fl.Rect b W Φ) :
    ∃ Ψ : ℂ → ℂ,
      (∀ ζ ∈ Qd W, (Ψ (Φ ζ)).im = ζ.im) ∧
        Tendsto (fun z => (Ψ z).im) (low (h b.e)) (𝓝 0) ∧
          Tendsto (fun z => (Ψ z).im) (far (h b.e) b.T) (𝓝 1) ∧
            ∀ z ∈ S (h b.e), (Ψ z).im ≤ z.im / h b.e :=
  by
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys H hA
  obtain ⟨R'⟩ := exists_rec Sy QuadMap.quadMap (up P₀ h₀ b)
  obtain ⟨_, _, _, _, C⟩ := Sy.cf (up P₀ h₀ b).L (up P₀ h₀ b).N
  have hW : R'.W = W + 2 := (Rec.wid R').symm.trans R.wid
  have hh : 0 < h b.e := (hA b.e).pos
  have q : QU (h b.e) R'.lo R'.hi (W + 2) R'.Φ R'.Ψ := hW ▸ R'.q
  have Hh : Pw.Height (S (h b.e)) {low (h b.e)} {far (h b.e) b.T} (W + 2) R'.Ψ :=
    qu_height q hh C b.L R'.J_eq
  have sh : ∀ z ∈ Bx (W + 2), z - 1 ∈ Qd W := fun z hz =>
    ⟨⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩, by simpa using hz.2⟩
  have key :=
    im_rigid (W := W + 2) (by linarith [R.pos]) (G := fun z => R'.Ψ (Φ (z - 1)))
      (Hh.d.comp (R.hol.comp (by fun_prop) sh) fun z hz => R.bij.mapsTo (sh z hz))
      (fun z hz w hw e => by
        have h1 := R.bij.mapsTo (sh z hz); have h2 := R.bij.mapsTo (sh w hw)
        have h3 : Φ (z - 1) = Φ (w - 1) := by
          rw [← q.r _ h1, ← q.r _ h2]
          exact congrArg R'.Φ e
        exact sub_left_injective (R.bij.injOn (sh z hz) (sh w hw) h3))
      (fun z hz => Hh.m (R.bij.mapsTo (sh z hz))) (fun x hx => ?_) (fun x hx => ?_)
  · refine
      ⟨R'.Ψ, fun ζ hζ => ?_, Hh.bot _ rfl, Hh.top _ rfl, fun z hz =>
        AlignWeight.qu_im_le q hh hz⟩
    have h1 :=
      key (ζ + 1)
        ⟨⟨by simp; linarith [hζ.1.1], by simp; linarith [hζ.1.2]⟩, by simpa using hζ.2⟩
    simpa using h1
  all_goals
    have hx' : x - 1 ∈ Ioo (-1) (W + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have e : ∀ y : ℝ, (x + y * I - 1 : ℂ) = ((x - 1 : ℝ) : ℂ) + y * I := fun y => by
      push_cast; ring
    have hS : ∀ y ∈ Ioo (0 : ℝ) 1, Φ (((x - 1 : ℝ) : ℂ) + y * I) ∈ S (h b.e) := fun y hy =>
      R.bij.mapsTo ⟨by simpa using hx', by simpa using hy⟩
    simp only [e]
  · exact
      (Hh.bot _ rfl).comp
        (tendsto_low.2
          ⟨R.bot _ hx', by filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using hS y hy⟩)
  · exact
      (Hh.top _ rfl).comp
        (tendsto_far.2
          ⟨R.top _ hx', by filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using hS y hy⟩)

omit [NeZero p] H in
/--
**A curve in the closed rectangle over `[0,W]` that goes to the upper boundary line of the strip
goes to the roof.**
-/
theorem to_roof {b : Arc P h} {W : ℝ} {Φ : ℂ → ℂ} (R : Fl.Rect b W Φ) {l : Filter ℝ}
    {k : ℝ → ℂ} (hk : ∀ᶠ y in l, k y ∈ Bx W)
    (ht : Tendsto (fun y => (Φ (k y)).im) l (𝓝 (h b.e))) :
    Tendsto (fun y => (k y).im) l (𝓝 1) :=
  by
  have hh : 0 < h b.e := (hA b.e).pos
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => hk.mono fun y hy => hy.2.2.trans hr⟩
  by_contra hcon
  have h1 : ∃ᶠ y in l, k y ∈ Icc 0 W ×ℂ Icc 0 r :=
    (not_eventually.1 hcon).and_eventually hk |>.mono fun y ⟨h2, h3⟩ =>
      ⟨⟨h3.1.1.le, h3.1.2.le⟩, h3.2.1.le, not_lt.1 h2⟩
  obtain ⟨ζ, hζ, hc⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_mapClusterPt_of_frequently h1
  have hre : ζ.re ∈ Ioo (-1) (W + 1) := ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  obtain ⟨h', h2, h3⟩ : ∃ h' < h b.e, ∀ᶠ z in 𝓝 ζ, z ∈ Bx W → (Φ z).im < h' :=
    by
    rcases hζ.2.1.eq_or_lt with h4 | h4
    · have e : ζ = ((ζ.re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simpa only [ofReal_im] using h4.symm)
      have h5 := Ct.im_low R.hol (fun w hw => R.bij.mapsTo hw) R.bot hre
      rw [← e] at h5
      refine ⟨h b.e / 2, by linarith, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.1
          (h5.eventually (gt_mem_nhds (show 0 < h b.e / 2 by linarith)))] with
        z hz hz' using hz hz'.2.1
    · have hQ : ζ ∈ Qd W := ⟨hre, h4, hζ.2.2.trans_lt hr⟩
      have h5 := (R.bij.mapsTo hQ).2
      obtain ⟨h', h6, h7⟩ := exists_between h5
      refine ⟨h', h7, ?_⟩
      have h8 :=
        (continuous_im.continuousAt.comp
              (R.hol.continuousOn.continuousAt ((isOpen_Qd W).mem_nhds hQ))).eventually
          (gt_mem_nhds h6)
      filter_upwards [h8] with z hz _ using hz
  have h4 := (hc.frequently h3).and_eventually (hk.and (ht.eventually (lt_mem_nhds h2)))
  obtain ⟨y, h5, h6, h7⟩ := h4.exists
  exact absurd (h5 h6) (not_lt.2 h7.le)

end

/-! ## 5. The good leaves -/

section
variable (p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ)

variable {p} in
/--
`γ''` starts at a point of the base of the rectangle, not in the outer strips of width 1
(`DL-bridge.md`, Lemma 1). `k` is `γ''` in the rectangle; it ends at the ideal interval of `a`
-/
def Bf {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (a : Arc P h) (W : ℝ) (Φ Pt : ℂ → ℂ) (g : Cv)
    (u v : ℝ) : Prop :=
  ∃ k : ℝ → ℂ,
    ContinuousOn k (Ioo u v) ∧
      MapsTo k (Ioo u v) (Qd W) ∧
        (∀ y ∈ Ioo u v, g.γ y = Pt (Φ (k y))) ∧
          Tendsto (fun y => (a.T (Φ (k y))).im) (𝓝[<] v) (𝓝 0) ∧
            ∃ ξ ∈ Icc 1 (W - 1), Tendsto k (𝓝[>] u) (𝓝 (ξ : ℂ))

variable (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (a : Arc P h) (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ)

/-- the lifts at the time `s p` of the good leaves of finite length -/
def Gd (s : ℕ) (Pt : ℂ → ℂ) : Set Cv :=
  {g |
    g.len (fun _ => 1) ≠ ⊤ ∧
      ∃ x ∈ X,
        ∃ c₁,
          Leaf (fun w => P a.e (Φ w)) x c₁ ∧
            ∃ u v, Good U C fs is (s * p) a Pt c₁ g u v ∧ Bf a W Φ Pt g u v}

end

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h} {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ}
  {s₀ : ℕ} (T : Tower p U C fs is)
  (hA : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i))
include T hA

/-- the map of the rectangle to `U (s p)` -/
lemma q_facts (R : Fl.Rect a W Φ) {t : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs t a Pt) :
    DifferentiableOn ℂ (fun w => Pt (Φ w)) (Qd W) ∧
      (∀ ζ ∈ Qd W, deriv (fun w => Pt (Φ w)) ζ ≠ 0) ∧ InjOn (fun w => Pt (Φ w)) (Bx W) :=
  by
  have hF : DifferentiableOn ℂ (ft fs 0 t) (U t) := by have := T.ft_holo 0 t; rwa [zero_add] at this
  have hS := isOpen_S (h a.e)
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys (T.holes 0) hA
  have A : AF _ _ (P a.e) (h a.e) := Sy.af (some a.e)
  have hd := HP.hol.comp R.hol R.bij.mapsTo
  refine ⟨hd, fun ζ hζ h0 => ?_, fun z hz w hw e => R.inj hz hw ?_⟩
  · have hz := R.bij.mapsTo hζ
    have h1 := HP.hol.differentiableAt (hS.mem_nhds hz)
    have h2 := R.hol.differentiableAt ((isOpen_Qd W).mem_nhds hζ)
    have h3 : deriv (fun w => Pt (Φ w)) ζ = deriv Pt (Φ ζ) * deriv Φ ζ :=
      (h1.hasDerivAt.comp ζ h2.hasDerivAt).deriv
    have h4 := hF.differentiableAt ((T.opn t).mem_nhds (HP.maps hz).1)
    have h5 : deriv (P a.e) (Φ ζ) = deriv (ft fs 0 t) (Pt (Φ ζ)) * deriv Pt (Φ ζ) :=
      ((h4.hasDerivAt.comp (Φ ζ) h1.hasDerivAt).congr_of_eventuallyEq
          (by filter_upwards [hS.mem_nhds hz] with y hy using (HP.comp y hy).symm)).deriv
    rw [h3] at h0
    rcases mul_eq_zero.1 h0 with h6 | h6
    · exact A.deriv_ne _ hz (by rw [h5, h6, mul_zero])
    · exact Koebe.deriv_ne_zero_of_injOn (isOpen_Qd W) R.hol R.bij.injOn hζ h6
  · change P a.e (Φ z) = P a.e (Φ w)
    rw [← HP.comp _ (R.bij.mapsTo (Bx_sub_Qd _ hz)), ←
      HP.comp _ (R.bij.mapsTo (Bx_sub_Qd _ hw))];
    exact congrArg _ e

/--
**The middle part of a leaf that is not in `Bf`** is a curve of the rectangle that starts near a
vertical side.
-/
lemma mid_bad (R : Fl.Rect a W Φ) {t : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs t a Pt)
    {c₁ g : Cv} {u v : ℝ} (G : Good U C fs is t a Pt c₁ g u v) (hB : ¬Bf a W Φ Pt g u v) :
    ∃ k ∈ {k ∈ Cr W | ¬∃ ξ ∈ Icc 1 (W - 1), Tendsto k.γ (𝓝[>] k.a) (𝓝 (ξ : ℂ))},
      ∃ c', Img (fun w => Pt (Φ w)) k c' ∧ Part c' g :=
  by
  obtain ⟨hd, hd', -⟩ := q_facts T hA R HP
  obtain ⟨w, ⟨w1, w2, w3, w4⟩, w5⟩ := G.mid
  obtain ⟨σ, -, s2, s3, s4, s5⟩ := exists_inv (isOpen_Qd W) R.hol R.bij.injOn
  rw [R.bij.image_eq] at s2 s3 s4
  obtain ⟨Ψ, p1, p2, p3, -⟩ := rect_im (T.holes 0) hA R
  have hc : ContinuousOn (fun y => σ (w y)) (Ioo u v) := s2.continuousOn.comp w1 w2
  let c' := part g G.le_u G.lt G.v_le
  let k :=
    c'.lift (isOpen_Qd W) hd hd' (g := fun y => σ (w y)) hc fun y hy =>
      ⟨s3 (w2 y hy), by
        change Pt (Φ (σ (w y))) = g.γ y
        rw [s4 _ (w2 y hy), w5 y hy]⟩
  have him : ∀ y ∈ Ioo u v, (Ψ (w y)).im = (σ (w y)).im := fun y hy => by
    rw [← p1 _ (s3 (w2 y hy)), s4 _ (w2 y hy)]
  refine
    ⟨k,
      ⟨⟨fun y hy => s3 (w2 y hy), ?_, ?_⟩, fun ⟨ξ, hξ, h1⟩ =>
        hB
          ⟨_, hc, fun y hy => s3 (w2 y hy), fun y hy => ?_,
            w4.congr'
              (by
                filter_upwards [Ioo_mem_nhdsLT G.lt] with y hy using by
                  rw [s4 _ (w2 y hy)]),
            ξ, hξ, h1⟩⟩,
      c', ⟨rfl, rfl, fun y hy => ?_⟩, part_part _ _ _ _⟩
  · exact
      (p2.comp
            (tendsto_low.2
              ⟨w3, by filter_upwards [Ioo_mem_nhdsGT G.lt] with y hy using w2 y hy⟩)).congr'
        (by filter_upwards [Ioo_mem_nhdsGT G.lt] with y hy using him y hy)
  · exact
      (p3.comp
            (tendsto_far.2
              ⟨w4, by filter_upwards [Ioo_mem_nhdsLT G.lt] with y hy using w2 y hy⟩)).congr'
        (by filter_upwards [Ioo_mem_nhdsLT G.lt] with y hy using him y hy)
  all_goals
    change g.γ y = Pt (Φ (σ (w y)))
    rw [s4 _ (w2 y hy), w5 y hy]

/-- **The width of the good leaves.** -/
theorem gd_width (hδ : 0 < δ) (hW : 6 / δ ≤ W) (Hw : Wave U C L fs is a W δ s₀ Φ X) {s : ℕ}
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt)
    (HG : ∀ x ∈ X, ∀ c₁, Leaf (fun w => P a.e (Φ w)) x c₁ → ∃ g u v, Good U C fs is (s * p)
        a Pt c₁ g u v) : ENNReal.ofReal ((1 - 2 * δ) * W) ≤ pw (Gd p U C fs is h P a W Φ X s Pt)
        := by
  have R := Hw.rect
  obtain ⟨hd, hd', -⟩ := q_facts T hA R HP
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys (T.holes 0) hA
  have A : AF _ _ (P a.e) (h a.e) := Sy.af (some a.e)
  have himm : Imm (U (s * p)) (C (s * p)) (U 0) (C 0) (ft is 0 (s * p)) :=
      by have := T.imm 0 (s * p); rwa [zero_add] at this
  let Γ : Set Cv := {g | ∃ x ∈ X, ∃ c₁, Leaf (fun w => P a.e (Φ w)) x c₁ ∧ ∃ u v,
      Good U C fs is (s * p) a Pt c₁ g u v}
  let B : Set Cv := {g | ∃ c₁ u v, Good U C fs is (s * p) a Pt c₁ g u v ∧ ¬ Bf a W Φ Pt g u v}
  have h1 : ENNReal.ofReal W ≤ volume X + ENNReal.ofReal (δ * W) := by
    calc ENNReal.ofReal W = volume (Ioo 0 W) := by simp
      _ ≤ volume (X ∪ (Ioo 0 W \ X)) := measure_mono fun x hx => by
        by_cases h : x ∈ X; exacts [.inl h, .inr ⟨hx, h⟩]
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl Hw.most)
  have h2 : volume X ≤ pw Γ := by
    refine (leaf_lower (q := fun w => P a.e (Φ w)) (A.diff.comp (R.hol.mono (Bx_sub_Qd W))
        fun z hz => R.bij.mapsTo (Bx_sub_Qd _ hz)) R.inj Hw.sub).trans ?_
    refine w3 (T.opn (s * p)) himm.holo ?_ (fun g ⟨_, _, _, _, _, _, G⟩ => G.inU) ?_
    · rw [show {z ∈ U (s * p) | deriv (ft is 0 (s * p)) z = 0} = ∅ from eq_empty_of_forall_notMem
        fun z hz => himm.imm z hz.1 hz.2]; exact countable_empty
    · rintro c₁ ⟨x, hx, hc⟩
      obtain ⟨g, u, v, G⟩ := HG x hx c₁ hc
      exact ⟨g, ⟨x, hx, c₁, hc, u, v, G⟩, c₁, G.img, Part.refl c₁⟩
  have h3 : pw Γ ≤ pw (Gd p U C fs is h P a W Φ X s Pt ∪ B) := by
    obtain ⟨ρ, r1, r2, r3⟩ := exists_wt
    refine pw_le_of_finite r1 r2 fun g ⟨x, hx, c₁, hc, u, v, G⟩ hl => ?_
    by_cases hB : Bf a W Φ Pt g u v
    · exact .inl ⟨r3 g (bdd_of g ((T.holes _).compact _) ((T.holes _).compact _) G.start G.fin)
        hl, x, hx, c₁, hc, u, v, G, hB⟩
    · exact .inr ⟨c₁, u, v, G, hB⟩
  have h4 : pw B ≤ ENNReal.ofReal 6 := by
    refine (w3 (isOpen_Qd W) hd ?_ (Γ' := {k ∈ Cr W | ¬ ∃ ξ ∈ Icc 1 (W - 1), Tendsto k.γ (𝓝[>]
        k.a) (𝓝 (ξ : ℂ))}) (fun k hk => hk.1.1) ?_).trans (bad_le W)
    · rw [show {z ∈ Qd W | deriv (fun w => Pt (Φ w)) z = 0} = ∅ from eq_empty_of_forall_notMem fun
        z hz => hd' z hz.1 hz.2]; exact countable_empty
    · rintro g ⟨c₁, u, v, G, hB⟩; exact mid_bad T hA R HP G hB
  have h5 : 6 ≤ δ * W := by rwa [div_le_iff₀ hδ, mul_comm] at hW
  have h6 : ENNReal.ofReal ((1 - 2 * δ) * W) + ENNReal.ofReal (2 * (δ * W)) ≤ pw (Gd p U C fs is h
      P a W Φ X s Pt) + ENNReal.ofReal (2 * (δ * W)) := by
    rcases le_total 0 (1 - 2 * δ) with h7 | h7
    · calc _ = ENNReal.ofReal W := by rw [← ENNReal.ofReal_add
      (mul_nonneg h7 R.pos.le) (by positivity)]; congr 1; ring
        _ ≤ (pw (Gd p U C fs is h P a W Φ X s Pt) + ENNReal.ofReal 6) + ENNReal.ofReal (δ * W) :=
            h1.trans (add_le_add (h2.trans (h3.trans ((pw_union_le _ _).trans (add_le_add le_rfl
            h4)))) le_rfl)
        _ ≤ (pw (Gd p U C fs is h P a W Φ X s Pt) + ENNReal.ofReal (δ * W)) + ENNReal.ofReal (δ *
            W) := by gcongr
        _ = _ := by rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h7 R.pos.le)]; exact add_le_add
        zero_le le_rfl
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h6

/-- **`γ''` has length `≥ 1` in the rectangle.** -/
theorem mid_len (R : Fl.Rect a W Φ) {t : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs t a Pt) {c₁ g : Cv}
    {u v : ℝ} (G : Good U C fs is t a Pt c₁ g u v) (hB : Bf a W Φ Pt g u v) :
    1 ≤ ∫⁻ y in Ioo u g.b, ((fun w => Pt (Φ w)) '' Bx W).indicator (fun w => ENNReal.ofReal ‖deriv
        (fun w => Pt (Φ w)) (invFunOn (fun w => Pt (Φ w)) (Bx W) w)‖⁻¹) (g.γ y) * ENNReal.ofReal
        ‖g.γ' y‖ := by
  obtain ⟨hd, hd', hi⟩ := q_facts T hA R HP
  obtain ⟨w, ⟨w1, w2, w3, w4⟩, w5⟩ := G.mid
  obtain ⟨k, k1, k2, k3, -, ξ, hξ, k4⟩ := hB
  obtain ⟨h₀, P₀, Sy⟩ := exists_sys (T.holes 0) hA
  have A : AF _ _ (P a.e) (h a.e) := Sy.af (some a.e)
  have hh := A.h_pos
  let c' := part g G.le_u G.lt G.v_le
  let κ := c'.lift (isOpen_Qd W) hd hd' (g := k) k1 fun y hy => ⟨k2 hy, (k3 y hy).symm⟩
  have hev : ∀ᶠ y in 𝓝[>] u, y ∈ Ioo u v := Ioo_mem_nhdsGT G.lt
  -- the two lifts of `γ''` differ by an integer
  have him : ∀ y ∈ Ioo u v, (w y).im = (Φ (k y)).im := by
    obtain ⟨ε, hε, e1⟩ := A.inj
    have h1 : Tendsto (fun y => (Φ (k y)).im) (𝓝[>] u) (𝓝 0) :=
      (Ct.im_low R.hol (fun w hw => R.bij.mapsTo hw) R.bot (x₀ := ξ) ⟨by linarith [hξ.1],
          by linarith [hξ.2]⟩).comp (tendsto_nhdsWithin_iff.2 ⟨k4, hev.mono fun y hy => (k2
          hy).2.1⟩)
    have := left_nhdsWithin_Ioo_neBot G.lt
    obtain ⟨y₀, h2, h3, h4⟩ := (hev.and ((h1.eventually (gt_mem_nhds hε)).and (w3.eventually
        (gt_mem_nhds hε)))).exists
    have hP : ∀ y ∈ Ioo u v, P a.e (w y) = P a.e (Φ (k y)) := fun y hy => by rw [← HP.comp _ (w2 y
        hy), ← HP.comp _ (R.bij.mapsTo (k2 hy)), ← w5 y hy, ← k3 y hy]
    obtain ⟨n, hn⟩ := e1 _ (R.bij.mapsTo (k2 h2)) _ (w2 _ h2) h3 h4 (hP y₀ h2).symm
    have h5 := A.uniq isPreconnected_Ioo w1 (g := fun y => Φ (k y) + n) ((R.hol.continuousOn.comp
        k1 k2).add continuousOn_const) w2
      (fun y hy => (hP y hy).trans (per_int A.period n _ (R.bij.mapsTo (k2 hy))).symm) h2 hn
    exact fun y hy => by rw [h5 y hy]; simp
  have hlen : 1 ≤ κ.len ((Bx W).indicator 1) := by
    refine len_ge (α := 0) (β := W) (ξ := ξ) κ k4 (fun y hy => (k2 hy).2) (fun y hy h1 => ?_)
        fun h1 => ?_
    · change (k y).re ∉ Ioo 0 W at h1
      change 1 ≤ |(k y).re - ξ|
      rcases le_or_gt (k y).re 0 with h2 | h2
      · exact le_abs.2 (.inr (by linarith [hξ.1]))
      · have h3 : W ≤ (k y).re := by by_contra! h3; exact h1 ⟨h2, h3⟩
        exact le_abs.2 (.inl (by linarith [hξ.2]))
    · change Tendsto (fun y => (k y).im) (𝓝[<] v) (𝓝 1)
      have hev' : ∀ᶠ y in 𝓝[<] v, y ∈ Ioo u v := Ioo_mem_nhdsLT G.lt
      obtain ⟨Ψ, -, -, p3, p4⟩ := rect_im (T.holes 0) hA R
      refine to_roof hA R (hev'.mono fun y hy => ⟨h1 y hy, (k2 hy).2⟩) ?_
      have h2 := (p3.comp (tendsto_far.2 ⟨w4, hev'.mono w2⟩)).mul_const (h a.e)
      rw [one_mul] at h2
      refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds (hev'.mono fun y hy
          => ?_) (hev'.mono fun y hy => (w2 y hy).2.le)).congr' (hev'.mono him)
      exact (le_div_iff₀ hh).1 (p4 _ (w2 y hy))
  refine hlen.trans (le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo le_rfl G.v_le)))
  refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
  change (Bx W).indicator 1 (k y) * ENNReal.ofReal ‖(deriv (fun w => Pt (Φ w)) (k y))⁻¹ * g.γ' y‖
      ≤ _
  by_cases hy' : k y ∈ Bx W
  · rw [indicator_of_mem hy', k3 y hy, indicator_of_mem (mem_image_of_mem (fun w => Pt (Φ w))
      hy'), hi.leftInvOn_invFunOn hy', norm_mul, norm_inv, ENNReal.ofReal_mul (by positivity)]
    simp
  · rw [indicator_of_notMem hy', zero_mul]; exact zero_le

omit [NeZero p] T hA in
/-- the point where the first part ends is not in the rectangle -/
lemma end_off (R : Fl.Rect a W Φ) {t : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs t a Pt)
    {c₁ g : Cv} {u v : ℝ} (G : Good U C fs is t a Pt c₁ g u v) (hu : g.a < u) :
    g.γ u ∉ (fun w => Pt (Φ w)) '' Bx W :=
  by
  rintro ⟨z, hz, e⟩
  obtain ⟨x, -, h1⟩ := mem_iUnion₂.1 (G.at_u hu)
  exact
    (HP.maps (R.bij.mapsTo (Bx_sub_Qd _ hz))).2
      (by have := (connectedComponentIn_subset _ _ h1).2; rwa [← e] at this)

end

/-- **F1** (`BlueV.Lem1`; `DL-bridge.md`, Lemma 1). -/
theorem lem1 (c : ℂ) (n : ℕ → ℕ) (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ)
    (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (a : Arc P h) (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ) :
    Stage c n J l p U C L Y pr fs is →
      (∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) →
        0 < δ →
          δ < 1 / 8 →
            6 / δ ≤ W →
              Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X →
                ∀ s,
                  s = 1 ∨ s = s0 (n (l + 1) / n l) →
                    ∀ Pt,
                      Lifted U C L fs (s * p) a Pt →
                        (∀ x ∈ X,
                            ∀ c₁,
                              Leaf (fun w => P a.e (Φ w)) x c₁ →
                                ∃ g u v, Good U C fs is (s * p) a Pt c₁ g u v) →
                          ENNReal.ofReal ((1 - 2 * δ) * W) ≤
                              pw (Gd p U C fs is h P a W Φ X s Pt) ∧
                            DifferentiableOn ℂ (fun w => Pt (Φ w)) (Bx W) ∧
                              InjOn (fun w => Pt (Φ w)) (Bx W) ∧
                                ∀ x ∈ X,
                                  ∀ c₁,
                                    Leaf (fun w => P a.e (Φ w)) x c₁ →
                                      ∀ g u v,
                                        Good U C fs is (s * p) a Pt c₁ g u v →
                                          Bf a W Φ Pt g u v →
                                            (g.a < u →
                                                g.γ u ∉ (fun w => Pt (Φ w)) '' Bx W) ∧
                                              1 ≤
                                                ∫⁻ y in Ioo u g.b,
                                                  ((fun w => Pt (Φ w)) '' Bx W).indicator
                                                      (fun w =>
                                                        ENNReal.ofReal
                                                          ‖deriv (fun w => Pt (Φ w))
                                                                (Function.invFunOn
                                                                  (fun w => Pt (Φ w)) (Bx W)
                                                                  w)‖⁻¹)
                                                      (g.γ y) *
                                                    ENNReal.ofReal ‖g.γ' y‖ :=
  by
  intro Z hA hδ _ hW Hw s _ Pt HP HG
  obtain ⟨h1, -, h3⟩ := q_facts Z.tower hA Hw.rect HP
  exact
    ⟨gd_width Z.tower hA hδ hW Hw HP HG, h1.mono (Bx_sub_Qd W), h3,
      fun x _ c₁ _ g u v G hB => ⟨end_off Hw.rect HP G, mid_len Z.tower hA Hw.rect HP G hB⟩⟩

end MLC.Wz
