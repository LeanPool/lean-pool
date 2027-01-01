/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuA
public import LeanPool.MandelbrotLocalConnectivity.Crossing

/-!
# Waves, E5, part A: the ends of ONE curve in a strip

`notes-review/WaveBd-blueprint.md`, section 5. `Q` is a bounded holomorphic function on the strip
`S h`, `k` a curve of the strip that goes to the lower line, and `Q ∘ k` converges to `p`.

* `thin_zero`: if `Q` is close to `p` on connected sets that are arbitrarily low and go from `Re ≤
  c` to `Re ≥ d`, then `Q = p` between `c` and `d` (maximum principle above such a set);
* **`land_real`**: so `k` converges to a real point, if `Q` has the period 1 and is not constant.
  No length of `k` is used.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5
open MLC.Funnel

/-- the weight: `0` on three sides of the rectangle `(c, d) × (0, H)`, positive inside -/
lemma wt_re (c L H : ℝ) (z : ℂ) :
    (-I * Complex.cos (π * (z - c) / L - I * (π * H / L))).re =
      Real.sin (π * (z.re - c) / L) * Real.sinh (π * (H - z.im) / L) :=
  by
  have e :
    (π * (z - c) / L - I * (π * H / L) : ℂ) =
      ((π * (z.re - c) / L : ℝ) : ℂ) + ((-(π * (H - z.im) / L) : ℝ) : ℂ) * I :=
    by
    conv_lhs => rw [← re_add_im z]
    push_cast; ring
  rw [e, Complex.cos_add_mul_I]
  simp only [← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh, neg_mul, neg_re,
    sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_re]
  rw [Real.sinh_neg]; ring

/-- a low connected set separates the points above it from the points below it -/
lemma low_sep {K Ω : Set ℂ} {H : ℝ} (hK : IsCompact K) (hKc : IsConnected K) {z₀ z₁ : ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h0 : z₀ ∈ Ω) (h1 : z₁ ∈ Ω) (hd : Disjoint K Ω)
    (hb : ∀ z ∈ Ω, 0 < z.im ∧ z.im < H ∧ (∃ w ∈ K, w.re ≤ z.re) ∧ ∃ w ∈ K, z.re ≤ w.re)
    (hK0 : ∀ z ∈ K, 0 < z.im ∧ z.im < z₀.im) (hz : ∀ z ∈ K, z₁.im < z.im) : False :=
  by
  obtain ⟨wa, ha, ha'⟩ := hK.exists_isMinOn hKc.nonempty continuous_re.continuousOn
  obtain ⟨wb, hb1, hb'⟩ := hK.exists_isMaxOn hKc.nonempty continuous_re.continuousOn
  have bx : ∀ z ∈ Ω, wa.re ≤ z.re ∧ z.re ≤ wb.re := fun z hz =>
    by
    obtain ⟨-, -, ⟨w, hw, h2⟩, w', hw', h3⟩ := hb z hz
    exact ⟨(ha' hw : wa.re ≤ w.re).trans h2, h3.trans (hb' hw' : w'.re ≤ wb.re)⟩
  have hH := (hb z₀ h0).2.1
  set S' : Set ℂ :=
    Ω ∪
      ({z | z.re = z₁.re ∧ z.im ∈ Icc 0 z₁.im} ∪
        {z | z.re = z₀.re ∧ z.im ∈ Icc z₀.im H}) with
    hS'
  have j1 : JoinedIn S' ⟨z₁.re, 0⟩ z₁ :=
    by
    have :=
      Crossing.vertical (S := S') (x := z₁.re) (y₁ := 0) (y₂ := z₁.im) (hb z₁ h1).1.le
        fun y hy => .inr (.inl ⟨rfl, hy⟩)
    exact this
  have j2 : JoinedIn S' z₁ z₀ :=
    (((hΩ.isConnected_iff_isPathConnected.1 ⟨⟨_, h0⟩, hΩc⟩).joinedIn _ h1 _ h0)).mono
      subset_union_left
  have j3 : JoinedIn S' z₀ ⟨z₀.re, H⟩ :=
    by
    have :=
      Crossing.vertical (S := S') (x := z₀.re) (y₁ := z₀.im) (y₂ := H) hH.le fun y hy =>
        .inr (.inr ⟨rfl, hy⟩)
    exact this
  obtain ⟨z, hz1, hz2⟩ :=
    Crossing.crossing (a := wa.re) (b := wb.re) (c := 0) (d := H) hKc.isPreconnected
      (fun z hz => ⟨⟨ha' hz, hb' hz⟩, (hK0 z hz).1.le, ((hK0 z hz).2.trans hH).le⟩)
      ⟨wa, ha, rfl⟩ ⟨wb, hb1, rfl⟩ (S := S')
      (by
        rintro z (hz | ⟨e, hz⟩ | ⟨e, hz⟩)
        · exact ⟨bx z hz, (hb z hz).1.le, (hb z hz).2.1.le⟩
        · exact ⟨by rw [mem_preimage, e]; exact bx _ h1, hz.1, hz.2.trans (hb _ h1).2.1.le⟩
        · exact ⟨by rw [mem_preimage, e]; exact bx _ h0, (hb _ h0).1.le.trans hz.1, hz.2⟩)
      (x := ⟨z₁.re, 0⟩) (y := ⟨z₀.re, H⟩) rfl rfl ((j1.trans j2).trans j3)
  rcases hz2 with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact disjoint_left.1 hd hz1 h
  · exact absurd (hz z hz1) (not_lt.2 h.2)
  · exact absurd (hK0 z hz1).2 (not_lt.2 h.1)

/-- **The maximum principle above low sets.** -/
theorem thin_zero {Q : ℂ → ℂ} {p : ℂ} {h H c d B : ℝ} (hd : DifferentiableOn ℂ Q (S h))
    (hB : ∀ z ∈ S h, ‖Q z - p‖ ≤ B) (hcd : c < d) (hH : H < h)
    (hK : ∀ η > 0, ∀ δ > 0, ∃ K, IsCompact K ∧ IsConnected K ∧ (∀ z ∈ K, 0 < z.im ∧ z.im < δ ∧ ‖Q
        z - p‖ ≤ η) ∧ (∃ z ∈ K, z.re ≤ c) ∧ ∃ z ∈ K, d ≤ z.re)
    {z₀ : ℂ} (h1 : z₀.re ∈ Ioo c d) (h2 : z₀.im ∈ Ioo 0 H) : Q z₀ = p := by
  by_contra hne
  have hA : 0 < ‖Q z₀ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hπ := Real.pi_pos
  have hL : 0 < d - c := sub_pos.2 hcd
  have hB0 : 0 < B := hA.trans_le (hB z₀ ⟨h2.1, h2.2.trans hH⟩)
  set Wt : ℂ → ℂ := fun z => -I * Complex.cos (π * (z - c) / (d - c : ℝ) - I * (π * H / (d - c :
      ℝ))) with hW
  have hre : ∀ z, (Wt z).re = Real.sin (π * (z.re - c) / (d - c)) * Real.sinh (π * (H - z.im)
      / (d - c)) := fun z => wt_re c (d - c) H z
  set M := Real.sinh (π * H / (d - c)) with hM
  have hle : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ H → (Wt z).re ≤ M := fun z z1 z2 => by
    rw [hre]
    have a1 : 0 ≤ Real.sinh (π * (H - z.im) / (d - c)) := Real.sinh_nonneg_iff.2 (div_nonneg
        (mul_nonneg hπ.le (by linarith)) hL.le)
    have a2 : Real.sinh (π * (H - z.im) / (d - c)) ≤ M := Real.sinh_le_sinh.2
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hπ.le) hL.le)
    exact (mul_le_of_le_one_left a1 (Real.sin_le_one _)).trans a2
  have hpos : 0 < (Wt z₀).re := by
    rw [hre]
    refine mul_pos (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hπ (by linarith [h1.1])) hL)
        ?_) (Real.sinh_pos_iff.2 (div_pos (mul_pos hπ (by linarith [h2.2])) hL))
    rw [div_lt_iff₀ hL]; exact mul_lt_mul_of_pos_left (by linarith [h1.2]) hπ
  -- the exponent
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ B * Real.exp (-(N * (Wt z₀).re)) < ‖Q z₀ - p‖ := by
    have t1 : Tendsto (fun N : ℝ => B * Real.exp (-(N * (Wt z₀).re))) atTop (𝓝 (B * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)).const_mul B
    rw [mul_zero] at t1
    obtain ⟨N, h3, h4⟩ := ((eventually_ge_atTop 0).and (t1.eventually_lt_const hA)).exists
    exact ⟨N, h3, h4⟩
  obtain ⟨K, k1, k2, k3, ⟨wa, k4, k4'⟩, wb, k5, k5'⟩ := hK (B * Real.exp (-(N * M)))
      (by positivity) z₀.im h2.1
  set R : Set ℂ := Ioo c d ×ℂ Ioo 0 H with hR
  have hRo : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  set E : Set ℂ := K ∪ Rᶜ with hE
  have hEc : IsClosed E := k1.isClosed.union hRo.isClosed_compl
  have hz0E : z₀ ∈ Eᶜ := by
    rintro (h | h)
    · exact absurd (k3 _ h).2.1 (lt_irrefl _)
    · exact h ⟨h1, h2⟩
  set Ω := connectedComponentIn Eᶜ z₀ with hΩ
  have hΩo : IsOpen Ω := hEc.isOpen_compl.connectedComponentIn
  have hΩE : Ω ⊆ Eᶜ := connectedComponentIn_subset _ _
  have hΩR : Ω ⊆ R := fun z hz => by by_contra h; exact hΩE hz (.inr h)
  have hz0 : z₀ ∈ Ω := mem_connectedComponentIn hz0E
  obtain ⟨wm, wm1, wm2⟩ := k1.exists_isMinOn k2.nonempty continuous_im.continuousOn
  have hlow : ∀ z ∈ Ω, wm.im ≤ z.im := fun z hz => by
    by_contra! hlt
    refine low_sep (H := H) (z₀ := z₀) (z₁ := z) k1 k2 hΩo isPreconnected_connectedComponentIn hz0
        hz (disjoint_left.2 fun x hx hx' => hΩE hx' (.inl hx)) (fun w hw => ?_) (fun w hw => ⟨(k3
        w hw).1, (k3 w hw).2.1⟩)
      fun w hw => hlt.trans_le (wm2 hw)
    exact ⟨(hΩR hw).2.1, (hΩR hw).2.2, ⟨wa, k4, k4'.trans (hΩR hw).1.1.le⟩, wb, k5,
        (hΩR hw).1.2.le.trans k5'⟩
  have hcl : ∀ z ∈ closure Ω, z.re ∈ Icc c d ∧ wm.im ≤ z.im ∧ z.im ≤ H := fun z hz => by
    have h3 : IsClosed {z : ℂ | z.re ∈ Icc c d ∧ wm.im ≤ z.im ∧ z.im ≤ H} :=
      (isClosed_Icc.preimage continuous_re).inter ((isClosed_le continuous_const
          continuous_im).inter (isClosed_le continuous_im continuous_const))
    refine closure_minimal (fun w hw => ?_) h3 hz
    exact ⟨⟨(hΩR hw).1.1.le, (hΩR hw).1.2.le⟩, hlow w hw, (hΩR hw).2.2.le⟩
  have hm0 := (k3 wm wm1).1
  have hclS : closure Ω ⊆ S h := fun z hz => ⟨hm0.trans_le (hcl z hz).2.1, (hcl z hz).2.2.trans_lt
      hH⟩
  set F : ℂ → ℂ := fun z => (Q z - p) * exp (N * Wt z) with hF
  have hFn : ∀ z, ‖F z‖ = ‖Q z - p‖ * Real.exp (N * (Wt z).re) :=
      fun z => by rw [hF, norm_mul, norm_exp]; simp
  have hFd : DifferentiableOn ℂ F (closure Ω) := ((hd.mono hclS).sub_const p).mul (by fun_prop)
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Ω) (f := F) (C := B)
      (((isBounded_Ioo c d).reProdIm (isBounded_Ioo 0 H)).subset hΩR) hFd.diffContOnCl (fun z hz
      => by
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    obtain ⟨c1, c2, c3⟩ := hcl z hzc
    rw [hFn]
    have hnInside : z ∉ Ω := fun h => by
      rw [hΩo.frontier_eq] at hz
      exact hz.2 h
    rcases (Wv.clos_comp E z₀ hzc).resolve_left hnInside with h | h
    · calc _ ≤ B * Real.exp (-(N * M)) * Real.exp (N * M) := mul_le_mul (k3 z
        h).2.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle z (hm0.le.trans
        c2) c3) hN0)) (Real.exp_pos _).le (by positivity)
        _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
    · have h0 : (Wt z).re = 0 := by
        rw [hre]
        rcases c1.1.eq_or_lt with e | e
        · rw [← e]; simp
        rcases c1.2.eq_or_lt with e' | e'
        · rw [e', mul_div_assoc, div_self hL.ne', mul_one, Real.sin_pi, zero_mul]
        rcases c3.eq_or_lt with e'' | e''
        · rw [e'']; simp
        · exact absurd ⟨⟨e, e'⟩, hm0.trans_le c2, e''⟩ h
      rw [h0, mul_zero, Real.exp_zero, mul_one]; exact hB z (hclS hzc)) (subset_closure hz0)
  rw [hFn] at key
  have : ‖Q z₀ - p‖ ≤ B * Real.exp (-(N * (Wt z₀).re)) := by rw
    [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact key
  linarith

/--
a bounded function with the period 1 is not close to `p` along a curve that is low and moves by a
fixed distance again and again
-/
lemma no_osc {Q : ℂ → ℂ} {p : ℂ} {h B c d a b : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ Q (S h)) (hB : ∀ z ∈ S h, ‖Q z‖ ≤ B)
    (hp : ∀ z ∈ S h, Q (z + 1) = Q z) (hn : ∃ z ∈ S h, Q z ≠ p) {k : ℝ → ℂ}
    (kc : ContinuousOn k (Ioo a b)) (km : ∀ t ∈ Ioo a b, k t ∈ S h)
    (k0 : Tendsto (fun t => (k t).im) (𝓝[<] b) (𝓝 0))
    (kp : Tendsto (fun t => Q (k t)) (𝓝[<] b) (𝓝 p)) (hcd : c < d) (hab : a < b)
    (H :
      ∀ t₀ ∈ Ioo a b,
        ∃ m : ℤ, ∃ s ∈ Ioo t₀ b, ∃ s' ∈ Ioo t₀ b, (k s).re ≤ c + m ∧ d + m ≤ (k s').re) :
    False := by
  obtain ⟨z₁, hz₁, hne⟩ := hn
  have hS : IsPreconnected (S h) := (CoverFacts.convex_S h).isPreconnected
  have hmem : ((((c + d) / 2 : ℝ) : ℂ) + ((h / 4 : ℝ) : ℂ) * I) ∈ S h :=
    CoverFacts.add_mem_S (by linarith) (by linarith)
  have hbox :
    ∀ᶠ z in 𝓝 ((((c + d) / 2 : ℝ) : ℂ) + ((h / 4 : ℝ) : ℂ) * I),
      z ∈ Ioo c d ×ℂ Ioo 0 (h / 2) :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      ⟨by
        simp only [mem_preimage, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero,
          add_zero];
        constructor <;> linarith, by
        simp only [mem_preimage, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add];
        constructor <;> linarith⟩
  refine
    hne
      (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd (isOpen_S h))
        analyticOnNhd_const hS hmem ?_ hz₁)
  filter_upwards [hbox] with z hz
  refine
    thin_zero (p := p) (B := B + ‖p‖) (H := h / 2) hd
      (fun z hz => (norm_sub_le _ _).trans (add_le_add_left (hB z hz) _)) hcd (by linarith)
      (fun η hη δ hδ => ?_) hz.1 hz.2
  have e1 : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b ∧ (k t).im < δ ∧ ‖Q (k t) - p‖ < η :=
    (show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b from Ioo_mem_nhdsLT hab).and
      ((k0.eventually_lt_const hδ).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 kp).eventually_lt_const hη))
  obtain ⟨t₀, ht₀, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).1 e1
  have ht1 : max t₀ ((a + b) / 2) ∈ Ioo a b :=
    ⟨lt_max_of_lt_right (by linarith), max_lt ht₀ (by linarith)⟩
  obtain ⟨m, s, hs, s', hs', h2, h3⟩ := H _ ht1
  have hsub : uIcc s s' ⊆ Ioo t₀ b := fun u hu =>
    ⟨(lt_min ((le_max_left _ _).trans_lt hs.1) ((le_max_left _ _).trans_lt hs'.1)).trans_le
        hu.1,
      hu.2.trans_lt (max_lt hs.2 hs'.2)⟩
  have hc : ContinuousOn (fun t => k t + ((-m : ℤ) : ℂ)) (uIcc s s') :=
    (kc.mono fun u hu => (h1 (hsub hu)).1).add continuousOn_const
  refine
    ⟨(fun t => k t + ((-m : ℤ) : ℂ)) '' uIcc s s', isCompact_uIcc.image_of_continuousOn hc,
      ⟨nonempty_uIcc.image _, isPreconnected_uIcc.image _ hc⟩, ?_,
      ⟨_, mem_image_of_mem _ left_mem_uIcc, ?_⟩, _, mem_image_of_mem _ right_mem_uIcc, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g1, g2, g3⟩ := h1 (hsub ht)
    have g4 := km t g1
    refine ⟨by simpa using g4.1, by simpa using g2, ?_⟩
    rw [Funnel.per_int (f := Q) (c := 0) (fun z hz => by rw [hp z hz, add_zero]) g4]
    simpa using g3.le
  · simp; linarith
  · simp; linarith

/--
**A curve that goes to the lower line and whose image converges, converges to a real point.**
-/
theorem land_real {Q : ℂ → ℂ} {p : ℂ} {h B a b : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ Q (S h)) (hB : ∀ z ∈ S h, ‖Q z‖ ≤ B)
    (hp : ∀ z ∈ S h, Q (z + 1) = Q z) (hn : ∃ z ∈ S h, Q z ≠ p) {k : ℝ → ℂ} (hab : a < b)
    (kc : ContinuousOn k (Ioo a b)) (km : ∀ t ∈ Ioo a b, k t ∈ S h)
    (k0 : Tendsto (fun t => (k t).im) (𝓝[<] b) (𝓝 0))
    (kp : Tendsto (fun t => Q (k t)) (𝓝[<] b) (𝓝 p)) :
    ∃ x : ℝ, Tendsto k (𝓝[<] b) (𝓝 (x : ℂ)) :=
  by
  have osc := fun (c d : ℝ) (hcd : c < d) =>
    no_osc (c := c) (d := d) hh hd hB hp hn kc km k0 kp hcd hab
  have ev : ∀ t₀ ∈ Ioo a b, ∀ᶠ t in 𝓝[<] b, t ∈ Ioo t₀ b := fun t₀ h0 => Ioo_mem_nhdsLT h0.2
  have mid : ∀ t₀ ∈ Ioo a b, (t₀ + b) / 2 ∈ Ioo t₀ b := fun t₀ h0 =>
    ⟨by linarith [h0.2], by linarith [h0.2]⟩
  have b1 : IsBoundedUnder (· ≤ ·) (𝓝[<] b) fun t => (k t).re :=
    by
    by_contra hcon
    refine osc 0 1 one_pos fun t₀ h0 => ?_
    have h1 : ∃ᶠ t in 𝓝[<] b, ⌈(k ((t₀ + b) / 2)).re⌉ + 1 < (k t).re := fun h2 =>
      hcon ⟨_, eventually_map.2 (h2.mono fun t ht => not_lt.1 ht)⟩
    obtain ⟨s', h3, h4⟩ := (h1.and_eventually (ev t₀ h0)).exists
    exact
      ⟨⌈(k ((t₀ + b) / 2)).re⌉, _, mid t₀ h0, s', h4, by rw [zero_add]; exact Int.le_ceil _,
        by linarith⟩
  have b2 : IsBoundedUnder (· ≥ ·) (𝓝[<] b) fun t => (k t).re :=
    by
    by_contra hcon
    refine osc 0 1 one_pos fun t₀ h0 => ?_
    have h1 : ∃ᶠ t in 𝓝[<] b, (k t).re < ⌊(k ((t₀ + b) / 2)).re⌋ - 1 := fun h2 =>
      hcon ⟨_, eventually_map.2 (h2.mono fun t ht => not_lt.1 ht)⟩
    obtain ⟨s', h3, h4⟩ := (h1.and_eventually (ev t₀ h0)).exists
    exact
      ⟨⌊(k ((t₀ + b) / 2)).re⌋ - 1, s', h4, _, mid t₀ h0, by push_cast; linarith, by
        push_cast; linarith [Int.floor_le (k ((t₀ + b) / 2)).re]⟩
  obtain ⟨x, hx⟩ :=
    tendsto_of_no_upcrossings (f := 𝓝[<] b) (u := fun t => (k t).re) (s := univ) dense_univ
      (fun c _ d _ hcd ⟨h1, h2⟩ =>
        osc c d hcd fun t₀ h0 =>
          by
          obtain ⟨s, h3, h4⟩ := (h1.and_eventually (ev t₀ h0)).exists
          obtain ⟨s', h5, h6⟩ := (h2.and_eventually (ev t₀ h0)).exists
          exact ⟨0, s, h4, s', h6, by simpa using h3.le, by simpa using h5.le⟩)
      b1 b2
  refine ⟨x, ?_⟩
  have h1 :=
    ((continuous_ofReal.tendsto x).comp hx).add
      (((continuous_ofReal.tendsto 0).comp k0).mul_const I)
  simp only [ofReal_zero, zero_mul, add_zero] at h1
  exact h1.congr fun t => re_add_im (k t)

end MLC.Wr5
