/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WdC
public import LeanPool.MandelbrotLocalConnectivity.WdB

/-!
# Local widths in a filled cover, upper bound: `W_i(𝕍) ≤ W_i(V) + W(𝕍 ∖ B)`

`notes-review/DL-depth.md`, Lemma 2; `Bounds-blueprint.md`, D2. A third proof, without extremal
length, harmonic measure or sums over fibres. `P₁ : S h₁ → 𝕍 ∖ C`, `P₂ : S h₂ → V ∖ 𝔅ⁿ` are the
annular covers
at `C_i`, `E₃ : S m → 𝕍 ∖ C_i` is the chart of the *annulus* `𝕍 ∖ C_i`; `T : S h₁ → S h₂` and `T₃
: S h₁ → S m` are the lifts of `ρ` and of the inclusion, both of degree one.

* `h ≤ m`: the annulus `𝕍 ∖ B` turns once around `C_i` (`turn_le`).
* **`Im z / h₁ ≤ Im T z / h₂ + Im T₃ z / m`** (in `widthUp`), by the maximum principle: near the
  upper line `P₁ z` tends to `∂𝕍`, and then `Im T₃ z → m`; or it does not, and then `Im T z → h₂`
  (`Su.top`; this uses that
  `T` is injective, `lift_inj`).
* The mean over a period of `Im T`, `Im T₃` at the height `y` is `y`. So `1/h₁ ≤ 1/h₂ + 1/m ≤ 1/h₂
  + 1/h` (`widthUp`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts
open MLC.Pt (Cont)

/-! ## 1. Two facts on the strip -/

/-- the maximum principle, with bounds near both lines that are uniform -/
lemma strip_max {h : ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (S h))
    (h1 : ∀ z ∈ S h, (G z).im ≤ 1)
    (hb : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ ∨ h - δ < z.im → (G z).im ≤ ε) :
    ∀ z ∈ S h, (G z).im ≤ 0 := by
  intro z hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hd⟩ := hb ε hε
  set a := min z.im (δ / 2) with ha
  set b := max z.im (h - δ / 2) with hbd
  have a0 : 0 < a := lt_min hz.1 (by linarith)
  have az : a ≤ z.im := min_le_left _ _
  have zb : z.im ≤ b := le_max_left _ _
  have bh : b < h := max_lt hz.2 (by linarith)
  rcases (az.trans zb).eq_or_lt with hab | hab
  · refine hd z hz (.inl ?_); have : z.im = a := le_antisymm (by linarith) az
    rw [this]; exact (min_le_right _ _).trans_lt (by linarith)
  let f : ℂ → ℂ := fun z => cexp (-I * G z)
  have hn : ∀ z, ‖f z‖ = rexp (G z).im := fun z => by simp only [f]; rw [norm_exp]; simp
  have hsub : closure (im ⁻¹' Ioo a b) ⊆ S h :=
    by
    rw [closure_preimage_im, closure_Ioo hab.ne]
    exact fun w hw => ⟨a0.trans_le hw.1, hw.2.trans_lt bh⟩
  have hf : DiffContOnCl ℂ f (im ⁻¹' Ioo a b) :=
    DifferentiableOn.diffContOnCl (DifferentiableOn.mono (hG.const_mul _).cexp hsub)
  have h3 :=
    PhragmenLindelof.horizontal_strip (C := rexp ε) (z := z) hf
      ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩ (fun w hw => ?_) (fun w hw => ?_) az zb
  · rw [hn, Real.exp_le_exp] at h3; exact h3
  · refine Asymptotics.IsBigO.of_bound (rexp 1) (Eventually.filter_mono inf_le_right ?_)
    filter_upwards [mem_principal_self _] with w hw
    rw [hn, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
    exact h1 w (hsub (subset_closure hw))
  · rw [hn, Real.exp_le_exp]
    exact
      hd w ⟨by rw [hw]; exact a0, by rw [hw]; linarith⟩
        (.inl (by rw [hw]; exact (min_le_right _ _).trans_lt (by linarith)))
  · rw [hn, Real.exp_le_exp]
    exact
      hd w ⟨by rw [hw]; linarith, by rw [hw]; exact bh⟩
        (.inr (by rw [hw]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)))

/-- the mean over a period: a function `G` with `G (z + 1) = G z + s`, with `Im G ≤ 0`, and `Im G
= 0` on the lower line, has `s ≤ 0` -/
lemma mean_nonpos {h s : ℝ} (hh : 0 < h) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (S h))
    (hp : ∀ z ∈ S h, G (z + 1) = G z + s) (h0 : ∀ z ∈ S h, (G z).im ≤ 0)
    (hl : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → -ε ≤ (G z).im) : s ≤ 0 := by
  by_contra! hs
  obtain ⟨δ, hδ, hd⟩ := hl (s * h / 8) (by positivity)
  set y₁ := min (δ / 2) (h / 8)
  have p1 : 0 < y₁ := lt_min (by linarith) (by linarith)
  have p2 : y₁ ≤ h / 8 := min_le_right _ _
  have p3 : y₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  set g : ℂ → ℂ := fun z => G z - s * z with hg
  have hgd : DifferentiableOn ℂ g (S h) := hG.sub (by fun_prop)
  have mem : ∀ x y : ℝ, 0 < y → y < h → (x + y * I : ℂ) ∈ S h := fun x y k1 k2 => ⟨by simpa using
      k1, by simpa using k2⟩
  have hr := integral_boundary_rect_eq_zero_of_differentiableOn g ((0 : ℝ) + y₁ * I) ((1 : ℝ)
      + (h / 2 : ℝ) * I) (hgd.mono fun z hz => by
    have h2 := (mem_reProdIm.1 hz).2
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at h2
    rw [uIcc_of_le (by linarith)] at h2
    exact ⟨p1.trans_le h2.1, by linarith [h2.2]⟩)
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, add_re, mul_re, sub_self] at hr
  have hv : (∫ y : ℝ in y₁..h / 2, g ((1 : ℝ) + y * I)) = ∫ y : ℝ in y₁..h / 2, g ((0 : ℝ)
      + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    have h3 := hp _ (mem 0 y (p1.trans_le hy.1) (by linarith [hy.2]))
    simp only [hg]
    rw [show ((1 : ℝ) + y * I : ℂ) = (0 : ℝ) + y * I + 1 by push_cast; ring, h3]; ring
  rw [hv, add_sub_cancel_right, sub_eq_zero] at hr
  have hint : ∀ y : ℝ, 0 < y → y < h → IntervalIntegrable (fun x : ℝ => g (x + y * I))
      MeasureTheory.volume 0 1 := fun y k1 k2 =>
    (hgd.continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (x + y * I : ℂ)).continuousOn
        fun x _ => mem x y k1 k2).intervalIntegrable
  have him : ∀ y : ℝ, 0 < y → y < h → (∫ x : ℝ in (0 : ℝ)..1, g (x + y * I)).im =
      ∫ x : ℝ in (0 : ℝ)..1, (g (x + y * I)).im := fun y k1 k2 =>
    (imCLM.intervalIntegral_comp_comm (hint y k1 k2)).symm
  have hii : ∀ y : ℝ, 0 < y → y < h → IntervalIntegrable (fun x : ℝ => (g (x + y * I)).im)
      MeasureTheory.volume 0 1 := fun y k1 k2 =>
    (continuous_im.comp_continuousOn (hgd.continuousOn.comp (by fun_prop : Continuous fun x : ℝ =>
        (x + y * I : ℂ)).continuousOn fun x _ => mem x y k1 k2)).intervalIntegrable
  have gi : ∀ x y : ℝ, (g (x + y * I)).im = (G (x + y * I)).im - s * y := fun x y => by simp [hg]
  have hq1 : -(s * h / 8) - s * y₁ ≤ ∫ x : ℝ in (0 : ℝ)..1, (g (x + y₁ * I)).im := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (intervalIntegrable_const (c := -(s * h / 8) - s * y₁)) (hii y₁ p1 (by linarith))
        fun x _ => by
      rw [gi]; have := hd _ (mem x y₁ p1 (by linarith)) (by simpa using p3); linarith
    simpa using this
  have hq2 : (∫ x : ℝ in (0 : ℝ)..1, (g (x + (h / 2 : ℝ) * I)).im) ≤ -(s * (h / 2)) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one (hii (h / 2)
        (by linarith) (by linarith)) (intervalIntegrable_const (c := -(s * (h / 2)))) fun x _ => by
      rw [gi]; have := h0 _ (mem x (h / 2) (by linarith) (by linarith)); linarith
    simpa using this
  rw [← him y₁ p1 (by linarith), hr, him _ (by linarith) (by linarith)] at hq1
  have := hq1.trans hq2
  have h5 : s * y₁ ≤ s * (h / 8) := by gcongr
  nlinarith [mul_pos hs hh]

/-! ## 2. The setting -/

/-- `P₁`, `P₂` are the annular covers of `D ∖ Bn'` and `V ∖ Bn` at `Ci`, `T` the lift of `ρ`
-/
structure Su (V 𝔅 B : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ)
    (Bn Ci : Set ℂ) (h₁ h₂ : ℝ) (P₁ P₂ T : ℂ → ℂ) (t : ℝ) : Prop where
  F : Fl.Filled V 𝔅 B h P D K' ρ E
  sub : Bn ⊆ 𝔅
  ci : Ci ⊆ Bn ∩ B
  cl : IsClosed Bn
  cont : Cont Ci
  A₁ : Height.AnnularCover D (K' ∩ ρ ⁻¹' Bn) (K' ∩ ρ ⁻¹' Ci) h₁ P₁
  A₂ : Height.AnnularCover V Bn Ci h₂ P₂
  hol : Hol T h₁ h₂
  eq : ∀ z ∈ S h₁, P₂ (T z) = ρ (P₁ z)
  t_pos : 0 < t
  t_le : t ≤ h
  rinj : InjOn ρ (dn K' E t)
  inj : InjOn T (S h₁ ∩ P₁ ⁻¹' dn K' E t)

section
variable {V 𝔅 B : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ} {Bn Ci : Set ℂ}
  {h₁ h₂ : ℝ} {P₁ P₂ T : ℂ → ℂ} {t : ℝ}

/-- the setting exists -/
theorem exists_su (F : Fl.Filled V 𝔅 B h P D K' ρ E) (hBn : Bn ⊆ 𝔅) (hCi : Ci ⊆ Bn ∩ B)
    (hcl : IsClosed Bn) (hc : Cont Ci)
    (A₁ : Height.AnnularCover D (K' ∩ ρ ⁻¹' Bn) (K' ∩ ρ ⁻¹' Ci) h₁ P₁)
    (A₂ : Height.AnnularCover V Bn Ci h₂ P₂) :
    ∃ T t, Su V 𝔅 B h P D K' ρ E Bn Ci h₁ h₂ P₁ P₂ T t :=
  by
  have Y₁ := ac_img A₁
  have Y₂ := ac_img A₂
  obtain ⟨hm₁, -⟩ := A₁.cover
  obtain ⟨hm₂, -⟩ := A₂.cover
  have off : ∀ x ∈ D \ (K' ∩ ρ ⁻¹' Bn), ρ x ∈ V \ Bn := fun x hx =>
    ⟨F.maps hx.1, fun hb => hx.2 ⟨by rw [← F.pre]; exact ⟨hx.1, hBn hb⟩, hb⟩⟩
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  have hci : K' ∩ ρ ⁻¹' Ci ⊆ O := fun x hx => o2 hx.1
  have into : ∀ z ∈ S h₁, ρ (P₁ z) ∈ P₂ '' S h₂ :=
    by
    have hA : IsPreconnected ((fun z => ρ (P₁ z)) '' S h₁) :=
      (convex_S h₁).isPreconnected.image _
        ((F.holo.continuousOn.comp A₁.holo.continuousOn fun z hz => (hm₁ hz).1))
    refine fun z hz =>
      subset_img A₂ hA (by rintro _ ⟨w, hw, rfl⟩; exact off _ (hm₁ hw)) ?_ ⟨z, hz, rfl⟩
    obtain ⟨O₂, q1, q2, q3⟩ := Y₂.onto 1 one_pos
    obtain ⟨ε, hε, k⟩ :=
      Y₁.low (O ∩ ρ ⁻¹' O₂) ((F.holo.mono o3).continuousOn.isOpen_inter_preimage o1 q1)
        fun x hx => ⟨hci hx, q2 hx.2⟩
    have hz₀ : ((min ε h₁ / 2 : ℝ) : ℂ) * I ∈ S h₁ :=
      S_mono (min_le_right _ _) (mid_mem (lt_min hε A₁.pos))
    have hlow : (((min ε h₁ / 2 : ℝ) : ℂ) * I).im < ε :=
      by simp; linarith [min_le_left ε h₁, lt_min hε A₁.pos]
    have h1 := (k _ hz₀ hlow).2
    obtain ⟨w, hw, -, hw'⟩ := q3 _ h1 fun h2 => (off _ (hm₁ hz₀)).2 (hCi h2).1
    exact ⟨_, ⟨_, hz₀, rfl⟩, ⟨w, hw, hw'⟩⟩
  have hdisj : Disjoint Ci (P₂ '' S h₂) :=
    disjoint_left.2 fun x hx ⟨w, hw, e⟩ => (hm₂ hw).2 (e ▸ (hCi hx).1)
  have himg : ρ '' (K' ∩ ρ ⁻¹' Ci) = Ci := by
    rw [image_inter_preimage, F.img]
    exact inter_eq_right.2 (hCi.trans inter_subset_right)
  obtain ⟨T, b, hb, hT⟩ :=
    lift_near Y₁ Y₂ hdisj (F.holo.mono (by rintro _ ⟨w, hw, rfl⟩; exact (hm₁ hw).1))
      (by rintro _ ⟨w, hw, rfl⟩; exact into w hw) o1 hci o4 (F.holo.mono o3)
      (fun z hz => F.imm z (o3 hz)) himg
  obtain ⟨ε, hε, k⟩ := F.e_low O o1 o2
  have hhp := F.ac.h_pos
  set t' := min ε h
  have ht' : 0 < t' := lt_min hε hhp
  have hi : InjOn ρ (dn K' E t') :=
    o4.mono
      (union_subset o2 (by
          rintro _ ⟨z, hz, rfl⟩
          exact k z (S_mono (min_le_right _ _) hz) (hz.2.trans_le (min_le_left _ _))))
  refine
    ⟨T, t' / 2, F, hBn, hCi, hcl, hc, A₁, A₂, hb.hol, hT, half_pos ht',
      (by linarith [min_le_right ε h]),
      hi.mono (union_subset_union_right _ (image_mono (S_mono (by linarith)))), ?_⟩
  obtain ⟨x, hx⟩ := hc.conn.nonempty
  exact
    lift_inj F ⟨x, (hCi hx).2, (hCi hx).1⟩ A₁ A₂ hb.hol.diff.continuousOn
      (fun z hz => hb.hol.maps z hz) hT (half_pos ht') (half_lt_self ht') (min_le_right _ _)
      hi

variable (H : Su V 𝔅 B h P D K' ρ E Bn Ci h₁ h₂ P₁ P₂ T t)
include H

namespace Su

omit H in
lemma shift_mem {m : ℝ} {z : ℂ} (hz : z ∈ S m) (n : ℤ) : z + n ∈ S m :=
  ⟨by simpa using hz.1, by simpa using hz.2⟩

lemma T_int {z : ℂ} (hz : z ∈ S h₁) (n : ℤ) : T (z + n) = T z + n := by
  rw [per_int (f := T) (c := 1) H.hol.period hz]; ring

lemma P₁_int {z : ℂ} (hz : z ∈ S h₁) (n : ℤ) : P₁ (z + n) = P₁ z := by
  rw [per_int (f := P₁) (c := 0) (fun z hz => by rw [H.A₁.period z hz, add_zero]) hz]; ring

lemma P₂_int {z : ℂ} (hz : z ∈ S h₂) (n : ℤ) : P₂ (z + n) = P₂ z := by
  rw [per_int (f := P₂) (c := 0) (fun z hz => by rw [H.A₂.period z hz, add_zero]) hz]; ring

lemma X_open : IsOpen (D \ (K' ∩ ρ ⁻¹' Bn)) := by
  have e : D \ (K' ∩ ρ ⁻¹' Bn) = D ∩ ρ ⁻¹' Bnᶜ := by
    ext x; constructor
    · exact fun hx => ⟨hx.1, fun h1 => hx.2 ⟨H.F.pre ▸ ⟨hx.1, H.sub h1⟩, h1⟩⟩
    · exact fun hx => ⟨hx.1, fun h1 => hx.2 h1.2⟩
  rw [e]; exact H.F.holo.continuousOn.isOpen_inter_preimage H.F.d_open H.cl.isOpen_compl

/-- `T z` is low only if `z` is low, over the neighbourhood of `K'` -/
lemma low_back {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ S h₁, P₁ z ∈ dn K' E t → (T z).im < δ → z.im < ε :=
  by
  have Y₁ := ac_img H.A₁
  have Y₂ := ac_img H.A₂
  obtain ⟨hm₂, -⟩ := H.A₂.cover
  have hdo := dn_open H.F H.t_pos H.t_le
  obtain ⟨ε₂, e2, i2⟩ := Y₂.inj
  obtain ⟨d, hd, hd'⟩ := H.hol.lower (ε₂ / 2) (half_pos e2)
  obtain ⟨O₁, o1, o2, o3⟩ := Y₁.onto (min ε d) (lt_min hε hd)
  obtain ⟨ε₄, e4, i4⟩ :=
    Y₂.low (ρ '' (O₁ ∩ dn K' E t))
      (open_img H.F.d_open H.F.holo H.F.imm (o1.inter hdo)
        (inter_subset_right.trans (dn_sub H.F H.t_le)))
      fun x hx => by
      have : x ∈ ρ '' K' := H.F.img ▸ (H.ci hx).2
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, ⟨o2 ⟨hy, hx⟩, .inl hy⟩, rfl⟩
  refine ⟨min ε₂ ε₄, lt_min e2 e4, fun z hz hz' hlow => ?_⟩
  have hw := H.hol.maps z hz
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := i4 _ hw (hlow.trans_le (min_le_right _ _))
  have hun : u ∉ K' ∩ ρ ⁻¹' Ci := fun h1 => (hm₂ hw).2 (H.ci (hu ▸ h1.2)).1
  obtain ⟨z', hz1, hz2, rfl⟩ := o3 u hu1 hun
  obtain ⟨n, hn⟩ :=
    i2 _ (H.hol.maps z' hz1) _ hw
      ((hd' z' hz1 (hz2.trans_le (min_le_right _ _))).trans_lt (by linarith))
      (hlow.trans_le (min_le_left _ _)) (by rw [H.eq z' hz1, hu])
  have h3 : z = z' + n :=
    H.inj ⟨hz, hz'⟩ ⟨shift_mem hz1 n, by rw [mem_preimage, H.P₁_int hz1]; exact hu2⟩
      (by rw [H.T_int hz1, hn])
  rw [h3]; simpa using hz2.trans_le (min_le_left _ _)

/--
**If `T (u n)` stays in the strip modulo `ℤ`, and `P₁ (u n)` in a chart that reaches the
neighbourhood of `K'`, then so does `u n`.**
-/
lemma stuck {C₀ : Set ℂ} (hC : Convex ℝ C₀) {g : ℂ → ℂ} (hg : ContinuousOn g C₀)
    (hgm : MapsTo g C₀ (D \ (K' ∩ ρ ⁻¹' Bn))) {c₀ w' w : ℂ} (hc₀ : c₀ ∈ C₀) (hw' : w' ∈ C₀)
    (hgw : g w' ∈ dn K' E t) {u c : ℕ → ℂ} {k : ℕ → ℤ} (hu : ∀ n, u n ∈ S h₁)
    (hc : ∀ᶠ n in atTop, c n ∈ C₀ ∧ g (c n) = P₁ (u n)) (hcl : Tendsto c atTop (𝓝 c₀))
    (hw : w ∈ S h₂) (hT : Tendsto (fun n => T (u n) + k n) atTop (𝓝 w)) :
    ∃ y < h₁, Tendsto (fun n => (u n).im) atTop (𝓝 y) :=
  by
  have Y₁ := ac_img H.A₁
  have Y₂ := ac_img H.A₂
  obtain ⟨hm₁, -⟩ := H.A₁.cover
  have hTu : ∀ n, T (u n) ∈ S h₂ := fun n => H.hol.maps _ (hu n)
  have hcw : Tendsto c atTop (𝓝[C₀] c₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hcl, hc.mono fun n hn => hn.1⟩
  have hρg : ContinuousOn (fun x => ρ (g x)) C₀ :=
    H.F.holo.continuousOn.comp hg fun x hx => (hgm hx).1
  have ev : ∀ᶠ n in atTop, P₂ (T (u n) + k n) = ρ (g (c n)) :=
    hc.mono fun n hn => by rw [H.P₂_int (hTu n), H.eq _ (hu n), hn.2]
  have hPw : P₂ w = ρ (g c₀) :=
    tendsto_nhds_unique
      (((H.A₂.holo.differentiableAt ((isOpen_S h₂).mem_nhds hw)).continuousAt.tendsto.comp
            hT).congr'
        ev)
      ((hρg c₀ hc₀).tendsto.comp hcw)
  have hgm₂ : MapsTo (fun x => ρ (g x)) C₀ (P₂ '' S h₂) := fun x hx =>
    by
    refine
      subset_img H.A₂ (hC.isPreconnected.image _ hρg) ?_
        ⟨P₂ w, ⟨c₀, hc₀, hPw.symm⟩, w, hw, rfl⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨H.F.maps (hgm hx).1, fun h1 => (hgm hx).2 ⟨H.F.pre ▸ ⟨(hgm hx).1, H.sub h1⟩, h1⟩⟩
  obtain ⟨M, m1, m2, m3, m4⟩ := Y₂.lift _ hC _ hρg hgm₂ c₀ hc₀ w hw hPw
  obtain ⟨N, n1, n2, n3⟩ := Y₂.inj_near hw
  have hMc : ∀ᶠ n in atTop, M (c n) ∈ N :=
    ((m1 c₀ hc₀).tendsto.comp hcw).eventually (by rw [m4]; exact n1.mem_nhds n2)
  have hall :=
    hc.and
      (ev.and (hMc.and (hT.eventually (n1.mem_nhds n2))))
        -- the lifts of `g`
  have hL :
    ∀ n,
      (c n ∈ C₀ ∧ g (c n) = P₁ (u n)) ∧
          P₂ (T (u n) + k n) = ρ (g (c n)) ∧ M (c n) ∈ N ∧ T (u n) + k n ∈ N →
        ∃ L : ℂ → ℂ,
          ContinuousOn L C₀ ∧
            MapsTo L C₀ (S h₁) ∧
              (∀ x ∈ C₀, P₁ (L x) = g x) ∧ L (c n) = u n ∧ ∀ x ∈ C₀, T (L x) + k n = M x :=
    fun n ⟨⟨k1, k2⟩, k3, k4, k5⟩ =>
    by
    have hgm₁ : MapsTo g C₀ (P₁ '' S h₁) := fun x hx =>
      subset_img H.A₁ (hC.isPreconnected.image _ hg)
        (by rintro _ ⟨x, hx, rfl⟩; exact hgm hx) ⟨P₁ (u n), ⟨c n, k1, k2⟩, u n, hu n, rfl⟩
        ⟨x, hx, rfl⟩
    obtain ⟨L, l1, l2, l3, l4⟩ := Y₁.lift _ hC g hg hgm₁ (c n) k1 (u n) (hu n) k2.symm
    refine
      ⟨L, l1, l2, l3, l4,
        Y₂.uniq hC.isPreconnected
          ((H.hol.diff.continuousOn.comp l1 l2).add continuousOn_const) m1
          (fun x hx => shift_mem (H.hol.maps _ (l2 hx)) _) (fun x hx => ?_) k1 ?_⟩
    · rw [H.P₂_int (H.hol.maps _ (l2 hx)), H.eq _ (l2 hx), l3 x hx, m3 x hx]
    · rw [l4]; exact n3 k5 k4 (by rw [k3, m3 _ k1])
  obtain ⟨m, hm⟩ := hall.exists
  obtain ⟨L, l1, l2, l3, -, l5⟩ := hL m hm
  refine
    ⟨(L c₀).im, (l2 hc₀).2,
      ((continuous_im.tendsto _).comp ((l1 c₀ hc₀).tendsto.comp hcw)).congr'
        (hall.mono fun n hn => ?_)⟩
  obtain ⟨L', l1', l2', l3', l4', l5'⟩ := hL n hn
  have e1 : L' w' + k n = L w' + k m :=
    H.inj ⟨shift_mem (l2' hw') _, by rw [mem_preimage, H.P₁_int (l2' hw'), l3' _ hw']; exact hgw⟩
      ⟨shift_mem (l2 hw') _, by rw [mem_preimage, H.P₁_int (l2 hw'), l3 _ hw']; exact hgw⟩
      (by rw [H.T_int (l2' hw'), H.T_int (l2 hw'), l5' _ hw', l5 _ hw'])
  have e2 :=
    Y₁.uniq hC.isPreconnected (f := fun x => L' x + k n) (g := fun x => L x + k m)
      (l1'.add continuousOn_const) (l1.add continuousOn_const)
      (fun x hx => shift_mem (l2' hx) _)
      (fun x hx => by rw [H.P₁_int (l2' hx), H.P₁_int (l2 hx), l3' x hx, l3 x hx]) hw' e1
      (c n) hn.1.1
  have e3 := congrArg im e2
  simp only [add_im, intCast_im, add_zero, l4'] at e3
  exact e3.symm

/-- the case of a convergent sequence -/
lemma no_stuck {u : ℕ → ℂ} {k : ℕ → ℤ} {ζ w : ℂ} (hu : ∀ n, u n ∈ S h₁)
    (hi : Tendsto (fun n => (u n).im) atTop (𝓝 h₁)) (hζ : ζ ∈ D)
    (hP : Tendsto (fun n => P₁ (u n)) atTop (𝓝 ζ)) (h0 : 0 ≤ w.im) (h2 : w.im < h₂)
    (hT : Tendsto (fun n => T (u n) + k n) atTop (𝓝 w)) : False :=
  by
  have Y₂ := ac_img H.A₂
  obtain ⟨hm₂, -⟩ := H.A₂.cover
  have hρ : Tendsto (fun n => ρ (P₁ (u n))) atTop (𝓝 (ρ ζ)) :=
    (H.F.holo.differentiableAt (H.F.d_open.mem_nhds hζ)).continuousAt.tendsto.comp hP
  have hTi : Tendsto (fun n => (T (u n)).im) atTop (𝓝 w.im) :=
    ((continuous_im.tendsto _).comp hT).congr fun n => by simp
  have hdo := dn_open H.F H.t_pos H.t_le
  rcases h0.eq_or_lt with h0 | h0
  · have h3 : ρ ζ ∈ Ci := by
      by_contra h3
      obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 H.cont.cpt.isClosed.isOpen_compl _ h3
      obtain ⟨ε, hε, l⟩ :=
        Y₂.low (closedBall (ρ ζ) (r / 2))ᶜ isClosed_closedBall.isOpen_compl fun x hx hx' =>
          hr' (closedBall_subset_ball (half_lt_self hr) hx') hx
      rw [← h0] at hTi
      obtain ⟨n, n1, n2⟩ :=
        ((hTi.eventually (gt_mem_nhds hε)).and
            (hρ.eventually (closedBall_mem_nhds _ (half_pos hr)))).exists
      exact l _ (H.hol.maps _ (hu n)) n1 (by rw [H.eq _ (hu n)]; exact n2)
    have h4 : ζ ∈ dn K' E t := .inl (H.F.pre ▸ ⟨hζ, H.F.k_sub (H.ci h3).2⟩)
    obtain ⟨δ, hδ, l⟩ := H.low_back (half_pos H.A₁.pos)
    rw [← h0] at hTi
    obtain ⟨n, n1, n2, n3⟩ :=
      ((hTi.eventually (gt_mem_nhds hδ)).and
          ((hP.eventually (hdo.mem_nhds h4)).and
            (hi.eventually (lt_mem_nhds (half_lt_self H.A₁.pos))))).exists
    exact absurd (l _ (hu n) n2 n1) (not_lt.2 n3.le)
  · have hw : w ∈ S h₂ := ⟨h0, h2⟩
    have hPw : P₂ w = ρ ζ :=
      tendsto_nhds_unique
        (((H.A₂.holo.differentiableAt ((isOpen_S h₂).mem_nhds hw)).continuousAt.tendsto.comp
              hT).congr
          fun n => by
            simp only [comp_apply]
            rw [H.P₂_int (H.hol.maps _ (hu n)), H.eq _ (hu n)])
        hρ
    have hζX : ζ ∈ D \ (K' ∩ ρ ⁻¹' Bn) := ⟨hζ, fun h1 => (hm₂ hw).2 (hPw ▸ h1.2)⟩
    have fin : ∀ y < h₁, ¬Tendsto (fun n => (u n).im) atTop (𝓝 y) := fun y hy h1 =>
      hy.ne (tendsto_nhds_unique h1 hi)
    by_cases hζK : ζ ∈ K'
    · obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 (H.X_open.inter hdo) ζ ⟨hζX, .inl hζK⟩
      obtain ⟨y, y1, y2⟩ :=
        H.stuck (convex_ball ζ r) continuousOn_id (fun x hx => (hr' hx).1)
          (mem_ball_self hr) (mem_ball_self hr) (.inl hζK) hu
          ((hP.eventually (ball_mem_nhds ζ hr)).mono fun n hn => ⟨hn, rfl⟩) hP hw hT
      exact fin y y1 y2
    · obtain ⟨c₀, hc₀, rfl⟩ := H.F.e_onto' hζ hζK
      obtain ⟨N, n1, n2, n3, n4⟩ :=
        Fl.inj_near (isOpen_S h) H.F.e_holo hc₀ (H.F.e_deriv hc₀)
      obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv n1 (H.F.e_holo.mono n3) n4
      have hcm : E c₀ ∈ E '' N := ⟨c₀, n2, rfl⟩
      have hlow : ((t / 2 : ℝ) : ℂ) * I ∈ S t := mid_mem H.t_pos
      obtain ⟨y, y1, y2⟩ :=
        H.stuck (convex_S h) H.F.e_holo.continuousOn
          (fun x hx => ⟨(H.F.e_maps hx).1, fun h1 => (H.F.e_maps hx).2 h1.1⟩) hc₀
          (S_mono H.t_le hlow) (.inr ⟨_, hlow, rfl⟩) hu (c := fun n => σ (P₁ (u n)))
          ((hP.eventually (s1.mem_nhds hcm)).mono fun n hn => ⟨n3 (s3 hn), s4 _ hn⟩)
          (by
            have := ((s2.differentiableAt (s1.mem_nhds hcm)).continuousAt.tendsto.comp hP);
            rwa [s5 c₀ n2] at this)
          hw hT
      exact fin y y1 y2

omit H in
/--
a sequence in a strip that does not tend to the upper line converges modulo `ℤ`, on a subsequence
-/
lemma subseq {m : ℝ} {v : ℕ → ℂ} (hv : ∀ n, v n ∈ S m)
    (hn : ¬Tendsto (fun n => (v n).im) atTop (𝓝 m)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ → ℤ) (w : ℂ),
      StrictMono φ ∧ 0 ≤ w.im ∧ w.im < m ∧ Tendsto (fun n => v (φ n) + k n) atTop (𝓝 w) :=
  by
  obtain ⟨δ, hδ, hf⟩ : ∃ δ < m, ∃ᶠ n in atTop, (v n).im ≤ δ :=
    by
    by_contra! hcon
    refine
      hn
        (tendsto_order.2
          ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (hv n).2.trans ha⟩)
    exact hcon a ha
  obtain ⟨φ, f1, f2⟩ := extraction_of_frequently_atTop hf
  choose k hk using fun n => exists_red (v (φ n))
  obtain ⟨w, hw, ψ, p1, p2⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc :
          IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc 0 δ)).tendsto_subseq
      (x := fun n => v (φ n) + k n) fun n =>
      mem_reProdIm.2 ⟨hk n, by simpa using (hv (φ n)).1.le, by simpa using f2 n⟩
  exact
    ⟨φ ∘ ψ, k ∘ ψ, w, f1.comp p1, (mem_reProdIm.1 hw).2.1,
      (mem_reProdIm.1 hw).2.2.trans_lt hδ, p2⟩

/-- **Near the upper line `T` is near the upper line, or `P₁` is near the boundary of `D`.**
-/
theorem top {u : ℕ → ℂ} {ζ : ℂ} (hu : ∀ n, u n ∈ S h₁)
    (hi : Tendsto (fun n => (u n).im) atTop (𝓝 h₁)) (hζ : ζ ∈ D)
    (hP : Tendsto (fun n => P₁ (u n)) atTop (𝓝 ζ)) :
    Tendsto (fun n => (T (u n)).im) atTop (𝓝 h₂) :=
  by
  by_contra hcon
  obtain ⟨φ, k, w, f1, w1, w2, f2⟩ :=
    subseq (v := fun n => T (u n)) (fun n => H.hol.maps _ (hu n)) hcon
  exact
    H.no_stuck (u := u ∘ φ) (fun n => hu _) (hi.comp f1.tendsto_atTop) hζ
      (hP.comp f1.tendsto_atTop) w1 w2 f2

/-! ## 3. The annulus `D ∖ Ci` -/

/-- the strip chart of `D ∖ K'` as an annular cover -/
lemma e_ac : AC K' (D \ K') E h where
  h_pos := H.F.ac.h_pos
  diff := H.F.e_holo
  maps _ hz := H.F.e_maps hz
  deriv_ne _ hz := H.F.e_deriv hz
  period := H.F.e_per
  surj y hy := H.F.e_onto' hy.1 hy.2
  low := H.F.e_low
  inj := ⟨h, H.F.ac.h_pos, fun z hz w hw _ _ e => H.F.e_inj z hz w hw e⟩
  onto t
    ht := by
    obtain ⟨O, o1, o2, o3⟩ := H.F.e_near ht
    exact ⟨O, o1, o2, o3⟩
  lift C hC g hg hgm y₀ hy a ha
    e :=
    by
    have hρ : ∀ x ∈ C, ρ (g x) ∈ V \ 𝔅 := fun x hx =>
      ⟨H.F.maps (hgm hx).1, fun h1 => (hgm hx).2 (H.F.pre ▸ ⟨(hgm hx).1, h1⟩)⟩
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      H.F.ac.lift C hC (fun x => ρ (g x))
        (H.F.holo.continuousOn.comp hg fun x hx => (hgm hx).1) hρ y₀ hy a ha
        (by rw [← H.F.e_lift a ha, e])
    refine
      ⟨G, g1, g2,
        Fl.lift_uniq H.F.d_open hC.isPreconnected H.F.holo H.F.imm
          (H.F.e_holo.continuousOn.comp g1 g2) hg (fun x hx => (H.F.e_maps (g2 hx)).1)
          (fun x hx => ?_) hy ?_,
        g4⟩
    · rw [H.F.e_lift _ (g2 hx), g3 x hx]
    · rw [g4, e]

lemma cont_ci : Cont (K' ∩ ρ ⁻¹' Ci) :=
  by
  have hD : dn K' E t ⊆ D := dn_sub H.F H.t_le
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ :=
    Fl.exists_inv (dn_open H.F H.t_pos H.t_le) (H.F.holo.mono hD) H.rinj
  have hC : Ci ⊆ ρ '' dn K' E t := fun x hx =>
    by
    have : x ∈ ρ '' K' := H.F.img ▸ (H.ci hx).2
    exact image_mono subset_union_left this
  have e : σ '' Ci = K' ∩ ρ ⁻¹' Ci := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : ρ (σ x) = x := s4 x (hC hx)
      exact
        ⟨H.F.pre ▸ ⟨hD (s3 (hC hx)), by rw [mem_preimage, h1]; exact H.sub (H.ci hx).1⟩, by
          rw [mem_preimage, h1]; exact hx⟩
    · exact fun hy => ⟨ρ y, hy.2, s5 y (.inl hy.1)⟩
  have hi : InjOn σ (ρ '' dn K' E t) := fun x hx y hy h1 => by rw [← s4 x hx, h1, s4 y hy]
  rw [← e]
  refine
    ⟨H.cont.cpt.image_of_continuousOn (s2.continuousOn.mono hC),
      H.cont.conn.image _ (s2.continuousOn.mono hC), ?_,
      H.cont.ntr.image_of_injOn (hi.mono hC)⟩
  exact
    Pt.full_image s1 s2 hi H.cont.cpt hC H.cont.full (Z := K')
      (by rw [e]; exact inter_subset_left)
      (fun y hy => ⟨ρ y, ⟨y, .inl hy, rfl⟩, s5 y (.inl hy)⟩) H.F.full H.F.cpt.isBounded

/--
the annulus `D ∖ Ci` is at least as high as `D ∖ K'`, and `P₁` lifts to it with degree one
-/
theorem ring :
    ∃ (m : ℝ) (R T₃ : ℂ → ℂ),
      Height.AnnularCover D (K' ∩ ρ ⁻¹' Ci) (K' ∩ ρ ⁻¹' Ci) m R ∧
        h ≤ m ∧ Hol T₃ h₁ m ∧ ∀ z ∈ S h₁, R (T₃ z) = P₁ z :=
  by
  have hc := H.cont_ci
  have hKc : Cont K' :=
    ⟨H.F.cpt, H.F.conn, H.F.full,
      by
      obtain ⟨x, hx, y, hy, hxy⟩ := H.F.k_nt
      rw [← H.F.img] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x', hx', y', hy', fun e => hxy (by rw [e])⟩⟩
  have Y₁ := ac_img H.A₁
  obtain ⟨hm₁, -⟩ := H.A₁.cover
  obtain ⟨m, R, A, B'⟩ :=
    Pw.exists_annular_family H.F.d_open H.F.d_conn H.F.bdd (ι := Unit) (K := fun _ =>
      K' ∩ ρ ⁻¹' Ci) (fun _ => hc.cpt) (fun _ => hc.conn) (fun _ => hc.full)
      (fun _ => hc.ntr) (fun i j hij => absurd rfl hij)
      (fun _ => inter_subset_left.trans H.F.sub) ()
  rw [iUnion_const] at A B'
  obtain ⟨W, w1, w2, w3⟩ := Bus.exists_nd hKc H.F.d_open H.F.sub
  obtain ⟨φ, Θ, X⟩ := Pt.hER K' hKc.cpt hKc.conn hKc.full hKc.ntr
  obtain ⟨q, hq⟩ := hc.conn.nonempty
  obtain ⟨G, g1, g2, g3⟩ :=
    FunnelFacts.AC_turn H.e_ac X disjoint_sdiff_right
      (by rw [union_sdiff_cancel H.F.sub]; exact H.F.d_open) hq.1
  have h1 :=
    turn_le A hc Subset.rfl w1 (inter_subset_left.trans w2) (sdiff_subset_sdiff_left w3)
      H.F.ac.h_pos H.F.e_holo
      (fun z hz => ⟨(H.F.e_maps hz).1, fun h => (H.F.e_maps hz).2 h.1⟩) H.F.e_per
      (H.F.e_low W w1.opn w2) hq g1 g2 g3
  have hsub : P₁ '' S h₁ ⊆ D \ (K' ∩ ρ ⁻¹' Ci) := by rintro _ ⟨z, hz, rfl⟩; exact ⟨(hm₁ hz).1,
      fun h => (hm₁ hz).2 ⟨h.1, (H.ci h.2).1⟩⟩
  obtain ⟨J, b, hb, hJ⟩ :=
    lift_near Y₁ B' disjoint_sdiff_right (g := id) differentiableOn_id hsub isOpen_univ
      (subset_univ _) (injOn_id _) differentiableOn_id (fun z _ => by simp) (image_id _)
  exact ⟨m, R, J, A, h1, hb.hol, hJ⟩

end Su
end

/-! ## 4. The upper bound -/

/-- **[Dep, Lemma 2], upper half: `W_i(𝕍) ≤ W_i(V) + W(𝕍 ∖ B)`.** `Bn` = the union of the islands
of level `n`, `Ci ⊆ B` one of them. -/
theorem widthUp {V 𝔅 B : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ} {Bn Ci : Set ℂ}
    {h₁ h₂ : ℝ} {P₁ P₂ : ℂ → ℂ} (F : Fl.Filled V 𝔅 B h P D K' ρ E) (hBn : Bn ⊆ 𝔅)
    (hCi : Ci ⊆ Bn ∩ B)
    (hcl : IsClosed Bn) (hc : Cont Ci) (A₁ : Height.AnnularCover D (K' ∩ ρ ⁻¹' Bn) (K' ∩ ρ ⁻¹' Ci)
        h₁ P₁) (A₂ : Height.AnnularCover V Bn Ci h₂ P₂) : 1 / h₁ ≤ 1 / h₂ + 1 / h := by
  obtain ⟨T, t, H⟩ := exists_su F hBn hCi hcl hc A₁ A₂
  obtain ⟨m, R, T₃, A₃, hhm, h3, e3⟩ := H.ring
  have Y₃ := ac_img A₃
  have p1 := A₁.pos
  have p2 := A₂.pos
  have p3 := A₃.pos
  have ph := F.ac.h_pos
  obtain ⟨hm₁, -⟩ := A₁.cover
  obtain ⟨hm₃, -⟩ := A₃.cover
  set G : ℂ → ℂ := fun z => z / h₁ - T z / h₂ - T₃ z / m with hG
  have gi : ∀ z, (G z).im = z.im / h₁ - (T z).im / h₂ - (T₃ z).im / m := fun z => by simp only
      [hG, sub_im, div_ofReal_im]
  have hGd : DifferentiableOn ℂ G (S h₁) := ((differentiableOn_id.div_const _).sub
      (H.hol.diff.div_const _)).sub (h3.diff.div_const _)
  have q2 : ∀ z ∈ S h₁, 0 ≤ (T z).im / h₂ := fun z hz => div_nonneg (H.hol.maps z hz).1.le p2.le
  have q3 : ∀ z ∈ S h₁, 0 ≤ (T₃ z).im / m := fun z hz => div_nonneg (h3.maps z hz).1.le p3.le
  have q1 : ∀ z ∈ S h₁, z.im / h₁ ≤ 1 := fun z hz => (div_le_one p1).2 hz.2.le
  -- the values near the upper line
  have up : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h₁, h₁ - δ < z.im → (G z).im ≤ ε := by
    intro ε hε
    by_contra! hcon
    choose u hu hu1 hu2 using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
    have hi : Tendsto (fun n => (u n).im) atTop (𝓝 h₁) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => h₁ - 1 / ((n : ℝ) + 1))
          ?_ tendsto_const_nhds (fun n => (hu1 n).le) fun n => (hu n).2.le
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨ζ, -, φ, f1, f2⟩ := F.bdd.isCompact_closure.tendsto_subseq (x := fun n => P₁ (u n))
        fun n => subset_closure (hm₁ (hu n)).1
    have hi' := hi.comp f1.tendsto_atTop
    have small : ∀ (v : ℕ → ℝ) (a : ℝ), 0 < a → Tendsto v atTop (𝓝 a) → (∀ n, ε < 1 - v n / a)
        → False := fun v a ha hv hn => by
      have h5 : Tendsto (fun n => 1 - v n / a) atTop (𝓝 (1 - a / a)) := tendsto_const_nhds.sub
          (hv.div_const _)
      rw [div_self ha.ne', sub_self] at h5
      obtain ⟨n, h6⟩ := (h5.eventually (gt_mem_nhds hε)).exists
      exact absurd (hn n) (not_lt.2 h6.le)
    by_cases hζ : ζ ∈ D
    · refine small _ h₂ p2 (H.top (u := u ∘ φ) (fun n => hu _) hi' hζ f2) fun n => ?_
      have h5 := hu2 (φ n)
      rw [gi] at h5
      have := q1 _ (hu (φ n)); have := q3 _ (hu (φ n))
      simp only [comp_apply]; linarith
    · refine small (fun n => (T₃ (u (φ n))).im) m p3 ?_ fun n => ?_
      · by_contra hno
        obtain ⟨ψ, k, w, g1, w1, w2, g2⟩ := Su.subseq (v := fun n => T₃ (u (φ n)))
            (fun n => h3.maps _ (hu _)) hno
        have hR : ∀ n, R (T₃ (u (φ (ψ n))) + k n) = P₁ (u (φ (ψ n))) := fun n => by
          rw [per_int (f := R) (c := 0) (fun z hz => by rw [A₃.period z hz, add_zero])
              (h3.maps _ (hu _)), e3 _ (hu _)]; ring
        have f3 : Tendsto (fun n => R (T₃ (u (φ (ψ n))) + k n)) atTop (𝓝 ζ) := (f2.comp
            g1.tendsto_atTop).congr fun n => (hR n).symm
        have hsm : ∀ n, T₃ (u (φ (ψ n))) + k n ∈ S m := fun n => Su.shift_mem (h3.maps _ (hu _)) _
        rcases w1.eq_or_lt with w1 | w1
        · have hci := H.cont_ci
          have hζC : ζ ∉ K' ∩ ρ ⁻¹' Ci := fun h => hζ (F.sub h.1)
          obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hci.cpt.isClosed.isOpen_compl _ hζC
          obtain ⟨ε', hε', l⟩ := Y₃.low (closedBall ζ (r / 2))ᶜ isClosed_closedBall.isOpen_compl
              fun x hx hx' => hr' (closedBall_subset_ball (half_lt_self hr) hx') hx
          have g3 := (continuous_im.tendsto _).comp g2
          rw [← w1] at g3
          obtain ⟨n, n1, n2⟩ := ((g3.eventually (gt_mem_nhds hε')).and (f3.eventually
              (closedBall_mem_nhds _ (half_pos hr)))).exists
          exact l _ (hsm n) n1 n2
        · have hw : w ∈ S m := ⟨w1, w2⟩
          have h5 := tendsto_nhds_unique ((A₃.holo.differentiableAt ((isOpen_S m).mem_nhds
              hw)).continuousAt.tendsto.comp g2) f3
          exact hζ (h5 ▸ (hm₃ hw).1)
      · have h5 := hu2 (φ n)
        rw [gi] at h5
        have := q1 _ (hu (φ n)); have := q2 _ (hu (φ n))
        linarith
  have main : ∀ z ∈ S h₁, (G z).im ≤ 0 := strip_max hGd (fun z hz =>
    by rw [gi]; linarith [q1 z hz, q2 z hz, q3 z hz]) fun ε hε => by
    obtain ⟨δ, hδ, hd⟩ := up ε hε
    refine ⟨min δ (h₁ * ε), by positivity, fun z hz hz' => ?_⟩
    rcases hz' with hz' | hz'
    · rw [gi]
      have : z.im / h₁ ≤ ε := by rw [div_le_iff₀ p1]; linarith [min_le_right δ (h₁ * ε)]
      linarith [q2 z hz, q3 z hz]
    · exact hd z hz (by linarith [min_le_left δ (h₁ * ε)])
  have hs := mean_nonpos (s := 1 / h₁ - 1 / h₂ - 1 / m) p1 hGd (fun z hz => by
      simp only [hG]; rw [H.hol.period z hz, h3.period z hz]; push_cast; ring) main fun ε hε => by
    obtain ⟨d2, a2, b2⟩ := H.hol.lower (h₂ * (ε / 2)) (by positivity)
    obtain ⟨d3, a3, b3⟩ := h3.lower (m * (ε / 2)) (by positivity)
    refine ⟨min d2 d3, lt_min a2 a3, fun z hz hz' => ?_⟩
    have c2 : (T z).im / h₂ ≤ ε / 2 := by rw [div_le_iff₀ p2]; linarith [b2 z hz (hz'.trans_le
        (min_le_left _ _))]
    have c3 : (T₃ z).im / m ≤ ε / 2 := by rw [div_le_iff₀ p3]; linarith [b3 z hz (hz'.trans_le
        (min_le_right _ _))]
    rw [gi]; linarith [div_nonneg hz.1.le p1.le]
  have := one_div_le_one_div_of_le ph hhm
  linarith

end MLC.Wd
