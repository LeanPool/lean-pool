/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Crossing
public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.CoverB

/-!
# Waves, E6, part A: a curve cuts the strip

`C` is a curve in the strip `S h` from the real point `m` to the top.

* `Wy.no_cross`: a connected set in the closed strip, below the top, that goes from `Re = -∞` to
  `Re = ∞`, meets the curve or contains its end;
* **`cut`**: its complement in the strip is the disjoint union of two open sets, the left side and
  the right side: real points `x < m` have neighborhoods in the left side, real points `x > m` in
  the right one.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wy
open MLC.Funnel
open scoped Real

/-- **Separation.** -/
lemma no_cross {V : ℝ → ℂ} {h h' : ℝ} {m' : ℝ} (hV : ContinuousOn V (Ioo 0 h))
    (hVS : ∀ y ∈ Ioo 0 h, V y ∈ S h') (h0 : Tendsto V (𝓝[>] 0) (𝓝 (m' : ℂ)))
    (h1 : ∀ ε > 0, ∃ y ∈ Ioo 0 h, h' - ε < (V y).im) {K : Set ℂ} (hK : IsPreconnected K)
    {H : ℝ} (hH : H < h') (hKH : ∀ z ∈ K, 0 ≤ z.im ∧ z.im ≤ H)
    (hl : ∀ R : ℝ, ∃ z ∈ K, z.re ≤ R) (hr : ∀ R : ℝ, ∃ z ∈ K, R ≤ z.re)
    (hKV : ∀ y ∈ Ioo 0 h, V y ∉ K) (hm : (m' : ℂ) ∉ K) : False :=
  by
  have hH0 : 0 ≤ H := by
    obtain ⟨z, hz, -⟩ := hl 0
    exact (hKH z hz).1.trans (hKH z hz).2
  -- The first time at the height `H₁`.
  obtain ⟨H₁, k1, k2⟩ := exists_between hH
  obtain ⟨y₂, hy₂, k3⟩ := h1 (h' - H₁) (by linarith)
  set f := Function.update V 0 (m' : ℂ) with hf
  have f0 : f 0 = m' := Function.update_self ..
  have fV : ∀ y, 0 < y → f y = V y := fun y hy => Function.update_of_ne hy.ne' _ _
  have hfc : ContinuousOn f (Icc 0 y₂) :=
    by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy0
    · rw [ContinuousWithinAt, f0]
      have h3 : Tendsto f (𝓝[>] 0) (𝓝 (m' : ℂ)) :=
        h0.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using (fV y hy).symm)
      have h4 : Icc 0 y₂ ⊆ insert 0 (Ioi 0) := fun x hx => hx.1.eq_or_lt.imp Eq.symm id
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      exact
        tendsto_sup.2
          ⟨by rw [tendsto_pure_left]; intro s hs; rw [f0]; exact mem_of_mem_nhds hs, h3⟩
    · have h3 : ContinuousAt V y := hV.continuousAt (Ioo_mem_nhds hy0 (hy.2.trans_lt hy₂.2))
      exact
        (h3.congr
            (by
              filter_upwards [lt_mem_nhds hy0] with x hx using
                (fV x hx).symm)).continuousWithinAt
  have hfi : ContinuousOn (fun y => (f y).im) (Icc 0 y₂) :=
    continuous_im.comp_continuousOn hfc
  obtain ⟨y₁, ⟨hy₁, k4⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset
          (hfi.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := H₁)))
          inter_subset_left).exists_isLeast
      ⟨y₂, ⟨hy₂.1.le, le_rfl⟩, by change H₁ ≤ (f y₂).im; rw [fV _ hy₂.1]; linarith⟩
  have hsub : Icc 0 y₁ ⊆ Icc 0 y₂ := Icc_subset_Icc_right hy₁.2
  have k5 : (f y₁).im = H₁ := by
    refine le_antisymm ?_ k4
    by_contra! hcon
    obtain ⟨y, hy, e⟩ :=
      intermediate_value_Icc hy₁.1 (hfi.mono hsub)
        (show H₁ ∈ Icc _ _ from ⟨by rw [f0, ofReal_im]; linarith, hcon.le⟩)
    have h3 := hmin ⟨hsub hy, e.ge⟩
    rw [le_antisymm h3 hy.2, show (f y).im = H₁ from e] at hcon; exact lt_irrefl _ hcon
  have k6 : ∀ y ∈ Icc 0 y₁, 0 ≤ (f y).im ∧ (f y).im ≤ H₁ := fun y hy =>
    by
    refine ⟨?_, ?_⟩
    · rcases hy.1.eq_or_lt with rfl | hy0
      · rw [f0, ofReal_im]
      · rw [fV y hy0]; exact (hVS y ⟨hy0, (hsub hy).2.trans_lt hy₂.2⟩).1.le
    · by_contra! hcon
      rcases hy.2.eq_or_lt with rfl | hy1
      · rw [k5] at hcon; exact lt_irrefl _ hcon
      · exact absurd (hmin ⟨hsub hy, hcon.le⟩) (not_le.2 hy1)
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.image_of_continuousOn (hfc.mono hsub)).isBounded.exists_norm_le
  have hR' : ∀ y ∈ Icc 0 y₁, |(f y).re| ≤ R := fun y hy =>
    (abs_re_le_norm _).trans (hR _ (mem_image_of_mem f hy))
  have hR0 : 0 ≤ R :=
    (abs_nonneg _).trans
      (hR' 0 ⟨le_rfl, hy₁.1⟩)
        -- the retraction to the rectangle
  set r := Crossing.clamp (-(R + 1)) (R + 1) 0 H₁ with hr0
  have hKr : ∀ z ∈ K, (r z).im = z.im := fun z hz =>
    by
    have h3 := hKH z hz
    change max 0 (min H₁ z.im) = z.im
    rw [min_eq_right (by linarith), max_eq_right h3.1]
  obtain ⟨zl, l1, l2⟩ := hl (-(R + 1))
  obtain ⟨zr, r1, r2⟩ := hr (R + 1)
  obtain ⟨w, ⟨z, hz, rfl⟩, y, hy, e⟩ :=
    Crossing.crossing (a := -(R + 1)) (b := R + 1) (c := 0) (d := H₁)
      (hK.image r (Crossing.continuous_clamp _ _ _ _).continuousOn)
      (by rintro _ ⟨z, -, rfl⟩; exact Crossing.clamp_mem (by linarith) (by linarith) z)
      ⟨_, mem_image_of_mem r l1, by
        change max _ (min _ _) = _
        rw [min_eq_right (by linarith), max_eq_left l2]⟩
      ⟨_, mem_image_of_mem r r1, by
        change max _ (min _ _) = _
        rw [min_eq_left r2, max_eq_right (by linarith)]⟩
      (S := f '' Icc 0 y₁)
      (by
        rintro _ ⟨y, hy, rfl⟩
        have h3 := abs_le.1 (hR' y hy)
        exact ⟨⟨by linarith, by linarith⟩, k6 y hy⟩)
      (x := f 0) (y := f y₁) (by rw [f0, ofReal_im]) k5
      (((convex_Icc 0 y₁).isPathConnected ⟨0, le_rfl, hy₁.1⟩).image'
          (hfc.mono hsub) |>.joinedIn
        _ (mem_image_of_mem f ⟨le_rfl, hy₁.1⟩) _ (mem_image_of_mem f ⟨hy₁.1, le_rfl⟩))
  have e1 : r z = z := by
    have h3 := abs_le.1 (hR' y hy)
    have h4 : max (-(R + 1)) (min (R + 1) z.re) = (f y).re := by rw [e]; rfl
    refine Complex.ext ?_ (hKr z hz)
    change max (-(R + 1)) (min (R + 1) z.re) = z.re
    rcases le_total (R + 1) z.re with h5 | h5
    · rw [min_eq_left h5, max_eq_right (by linarith)] at h4; linarith
    · rw [min_eq_right h5] at h4 ⊢
      rcases le_total z.re (-(R + 1)) with h6 | h6
      · rw [max_eq_left h6] at h4; linarith
      · exact max_eq_right h6
  rw [e1] at e
  rcases hy.1.eq_or_lt with rfl | hy0
  · rw [f0] at e; exact hm (e ▸ hz)
  · rw [fV y hy0] at e; exact hKV y ⟨hy0, (hsub hy).2.trans_lt hy₂.2⟩ (e ▸ hz)

end MLC.Wy

namespace MLC.Wv
open MLC.Funnel

/-- the curve is closed below the top -/
lemma cut_far {C : ℝ → ℂ} {s₁ h m : ℝ} (hs : 0 < s₁) (hC : ContinuousOn C (Ioo 0 s₁))
    (h0 : Tendsto C (𝓝[>] 0) (𝓝 (m : ℂ))) (h1 : Tendsto (fun s => (C s).im) (𝓝[<] s₁) (𝓝 h))
    {w : ℂ} (a : w.im < h) (b : w ≠ m) (d : w ∉ C '' Ioo 0 s₁) :
    ∃ r > 0, Disjoint (ball w r) (C '' Ioo 0 s₁) :=
  by
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation b
  have a1 : ∀ᶠ x in 𝓝 w, x.im < (w.im + h) / 2 :=
    (continuous_im.tendsto w).eventually_lt_const (by linarith)
  obtain ⟨ε, hε, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h0 (o2.mem_nhds o4))
  obtain ⟨δ, hδ, h6⟩ :=
    (mem_nhdsLT_iff_exists_Ioo_subset' hs).1
      (h1.eventually_const_lt (show (w.im + h) / 2 < h by linarith))
  have hε : 0 < ε := hε
  have hδ : δ < s₁ := hδ
  have hcl : IsClosed (C '' Icc (ε / 2) ((max δ 0 + s₁) / 2)) :=
    by
    refine
      (isCompact_Icc.image_of_continuousOn
          (hC.mono fun s h => ⟨by linarith [h.1], h.2.trans_lt ?_⟩)).isClosed
    have : max δ 0 < s₁ := max_lt hδ hs
    linarith
  have hsub : C '' Icc (ε / 2) ((max δ 0 + s₁) / 2) ⊆ C '' Ioo 0 s₁ :=
    by
    refine image_mono fun s h => ⟨by linarith [h.1], h.2.trans_lt ?_⟩
    have : max δ 0 < s₁ := max_lt hδ hs
    linarith
  obtain ⟨r, r0, hr⟩ :=
    Metric.mem_nhds_iff.1
      (inter_mem (inter_mem a1 (o1.mem_nhds o3))
        (hcl.isOpen_compl.mem_nhds fun h => d (hsub h)))
  refine ⟨r, r0, disjoint_left.2 ?_⟩
  rintro _ hz ⟨s, h7, rfl⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := hr hz
  by_cases c1 : s < ε
  · exact disjoint_left.1 o5 b2 (h5 ⟨h7.1, c1⟩)
  by_cases c2 : δ < s
  · exact lt_asymm b1 (show (w.im + h) / 2 < (C s).im from h6 ⟨c2, h7.2⟩)
  · exact b3 ⟨s, ⟨by linarith, by have := le_max_left δ 0; linarith [h7.2]⟩, rfl⟩

/-- **A curve from the line to the top cuts the strip.** -/
theorem cut {C : ℝ → ℂ} {s₁ h m : ℝ} (hs : 0 < s₁) (hC : ContinuousOn C (Ioo 0 s₁))
    (hCS : ∀ s ∈ Ioo 0 s₁, C s ∈ S h) (h0 : Tendsto C (𝓝[>] 0) (𝓝 (m : ℂ)))
    (h1 : Tendsto (fun s => (C s).im) (𝓝[<] s₁) (𝓝 h)) :
    ∃ A B : Set ℂ,
      IsOpen A ∧
        IsOpen B ∧
          Disjoint A B ∧
            A ∪ B = S h \ C '' Ioo 0 s₁ ∧
              (∀ x < m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ A) ∧
                ∀ x > m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ B :=
  by
  have hh : 0 < h := by have := hCS (s₁ / 2) ⟨by linarith, by linarith⟩; exact this.1.trans this.2
  set V := C '' Ioo 0 s₁ with hV
  have hVS : V ⊆ S h := by rintro _ ⟨s, h, rfl⟩; exact hCS s h
  set W := S h \ V with hW
  have real_ne : ∀ x : ℝ, (x : ℂ) ∉ V := fun x h => by
    have := (hVS h).1
    rw [ofReal_im] at this; exact lt_irrefl _ this
  have hWo : IsOpen W :=
    isOpen_iff_mem_nhds.2 fun w ⟨a1, a2⟩ =>
      by
      obtain ⟨r, r0, hr⟩ :=
        cut_far hs hC h0 h1 a1.2
          (fun e => by have := a1.1; rw [e, ofReal_im] at this; exact lt_irrefl _ this) a2
      filter_upwards [ball_mem_nhds w r0, (isOpen_S h).mem_nhds a1] with x h3 h4 using
        ⟨h4, disjoint_left.1 hr h3⟩
  have disk :
    ∀ x : ℝ, x ≠ m → ∃ r, 0 < r ∧ r < h ∧ r < |x - m| ∧ Disjoint (ball (x : ℂ) r) V :=
    fun x hx =>
    by
    obtain ⟨r, r0, hr⟩ :=
      cut_far hs hC h0 h1 (w := x) (by simpa using hh) (by exact_mod_cast hx) (real_ne x)
    have h3 : 0 < |x - m| := abs_pos.2 (sub_ne_zero.2 hx)
    refine
      ⟨min r (min (h / 2) (|x - m| / 2)), by positivity, ?_, ?_,
        hr.mono_left (ball_subset_ball (min_le_left _ _))⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have him : ∀ {x r : ℝ} {w : ℂ}, w ∈ ball (x : ℂ) r → |w.im| < r := fun {x r w} hw => by
    have := (abs_im_le_norm (w - x)).trans_lt (mem_ball_iff_norm.1 hw); simpa using this
  have far : ∀ {x r : ℝ}, r < |x - m| → (m : ℂ) ∉ ball (x : ℂ) r := fun {x r} h1 h2 => by
    rw [mem_ball, dist_comm, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h2;
    linarith
  have hD : ∀ {x r : ℝ}, Disjoint (ball (x : ℂ) r) V → ball (x : ℂ) r ∩ S h ⊆ W :=
    fun {x r} h2 w hw => ⟨hw.2, disjoint_left.1 h2 hw.1⟩
  have hDc : ∀ x r : ℝ, IsPreconnected (ball (x : ℂ) r ∩ S h) := fun x r =>
    ((convex_ball _ _).inter (CoverFacts.convex_S h)).isPreconnected
  have pt : ∀ {x r : ℝ}, 0 < r → (ball (x : ℂ) r ∩ S h).Nonempty := fun {x r} h1 =>
    by
    have h2 : 0 < min r h / 2 := by positivity
    have h3 := min_le_left r h; have h4 := min_le_right r h
    refine
      ⟨x + (min r h / 2 : ℝ) * I, by
        rw [mem_ball_iff_norm]
        simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
          Real.norm_of_nonneg h2.le];
        linarith, ?_⟩
    change 0 < (x + (min r h / 2 : ℝ) * I : ℂ).im ∧ (x + (min r h / 2 : ℝ) * I : ℂ).im < h
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one];
    exact
      ⟨h2, by linarith⟩
        -- the left side: the components that come close to a point on the left
  set A : Set ℂ :=
    {w |
      w ∈ W ∧ ∃ x < m, ∀ r > 0, (ball (x : ℂ) r ∩ connectedComponentIn W w).Nonempty} with
    hA
  have hAo : IsOpen A :=
    isOpen_iff_mem_nhds.2 fun w ⟨a1, x, a2, a3⟩ =>
      by
      filter_upwards [hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn a1)] with
        z hz
      exact
        ⟨connectedComponentIn_subset _ _ hz, x, a2, by
          rw [← connectedComponentIn_eq hz]
          exact a3⟩
  have hBo : IsOpen (W \ A) :=
    isOpen_iff_mem_nhds.2 fun w ⟨a1, a2⟩ =>
      by
      filter_upwards [hWo.connectedComponentIn.mem_nhds (mem_connectedComponentIn a1)] with
        z hz
      refine ⟨connectedComponentIn_subset _ _ hz, fun h4 => a2 ?_⟩
      obtain ⟨-, x, h5, h6⟩ := h4
      exact ⟨a1, x, h5, by rw [connectedComponentIn_eq hz]; exact h6⟩
  refine
    ⟨A, W \ A, hAo, hBo, disjoint_sdiff_right, union_sdiff_cancel fun w hw => hw.1,
      fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨r, r0, r1, r2, r3⟩ := disk x hx.ne
    filter_upwards [inter_mem_nhdsWithin (S h) (ball_mem_nhds (x : ℂ) r0)] with w hw
    refine ⟨hD r3 ⟨hw.2, hw.1⟩, x, hx, fun ρ hρ => ?_⟩
    obtain ⟨z, z1, z2⟩ := pt (x := x) (lt_min hρ r0)
    exact
      ⟨z, ball_subset_ball (min_le_left _ _) z1,
        (hDc x r).subset_connectedComponentIn ⟨hw.2, hw.1⟩ (hD r3)
          ⟨ball_subset_ball (min_le_right _ _) z1, z2⟩⟩
  · obtain ⟨q, q0, q1, q2, q3⟩ := disk y hy.ne'
    filter_upwards [inter_mem_nhdsWithin (S h) (ball_mem_nhds (y : ℂ) q0)] with w hw
    have hwW := hD q3 ⟨hw.2, hw.1⟩
    refine ⟨hwW, fun ⟨_, x, hx, hc⟩ => ?_⟩
    obtain ⟨r, r0, r1, r2, r3⟩ := disk x hx.ne
    obtain ⟨a, a1, a2⟩ := hc r r0
    have hcw := mem_connectedComponentIn hwW
    obtain ⟨γ, hγ⟩ :=
      (hWo.connectedComponentIn.isConnected_iff_isPathConnected.1
            ⟨⟨_, hcw⟩, isPreconnected_connectedComponentIn⟩).joinedIn
        _ a2 _ hcw
    have hγ : ∀ t, γ t ∈ W := fun t => connectedComponentIn_subset _ _ (hγ t)
    obtain ⟨tm, -, ht⟩ :=
      isCompact_univ.exists_isMaxOn univ_nonempty
        (continuous_im.comp γ.continuous).continuousOn
    have half :
      ∀ x r : ℝ,
        0 < r →
          ∀ K : Set ℂ,
            Convex ℝ K →
              (x : ℂ) ∈ K → IsPreconnected (K ∪ (ball (x : ℂ) r ∩ {z | 0 ≤ z.im})) :=
      fun x r hr K hK hx =>
      IsPreconnected.union (x : ℂ) hx ⟨mem_ball_self hr, by simp⟩ hK.isPreconnected
        ((convex_ball _ _).inter
            (convex_halfSpace_ge (f := fun z : ℂ => z.im) ⟨by simp, by simp⟩
              0)).isPreconnected
    set L : Set ℂ := {z | z.im = 0 ∧ z.re ≤ x} ∪ (ball (x : ℂ) r ∩ {z | 0 ≤ z.im}) with hL
    set R : Set ℂ := {z | z.im = 0 ∧ y ≤ z.re} ∪ (ball (y : ℂ) q ∩ {z | 0 ≤ z.im}) with hR
    have l1 : IsPreconnected L :=
      half x r r0 _
        ((convex_hyperplane (f := fun z : ℂ => z.im) ⟨by simp, by simp⟩ 0).inter
          (convex_halfSpace_le (f := fun z : ℂ => z.re) ⟨by simp, by simp⟩ x))
        ⟨by simp, by simp⟩
    have l2 : IsPreconnected R :=
      half y q q0 _
        ((convex_hyperplane (f := fun z : ℂ => z.im) ⟨by simp, by simp⟩ 0).inter
          (convex_halfSpace_ge (f := fun z : ℂ => z.re) ⟨by simp, by simp⟩ y))
        ⟨by simp, by simp⟩
    refine
      _root_.MLC.Wy.no_cross (V := C) (h := s₁) (K := L ∪ range γ ∪ R) (H :=
        max (max r (γ tm).im) q) hC hCS h0 (fun ε hε => ?_)
        ((l1.union a
              (show a ∈ L from .inr ⟨a1, (connectedComponentIn_subset _ _ a2).1.1.le⟩)
              (show a ∈ range γ from ⟨0, γ.source⟩)
              (isPreconnected_range γ.continuous)).union
          w (show w ∈ L ∪ range γ from .inr ⟨1, γ.target⟩)
          (show w ∈ R from .inr ⟨hw.2, hw.1.1.le⟩) l2)
        ?_ ?_ (fun a => ?_) (fun a => ?_) (fun s hs' => ?_) ?_
    · obtain ⟨s, h3, h4⟩ :=
        ((h1.eventually_const_lt (show h - ε < h by linarith)).and
            (Ioo_mem_nhdsLT hs)).exists
      exact ⟨s, h4, h3⟩
    · exact max_lt (max_lt r1 (hγ tm).1.2) q1
    · rintro z (((⟨h1, -⟩ | ⟨h1, h2⟩) | ⟨t, rfl⟩) | (⟨h1, -⟩ | ⟨h1, h2⟩))
      · rw [h1]; exact ⟨le_rfl, le_max_of_le_right q0.le⟩
      · exact
          ⟨h2, le_max_of_le_left (le_max_of_le_left ((le_abs_self _).trans (him h1).le))⟩
      · exact ⟨(hγ t).1.1.le, le_max_of_le_left (le_max_of_le_right (ht (mem_univ t)))⟩
      · rw [h1]; exact ⟨le_rfl, le_max_of_le_right q0.le⟩
      · exact ⟨h2, le_max_of_le_right ((le_abs_self _).trans (him h1).le)⟩
    · exact ⟨((min a x : ℝ) : ℂ), .inl (.inl (.inl ⟨by simp, by simp⟩)), by simp⟩
    · exact ⟨((max a y : ℝ) : ℂ), .inr (.inl ⟨by simp, by simp⟩), by simp⟩
    · have hv : C s ∈ V := ⟨s, hs', rfl⟩
      rintro (((⟨h1, -⟩ | ⟨h1, -⟩) | ⟨t, h1⟩) | (⟨h1, -⟩ | ⟨h1, -⟩))
      · have := (hVS hv).1; rw [h1] at this; exact lt_irrefl _ this
      · exact disjoint_left.1 r3 h1 hv
      · exact (hγ t).2 (by rw [h1]; exact hv)
      · have := (hVS hv).1; rw [h1] at this; exact lt_irrefl _ this
      · exact disjoint_left.1 q3 h1 hv
    · rintro (((⟨-, h1⟩ | ⟨h1, -⟩) | ⟨t, h1⟩) | (⟨-, h1⟩ | ⟨h1, -⟩))
      · rw [ofReal_re] at h1; linarith
      · exact far r2 h1
      · have := (hγ t).1.1; rw [h1, ofReal_im] at this; exact lt_irrefl _ this
      · rw [ofReal_re] at h1; linarith
      · exact far q2 h1

end MLC.Wv

namespace MLC.Sides
open MLC.Funnel

/-- `Wv.cut`, in the form `Two` -/
theorem cut {C : ℝ → ℂ} {s₁ h m : ℝ} (hs : 0 < s₁) (hC : ContinuousOn C (Ioo 0 s₁))
    (hCS : ∀ s ∈ Ioo 0 s₁, C s ∈ S h) (h0 : Tendsto C (𝓝[>] 0) (𝓝 (m : ℂ)))
    (h1 : Tendsto (fun s => (C s).im) (𝓝[<] s₁) (𝓝 h)) :
    ∃ A B : Set ℂ,
      Two (S h \ C '' Ioo 0 s₁) A B ∧
        (∀ x < m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ A) ∧ ∀ x > m, ∀ᶠ w in 𝓝[S h] (x : ℂ), w ∈ B :=
  let ⟨A, B, a1, a2, a3, a4, a5⟩ := Wv.cut hs hC hCS h0 h1
  ⟨A, B, ⟨a1, a2, a3, a4⟩, a5⟩

end MLC.Sides
