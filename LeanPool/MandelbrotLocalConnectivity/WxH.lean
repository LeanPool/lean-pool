/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzC
public import LeanPool.MandelbrotLocalConnectivity.TwB
public import LeanPool.MandelbrotLocalConnectivity.PtO

/-!
# D4: the arcs over a side, transferred to the low tower

`notes-review/WaveBd-blueprint.md`, package D4.

* `transfer`: a holomorphic `G : D → U'` that maps `D ∖ T₁` to `U' ∖ T₂` and `T₁` to `T₂` lifts to
  a map `χ` of the strips of the annular covers, with `χ (z + 1) = χ z + d`,
  `0 < d` (`lift_bd`, by `base_vals`) and `d ≤ m` if `G` is at most `m` to one near `T₁`
  (`lift_deg`). The boundary values `β` of `χ` are increasing with `β (x + 1) = β x + d`.
* `rm_map`: marks go to marks: the mark `x` of the ray `θ` upstairs goes to the mark `β x` of the
  ray `2^m θ` downstairs.
* `low_map`: `f^{s n_l} ∘ pr ∘ r` lifts from the disk `D` of the second cover to the filled cover
  at the bush `a` of the low tower, and is at most `2^{s n_l / n_{l-1}}` to one near `K'`.
* **`overW`: D4 = `OverW`, with the Wave Lemma C2 (`WaveLem`) as hypothesis.** No order of the
  marks is needed: from any marks `β u < β v` of the two sides, a shift of `β v`
  by an integer gives a mark in `(β u, β u + 1]`; at the end point `β u + 1` the width is at most
  `3` (`far_pair`).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)

section transfer
variable {D T₁ U' T₂ : Set ℂ} {Q Q' G χ : ℂ → ℂ} {h h' : ℝ}

/-- the lift of `G ∘ Q` to the strip of `Q'` -/
lemma lift_strip (A : AC T₁ (D \ T₁) Q h) (A' : AC T₂ (U' \ T₂) Q' h')
    (hG : DifferentiableOn ℂ G D) (hGm : MapsTo G (D \ T₁) (U' \ T₂)) :
    ∃ χ,
      DifferentiableOn ℂ χ (S h) ∧ MapsTo χ (S h) (S h') ∧ ∀ z ∈ S h, Q' (χ z) = G (Q z) :=
  by
  have hg : DifferentiableOn ℂ (fun z => G (Q z)) (S h) :=
    hG.comp A.diff fun z hz => (A.maps hz).1
  have hgm : MapsTo (fun z => G (Q z)) (S h) (U' \ T₂) := fun z hz => hGm (A.maps hz)
  have h0 := Funnel.mid_mem A.h_pos
  obtain ⟨a, ha, e⟩ := A'.surj _ (hgm h0)
  obtain ⟨χ, c1, c2, c3, -⟩ := A'.lift (S h) (convex_S h) _ hg.continuousOn hgm _ h0 a ha e
  exact ⟨χ, A'.lift_diff (isOpen_S h) hg c1 c2 c3, c2, c3⟩

/-- the lift has a degree -/
lemma lift_per (A : AC T₁ (D \ T₁) Q h)
    (hfib : ∀ z ∈ S h', ∀ w ∈ S h', Q' z = Q' w → ∃ n : ℤ, w = z + n)
    (hc : ContinuousOn χ (S h)) (hm : MapsTo χ (S h) (S h'))
    (he : ∀ z ∈ S h, Q' (χ z) = G (Q z)) : ∃ d : ℤ, ∀ z ∈ S h, χ (z + 1) = χ z + d :=
  by
  obtain ⟨N, hN⟩ :=
    int_diff (convex_S h).isPreconnected (f := fun z => χ (z + 1)) (g := χ)
      (hc.comp (by fun_prop) fun z hz => Fl.add_one_mem hz) hc
      (fun z hz =>
        by
        obtain ⟨n, hn⟩ :=
          hfib _ (hm hz) _ (hm (Fl.add_one_mem hz))
            (by rw [he _ hz, he _ (Fl.add_one_mem hz), A.period z hz])
        rw [hn, ex_add])
      ⟨_, Funnel.mid_mem A.h_pos⟩
  exact ⟨N, hN⟩

/-- the lift goes to the lower line -/
lemma lift_low (A : AC T₁ (D \ T₁) Q h) (A' : AC T₂ (U' \ T₂) Q' h')
    (hfib : ∀ z ∈ S h', ∀ w ∈ S h', Q' z = Q' w → ∃ n : ℤ, w = z + n) (hD : IsOpen D)
    (hG : ContinuousOn G D) (hGm : MapsTo G (D \ T₁) (U' \ T₂)) (hGT : MapsTo G T₁ T₂)
    (hT₁ : T₁ ⊆ D) (hm : MapsTo χ (S h) (S h')) (he : ∀ z ∈ S h, Q' (χ z) = G (Q z)) :
    ∀ η > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < η := fun η hη =>
  by
  obtain ⟨O, o1, o2, o3⟩ := A'.onto η hη
  obtain ⟨δ, hδ, h1⟩ :=
    A.low _ (hG.isOpen_inter_preimage hD o1) fun z hz => ⟨hT₁ hz, o2 (hGT hz)⟩
  refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
  have h2 := h1 z hz hzδ
  obtain ⟨w, hw, hwη, e⟩ := o3 _ h2.2 (hGm (A.maps hz)).2
  obtain ⟨n, hn⟩ := hfib _ hw _ (hm hz) (by rw [e, he z hz])
  rw [hn]; simpa using hwη

lemma neBot_S (hh : 0 < h) (x : ℝ) : (𝓝[S h] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have h1 : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have : Continuous (fun t : ℝ => (x : ℂ) + t * I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with t ht
  change ((x : ℂ) + t * I).im ∈ Ioo 0 h
  simpa using ht

/-- `base_vals` for the strip `S h`, on `(-2, 2)` -/
lemma resc (hh : 0 < h) (hd : DifferentiableOn ℂ χ (S h)) (hm : MapsTo χ (S h) (S h'))
    (hl : ∀ η > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < η) :
    ∃ β₀ : ℝ → ℝ,
      StrictMonoOn β₀ (Ioo (-2) 2) ∧
        (∀ x ∈ Ioo (-2 : ℝ) 2, Tendsto χ (𝓝[S h] (x : ℂ)) (𝓝 (β₀ x : ℂ))) ∧
          ∀ x ∈ Ioo (-2 : ℝ) 2,
            ∀ ε > 0,
              ∀ᶠ ζ in 𝓝[{w : ℂ | 0 < w.im}] (β₀ x : ℂ), ∃ z ∈ S h, z.im < ε ∧ χ z = ζ :=
  by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hS : ∀ w : ℂ, w.im ∈ Ioo 0 1 → (h : ℂ) * w ∈ S h := fun w hw =>
    by
    change ((h : ℂ) * w).im ∈ Ioo 0 h
    rw [im_ofReal_mul]; exact ⟨mul_pos hh hw.1, by nlinarith [hw.2]⟩
  have hdΦ : DifferentiableOn ℂ (fun w => χ (h * w)) (Ioo (-2 / h) (2 / h) ×ℂ Ioo 0 1) :=
    hd.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (h : ℂ) * w).differentiableOn
      fun w hw => hS w hw.2
  have hlΦ :
    ∀ x ∈ Ioo (-2 / h) (2 / h),
      Tendsto (fun y : ℝ => (χ (h * (x + y * I))).im) (𝓝[>] 0) (𝓝 0) :=
    fun x _ => by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨δ, hδ, h1⟩ := hl η hη
    refine ⟨min 1 (δ / h), lt_min one_pos (div_pos hδ hh), fun {y} hy hy' => ?_⟩
    have hy0 : 0 < y := hy
    rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy'
    have h2 : (h : ℂ) * (x + y * I) ∈ S h :=
      hS _ (by simpa using ⟨hy0, hy'.trans_le (min_le_left _ _)⟩)
    have h3 : ((h : ℂ) * (x + y * I)).im < δ :=
      by
      have : ((h : ℂ) * (x + y * I)).im = h * y := by simp
      rw [this]; have := (lt_div_iff₀' hh).1 (hy'.trans_le (min_le_right _ _)); linarith
    have h4 := h1 _ h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_pos (hm h2).1]; exact h4
  obtain ⟨β, b1, -, b3, b4⟩ := base_vals hdΦ (fun w hw => hm (hS w hw.2)) hlΦ
  have hx : ∀ x ∈ Ioo (-2 : ℝ) 2, x / h ∈ Ioo (-2 / h) (2 / h) := fun x hx =>
    ⟨div_lt_div_of_pos_right hx.1 hh, div_lt_div_of_pos_right hx.2 hh⟩
  have hχ : ∀ z, χ z = χ (h * (z / h)) := fun z => by rw [mul_div_cancel₀ _ hh0]
  have hdiv :
    ∀ x : ℝ,
      Tendsto (fun z : ℂ => z / h) (𝓝[S h] (x : ℂ))
        (𝓝[{w : ℂ | 0 < w.im}] ((x / h : ℝ) : ℂ)) :=
    fun x => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z / h := by fun_prop
      exact (this.tendsto' _ _ (by push_cast; rfl)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [div_ofReal_im]; exact div_pos hz.1 hh
  refine
    ⟨fun x => β (x / h), fun x hx1 y hy1 hxy =>
      b1 (hx x hx1) (hx y hy1) (div_lt_div_of_pos_right hxy hh), fun x hxI => ?_,
      fun x hxI ε hε => ?_⟩
  · have := (b3 _ (hx x hxI)).comp (hdiv x)
    exact this.congr fun z => (hχ z).symm
  · have h1 :=
      b4 _ (hx x hxI) (ball ((x / h : ℝ) : ℂ) (ε / h)) (ball_mem_nhds _ (div_pos hε hh))
    filter_upwards [h1] with ζ ⟨w, hw, hwr, e⟩
    refine ⟨h * w, hS w hwr.2, ?_, e⟩
    have h2 : |w.im - 0| < ε / h :=
      by
      have := (abs_im_le_norm (w - ((x / h : ℝ) : ℂ))).trans_lt (mem_ball_iff_norm.1 hw)
      simpa using this
    rw [sub_zero] at h2
    have : ((h : ℂ) * w).im = h * w.im := im_ofReal_mul _ _
    rw [this]; have := (lt_div_iff₀' hh).1 ((le_abs_self _).trans_lt h2); linarith

/--
**the boundary values of the lift**: `0 < d`, `β` is increasing with `β (x + 1) = β x + d`, and
`χ` is open at the base
-/
theorem lift_bd (hh : 0 < h) (hh' : 0 < h') (hd : DifferentiableOn ℂ χ (S h))
    (hm : MapsTo χ (S h) (S h')) {d : ℤ} (hp : ∀ z ∈ S h, χ (z + 1) = χ z + d)
    (hl : ∀ η > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < η) :
    0 < d ∧
      ∃ β : ℝ ≃o ℝ,
        Bm χ h h' β ∧
          (∀ x, β (x + 1) = β x + d) ∧
            ∀ x ∈ Ioo (-2 : ℝ) 2,
              ∀ ε > 0,
                ∀ᶠ ζ in 𝓝[{w : ℂ | 0 < w.im}] (β x : ℂ), ∃ z ∈ S h, z.im < ε ∧ χ z = ζ :=
  by
  obtain ⟨β₀, b1, b2, b3⟩ := resc hh hd hm hl
  have hne := neBot_S hh
  have hsh :
    ∀ x : ℝ, Tendsto (fun z => z + 1) (𝓝[S h] (x : ℂ)) (𝓝[S h] ((x + 1 : ℝ) : ℂ)) :=
    fun x => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact
        (((continuous_id.add continuous_const : Continuous fun z : ℂ => z + 1)).tendsto' _ _
              (by push_cast; rfl)).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using Fl.add_one_mem hz
  have h01 : (0 + 1 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have h00 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := by norm_num
  have hd0 : β₀ (0 + 1) = β₀ 0 + d :=
    by
    have h1 := (b2 _ h01).comp (hsh 0)
    have h2 : Tendsto (fun z => χ z + d) (𝓝[S h] ((0 : ℝ) : ℂ)) (𝓝 ((β₀ 0 : ℂ) + d)) :=
      (b2 0 h00).add_const _
    have h3 :=
      tendsto_nhds_unique
        (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using hp z hz)) h2
    exact_mod_cast h3
  have hdR : (0 : ℝ) < d := by have := b1 h00 h01 (by norm_num); linarith
  have hdp : 0 < d := by exact_mod_cast hdR
  refine ⟨hdp, ?_⟩
  have hdC : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdR.ne'
  have HJ : Hol (fun z => χ z / ((d : ℝ) : ℂ)) h (h' / d) :=
    { diff := hd.div_const _
      period := fun z hz => by rw [hp z hz]; field_simp; push_cast; ring
      maps := fun z hz =>
        by
        change (χ z / ((d : ℝ) : ℂ)).im ∈ Ioo 0 (h' / d)
        rw [div_ofReal_im];
        exact ⟨div_pos (hm hz).1 hdR, div_lt_div_of_pos_right (hm hz).2 hdR⟩
      lower := fun η hη =>
        by
        obtain ⟨δ, hδ, h1⟩ := hl (η * d) (mul_pos hη hdR)
        refine ⟨δ, hδ, fun z hz hzδ => ?_⟩
        rw [div_ofReal_im, div_le_iff₀ hdR]; exact (h1 z hz hzδ).le }
  obtain ⟨b, B⟩ := Tw.exists_bd hh HJ
  set β : ℝ ≃o ℝ := b.trans (OrderIso.mulLeft₀ (d : ℝ) hdR) with hβ
  have hβx : ∀ x, β x = d * b x := fun x => rfl
  have hlim : ∀ x : ℝ, Tendsto χ (𝓝[S h] (x : ℂ)) (𝓝 (β x : ℂ)) := fun x =>
    by
    have := (B.lim x).const_mul ((d : ℝ) : ℂ)
    rw [hβx]; push_cast
    refine this.congr' (by filter_upwards with z using by field_simp)
  have BM : Bm χ h h' β := ⟨hh, hh', hd, hm, hlim⟩
  refine ⟨β, BM, fun x => by rw [hβx, hβx, B.per]; ring, fun x hx ε hε => ?_⟩
  have e : (β₀ x : ℂ) = β x := tendsto_nhds_unique (b2 x hx) (hlim x)
  have e' : β₀ x = β x := by exact_mod_cast e
  rw [← e']; exact b3 x hx ε hε

/-- **the degree is at most the number of preimages near `T₁`** -/
lemma lift_deg (A : AC T₁ (D \ T₁) Q h) (A' : AC T₂ (U' \ T₂) Q' h') {N : Set ℂ}
    (hN : IsOpen N) (hTN : T₁ ⊆ N) {m : ℕ} (hcnt : ∀ w, {z ∈ N | G z = w}.encard ≤ (m : ℕ∞))
    (hm : MapsTo χ (S h) (S h')) (he : ∀ z ∈ S h, Q' (χ z) = G (Q z)) {d : ℤ}
    (hp : ∀ z ∈ S h, χ (z + 1) = χ z + d) {β : ℝ ≃o ℝ} (hβ : ∀ x, β (x + 1) = β x + d)
    (ho :
      ∀ x ∈ Ioo (-2 : ℝ) 2,
        ∀ ε > 0, ∀ᶠ ζ in 𝓝[{w : ℂ | 0 < w.im}] (β x : ℂ), ∃ z ∈ S h, z.im < ε ∧ χ z = ζ) :
    d ≤ m := by
  by_contra! hcon
  obtain ⟨ε₁, e1, hinj⟩ := A.inj
  obtain ⟨ε₂, e2, hlow⟩ := A.low N hN hTN
  have hε : 0 < min ε₁ ε₂ := lt_min e1 e2
  have hb1 : β 1 = β 0 + d := by rw [← hβ, zero_add]
  have hx : ∀ j ∈ Finset.range (m + 1), β.symm (β 0 + j) ∈ Ioo (-2 : ℝ) 2 := fun j hj =>
    by
    have hj' : (j : ℤ) < d := by have := Finset.mem_range.1 hj; omega
    have hjR : (j : ℝ) < d := by exact_mod_cast hj'
    have h1 : β 0 ≤ β (β.symm (β 0 + j)) := by rw [β.apply_symm_apply]; simp
    have h2 : β (β.symm (β 0 + j)) < β 1 := by rw [β.apply_symm_apply, hb1]; linarith
    exact ⟨by linarith [β.le_iff_le.1 h1], by linarith [β.lt_iff_lt.1 h2]⟩
  have htr :
    ∀ j : ℕ,
      Tendsto (fun ζ : ℂ => ζ + j) (𝓝[{w : ℂ | 0 < w.im}] (β 0 : ℂ))
        (𝓝[{w : ℂ | 0 < w.im}] ((β 0 + j : ℝ) : ℂ)) :=
    fun j => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact
        ((continuous_id.add continuous_const : Continuous fun ζ : ℂ => ζ + j).tendsto' _ _
              (by push_cast; rfl)).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      simpa using hζ
  have hev :
    ∀ᶠ ζ in 𝓝[{w : ℂ | 0 < w.im}] (β 0 : ℂ),
      ∀ j ∈ Finset.range (m + 1), ∃ z ∈ S h, z.im < min ε₁ ε₂ ∧ χ z = ζ + j :=
    by
    rw [Filter.eventually_all_finset]
    intro j hj
    have h1 := ho _ (hx j hj) _ hε
    rw [β.apply_symm_apply] at h1
    exact (htr j).eventually h1
  have hne : (𝓝[{w : ℂ | 0 < w.im}] (β 0 : ℂ)).NeBot :=
    (neBot_S A'.h_pos (β 0)).mono (nhdsWithin_mono _ fun w hw => hw.1)
  obtain ⟨ζ, hζ⟩ := hev.exists
  choose! z hz1 hz2 hz3 using hζ
  have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := by simp
  have hζS : ζ ∈ S h' := by have := hm (hz1 0 h0); rwa [hz3 0 h0, Nat.cast_zero, add_zero] at this
  have hmem : ∀ j ∈ Finset.range (m + 1), Q (z j) ∈ {w ∈ N | G w = Q' ζ} := fun j hj =>
    ⟨hlow _ (hz1 j hj) ((hz2 j hj).trans_le (min_le_right _ _)),
      by
      rw [← he _ (hz1 j hj), hz3 j hj]
      have :=
        per_int (f := Q') (c := 0) (fun w hw => by rw [A'.period w hw, add_zero]) hζS
          (j : ℤ)
      simpa using this⟩
  have hi : InjOn (fun j => Q (z j)) (Finset.range (m + 1) : Set ℕ) := fun i hi j hj e =>
    by
    obtain ⟨n, hn⟩ :=
      hinj _ (hz1 i hi) _ (hz1 j hj) ((hz2 i hi).trans_le (min_le_left _ _))
        ((hz2 j hj).trans_le (min_le_left _ _)) e
    have h3 := congrArg χ hn
    rw [per_int hp (hz1 i hi) n, hz3 i hi, hz3 j hj] at h3
    have h4 : ((j - i : ℤ) : ℂ) = ((n * d : ℤ) : ℂ) := by push_cast; linear_combination h3
    have h5 : (j : ℤ) - i = n * d := by exact_mod_cast h4
    have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · nlinarith
    · simp at h5; omega
    · nlinarith
  have h5 :=
    (encard_le_encard
          (show (fun j => Q (z j)) '' (Finset.range (m + 1) : Set ℕ) ⊆ {w ∈ N | G w = Q' ζ}
            by rintro _ ⟨j, hj, rfl⟩; exact hmem j hj)).trans
      (hcnt _)
  rw [hi.encard_image, encard_coe_eq_coe_finsetCard, Finset.card_range] at h5
  have : m + 1 ≤ m := by exact_mod_cast h5
  omega

/--
**the transfer of the strips**: `G` lifts to `χ` with `χ (z + 1) = χ z + d`, `0 < d ≤ m`, and
increasing boundary values `β`
-/
theorem transfer (A : AC T₁ (D \ T₁) Q h) (A' : AC T₂ (U' \ T₂) Q' h')
    (hU : IsOpen U') (hUc : IsConnected U') (hUb : Bornology.IsBounded U')
    (hUH : MLC.Unif.Hull U') (hTU : T₂ ⊆ U') (hT : IsCompact T₂)
    (hTc : IsConnected T₂) (hTf : IsPreconnected T₂ᶜ) (hTn : T₂.Nontrivial)
    (hD : IsOpen D) (hG : DifferentiableOn ℂ G D)
    (hGm : MapsTo G (D \ T₁) (U' \ T₂)) (hGT : MapsTo G T₁ T₂) (hT₁ : T₁ ⊆ D)
    {N : Set ℂ} (hN : IsOpen N) (hTN : T₁ ⊆ N) {m : ℕ}
    (hcnt : ∀ w, {z ∈ N | G z = w}.encard ≤ (m : ℕ∞)) :
    ∃ χ β,
      ∃ d : ℕ,
        0 < d ∧
          d ≤ m ∧
            Bm χ h h' β ∧
              (∀ z ∈ S h, Q' (χ z) = G (Q z)) ∧ ∀ x, β (x + 1) = β x + d :=
  by
  have hfib := ann hU hUc hUb hUH hTU hT hTc hTf hTn A'
  obtain ⟨χ, c1, c2, c3⟩ := lift_strip A A' hG hGm
  obtain ⟨d, hp⟩ := lift_per A hfib c1.continuousOn c2 c3
  have hl := lift_low A A' hfib hD hG.continuousOn hGm hGT hT₁ c2 c3
  obtain ⟨hd, β, B, hβ, ho⟩ := lift_bd A.h_pos A'.h_pos c1 c2 hp hl
  have hdm := lift_deg A A' hN hTN hcnt c2 c3 hp hβ ho
  lift d to ℕ using hd.le
  exact
    ⟨χ, β, d, by exact_mod_cast hd, by exact_mod_cast hdm, B, c3, fun x => by
      rw [hβ]; push_cast; rfl⟩

end transfer
/-! ## Marks -/

lemma rb_iter {c : ℂ} (hc : c ∈ M) (m : ℕ) :
    ∀ (θ : ℝ) {t : ℝ}, 0 < t → (f c)^[m] (Rb c θ t) = Rb c (2 ^ m * θ) (2 ^ m * t) := by
  induction m with
  | zero => intro θ t _; simp
  | succ m ih =>
    intro θ t ht
    rw [iterate_succ_apply', ih θ ht, Btt.Rb_step hc _ (by positivity)]
    congr 1 <;> ring

lemma rb_int (c : ℂ) (θ t : ℝ) (k : ℤ) : Rb c (θ + k) t = Rb c θ t :=
  congrFun (Fib.rayG_add (Φ := fun w => Btt.Yb w c) θ k) t

section marks
variable {D : Set ℂ} {Q Q' G χ : ℂ → ℂ} {h h' : ℝ}

/--
**marks go to marks**: if `χ` lifts `G` and `pr' ∘ G = f^m ∘ φ`, the mark `x` of the ray `θ` goes
to the mark `β x` of the ray `2^m θ`
-/
lemma rm_map {c : ℂ} (hc : c ∈ M) {φ pr' : ℂ → ℂ} {m : ℕ} (hQD : MapsTo Q (S h) D)
    (hGp : ∀ z ∈ D, pr' (G z) = (f c)^[m] (φ z)) (he : ∀ z ∈ S h, Q' (χ z) = G (Q z))
    (hχc : ContinuousOn χ (S h)) (hχ : MapsTo χ (S h) (S h')) {β : ℝ → ℝ}
    (hlim : ∀ x : ℝ, Tendsto χ (𝓝[S h] (x : ℂ)) (𝓝 (β x : ℂ))) {θ x : ℝ}
    (H : Rm c φ Q h θ x) : Rm c pr' Q' h' (2 ^ m * θ) (β x) :=
  by
  obtain ⟨ε, hε, g, g1, g2, g3⟩ := H
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hs : ∀ s ∈ Ioo 0 (2 ^ m * ε), s / 2 ^ m ∈ Ioo 0 ε := fun s hs =>
    ⟨div_pos hs.1 h2, (div_lt_iff₀' h2).2 hs.2⟩
  refine
    ⟨2 ^ m * ε, by positivity, fun s => χ (g (s / 2 ^ m)),
      hχc.comp (g1.comp (by fun_prop) hs) fun s hs' => (g2 _ (hs s hs')).1, fun s hs' =>
      ⟨hχ (g2 _ (hs s hs')).1, ?_⟩, ?_⟩
  · have k := g2 _ (hs s hs')
    rw [he _ k.1, hGp _ (hQD k.1), k.2, rb_iter hc m θ (hs s hs').1,
      mul_div_cancel₀ _ h2.ne']
  · refine (hlim x).comp (tendsto_nhdsWithin_iff.2 ⟨g3.comp ?_, ?_⟩)
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact
          ((by fun_prop : Continuous fun s : ℝ => s / 2 ^ m).tendsto' 0 0
                (by simp)).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs0 using div_pos hs0 h2
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 ^ m * ε by positivity)] with s
        hs' using (g2 _ (hs s hs')).1

/-- a mark of the ray `θ + k` is one of the ray `θ` -/
lemma rm_int {c : ℂ} {r Q : ℂ → ℂ} {h θ x : ℝ} (k : ℤ) (H : Rm c r Q h (θ + k) x) :
    Rm c r Q h θ x := by
  obtain ⟨ε, hε, g, g1, g2, g3⟩ := H
  exact ⟨ε, hε, g, g1, fun s hs => ⟨(g2 s hs).1, by rw [(g2 s hs).2, rb_int]⟩, g3⟩

end marks
/-! ## The map of the second cover to the low tower -/

section low
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} {J l p : ℕ} [NeZero p]
  {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}

/-- **`f^{s n_l} ∘ pr ∘ r` lifts to the filled cover `U₀` at the bush `a`**, and is at most `2^{s
n_l / n_{l-1}}` to one near `K'` -/
theorem low_map (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is) {a s : ℕ}
    (ha : Bsh c (n (l - 1)) (n l) a ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0)
    {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ} (hS : Snd c n l a (s * n l) (U (s * p))
        (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    {h₀ : ℝ} {P₀ E₀ pr₀ : ℂ → ℂ} {U₀ Y₀ : Set ℂ} (F₀ : Filled (Om c 0) (Lit c (n l))
        (Bsh c (n (l - 1)) (n l) a) h₀ P₀ U₀ Y₀ pr₀ E₀) :
    ∃ Gl : ℂ → ℂ, DifferentiableOn ℂ Gl D ∧ MapsTo Gl D U₀ ∧ (∀ z ∈ D, pr₀ (Gl z) =
        (f c)^[s * n l] (pr (s * p) (r z))) ∧
      (∀ z ∈ D, (f c)^[s * n l] (pr (s * p) (r z)) ∈ Lit c (n l) → z ∈ K') ∧
      ∃ N, IsOpen N ∧ K' ⊆ N ∧ ∀ w, {z ∈ N | Gl z = w}.encard ≤ ((2 ^ (s * n l / n (l - 1)) : ℕ)
          : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := Z.one_le; omega⟩
  have Ch := H.ch (m + 1) (by omega)
  have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  set M := s * n (m + 1) with hMd
  set τ := s * p with hτ
  have hM : n (J - 1) * τ = M := by rw [hτ, hMd, ← Z.per]; ring
  have hFM : ∀ u, ((f c)^[n (J - 1)])^[τ] u = (f c)^[M] u := fun u => by rw [← iterate_mul, hM]
  obtain ⟨g₁, Q₁, W₁, V₁⟩ := Z.proj.cover τ
  have k1 : ∀ z ∈ U τ, (f c)^[M] (pr τ z) ∈ Lit c (n (m + 1)) → z ∈ Y τ := fun z hz h => V₁.mem_k
      hz (pre_base H hM Z.le h)
  have hr : ∀ z ∈ D, r z ∈ U τ := fun z hz => hS.maps hz
  set G₀ : ℂ → ℂ := fun z => (f c)^[M] (pr τ (r z)) with hG₀
  have hG : DifferentiableOn ℂ G₀ D := ((differentiable_f c).iterate M).comp_differentiableOn
      (V₁.holo.comp hS.holo hr)
  have hK : ∀ z ∈ D, G₀ z ∈ Lit c (n (m + 1)) → z ∈ K' := fun z hz h => hS.mem_k hz ⟨k1 _ (hr z
      hz) h, h⟩
  have hGm : MapsTo G₀ (D \ K') (Om c 0 \ Lit c (n (m + 1))) := fun z hz => by
    refine ⟨?_, fun h => hz.2 (hK z hz.1 h)⟩
    have := V₁.maps (hr z hz.1)
    change ((f c)^[n (J - 1)])^[τ] (pr τ (r z)) ∈ Om c 0 at this
    rwa [hFM] at this
  -- the bush and its component
  obtain ⟨x, hx⟩ := (bsh_cont Ch a).2.1.nonempty
  have hd : n m ∣ s * n (m + 1) := (H.dvd (Nat.le_succ m)).mul_left s
  have he : (f c)^[M] x ∈ Bsh c (n (m + 1 - 1)) (n (m + 1)) a := by
    have h1 := bsh_iter Ch M a ▸ mem_image_of_mem _ hx
    obtain ⟨q, hq⟩ : n (m + 1 - 1) ∣ M := by rw [hsub1]; exact hd
    rwa [hq, ← bsh_mod, Nat.add_mul_mod_self_left, bsh_mod, ← hq] at h1
  set X := connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) x with hX
  have hXi : (f c)^[M] '' X = Bsh c (n (m + 1 - 1)) (n (m + 1)) a := comp_img Ch he
  have hKX : ∀ z ∈ K', r z ∈ Y τ ∩ pr τ ⁻¹' X := fun z hz => by
    have h1 := hS.img ▸ mem_image_of_mem r hz
    rwa [cmp_eq H (by omega) hx] at h1
  have hKB : ∀ z ∈ K', G₀ z ∈ Bsh c (n (m + 1 - 1)) (n (m + 1)) a := fun z hz => hXi ▸
      mem_image_of_mem _ (hKX z hz).2
  -- the lift
  obtain ⟨O, q1, q2, q3, q4⟩ := F₀.near
  obtain ⟨σ, s1, s2, s3, s4, -⟩ := exists_inv q1 (F₀.holo.mono q3) q4
  obtain ⟨g, g1, g2, g3, -⟩ := lift_filled (G := G₀) (g₀ := fun z => σ (G₀ z)) (N :=
      D ∩ G₀ ⁻¹' (pr₀ '' O)) F₀ hS hG hGm (hG.continuousOn.isOpen_inter_preimage hS.d_open s1)
    (fun z hz => ⟨hS.sub hz, by obtain ⟨u, hu, e⟩ := F₀.sur_k (hKB z hz); exact ⟨u, q2 hu, e⟩⟩)
        (s2.comp (hG.mono inter_subset_left) fun z hz => hz.2) (fun z hz => q3 (s3 hz.2))
        fun z hz => s4 _ hz.2
  refine ⟨g, g1, g2, g3, hK, ?_⟩
  -- the degree
  obtain ⟨N, n1, n2, n3⟩ := near_deg Ch (H.pos m) (by rw [hsub1]) hd he
  obtain ⟨O₁, p1, p2, p3, p4⟩ := hS.near
  obtain ⟨O₂, w1, w2, w3, w4⟩ := V₁.near
  refine ⟨(O₁ ∩ r ⁻¹' O₂) ∩ (fun z => pr τ (r z)) ⁻¹' N, ((V₁.holo.continuousOn.comp
      (hS.holo.continuousOn.mono (inter_subset_left.trans p3)) fun z hz => hr z (p3
      hz.1))).isOpen_inter_preimage
    ((hS.holo.continuousOn.mono p3).isOpen_inter_preimage p1 w1) n1, fun z hz => ⟨⟨p2 hz,
        w2 (hKX z hz).1⟩, n2 (hKX z hz).2⟩, fun u => ?_⟩
  have hi : InjOn (fun z => pr τ (r z)) {z ∈ (O₁ ∩ r ⁻¹' O₂) ∩ (fun z => pr τ (r z)) ⁻¹' N | g z =
      u} := fun z hz z' hz' e => p4 hz.1.1.1 hz'.1.1.1 (w4 hz.1.1.2 hz'.1.1.2 e)
  rw [← hi.encard_image, hsub1]
  refine (encard_le_encard ?_).trans (n3 (pr₀ u))
  rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
  exact ⟨hz.2, (g3 z (p3 hz.1.1)).symm⟩

end low
/-! ## D4 -/

section main
variable (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) (J l p : ℕ) [NeZero p]
  (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ) (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ)

/-- **D4 from the Wave Lemma.** The second cover maps to the low tower over the bush `a` with
degree `≤ 2^{s n_l / n_{l-1}}` (`low_map`, `transfer`); the marks go to marks
(`rm_map`); one turn upstairs is at most `2^{s n_l / n_{l-1}}` turns downstairs (`over_le`); there
C2 applies. -/
theorem overW (hW : WaveLem) : OverW b c n t t' ρ y J l p U C L Y pr fs is := by
  intro H Z y' K Sn a s h₃ P₃ D K' r E ha hS k M i₀ T hT h Q A X i d hi hiM hX u v hu hv huv hvu w
      hw
  have Ch := H.ch l Z.one_le
  -- the low tower over the bush `a`
  obtain ⟨U', Y', pr', fs', is', hLow⟩ := lowEx b c n t t' ρ y H l a Z.one_le
  obtain ⟨b₀, c₀, p', _, C', hb₀, TX⟩ := id hLow
  obtain ⟨h₀, P₀, E₀, F₀⟩ := TX.proj.cover 0
  have F₀' : Filled (Om c 0) (Lit c (n l)) (Bsh c (n (l - 1)) (n l) a) h₀ P₀ (U' 0) (Y' 0) (pr' 0)
      E₀ := by rw [← bsh_comp Ch hb₀]; exact F₀
  obtain ⟨Gl, l1, l2, l3, l4, N, n1, n2, n3⟩ := low_map H Z ha hS F₀'
  -- the trees
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := isT_facts H Sn Z.one_le hT
  obtain ⟨c1, c2, c3, c4, -⟩ := F₀'.copy t5 t1 t2 t3 t4
  have hTU : Y' 0 ∩ pr' 0 ⁻¹' T ⊆ U' 0 := inter_subset_left.trans F₀'.sub
  obtain ⟨h', Q', A'⟩ := exists_ac F₀'.d_open F₀'.d_conn F₀'.bdd hTU c1 c2 c3 c4
  have hTL : T ⊆ Lit c (n l) := t5.trans (Pt.bsh_lit Ch a)
  have hGm : MapsTo Gl (D \ (K' ∩ (fun z => pr (s * p) (r z)) ⁻¹' ((f c)^[s * n l] ⁻¹' T)))
      (U' 0 \ (Y' 0 ∩ pr' 0 ⁻¹' T)) := fun z hz =>
    ⟨l2 hz.1, fun h1 => hz.2 ⟨l4 z hz.1 (by rw [← l3 z hz.1]; exact hTL h1.2),
        by change (f c)^[s * n l] (pr (s * p) (r z)) ∈ T; rw [← l3 z hz.1]; exact h1.2⟩⟩
  have hGT : MapsTo Gl (K' ∩ (fun z => pr (s * p) (r z)) ⁻¹' ((f c)^[s * n l] ⁻¹' T))
      (Y' 0 ∩ pr' 0 ⁻¹' T) := fun z hz => by
    have hzD := hS.sub hz.1
    have h1 : pr' 0 (Gl z) ∈ T := by rw [l3 z hzD]; exact hz.2
    exact ⟨F₀'.mem_k (l2 hzD) (hTL h1), h1⟩
  obtain ⟨ψ, a₀, hψ⟩ := F₀'.disk
  obtain ⟨χ, β, e, -, e1, B, he, hβ⟩ := transfer A A' F₀'.d_open F₀'.d_conn F₀'.bdd
      (Pt.hull_of_unif hψ F₀'.bdd) hTU c1 c2 c3 c4 hS.d_open l1 hGm hGT
    (inter_subset_left.trans hS.sub) n1 (fun z hz => n2 hz.1) n3
  -- the marks downstairs
  obtain ⟨j₀, x1, x2⟩ := hX
  have hQD : MapsTo Q (S h) D := fun z hz => (A.maps hz).1
  have mu := rm_int j₀ (by
    rw [← x2]
    exact rm_map H.mem hQD l3 he B.hol.continuousOn B.maps B.lim hu)
  have mv := rm_int j₀ (by
    rw [← x1]
    exact rm_map H.mem hQD l3 he B.hol.continuousOn B.maps B.lim hv)
  have hbuv : β u < β v := β.strictMono huv
  set q := ⌈β v - β u⌉ with hq
  have q1 : 0 < q := Int.ceil_pos.2 (by linarith)
  have q2 : β v - β u ≤ q := Int.le_ceil _
  have q3 : (q : ℝ) < β v - β u + 1 := Int.ceil_lt_add_one _
  have q4 : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have mv₂ := mv.shift (fun z hz => A'.period z hz) (-(q - 1))
  have v1 : β u < β v + ((-(q - 1) : ℤ) : ℝ) := by push_cast; linarith
  have v2 : β v + ((-(q - 1) : ℤ) : ℝ) ≤ β u + 1 := by push_cast; linarith
  have v3 : β v + ((-(q - 1) : ℤ) : ℝ) ≤ β v := by push_cast; linarith
  -- the arcs upstairs make at most `2^{s n_l / n_{l-1}}` turns downstairs
  have he1 : (e : ℝ) ≤ 2 ^ (s * n l / n (l - 1)) := by exact_mod_cast e1
  have hsub : ∀ v₀, v₀ ≤ β v → {g : Cv | In g (S h) ∧ ∃ x y : ℝ, x ≤ u ∧ v ≤ y ∧ y ≤ x + 1 ∧
      Tendsto g.γ (𝓝[>] g.a) (𝓝 (x : ℂ)) ∧ Tendsto g.γ (𝓝[<] g.b) (𝓝 (y : ℂ))} ⊆
      {g : Cv | In g (S h) ∧ ∃ x y : ℝ, β x ≤ β u ∧ v₀ ≤ β y ∧ β y ≤ β x + 2 ^ (s * n l / n (l -
          1)) ∧ Tendsto g.γ (𝓝[>] g.a) (𝓝 (x : ℂ)) ∧ Tendsto g.γ (𝓝[<] g.b) (𝓝 (y : ℂ))} :=
    fun v₀ hv₀ g ⟨hg, x, y, k1, k2, k3, k4, k5⟩ => ⟨hg, x, y, β.monotone k1, hv₀.trans (β.monotone
        k2), by have := β.monotone k3; rw [hβ] at this; linarith, k4, k5⟩
  -- the bound
  have hw0 : 0 < w := by obtain ⟨g, P, Ah, hg⟩ := hw; rw [hg]; exact one_div_pos.2 Ah.pos
  have hB : (0 : ℝ) ≤ 2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n (l - 1)) : ℕ)
      + 52 := by positivity
  have hB3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n
      (l - 1)) : ℕ) + 52) := by
    rw [← ENNReal.ofReal_ofNat 3]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ 2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n (l - 1)) : ℕ) :=
        by positivity
    linarith
  have hR : ENNReal.ofReal (2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n (l - 1)) : ℕ)
      + 52 + 6 * (s * n l / n (l - 1) : ℕ)) =
      ENNReal.ofReal (2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n (l - 1)) : ℕ) + 52)
          + 6 * ((s * n l / n (l - 1) : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add hB (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hR]
  rcases v2.lt_or_eq with hlt | heq
  · have hWv := hW b c n t t' ρ y y' K H l a Z.one_le Sn U' Y' pr' fs' is' hLow k M i₀ T hT h' Q'
      A' i hi hiM d (β u) _ mu mv₂ v1 hlt w hw
    calc _ ≤ _ := pw_mono (hsub _ v3)
      _ ≤ om h' (β u) (β v + ((-(q - 1) : ℤ) : ℝ)) + 6 * ((s * n l / n (l - 1) : ℕ) : ℝ≥0∞) :=
          over_le B _ v1 hlt
      _ ≤ _ := add_le_add_left hWv _
  · have h3 : om h' (β u) (β u + 1 / 2) ≤ 3 := far_pair (s := β u + 1 / 2 - 1) (t := β u)
      (by norm_num : (0 : ℝ) < 1 / 2) (by ring) (by linarith)
    calc _ ≤ _ := pw_mono (hsub (β u + 1 / 2) (by rw [heq] at v3; linarith))
      _ ≤ om h' (β u) (β u + 1 / 2) + 6 * ((s * n l / n (l - 1) : ℕ) : ℝ≥0∞) := over_le B _ (by
          linarith) (by linarith)
      _ ≤ _ := add_le_add_left (h3.trans hB3) _

end main
end MLC.Wv
