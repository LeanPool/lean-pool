/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwF
public import LeanPool.MandelbrotLocalConnectivity.CoverB
public import LeanPool.MandelbrotLocalConnectivity.PwD

/-!
# Curves that end on the lower line of an annular cover

`notes-review/AL-blueprint-A.md`, section 4 (R1) 4, (R2), package B2. `A : AC K Y P h` is the
annular cover of the bounded domain `Y` at the continuum `K`.

* `lift_low`: a curve in `Y` that ends at a point of `K` lifts to a curve that tends to the lower
  line.
* `good_line`: in each interval there is a vertical line whose image ends at a point other than a
  given one.
* `conv`: **a curve of the strip that tends to the lower line, and whose image converges,
  converges to a point of the line.**
* `koebe`: **if two curves converge to the same point of the line and their images converge, then
  the images have the same limit.** (Half circles around this point have short images.)
* `clear`: near the other points of the line the lift of such a curve is not seen.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.Sd
open MLC.CanonProof MLC.Funnel MLC.Pw MLC.Surf MLC.CoverFacts

/-- the part of a curve between two times -/
def cut (c : Cv) {a b : ℝ} (hab : a < b) (ha : a ∈ Ioo c.a c.b) (hb : b ∈ Ioo c.a c.b) : Cv where
  a := a
  b := b
  γ := c.γ
  γ' := c.γ'
  X := c.X
  lt := hab
  cont := c.cont.mono (Ioo_subset_Ioo ha.1.le hb.2.le)
  cnt := c.cnt
  der t ht := c.der t ⟨⟨ha.1.trans ht.1.1, ht.1.2.trans hb.2⟩, ht.2⟩

/-- a curve in `Y` is at least as long as the distance of two of its points -/
lemma long_of (c : Cv) {Y : Set ℂ} (hY : IsOpen Y) (hc : In c Y) {κ : ℂ} (hκ : ‖κ‖ = 1)
    {y y' δ : ℝ} (hy : y ∈ Ioo c.a c.b) (hy' : y' ∈ Ioo c.a c.b)
    (h : δ ≤ (κ * c.γ y).im - (κ * c.γ y').im) :
    ENNReal.ofReal δ ≤ c.len (Y.indicator fun _ => 1) :=
  by
  have key :
    ∀ (κ : ℂ),
      ‖κ‖ = 1 →
        ∀ a b : ℝ,
          ∀ (hab : a < b) (ha : a ∈ Ioo c.a c.b) (hb : b ∈ Ioo c.a c.b),
            ENNReal.ofReal ((κ * c.γ b).im - (κ * c.γ a).im) ≤
              c.len (Y.indicator fun _ => 1) :=
    by
    intro κ hκ a b hab ha hb
    have h1 : ContinuousOn (fun t => (κ * c.γ t).im) (Ioo c.a c.b) :=
      continuous_im.comp_continuousOn (continuousOn_const.mul c.cont)
    have hin : In (cut c hab ha hb) Y := fun t ht => hc t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have h2 :
      ENNReal.ofReal ((κ * c.γ b).im - (κ * c.γ a).im) ≤
        (cut c hab ha hb).len fun z => ENNReal.ofReal ‖deriv (fun z => κ * z) z‖ :=
      (cut c hab ha hb).im_le_len hY (F := fun z => κ * z) (by fun_prop) hin
        ((h1.continuousAt (Ioo_mem_nhds ha.1 ha.2)).tendsto.mono_left nhdsWithin_le_nhds)
        ((h1.continuousAt (Ioo_mem_nhds hb.1 hb.2)).tendsto.mono_left nhdsWithin_le_nhds)
    have h4 : ∀ z, deriv (fun z => κ * z) z = κ := fun z => by simp
    have h5 :
      (cut c hab ha hb).len (fun z => ENNReal.ofReal ‖deriv (fun z => κ * z) z‖) ≤
        (cut c hab ha hb).len (Y.indicator fun _ => 1) :=
      Cv.len_mono _ fun t ht => by
        rw [h4, hκ, indicator_of_mem (hin t ht), ENNReal.ofReal_one]
    have h6 :
      (cut c hab ha hb).len (Y.indicator fun _ => 1) ≤ c.len (Y.indicator fun _ => 1) :=
      by
      have h7 : Part (cut c hab ha hb) c := ⟨Ioo_subset_Ioo ha.1.le hb.2.le, fun _ _ => rfl⟩
      exact h7.len_le _
    exact h2.trans (h5.trans h6)
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · refine
      (ENNReal.ofReal_le_ofReal ?_).trans (key (-κ) (by rw [norm_neg, hκ]) y y' h1 hy hy')
    simp only [neg_mul, neg_im]; linarith
  · rw [h1, sub_self] at h; rw [ENNReal.ofReal_of_nonpos h]; exact zero_le
  · exact (ENNReal.ofReal_le_ofReal h).trans (key κ hκ y' y h1 hy' hy)

variable {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h)
include A

lemma per_int' {z : ℂ} (hz : z ∈ S h) (n : ℤ) : P (z + n) = P z := per_int A.period n z hz

theorem lift_low (hd : Disjoint K Y) {ρ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hρ : ContinuousOn ρ (Ioo 0
    τ)) (hm : MapsTo ρ (Ioo 0 τ) Y) {a : ℂ} (ha : a ∈ K) (hl : Tendsto ρ (𝓝[>] 0) (𝓝 a)) :
    ∃ (β : ℝ → ℂ) (τ' : ℝ), 0 < τ' ∧ τ' ≤ τ ∧ ContinuousOn β (Ioo 0 τ') ∧ MapsTo β (Ioo 0 τ')
        (S h) ∧ (∀ t ∈ Ioo 0 τ', P (β t) = ρ t) ∧ Tendsto (fun t => (β t).im) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε, hε, hi⟩ := A.inj
  -- close to `K` there are low preimages
  have key : ∀ δ > 0, ∃ σ > 0, σ ≤ τ ∧ ∀ t ∈ Ioo 0 σ, ∃ z ∈ S h, z.im < δ ∧ P z = ρ t :=
      fun δ hδ => by
    obtain ⟨O, h1, h2, h3⟩ := A.onto δ hδ
    obtain ⟨σ, h4, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hl.eventually_mem (h1.mem_nhds (h2
        ha)))
    exact ⟨min σ τ, lt_min h4 hτ, min_le_right _ _, fun t ht => h3 _ (h5 ⟨ht.1, ht.2.trans_le
        (min_le_left _ _)⟩) fun h => disjoint_left.1 hd h (hm ⟨ht.1, ht.2.trans_le (min_le_right _
        _)⟩)⟩
  obtain ⟨σ, s1, s2, s3⟩ := key (ε / 2) (by positivity)
  have hmid : σ / 2 ∈ Ioo 0 σ := ⟨by linarith, by linarith⟩
  obtain ⟨z₀, z1, z2, z3⟩ := s3 _ hmid
  have hC : Convex ℝ (ofReal '' Ioo 0 σ) := (convex_Ioo 0 σ).is_linear_image
      ofRealCLM.toLinearMap.isLinear
  have hre : MapsTo re (ofReal '' Ioo 0 σ) (Ioo 0 τ) := by rintro _ ⟨t, ht, rfl⟩; exact ⟨ht.1,
      by simpa using ht.2.trans_le s2⟩
  obtain ⟨G, g1, g2, g3, g4⟩ := A.lift _ hC (fun z => ρ z.re) (hρ.comp continuous_re.continuousOn
      hre) (hm.comp hre) _ (mem_image_of_mem _ hmid) z₀ z1 (by simpa using z3)
  let β : ℝ → ℂ := fun t => G t
  have b1 : ContinuousOn β (Ioo 0 σ) := g1.comp continuous_ofReal.continuousOn (mapsTo_image _ _)
  have b2 : MapsTo β (Ioo 0 σ) (S h) := fun t ht => g2 (mem_image_of_mem _ ht)
  have b3 : ∀ t ∈ Ioo 0 σ, P (β t) = ρ t := fun t ht => by simpa using g3 _ (mem_image_of_mem _ ht)
  have low : ∀ δ ≤ ε, ∀ t ∈ Ioo 0 σ, (β t).im < ε → (∃ z ∈ S h, z.im < δ ∧ P z = ρ t)
      → (β t).im < δ := fun δ hδ t ht h1 ⟨z, h2, h3, h4⟩ => by
    obtain ⟨n, hn⟩ := hi z h2 _ (b2 ht) (h3.trans_le hδ) h1 (h4.trans (b3 t ht).symm)
    rw [hn]; simpa using h3
  have im : ContinuousOn (fun t => (β t).im) (Ioo 0 σ) := continuous_im.comp_continuousOn b1
  -- the lift stays low
  have stay : ∀ t ∈ Ioo 0 σ, (β t).im < ε := fun t ht => by
    by_contra! h1
    have h2 : (β (σ / 2)).im < ε / 2 := by change (G _).im < _; rw [g4]; exact z2
    obtain ⟨t', h3, h4⟩ := isPreconnected_Ioo.intermediate_value hmid ht im (show 3 / 4 * ε ∈ Icc
        _ _ from ⟨by linarith, by linarith⟩)
    have h4 : (β t').im = 3 / 4 * ε := h4
    have := low (ε / 2) (by linarith) t' h3 (by rw [h4]; linarith) (s3 t' h3)
    rw [h4] at this; linarith
  refine ⟨β, σ, s1, s2, b1, b2, b3, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  obtain ⟨σ', r1, -, r3⟩ := key (min δ ε) (lt_min hδ hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min r1 s1)] with t ht
  have ht1 : t ∈ Ioo 0 σ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have := low _ (min_le_right _ _) t ht1 (stay t ht1) (r3 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  rw [Real.dist_eq, sub_zero, abs_of_pos (b2 ht1).1]; exact this.trans_le (min_le_left _ _)

theorem good_line (hb : Bornology.IsBounded Y) (B : Set ℂ) (hB : B.Countable) {s t : ℝ}
    (hst : s < t) :
    ∃ x ∈ Ioo s t, ∃ b ∉ B, Tendsto (fun y : ℝ => P (x + y * I)) (𝓝[>] 0) (𝓝 b) :=
  by
  obtain ⟨ε, hε, hi⟩ := A.inj
  have hh := A.h_pos
  set δ := min (min ε h) 1 with hδd
  have hδ : 0 < δ := lt_min (lt_min hε hh) one_pos
  set W := min (t - s) 1 / δ with hW
  have hW0 : 0 < W := div_pos (lt_min (by linarith) one_pos) hδ
  have hWδ : W * δ = min (t - s) 1 := div_mul_cancel₀ _ hδ.ne'
  let φ : ℂ → ℂ := fun w => s + δ * w
  have re : ∀ w, (φ w).re = s + δ * w.re := fun w => by simp [φ]
  have im : ∀ w, (φ w).im = δ * w.im := fun w => by simp [φ]
  have low : ∀ w ∈ Bx W, 0 < (φ w).im ∧ (φ w).im < δ := fun w hw => by
    rw [im]
    exact ⟨mul_pos hδ hw.2.1, by nlinarith [hw.2.2]⟩
  have hφ : MapsTo φ (Bx W) (S h) := fun w hw =>
    ⟨(low w hw).1, (low w hw).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hinj : InjOn (fun w => P (φ w)) (Bx W) := fun w hw w' hw' e =>
    by
    have l : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    obtain ⟨n, hn⟩ :=
      hi _ (hφ hw) _ (hφ hw') ((low w hw).2.trans_le l) ((low w' hw').2.trans_le l) e
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp only [add_re, add_im, intCast_re, intCast_im, re, im, add_zero] at h1 h2
    have h3 : ∀ w ∈ Bx W, 0 < δ * w.re ∧ δ * w.re < 1 := fun w hw =>
      ⟨mul_pos hδ hw.1.1,
        by
        have : δ * w.re < δ * W := mul_lt_mul_of_pos_left hw.1.2 hδ
        have := min_le_right (t - s) 1
        linarith [mul_comm δ W]⟩
    have h4 := h3 w hw; have h5 := h3 w' hw'
    have h6 : (-1 : ℝ) < n := by linarith
    have h7 : (n : ℝ) < 1 := by linarith
    have : n = 0 := by
      have : -1 < n := by exact_mod_cast h6
      have : n < 1 := by exact_mod_cast h7
      omega
    rw [this] at h1; simp at h1
    exact Complex.ext (h1.resolve_right hδ.ne').symm (mul_left_cancel₀ hδ.ne' h2).symm
  have hdiff : DifferentiableOn ℂ (fun w => P (φ w)) (Bx W) := A.diff.comp (by fun_prop) hφ
  have h1 :=
    leaves_land hdiff hinj (hb.subset (by rintro _ ⟨w, hw, rfl⟩; exact A.maps (hφ hw))) hB
  have h2 :
    ∃ x ∈ Ioo 0 W, ∃ b ∉ B, Tendsto (fun y : ℝ => P (φ (x + y * I))) (𝓝[>] 0) (𝓝 b) :=
    by
    by_contra! hno
    have h3 : volume (Ioo 0 W) = 0 :=
      measure_mono_null
        (fun x hx => fun h4 => by
          obtain ⟨b, h5, h6⟩ := (h4 hx).1
          exact hno x hx b h5 h6)
        (ae_iff.1 h1)
    rw [Real.volume_Ioo] at h3; exact absurd h3 (by simpa using hW0)
  obtain ⟨x, hx, b, h3, h4⟩ := h2
  refine ⟨s + δ * x, ⟨by nlinarith [mul_pos hδ hx.1], ?_⟩, b, h3, ?_⟩
  · have : δ * x < δ * W := mul_lt_mul_of_pos_left hx.2 hδ
    have := min_le_left (t - s) 1
    linarith [mul_comm δ W]
  · have h5 : Tendsto (fun y : ℝ => y / δ) (𝓝[>] 0) (𝓝[>] 0) :=
      by
      refine
        tendsto_nhdsWithin_iff.2
          ⟨((continuous_id.div_const δ).tendsto' 0 0 (by simp)).mono_left
              nhdsWithin_le_nhds,
            ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy using div_pos hy hδ
    refine (h4.comp h5).congr fun y => ?_
    have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    simp only [comp_apply, φ]; congr 1; push_cast; field_simp; ring

theorem conv (hb : Bornology.IsBounded Y) {β : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hβ : ContinuousOn β
    (Ioo 0 τ)) (hm : MapsTo β (Ioo 0 τ) (S h)) (hi : Tendsto (fun t => (β t).im) (𝓝[>] 0) (𝓝 0))
    {a : ℂ}
    (hl : Tendsto (fun t => P (β t)) (𝓝[>] 0) (𝓝 a)) : ∃ m : ℝ, Tendsto β (𝓝[>] 0) (𝓝 (m : ℂ)) := by
  -- the lines that are crossed only finitely often
  let D : Set ℝ := {x | ∃ b ≠ a, Tendsto (fun y : ℝ => P (x + y * I)) (𝓝[>] 0) (𝓝 b)}
  have hD : Dense D := dense_iff_exists_between.2 fun s t hst => by
    obtain ⟨x, hx, b, h1, h2⟩ := good_line A hb {a} (countable_singleton a) hst
    exact ⟨x, ⟨b, h1, h2⟩, hx⟩
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 τ := Ioo_mem_nhdsGT hτ
  have cross : ∀ x ∈ D, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : ℤ, (β t).re ≠ x + n := fun x ⟨b, h1, h2⟩ => by
    obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation h1
    obtain ⟨η, e1, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.eventually_mem (o1.mem_nhds o3))
    filter_upwards [hin, hi.eventually_lt_const e1, hl.eventually_mem (o2.mem_nhds o4)]
        with t h3 h4 h5 n h6
    refine disjoint_left.1 o5 (e2 ⟨(hm h3).1, h4⟩ : P (x + (β t).im * I) ∈ O) ?_
    have h7 : (x + (β t).im * I : ℂ) + n = β t := by
      refine Complex.ext ?_ ?_ <;> simp [h6]
    rw [← per_int' A (z := x + (β t).im * I) (by simpa [S] using hm h3) n, h7]; exact h5
  -- so the curve is finally on one side of such a line
  have side : ∀ x ∈ D, (∀ᶠ t in 𝓝[>] (0 : ℝ), (β t).re < x) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      x < (β t).re := fun x hx => by
    obtain ⟨η, e1, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hin.and (cross x hx))
    have hc : ContinuousOn (fun t => (β t).re) (Ioo 0 η) := continuous_re.comp_continuousOn
        (hβ.mono fun t ht => (e2 ht).1)
    have h0 : ∀ t ∈ Ioo 0 η, (β t).re ≠ x := fun t ht => by simpa using (e2 ht).2 0
    have hη : η / 2 ∈ Ioo 0 η := ⟨by linarith [mem_Ioi.1 e1], by linarith [mem_Ioi.1 e1]⟩
    rcases (h0 _ hη).lt_or_gt with h1 | h1
    · left; filter_upwards [Ioo_mem_nhdsGT e1] with t ht
      by_contra! h2
      obtain ⟨t', h3, h4⟩ := isPreconnected_Ioo.intermediate_value hη ht hc ⟨h1.le, h2⟩
      exact h0 t' h3 h4
    · right; filter_upwards [Ioo_mem_nhdsGT e1] with t ht
      by_contra! h2
      obtain ⟨t', h3, h4⟩ := isPreconnected_Ioo.intermediate_value ht hη hc ⟨h2, h1.le⟩
      exact h0 t' h3 h4
  have shift : ∀ x ∈ D, ∀ n : ℤ, x + n ∈ D := fun x ⟨b, h1, h2⟩ n => ⟨b, h1, h2.congr' (by
    filter_upwards [Ioo_mem_nhdsGT A.h_pos] with y hy
    rw [← per_int' A (z := x + y * I) (by simpa [S] using hy) n]; congr 1; push_cast; ring)⟩
  -- bounded
  obtain ⟨x, hx⟩ := hD.nonempty
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ᶠ t in 𝓝[>] (0 : ℝ), x + N < (β t).re ∧ (β t).re < x + (N + 1 : ℤ) :=
      by
    obtain ⟨η, e1, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hin.and (cross x hx))
    have hη : η / 2 ∈ Ioo 0 η := ⟨by linarith [mem_Ioi.1 e1], by linarith [mem_Ioi.1 e1]⟩
    have hc : ContinuousOn (fun t => (β t).re) (Ioo 0 η) := continuous_re.comp_continuousOn
        (hβ.mono fun t ht => (e2 ht).1)
    set N := ⌊(β (η / 2)).re - x⌋ with hNd
    have h1 := Int.floor_le ((β (η / 2)).re - x)
    have h2 := Int.lt_floor_add_one ((β (η / 2)).re - x)
    refine ⟨N, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT e1] with t ht
    constructor
    · by_contra! h3
      obtain ⟨t', h4, h5⟩ := isPreconnected_Ioo.intermediate_value ht hη hc (show x + N ∈ Icc _ _
          from ⟨h3, by rw [hNd]; linarith⟩)
      exact (e2 h4).2 N h5
    · by_contra! h3
      obtain ⟨t', h4, h5⟩ := isPreconnected_Ioo.intermediate_value hη ht hc (show x + (N + 1 : ℤ)
          ∈ Icc _ _ from ⟨by rw [hNd]; push_cast; linarith, h3⟩)
      exact (e2 h4).2 _ h5
  obtain ⟨m, h1⟩ := tendsto_of_no_upcrossings (f := 𝓝[>] (0 : ℝ)) (u := fun t => (β t).re)
      hD (fun u hu v hv huv ⟨h1, h2⟩ => by
    rcases side u hu with h3 | h3
    · exact h2 (h3.mono fun t ht => not_lt.2 (ht.trans huv).le)
    · exact h1 (h3.mono fun t ht => not_lt.2 ht.le)) ⟨_, eventually_map.2 (hN.mono fun t ht =>
        ht.2.le)⟩ ⟨_, eventually_map.2 (hN.mono fun t ht => ht.1.le)⟩
  refine ⟨m, ?_⟩
  have h2 : Tendsto (fun t => (((β t).re : ℝ) : ℂ) + (((β t).im : ℝ) : ℂ) * I) (𝓝[>] 0)
      (𝓝 ((m : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto m).comp h1).add (((continuous_ofReal.tendsto 0).comp hi).mul_const
        I)
  simpa [re_add_im] using h2

omit A in
/-- a curve that converges to `m`, and is not at `m`, crosses all small circles around `m`
-/
lemma cross_circle {β : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hβ : ContinuousOn β (Ioo 0 τ)) {m : ℂ}
    (hne : ∀ t ∈ Ioo 0 τ, β t ≠ m) (hl : Tendsto β (𝓝[>] 0) (𝓝 m)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ t ∈ Ioo 0 τ, t < σ ∧ ‖β t - m‖ = r :=
  by
  set t₁ := min τ σ / 2 with ht₁
  have h0 : 0 < min τ σ := lt_min hτ hσ
  have h1 : t₁ ∈ Ioo 0 τ := ⟨by positivity, by linarith [min_le_left τ σ]⟩
  refine ⟨‖β t₁ - m‖, norm_pos_iff.2 (sub_ne_zero.2 (hne _ h1)), fun r hr => ?_⟩
  have h2 : Tendsto (fun t => ‖β t - m‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.sub_const m).norm
  obtain ⟨t₂, h3, h4⟩ := ((h2.eventually_lt_const hr.1).and (Ioo_mem_nhdsGT h1.1)).exists
  have hs : Icc t₂ t₁ ⊆ Ioo 0 τ := fun t ht => ⟨h4.1.trans_le ht.1, ht.2.trans_lt h1.2⟩
  obtain ⟨t, h5, h6⟩ :=
    intermediate_value_Icc h4.2.le (((hβ.mono hs).sub continuousOn_const).norm)
      ⟨h3.le, hr.2.le⟩
  exact ⟨t, hs h5, h5.2.trans_lt (by linarith [min_le_right τ σ]), h6⟩

omit A in
/-- `koebe` for a map `P` that is defined and injective in a box `{|re z - m| < 1/2}` only -/
theorem koebe' (hh : 0 < h) (hY : IsOpen Y) (hb : Bornology.IsBounded Y) {m : ℝ} (hPd :
    DifferentiableOn ℂ P {z ∈ S h | |z.re - m| < 1 / 2}) (hPm : MapsTo P {z ∈ S h | |z.re - m| < 1
    / 2} Y)
    (hi : ∃ ε > 0, ∀ z ∈ S h, ∀ w ∈ S h, z.im < ε → w.im < ε → |z.re - m| < 1 / 2 → |w.re - m| < 1
        / 2 → P z = P w → z = w)
    {β₁ β₂ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (h1 : ContinuousOn β₁ (Ioo 0 τ)) (h2 : ContinuousOn β₂
        (Ioo 0 τ)) (m1 : MapsTo β₁ (Ioo 0 τ) (S h)) (m2 : MapsTo β₂ (Ioo 0 τ) (S h))
    (l1 : Tendsto β₁ (𝓝[>] 0) (𝓝 (m : ℂ))) (l2 : Tendsto β₂ (𝓝[>] 0) (𝓝 (m : ℂ))) {b₁ b₂ : ℂ}
        (p1 : Tendsto (fun t => P (β₁ t)) (𝓝[>] 0) (𝓝 b₁)) (p2 : Tendsto (fun t => P (β₂ t)) (𝓝[>]
        0) (𝓝 b₂)) :
    b₁ = b₂ := by
  by_contra hne
  have hπ := Real.pi_pos
  set d := ‖b₁ - b₂‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  -- a linear functional that separates the limits
  set κ : ℂ := I * (starRingEnd ℂ) (b₁ - b₂) / d with hκ
  have hκn : ‖κ‖ = 1 := by rw [hκ, norm_div, norm_mul, norm_I, one_mul, Complex.norm_conj, ← hd,
      norm_real, Real.norm_eq_abs, abs_of_pos hd0, div_self hd0.ne']
  have hκd : (κ * b₁).im - (κ * b₂).im = d := by
    rw [← sub_im, ← mul_sub, hκ, div_mul_eq_mul_div, mul_assoc, mul_comm (starRingEnd ℂ _),
        mul_conj, normSq_eq_norm_sq, ← hd]
    have : (I * ((d ^ 2 : ℝ) : ℂ) / d : ℂ) = ((d : ℝ) : ℂ) * I := by
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
      push_cast; field_simp
    rw [this]; simp
  obtain ⟨ε, hε, hi⟩ := hi
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (κ * b₁).im - d / 4 < (κ * P (β₁ t)).im :=
      ((continuous_im.tendsto _).comp (p1.const_mul κ)).eventually_const_lt (by linarith)
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (κ * P (β₂ t)).im < (κ * b₂).im + d / 4 :=
      ((continuous_im.tendsto _).comp (p2.const_mul κ)).eventually_lt_const (by linarith)
  obtain ⟨σ, s1, s2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e1.and e2)
  have ne : ∀ {β : ℝ → ℂ}, MapsTo β (Ioo 0 τ) (S h) → ∀ t ∈ Ioo 0 τ, β t ≠ (m : ℂ) :=
      fun hm t ht e => by have := (hm ht).1; rw [e] at this; simp at this
  obtain ⟨r₁, r1, c1⟩ := cross_circle hτ h1 (ne m1) l1 s1
  obtain ⟨r₂, r2, c2⟩ := cross_circle hτ h2 (ne m2) l2 s1
  obtain ⟨r, r0, hr⟩ := exists_between (show 0 < min (min r₁ r₂) (min (min ε h) (1 / 2))
      from lt_min (lt_min r1 r2) (lt_min (lt_min hε hh) (by norm_num)))
  simp only [lt_min_iff] at hr
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5⟩ := hr
  -- the half circles
  set F : ℂ → ℂ := fun w => m - r * exp (-(π * w)) with hF
  have him : ∀ z, (F z).im = r * (Real.exp (-(π * z.re)) * Real.sin (π * z.im)) :=
      fun z => by simp [hF, Complex.exp_im, Complex.exp_re]
  have hre : ∀ z, (F z).re = m - r * (Real.exp (-(π * z.re)) * Real.cos (π * z.im)) :=
      fun z => by simp [hF, Complex.exp_im, Complex.exp_re]
  have hlow : ∀ z : ℂ, 0 < z.re → z.im ∈ Ioo (0 : ℝ) 1 → 0 < (F z).im ∧ (F z).im < r ∧ |(F z).re -
      m| < 1 / 2 := fun z hz hz' => by
    have a1 : 0 < Real.sin (π * z.im) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hz'.1)
        (by nlinarith [hz'.2])
    have a2 : Real.exp (-(π * z.re)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have a3 := Real.sin_le_one (π * z.im)
    have a4 := Real.exp_pos (-(π * z.re))
    refine ⟨by rw [him]; positivity, ?_, ?_⟩
    · rw [him]
      have : Real.exp (-(π * z.re)) * Real.sin (π * z.im) < 1 := by nlinarith
      nlinarith
    · rw [hre, show m - r * (Real.exp (-(π * z.re)) * Real.cos (π * z.im)) - m = -(r * (Real.exp
        (-(π * z.re)) * Real.cos (π * z.im))) by ring, abs_neg, abs_mul, abs_mul, abs_of_pos r0,
        abs_of_pos a4]
      have := Real.abs_cos_le_one (π * z.im)
      have : Real.exp (-(π * z.re)) * |Real.cos (π * z.im)| ≤ 1 :=
          by nlinarith [abs_nonneg (Real.cos (π * z.im))]
      nlinarith
  have hFm : ∀ W, MapsTo F (Bx W) (S h) := fun W z hz => ⟨(hlow z hz.1.1 hz.2).1,
      (hlow z hz.1.1 hz.2).2.1.trans q4⟩
  have hFd : ∀ W, DifferentiableOn ℂ (fun w => P (F w)) (Bx W) := fun W => hPd.comp (by fun_prop)
      fun z hz => ⟨hFm W hz, (hlow z hz.1.1 hz.2).2.2⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hFi : ∀ W, InjOn (fun w => P (F w)) (Bx W) := fun W z hz w hw e => by
    have a1 := hlow z hz.1.1 hz.2
    have a2 := hlow w hw.1.1 hw.2
    have hn := hi _ (hFm W hz) _ (hFm W hw) (a1.2.1.trans q3) (a2.2.1.trans q3) a1.2.2 a2.2.2 e
    have a6 : exp (-(π * w)) = exp (-(π * z)) := by
      refine mul_left_cancel₀ hrc ?_
      simp only [hF] at hn; linear_combination hn
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 a6
    have a7 : -(π * w.im) = -(π * z.im) + (k : ℝ) * (2 * π) := by
      simpa using congrArg Complex.im hk
    have a8 : -(π * w.re) = -(π * z.re) := by
      simpa using congrArg Complex.re hk
    have a9 : z.im - w.im = 2 * k := by
      have : π * (z.im - w.im - 2 * k) = 0 := by linear_combination a7
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hπ.ne'
      · linarith
    have : k = 0 := by
      have b1 : (2 * k : ℝ) < 1 := by linarith [hz.2.2, hw.2.1]
      have b2 : (-1 : ℝ) < 2 * k := by linarith [hz.2.1, hw.2.2]
      have b3 : 2 * k < 1 := by exact_mod_cast b1
      have b4 : -1 < 2 * k := by exact_mod_cast b2
      omega
    refine Complex.ext (mul_left_cancel₀ hπ.ne' (neg_injective a8)).symm ?_
    rw [this] at a9; simp at a9; linarith
  -- a point of the strip on a small circle around `m` is on a half circle
  have hon : ∀ z ∈ S h, ∀ x > 0, ‖z - m‖ = r * Real.exp (-(π * x)) → ∃ y ∈ Ioo (0 : ℝ) 1,
      F (x + y * I) = z := fun z hz x hx hn => by
    have hs : 0 < r * Real.exp (-(π * x)) := mul_pos r0 (Real.exp_pos _)
    -- `m - z` is in the lower half plane, `π y = arg (m - z) + π - π`
    set u : ℂ := (z - m) with hu
    have u1 : 0 < u.im := by simpa [hu] using hz.1
    have u2 := arg_mem u1
    refine ⟨1 - arg u / π, ⟨by rw [sub_pos, div_lt_one hπ]; exact u2.2,
        by have := div_pos u2.1 hπ; linarith⟩, ?_⟩
    have a1 : exp (-(π * (x + ((1 - arg u / π : ℝ) : ℂ) * I))) = -((Real.exp (-(π * x)) : ℝ) : ℂ)
        * exp (arg u * I) := by
      have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      rw [show (-(π * (x + ((1 - arg u / π : ℝ) : ℂ) * I)) : ℂ) = ((-(π * x) : ℝ) : ℂ) + (-(π * I)
          + arg u * I) by push_cast; field_simp; ring, Complex.exp_add, Complex.exp_add,
          exp_neg_pi_mul_I, ofReal_exp]; ring
    have a2 : (‖u‖ : ℂ) * exp (arg u * I) = u := norm_mul_exp_arg_mul_I u
    rw [hn] at a2
    simp only [hF, a1]
    push_cast at a2 ⊢
    linear_combination a2
  -- the leaves are long
  have hlong : ∀ x > 0, ∀ c, Leaf (fun w => P (F w)) x c → ENNReal.ofReal (d / 2)
      ≤ c.len (Y.indicator fun _ => 1) := fun x hx c hc => by
    have hs : r * Real.exp (-(π * x)) < r := by
      have hexp := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (mul_pos hπ hx))
      exact mul_lt_of_lt_one_right r0 hexp
    have hs0 : 0 < r * Real.exp (-(π * x)) := mul_pos r0 (Real.exp_pos _)
    obtain ⟨t, t1, t2, t3⟩ := c1 _ ⟨hs0, hs.trans q1⟩
    obtain ⟨t', t1', t2', t3'⟩ := c2 _ ⟨hs0, hs.trans q2⟩
    obtain ⟨y, y1, y2⟩ := hon _ (m1 t1) x hx t3
    obtain ⟨y', y1', y2'⟩ := hon _ (m2 t1') x hx t3'
    have b1 := (s2 ⟨t1.1, t2⟩).1
    have b2 := (s2 ⟨t1'.1, t2'⟩).2
    obtain ⟨ca, cb, cg⟩ := hc
    have hin : In c Y := fun s hs => by
      rw [ca, cb] at hs; rw [cg s hs]; exact hPm ⟨hFm (x + 1) (bx_pt ⟨hx, by linarith⟩ hs),
          (hlow _ (by simpa using hx) (by simpa using hs)).2.2⟩
    exact long_of c hY hin hκn (by rw [ca, cb]; exact y1) (by rw [ca, cb]; exact y1')
        (by rw [cg y y1, cg y' y1']; simp only [y2, y2']; linarith)
  -- so their number is bounded
  set ar : ℝ≥0∞ := volume Y with har
  have har0 : ar ≠ ⊤ := hb.measure_lt_top.ne
  have hc0 : ENNReal.ofReal (d / 2) ≠ 0 := by simpa using hd0
  have bound : ∀ W > 0, ENNReal.ofReal W ≤ (ENNReal.ofReal (d / 2))⁻¹ ^ 2 * ar := fun W hW => by
    have a1 := leaf_lower (hFd W) (hFi W) (X := Ioo 0 W) Subset.rfl
    rw [Real.volume_Ioo, sub_zero] at a1
    refine a1.trans ((pw_le (ρ := Y.indicator fun _ => (ENNReal.ofReal (d / 2))⁻¹)
        ⟨measurable_const.indicator hY.measurableSet, ?_⟩).trans ?_)
    · rintro c ⟨x, hx, hc⟩
      have a2 := hlong x hx.1 c hc
      have a3 : c.len (Y.indicator fun _ => (ENNReal.ofReal (d / 2))⁻¹) = (ENNReal.ofReal (d /
          2))⁻¹ * c.len (Y.indicator fun _ => 1) := by
        unfold Cv.len
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]
        refine lintegral_congr fun t => ?_
        by_cases h : c.γ t ∈ Y <;> simp [h]
      rw [a3]
      calc (1 : ℝ≥0∞) = (ENNReal.ofReal (d / 2))⁻¹ * ENNReal.ofReal (d / 2) :=
          (ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top).symm
        _ ≤ _ := mul_le_mul_right a2 _
    · have : ∀ z, (Y.indicator fun _ => (ENNReal.ofReal (d / 2))⁻¹) z ^ 2 = Y.indicator (fun _ =>
        (ENNReal.ofReal (d / 2))⁻¹ ^ 2) z := fun z => by by_cases h : z ∈ Y <;> simp [h]
      simp only [this]
      rw [lintegral_indicator hY.measurableSet, setLIntegral_const]
  have hfin : (ENNReal.ofReal (d / 2))⁻¹ ^ 2 * ar ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.2 hc0)) har0
  have := bound (((ENNReal.ofReal (d / 2))⁻¹ ^ 2 * ar).toReal + 1) (by positivity)
  rw [ENNReal.ofReal_le_iff_le_toReal hfin] at this
  linarith

theorem koebe (hY : IsOpen Y) (hb : Bornology.IsBounded Y) {β₁ β₂ : ℝ → ℂ} {τ : ℝ}
    (hτ : 0 < τ) (h1 : ContinuousOn β₁ (Ioo 0 τ)) (h2 : ContinuousOn β₂ (Ioo 0 τ))
    (m1 : MapsTo β₁ (Ioo 0 τ) (S h)) (m2 : MapsTo β₂ (Ioo 0 τ) (S h)) {m : ℝ}
    (l1 : Tendsto β₁ (𝓝[>] 0) (𝓝 (m : ℂ))) (l2 : Tendsto β₂ (𝓝[>] 0) (𝓝 (m : ℂ)))
    {b₁ b₂ : ℂ} (p1 : Tendsto (fun t => P (β₁ t)) (𝓝[>] 0) (𝓝 b₁))
    (p2 : Tendsto (fun t => P (β₂ t)) (𝓝[>] 0) (𝓝 b₂)) : b₁ = b₂ :=
  by
  obtain ⟨ε, hε, hi⟩ := A.inj
  refine
    koebe' A.h_pos hY hb (A.diff.mono fun _ hz => hz.1) (fun _ hz => A.maps hz.1)
      ⟨ε, hε, fun z hz w hw a1 a2 a3 a4 e => ?_⟩ hτ h1 h2 m1 m2 l1 l2 p1 p2
  obtain ⟨n, hn⟩ := hi _ hz _ hw a1 a2 e
  have a5 := congrArg Complex.re hn
  simp only [add_re, intCast_re] at a5
  have a6 := abs_lt.1 a3; have a7 := abs_lt.1 a4
  have h6 : (-1 : ℝ) < n := by linarith
  have h7 : (n : ℝ) < 1 := by linarith
  have : n = 0 := by
    have : -1 < n := by exact_mod_cast h6
    have : n < 1 := by exact_mod_cast h7
    omega
  rw [hn, this]; simp

/-- near a point of the line that is not a translate of the end of `β`, the image of `β` is not
seen -/
theorem clear {ρ β : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hm : MapsTo β (Ioo 0 τ) (S h)) (hP : ∀ t ∈ Ioo 0
    τ, P (β t) = ρ t) {m : ℝ} (hl : Tendsto β (𝓝[>] 0) (𝓝 (m : ℂ))) {y : ℝ} (hy : ∀ n : ℤ,
    y ≠ m + n) :
    ∃ σ ∈ Ioc 0 τ, ∀ᶠ z in 𝓝[S h] (y : ℂ), ∀ t ∈ Ioo 0 σ, P z ≠ ρ t := by
  obtain ⟨ε, hε, hi⟩ := A.inj
  -- the distance of `y` from the translates
  obtain ⟨η, e0, e1⟩ : ∃ η > 0, ∀ n : ℤ, η ≤ |y - m - n| := by
    refine ⟨min (Int.fract (y - m)) (1 - Int.fract (y - m)), lt_min ((Int.fract_nonneg _).lt_of_ne
        fun h => ?_) (by linarith [Int.fract_lt_one (y - m)]), fun n => ?_⟩
    · obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h.symm; exact hy n (by rw [hn]; ring)
    · have h1 := Int.floor_add_fract (y - m)
      rcases le_or_gt n ⌊y - m⌋ with h2 | h2
      · have : (n : ℝ) ≤ ⌊y - m⌋ := by exact_mod_cast h2
        exact (min_le_left _ _).trans ((by linarith : _ ≤ y - m - n).trans (le_abs_self _))
      · have : (⌊y - m⌋ + 1 : ℝ) ≤ n := by exact_mod_cast h2
        exact (min_le_right _ _).trans ((by linarith : _ ≤ -(y - m - n)).trans (neg_le_abs _))
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (β t).im < ε ∧ |(β t).re - m| < η / 2 := by
    refine (((continuous_im.tendsto (m : ℂ)).comp hl).eventually_lt_const (by simpa using hε)).and
        ?_
    have := (((continuous_re.tendsto (m : ℂ)).comp hl).sub_const m).abs
    exact this.eventually_lt_const (by simpa using e0)
  obtain ⟨σ, s1, s2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨min σ τ, ⟨lt_min s1 hτ, min_le_right _ _⟩, ?_⟩
  have h2 : ∀ᶠ z in 𝓝 (y : ℂ), z.im < ε ∧ |z.re - y| < η / 2 :=
    ((continuous_im.tendsto (y : ℂ)).eventually_lt_const (by simpa using hε)).and
      (((continuous_re.sub continuous_const).abs.tendsto' (y : ℂ) 0 (by simp)).eventually_lt_const
          (by positivity))
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z h3 hz t ht he
  have ht' : t ∈ Ioo 0 τ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have h4 := s2 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨n, hn⟩ := hi _ (hm ht') z hz h4.1 h3.1 ((hP t ht').trans he.symm)
  have h5 := congrArg Complex.re hn
  simp only [add_re, intCast_re] at h5
  have h6 := e1 n
  have h7 : y - m - n = -(z.re - y) + ((β t).re - m) := by rw [h5]; ring
  rw [h7] at h6
  have := (abs_add_le (-(z.re - y)) ((β t).re - m)).trans_lt
    (by rw [abs_neg]; exact add_lt_add h3.2 h4.2)
  linarith

end MLC.Sd
