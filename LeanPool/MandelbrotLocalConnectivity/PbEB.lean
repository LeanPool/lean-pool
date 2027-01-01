/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BersRD
public import LeanPool.MandelbrotLocalConnectivity.StrA

/-! # Tools for the pull-back argument (`Tun.PullBack`), XIX: distortion on one side

`SQ F S z l H`: near `z`, for points `a, b` of the set `S` with `|a - z| ≤ l |b - z|`, `|F a - F
z| ≤ H |F b - F z|`.
* `sq_of_mqc`: metrically quasiconformal maps satisfy it, with constants that depend only on the
  constant of the map;
* `SQ.anchor`: finitely many sets with a common curve that ends at `z`;
* `SQ.shot`: composition with holomorphic maps with nonzero derivative, on both sides;
* `SQ.cond`: if `S` is a neighbourhood, this is the metric condition. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.Gehr MLC.Str

/-- the distortion of `F` at `z` on the set `S` -/
def SQ (F : ℂ → ℂ) (S : Set ℂ) (z : ℂ) (l H : ℝ) : Prop :=
  ∃ ε > 0,
    ∀ a ∈ S,
      ∀ b ∈ S,
        dist b z < ε → dist a z ≤ l * dist b z → dist (F a) (F z) ≤ H * dist (F b) (F z)

variable {F F' G P : ℂ → ℂ} {S S' : Set ℂ} {z : ℂ} {l H : ℝ}

lemma SQ.mono (h : SQ F S z l H) (hS : S' ⊆ S) : SQ F S' z l H := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun a ha b hb => h a (hS ha) b (hS hb)⟩

lemma SQ.le (h : SQ F S z l H) {H' : ℝ} (hH : H ≤ H') : SQ F S z l H' :=
  by
  obtain ⟨ε, hε, h⟩ := h
  exact
    ⟨ε, hε, fun a ha b hb h1 h2 =>
      (h a ha b hb h1 h2).trans (mul_le_mul_of_nonneg_right hH dist_nonneg)⟩

lemma SQ.slack (h : SQ F S z l H) {l' : ℝ} (hl : l' ≤ l) : SQ F S z l' H :=
  by
  obtain ⟨ε, hε, h⟩ := h
  exact
    ⟨ε, hε, fun a ha b hb h1 h2 =>
      h a ha b hb h1 (h2.trans (mul_le_mul_of_nonneg_right hl dist_nonneg))⟩

/-- the condition only concerns points near `z` -/
lemma SQ.local (h : SQ F S z l H) (hl : 0 < l) (hS : ∀ᶠ a in 𝓝 z, a ∈ S' → a ∈ S)
    (hF : ∀ᶠ a in 𝓝 z, a ∈ S' → F' a = F a) (hz : F' z = F z) : SQ F' S' z l H :=
  by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hS.and hF)
  refine ⟨min ε (min δ (δ / l)), by positivity, fun a ha b hb hb1 hab => ?_⟩
  have b1 := hb1.trans_le (min_le_left _ _)
  have b2 := hb1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b3 := hb1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have a1 : dist a z < δ := hab.trans_lt (by rw [lt_div_iff₀ hl] at b3; linarith)
  obtain ⟨p1, p2⟩ := h1 a1
  obtain ⟨q1, q2⟩ := h1 b2
  rw [hz, p2 ha, q2 hb]
  exact h a (p1 ha) b (q1 hb) b1 hab

lemma SQ.congr (h : SQ F S z l H) (hl : 0 < l) (hF : ∀ᶠ a in 𝓝 z, a ∈ S → F' a = F a)
    (hz : F' z = F z) : SQ F' S z l H :=
  h.local hl (.of_forall fun _ => id) hF hz

/-- metrically quasiconformal maps -/
theorem sq_of_mqc (H l : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (N : Set ℂ) (ψ : ℂ → ℂ), MQc N ψ H → ∀ z ∈ N, ∀ S, SQ ψ S z l T :=
  by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt l (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨T, hT, key⟩ := large H n
  refine ⟨T, hT, fun N ψ h z hz S => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (key N ψ h z hz)
  refine ⟨δ, hδ, fun a _ b _ hb hab => ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := b) (y := z)) with h0 | h0
  · rw [← h0, mul_zero] at hab
    have h2 : a = z := dist_le_zero.1 hab
    rw [h2, dist_self]; positivity
  · exact h1 ⟨h0, hb⟩ a b (hab.trans (by gcongr)) rfl

/-- **finitely many sets with a common curve** -/
theorem SQ.anchor {ι : Type*} [Finite ι] {T : ι → Set ℂ} (h : ∀ i, SQ F (T i) z l H)
    (hl : 1 ≤ l) (hH : 0 ≤ H)
    (hW : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w, dist w z = r ∧ ∀ i, w ∈ T i) :
    SQ F (⋃ i, T i) z l (H * H) :=
  by
  rcases isEmpty_or_nonempty ι with he | hne
  · exact ⟨1, one_pos, fun a ha => by simp at ha⟩
  choose ε hε h1 using h
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hW
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε
  refine ⟨min δ (ε i₀), lt_min hδ (hε i₀), fun a ha b hb hb1 hab => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 ha
  obtain ⟨j, hj⟩ := mem_iUnion.1 hb
  rcases eq_or_lt_of_le (dist_nonneg (x := b) (y := z)) with h0 | h0
  · rw [← h0, mul_zero] at hab
    have h3 : a = z := dist_le_zero.1 hab
    rw [h3, dist_self]; positivity
  · obtain ⟨w, w1, w2⟩ := h2 ⟨h0, hb1.trans_le (min_le_left _ _)⟩
    have h3 : ∀ i, dist b z < ε i := fun i =>
      hb1.trans_le ((min_le_right _ _).trans (hi₀ i))
    have h4 := h1 i a hi w (w2 i) (by rw [w1]; exact h3 i) (by rw [w1]; exact hab)
    have h5 := h1 j w (w2 j) b hj (h3 j) (by rw [w1]; nlinarith)
    calc
      _ ≤ H * dist (F w) (F z) := h4
      _ ≤ H * (H * dist (F b) (F z)) := by gcongr
      _ = _ := by ring

/-- the metric condition -/
lemma SQ.cond (h : SQ F S z l H) (hl : 1 ≤ l) (hS : S ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Cond F H z r :=
  by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 hS
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδ)] with r hr a b ha hb
  have r1 := hr.2.trans_le (min_le_left _ _)
  have r2 := hr.2.trans_le (min_le_right _ _)
  exact
    h a (h1 (by rw [mem_ball, ha]; exact r2)) b (h1 (by rw [mem_ball, hb]; exact r2))
      (by rw [hb]; exact r1) (by rw [ha, hb]; nlinarith [hr.1])

/-- distances at a point with nonzero derivative -/
lemma deriv_dist {g : ℂ → ℂ} {d : ℂ} (hg : HasDerivAt g d z) (hd : d ≠ 0) :
    ∀ᶠ a in 𝓝 z,
      ‖d‖ / 2 * dist a z ≤ dist (g a) (g z) ∧ dist (g a) (g z) ≤ 2 * ‖d‖ * dist a z :=
  by
  have hd0 := norm_pos_iff.2 hd
  filter_upwards [BersR.near_deriv hg hd] with a h
  simp only [dist_eq_norm]
  have h1 := mul_nonneg hd0.le (norm_nonneg (a - z))
  constructor <;> nlinarith [h.1, h.2]

/-- **composition with holomorphic maps on both sides** -/
theorem SQ.shot {g : ℂ → ℂ} {d e : ℂ} (hg : HasDerivAt g d z) (hd : d ≠ 0)
    (hP : HasDerivAt P e (F z)) (he : e ≠ 0) (hc : ContinuousWithinAt F S z)
    (hz : P (F z) = G (g z)) (hS : ∀ᶠ a in 𝓝 z, a ∈ S → g a ∈ S' ∧ P (F a) = G (g a))
    (hl : 0 < l) (hH : 0 ≤ H) (h : SQ G S' (g z) (4 * l) H) : SQ F S z l (4 * H) :=
  by
  obtain ⟨ε, hε, h⟩ := h
  have d0 := norm_pos_iff.2 hd; have e0 := norm_pos_iff.2 he
  have h1 :
    ∀ᶠ a in 𝓝 z,
      a ∈ S →
        ‖e‖ / 2 * dist (F a) (F z) ≤ dist (P (F a)) (P (F z)) ∧
          dist (P (F a)) (P (F z)) ≤ 2 * ‖e‖ * dist (F a) (F z) :=
    eventually_nhdsWithin_iff.1 (hc.tendsto.eventually (deriv_dist hP he))
  obtain ⟨δ, hδ, h2⟩ :=
    Metric.eventually_nhds_iff.1
      ((h1.and hS).and
        ((deriv_dist hg hd).and (hg.continuousAt.eventually (ball_mem_nhds _ hε))))
  refine ⟨min δ (δ / l), by positivity, fun a ha b hb hb1 hab => ?_⟩
  have b2 := hb1.trans_le (min_le_left _ _)
  have b3 := hb1.trans_le (min_le_right _ _)
  have a1 : dist a z < δ := hab.trans_lt (by rw [lt_div_iff₀ hl] at b3; linarith)
  obtain ⟨⟨p1, p2⟩, p3, -⟩ := h2 a1
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := h2 b2
  obtain ⟨p4, p5⟩ := p2 ha
  obtain ⟨q5, q6⟩ := q2 hb
  have h3 :=
    h (g a) p4 (g b) q5 q4
      (by
        have : dist a z * ‖d‖ ≤ l * dist b z * ‖d‖ := mul_le_mul_of_nonneg_right hab d0.le
        nlinarith [p3.2, mul_le_mul_of_nonneg_left q3.1 hl.le])
  rw [← p5, ← q6, ← hz] at h3
  have h4 := (p1 ha).1
  have h5 := (q1 hb).2
  have h6 : ‖e‖ / 2 * dist (F a) (F z) ≤ ‖e‖ / 2 * (4 * H * dist (F b) (F z)) := by
    calc
      _ ≤ _ := h4
      _ ≤ _ := h3
      _ ≤ H * (2 * ‖e‖ * dist (F b) (F z)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 (by positivity)

end MLC.Pb
