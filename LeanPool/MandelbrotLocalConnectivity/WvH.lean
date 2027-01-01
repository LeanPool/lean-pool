/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LcA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# Widths of families of arcs in a strip

`notes-review/Bounds-blueprint.md`, W1 (`DL-waves.md`, Lemmas 1 and 2).

* `exit_len`: a curve that comes close to an interval `J` of the line, and later is at distance `≥
  r` from it, has length at least `r` in the rectangle of height `r` over the `r`-neighbourhood of
  `J`.
* `far_arcs`: **the arcs of a strip from an interval of length `r` to points at distance at least
  `r` from it have width at most 3.**
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Wv
open Funnel (S)
open MLC.Pw MLC.Lc MLC.Sd MLC.Surf MLC.CanonProof

/-- the rectangle of height `r` over the `r`-neighbourhood of `J` -/
def Nb (J : Set ℝ) (r : ℝ) : Set ℂ := {z | infDist z.re J ≤ r ∧ z.im ≤ r}

lemma nb_meas (J : Set ℝ) (r : ℝ) : MeasurableSet (Nb J r) :=
  ((isClosed_le ((continuous_infDist_pt J).comp continuous_re) continuous_const).inter
      (isClosed_le continuous_im continuous_const)).measurableSet

theorem exit_len (c : Cv) {J : Set ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : Tendsto (fun t => max (infDist (c.γ t).re J) (c.γ t).im) (𝓝[>] c.a) (𝓝 0))
    (h1 : ∀ ε > 0, ∃ᶠ t in 𝓝[<] c.b, r - ε ≤ max (infDist (c.γ t).re J) (c.γ t).im) :
    ENNReal.ofReal r ≤ c.len ((Nb J r).indicator fun _ => 1) :=
  by
  have hm : (c.a + c.b) / 2 ∈ Ioo c.a c.b := ⟨by linarith [c.lt], by linarith [c.lt]⟩
  set f : ℝ → ℝ := fun t => max (infDist (c.γ t).re J) (c.γ t).im with hf
  have key :
    ∀ ε ∈ Ioo 0 (r / 2),
      ENNReal.ofReal (r - 2 * ε) ≤ c.len ((Nb J r).indicator fun _ => 1) :=
    fun ε hε =>
    by
    obtain ⟨s, s1, s2⟩ :=
      ((show ∀ᶠ s in 𝓝[>] c.a, s ∈ Ioo c.a ((c.a + c.b) / 2) from Ioo_mem_nhdsGT hm.1).and
          (h0.eventually_lt_const hε.1)).exists
    obtain ⟨t, t2, t1⟩ :=
      ((h1 ε hε.1).and_eventually
          (show ∀ᶠ s in 𝓝[<] c.b, s ∈ Ioo ((c.a + c.b) / 2) c.b from
            Ioo_mem_nhdsLT hm.2)).exists
    have hst : s < t := s1.2.trans t1.1
    have hs : s ∈ Ioo c.a c.b := ⟨s1.1, s1.2.trans hm.2⟩
    have hsub : Icc s t ⊆ Ioo c.a c.b := fun r hr =>
      ⟨hs.1.trans_le hr.1, hr.2.trans_lt t1.2⟩
    have hfc : ContinuousOn f (Icc s t) :=
      (((continuous_infDist_pt J).comp continuous_re).max continuous_im).comp_continuousOn
        (c.cont.mono hsub)
    obtain ⟨u, ⟨hu, hu1⟩, hmin⟩ :=
      (isCompact_Icc.of_isClosed_subset
            (hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r - ε)))
            inter_subset_left).exists_isLeast
        ⟨t, ⟨hst.le, le_rfl⟩, t2⟩
    have hus : s < u :=
      hu.1.lt_of_ne fun h => by
        have h2 : r - ε ≤ f u := hu1
        rw [← h] at h2
        linarith [hε.2]
    have hN : ∀ v ∈ Ioo s u, c.γ v ∈ Nb J r := fun v hv =>
      by
      have : f v < r - ε := by by_contra hcon; exact absurd (hmin ⟨⟨hv.1.le, hv.2.le.trans
          hu.2⟩, not_lt.1 hcon⟩) (not_le.2 hv.2)
      have := max_lt_iff.1 this
      exact ⟨by linarith [hε.1], by linarith [hε.1]⟩
    have s3 := max_lt_iff.1 s2
    rcases le_max_iff.1 (show r - ε ≤ max _ _ from hu1) with h | h
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (seg_re c hus hs (hsub hu) hN)
      have := infDist_le_infDist_add_dist (s := J) (x := (c.γ u).re) (y := (c.γ s).re)
      rw [Real.dist_eq] at this
      linarith [hε.1]
    · have := seg c (κ := 1) (by simp) hus hs (hsub hu) hN
      simp only [one_mul] at this
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans this
  refine
    le_of_tendsto (f := fun ε : ℝ => ENNReal.ofReal (r - 2 * ε)) (x := 𝓝[>] 0) ?_
      (by filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with ε hε using key ε hε)
  have h3 : Continuous fun ε : ℝ => ENNReal.ofReal (r - 2 * ε) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- the area of the part of the rectangle in the strip -/
lemma nb_vol {h r x₀ : ℝ} (hr : 0 < r) :
    volume (Nb (Icc x₀ (x₀ + r)) r ∩ S h) ≤ ENNReal.ofReal (3 * r) * ENNReal.ofReal r :=
  by
  have h1 : Nb (Icc x₀ (x₀ + r)) r ∩ S h ⊆ Icc (x₀ - r) (x₀ + 2 * r) ×ℂ Icc 0 r :=
    by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨y, hy, hd⟩ :=
      isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.2 (show x₀ ≤ x₀ + r by linarith))
        z.re
    rw [hd, Real.dist_eq, abs_le] at h1
    exact ⟨⟨by linarith [hy.1, h1.1], by linarith [hy.2, h1.2]⟩, h3.1.le, h2⟩
  refine (measure_mono h1).trans ?_
  rw [vol_rect measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  exact
    mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
      (ENNReal.ofReal_le_ofReal (by linarith))

/-- **Far arcs.** -/
theorem far_arcs {h r x₀ : ℝ} (hr : 0 < r) :
    pw
        {c |
          In c (S h) ∧
            ∃ x y : ℝ,
              x ∈ Icc x₀ (x₀ + r) ∧
                (∀ s ∈ Icc x₀ (x₀ + r), r ≤ |y - s|) ∧
                  Tendsto c.γ (𝓝[>] c.a) (𝓝 x) ∧ Tendsto c.γ (𝓝[<] c.b) (𝓝 y)} ≤
      3 :=
  by
  set J := Icc x₀ (x₀ + r) with hJ
  have hJn : J.Nonempty := nonempty_Icc.2 (by linarith)
  have hpos : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  set a : ℝ≥0∞ := (ENNReal.ofReal r)⁻¹
  refine
    (pw_le (ρ := (Nb J r ∩ S h).indicator fun _ => a)
          ⟨measurable_const.indicator
              ((nb_meas J r).inter (Funnel.isOpen_S h).measurableSet),
            ?_⟩).trans
      ?_
  · rintro c ⟨hc, x, y, hx, hy, h0, h1⟩
    have g :
      ∀ {u : ℝ} {l : Filter ℝ},
        Tendsto c.γ l (𝓝 u) →
          Tendsto (fun t => max (infDist (c.γ t).re J) (c.γ t).im) l
            (𝓝 (max (infDist u J) 0)) :=
      fun {u l} hu =>
      by
      have hcn : Continuous fun z : ℂ => max (infDist z.re J) z.im :=
        ((continuous_infDist_pt J).comp continuous_re).max continuous_im
      simpa [Function.comp_def] using (hcn.tendsto (u : ℂ)).comp hu
    have h2 : r ≤ infDist y J := (le_infDist hJn).2 fun s hs => hy s hs
    have h3 :=
      exit_len c (J := J) hr (by simpa [infDist_zero_of_mem hx] using g h0) fun ε hε =>
        (((g h1).eventually_const_lt
                (show r - ε < max (infDist y J) 0 from
                  (by linarith : r - ε < infDist y J).trans_le (le_max_left _ _))).mono
            fun _ h => h.le).frequently
    refine le_trans ?_ (len_inter c hc a)
    have h4 :
      c.len ((Nb J r).indicator fun _ => a) = a * c.len ((Nb J r).indicator fun _ => 1) :=
      by
      unfold Cv.len
      rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hpos)]
      refine lintegral_congr fun t => ?_
      by_cases hN : c.γ t ∈ Nb J r <;> simp [hN, a]
    rw [h4]
    exact
      (ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top).ge.trans (mul_le_mul_right h3 _)
  · have h5 :
      ∀ z,
        (Nb J r ∩ S h).indicator (fun _ => a) z ^ 2 =
          (Nb J r ∩ S h).indicator (fun _ => a ^ 2) z :=
      fun z => by by_cases hz : z ∈ Nb J r ∩ S h <;> simp [hz]
    simp_rw [h5]
    rw [lintegral_indicator_const ((nb_meas J r).inter (Funnel.isOpen_S h).measurableSet)]
    refine (mul_le_mul_right (nb_vol hr) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num),
      show
        a ^ 2 * (ENNReal.ofReal 3 * ENNReal.ofReal r * ENNReal.ofReal r) =
          ENNReal.ofReal 3 * ((a * ENNReal.ofReal r) * (a * ENNReal.ofReal r))
        by ring,
      ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top]
    simp

end MLC.Wv
