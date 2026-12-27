/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SdC
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.SingularIntegral.Beurling.Kernel

/-!
# The Wave Lemma, part B: periodic metrics and the length of the good arcs

* `push_per`: a periodic metric is pushed forward by a map with the period `d`; the area is that
  of one period.
* `good_len`: an arc that crosses the rectangle and enters the part `2 ≤ Re` has length `≥ 1` in
  the part `1 < Re`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Wy
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Surf

/-! ## 1. The period `d` -/

/-- a fundamental domain of the strip for `z ↦ z + d` -/
def Fp (d : ℕ) (h : ℝ) : Set ℂ := Ico 0 (d : ℝ) ×ℂ Ioo 0 h

variable {d : ℕ} {h : ℝ}

lemma fp_sub : Fp d h ⊆ S h := fun _ hz => hz.2

lemma fp_meas : MeasurableSet (Fp d h) :=
  (measurableSet_Ico.preimage measurable_re).inter
    (measurableSet_Ioo.preimage measurable_im)

lemma fp_vol (d : ℕ) (h : ℝ) : volume (Fp d h) = ENNReal.ofReal d * ENNReal.ofReal h := by
  rw [Fp, vol_rect measurableSet_Ico measurableSet_Ioo]; simp

/-- the number of periods between `z` and the fundamental domain -/
lemma fp_mem (hd : 0 < d) {z : ℂ} (hz : z ∈ S h) (k : ℤ) :
    z + k * d ∈ Fp d h ↔ k = -⌊z.re / d⌋ :=
  by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : (z + k * d).re = z.re + k * d := by simp
  have e2 : (z + k * d).im = z.im := by simp
  have h1 : z + k * d ∈ Fp d h ↔ 0 ≤ z.re + k * d ∧ z.re + k * d < d := by
    rw [Fp, mem_reProdIm, e1, e2]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  rw [h1, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero (a := k), ← neg_eq_iff_eq_neg,
    eq_comm, Int.floor_eq_iff, div_lt_iff₀ hd', le_div_iff₀ hd']
  push_cast
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> nlinarith

lemma per_mul {α : Type*} {f : ℂ → α} (hf : ∀ z ∈ S h, f (z + d) = f z) (k : ℤ) :
    ∀ z ∈ S h, f (z + k * d) = f z :=
  by
  have sh : ∀ (x : ℝ) {z : ℂ}, z ∈ S h → z + x ∈ S h := fun x z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  have key : ∀ (n : ℕ), ∀ z ∈ S h, f (z + n * d) = f z := fun n => by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      have h1 := hf (z + n * d) (by simpa using sh (n * d) hz)
      rw [ih z hz] at h1
      rw [← h1]; congr 1; push_cast; ring
  intro z hz
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact_mod_cast key n z hz
  · have h1 := key n (z + ((-(n * d) : ℝ) : ℂ)) (sh _ hz)
    rw [show z + ((-(n * d) : ℝ) : ℂ) + n * d = z by push_cast; ring] at h1
    rw [h1]; congr 1; push_cast; ring

/-- **Pushing a periodic metric forward** by a map with the period `d`. -/
theorem push_per (hd : 0 < d) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (S h))
    (hp : ∀ z ∈ S h, P (z + d) = P z) {σ : ℂ → ℝ≥0∞} (hσ : Measurable σ)
    (hσp : ∀ z ∈ S h, σ (z + d) = σ z) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ z, ρ z ^ 2 ≤ ∫⁻ z in Fp d h, σ z ^ 2 ∧
          ∀ z ∈ S h, deriv P z ≠ 0 → σ z ≤ pull P ρ z :=
  by
  obtain ⟨ρ, h1, h2, h3⟩ := push_metric (isOpen_S h) hP fp_meas fp_sub hσ
  refine ⟨ρ, h1, h2, fun z hz h0 => ?_⟩
  have hdp : ∀ z ∈ S h, deriv P (z + d) = deriv P z := fun z hz =>
    by
    rw [← deriv_comp_add_const]
    exact
      Filter.EventuallyEq.deriv_eq
        (by filter_upwards [(isOpen_S h).mem_nhds hz] with w hw using hp w hw)
  have e1 := per_mul hσp (-⌊z.re / d⌋) z hz
  have e2 := per_mul hp (-⌊z.re / d⌋) z hz
  have e3 := per_mul hdp (-⌊z.re / d⌋) z hz
  have := h3 _ ((fp_mem hd hz _).2 rfl) (by rwa [e3])
  rwa [pull, e1, e2, e3] at this

/-! ## 2. The length of the arcs in the rectangle -/

lemma abs_re_len (c : Cv) {D : Set ℂ} (hD : IsOpen D) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F D) (hc : In c D) {s t : ℝ} (hs : s ∈ Ioo c.a c.b)
    (ht : t ∈ Ioo c.a c.b) (hst : s < t) {A : Set ℂ} (hA : ∀ x ∈ Ioo s t, F (c.γ x) ∈ A) :
    ENNReal.ofReal |(F (c.γ t)).re - (F (c.γ s)).re| ≤
      c.len fun z => (F ⁻¹' A).indicator (fun z => ENNReal.ofReal ‖deriv F z‖) z :=
  by
  have hsub : Icc s t ⊆ Ioo c.a c.b := fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  have key :
    ∀ κ : ℂ,
      ‖κ‖ = 1 →
        ENNReal.ofReal ((κ * F (c.γ t)).im - (κ * F (c.γ s)).im) ≤
          c.len fun z => (F ⁻¹' A).indicator (fun z => ENNReal.ofReal ‖deriv F z‖) z :=
    fun κ hκ =>
    by
    have hF' : DifferentiableOn ℂ (fun w => κ * F w) D := hF.const_mul κ
    have hcF : ContinuousOn (fun x => (κ * F (c.γ x)).im) (Icc s t) :=
      continuous_im.comp_continuousOn
        (hF'.continuousOn.comp (c.cont.mono hsub) fun x hx => hc x (hsub hx))
    have h6 :=
      (Sd.cut c hst hs ht).im_le_len hD hF'
        (fun x hx => hc x (hsub (Ioo_subset_Icc_self hx)))
        (((hcF s ⟨le_rfl, hst.le⟩).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsGE hst)).tendsto.mono_left
          (nhdsWithin_mono _ Ioi_subset_Ici_self))
        (((hcF t ⟨hst.le, le_rfl⟩).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsLE hst)).tendsto.mono_left
          (nhdsWithin_mono _ Iio_subset_Iic_self))
    refine
      h6.trans
        (le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_))
          (lintegral_mono_set (Ioo_subset_Ioo hs.1.le ht.2.le)))
    have hx' := hc x (hsub (Ioo_subset_Icc_self hx))
    change
      ENNReal.ofReal ‖deriv (fun w => κ * F w) (c.γ x)‖ * _ =
        (F ⁻¹' A).indicator (fun z => ENNReal.ofReal ‖deriv F z‖) (c.γ x) * _
    rw [deriv_const_mul _ (hF.differentiableAt (hD.mem_nhds hx')), norm_mul, hκ, one_mul,
      indicator_of_mem (show c.γ x ∈ F ⁻¹' A from hA x hx)]
    rfl
  rcases abs_choice ((F (c.γ t)).re - (F (c.γ s)).re) with h | h <;> rw [h]
  · simpa using key I (by simp)
  · convert key (-I) (by simp) using 2
    simp; ring

/-- **The good arcs.** -/
theorem good_len (c : Cv) {D : Set ℂ} (hD : IsOpen D) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F D) (hc : In c D)
    (h0 : Tendsto (fun t => (F (c.γ t)).im) (𝓝[>] c.a) (𝓝 0))
    (h1 : Tendsto (fun t => (F (c.γ t)).im) (𝓝[<] c.b) (𝓝 1)) {t : ℝ} (ht : t ∈ Ioo c.a c.b)
    (h2 : 2 ≤ (F (c.γ t)).re) :
    1 ≤
      c.len fun z =>
        (F ⁻¹' {w | 1 < w.re}).indicator (fun z => ENNReal.ofReal ‖deriv F z‖) z :=
  by
  have hcF : ContinuousOn (fun x => (F (c.γ x)).re) (Ioo c.a c.b) :=
    continuous_re.comp_continuousOn (hF.continuousOn.comp c.cont hc)
  by_cases h3 : ∀ x ∈ Ioo c.a c.b, 1 < (F (c.γ x)).re
  · have h4 := c.im_le_len hD hF hc h0 h1
    rw [sub_zero, ENNReal.ofReal_one] at h4
    exact
      h4.trans
        (c.len_mono fun x hx => by
          rw [indicator_of_mem (show c.γ x ∈ F ⁻¹' {w | 1 < w.re} from h3 x hx)])
  push Not at h3
  obtain ⟨s, hs, h4⟩ := h3
  have hne : s ≠ t := fun e => by rw [e] at h4; linarith
  have fin :
    ∀ e, (F (c.γ e)).re ≤ 1 → 1 ≤ ENNReal.ofReal |(F (c.γ e)).re - (F (c.γ t)).re| :=
    fun e he => by
    rw [← ENNReal.ofReal_one]
    exact
      ENNReal.ofReal_le_ofReal
        (by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
  rcases hne.lt_or_gt with h5 | h5
  · have hsub : Icc s t ⊆ Ioo c.a c.b := fun x hx =>
      ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
    obtain ⟨e, ⟨he, he1⟩, hmax⟩ :=
      (isCompact_Icc.of_isClosed_subset
            ((hcF.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
              (isClosed_Iic (a := 1)))
            inter_subset_left).exists_isGreatest
        ⟨s, ⟨le_rfl, h5.le⟩, h4⟩
    have het : e < t :=
      he.2.lt_of_ne fun h => by have h6 : (F (c.γ e)).re ≤ 1 := he1; rw [h] at h6; linarith
    have :=
      abs_re_len c hD hF hc (hsub he) ht het (A := {w | 1 < w.re}) fun x hx => by
        by_contra hcon;
        exact
          absurd
            (hmax
              ⟨⟨he.1.trans hx.1.le, hx.2.le⟩, show (F (c.γ x)).re ≤ 1 from not_lt.1 hcon⟩)
            (not_le.2 hx.1)
    rw [abs_sub_comm] at this
    exact (fin e he1).trans this
  · have hsub : Icc t s ⊆ Ioo c.a c.b := fun x hx =>
      ⟨ht.1.trans_le hx.1, hx.2.trans_lt hs.2⟩
    obtain ⟨e, ⟨he, he1⟩, hmin⟩ :=
      (isCompact_Icc.of_isClosed_subset
            ((hcF.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
              (isClosed_Iic (a := 1)))
            inter_subset_left).exists_isLeast
        ⟨s, ⟨h5.le, le_rfl⟩, h4⟩
    have het : t < e :=
      he.1.lt_of_ne fun h => by
        have h6 : (F (c.γ e)).re ≤ 1 := he1
        rw [← h] at h6
        linarith
    have :=
      abs_re_len c hD hF hc ht (hsub he) het (A := {w | 1 < w.re}) fun x hx => by
        by_contra hcon;
        exact
          absurd
            (hmin
              ⟨⟨hx.1.le, hx.2.le.trans he.2⟩, show (F (c.γ x)).re ≤ 1 from not_lt.1 hcon⟩)
            (not_le.2 hx.2)
    exact (fin e he1).trans this

end MLC.Wy
