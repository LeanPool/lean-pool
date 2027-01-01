/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtJ
public import LeanPool.MandelbrotLocalConnectivity.StripHarnack
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA
public import LeanPool.MandelbrotLocalConnectivity.CtI

/-!
# The boundary values of a rectangle in a strip

`notes-review/WaveBd-blueprint.md`, section 3, package E3, first half. `Φ` maps the rectangle `(a,
b) × (0, 1)` holomorphically into the strip `0 < Im < h`, and its vertical lines start on the
lower line: `Im Φ → 0`
along each of them. Nothing is assumed about `Re Φ`.

* `low_lin`: `Im Φ ≤ C Im w` near a point of the base. (`Ct.im_low`, and the maximum principle
  `Surf.im_le` in the half disc, which is a strip.)
* `exists_refl`: so `Φ'` is bounded there, `Φ` extends continuously, and by reflection
  holomorphically across the base.
* `base_vals`: **`Φ` has real boundary values `β`, continuous and strictly increasing, and it is
  open at the base**: each point of the strip next to `β x` is the image of a point next to `x`.
-/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate

namespace MLC.Wv
open MLC.Funnel MLC.Surf

/-- the half disc is a strip, `0 < Im z < π / 2` -/
noncomputable def Td (z : ℂ) : ℂ := (exp z - 1) / (exp z + 1)

lemma half_disc {z : ℂ} (hz : z ∈ S (π / 2)) : exp z + 1 ≠ 0 ∧ 0 < (Td z).im ∧ ‖Td z‖ < 1 :=
  by
  unfold Td
  obtain ⟨h1, h2⟩ := hz
  have hr : 0 < (exp z).re := by
    rw [exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith
        [Real.pi_pos], h2⟩)
  have hi : 0 < (exp z).im := by
    rw [exp_im]
    exact
      mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]))
  generalize exp z = u at hr hi
  have h0 : u + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have hn : 0 < normSq (u + 1) := normSq_pos.2 h0
  refine ⟨h0, ?_, ?_⟩
  · have : ((u - 1) / (u + 1)).im = 2 * u.im / normSq (u + 1) := by
      rw [div_im]
      simp
      field_simp
      ring
    rw [this]; positivity
  · rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp; nlinarith

/-- the inverse, with a linear bound of the height -/
lemma half_disc_inv {ζ : ℂ} (h1 : ‖ζ‖ ≤ 1 / 2) (h2 : 0 < ζ.im) :
    ∃ z ∈ S (π / 2), Td z = ζ ∧ z.im ≤ 3 * ζ.im :=
  by
  have hs : ζ.re ^ 2 + ζ.im ^ 2 ≤ 1 / 4 :=
    by
    have := Complex.sq_norm ζ
    rw [normSq_apply] at this; nlinarith [norm_nonneg ζ]
  have h0 : 1 - ζ ≠ 0 := fun h => by have := congrArg im h; simp at this; linarith
  have hn : 0 < normSq (1 - ζ) := normSq_pos.2 h0
  set u := (1 + ζ) / (1 - ζ) with hu
  have ur : u.re = (1 - (ζ.re ^ 2 + ζ.im ^ 2)) / normSq (1 - ζ) := by
    rw [hu, div_re]
    simp
    field_simp
    ring
  have ui : u.im = 2 * ζ.im / normSq (1 - ζ) := by rw [hu, div_im]; simp; field_simp; ring
  have r0 : 0 < u.re := by rw [ur]; exact div_pos (by linarith) hn
  have i0 : 0 < u.im := by rw [ui]; positivity
  have u0 : u ≠ 0 := fun h => by rw [h] at r0; simp at r0
  have a1 : 0 < arg u :=
    (arg_nonneg_iff.2 i0.le).lt_of_ne fun h => i0.ne' (arg_eq_zero_iff.1 h.symm).2
  have a2 : arg u < π / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl r0))).2
  refine ⟨log u, ⟨by rwa [log_im], by rwa [log_im]⟩, ?_, ?_⟩
  · unfold Td
    have h3 : u + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
    rw [exp_log u0, div_eq_iff h3, hu]; field_simp; ring
  · rw [log_im]
    refine (Real.le_tan a1.le a2).trans ?_
    rw [tan_arg, ur, ui, div_div_div_cancel_right₀ hn.ne', div_le_iff₀ (by linarith)]
    nlinarith

lemma Td_diff : DifferentiableOn ℂ Td (S (π / 2)) :=
  (differentiable_exp.sub_const 1).differentiableOn.fun_div
    (differentiable_exp.add_const 1).differentiableOn fun _ hz => (half_disc hz).1

lemma Td_real (x : ℝ) : ∃ σ ∈ Ioo (-1 : ℝ) 1, Tendsto Td (𝓝 (x : ℂ)) (𝓝 (σ : ℂ)) :=
  by
  have e0 : (0 : ℝ) < Real.exp x + 1 := by positivity
  have h1 : exp (x : ℂ) + 1 ≠ 0 := by rw [← ofReal_exp,
          ← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.2 e0.ne'
  refine
    ⟨(Real.exp x - 1) / (Real.exp x + 1),
      ⟨by rw [lt_div_iff₀ e0]; linarith [Real.exp_pos x], by rw [div_lt_one e0]; linarith⟩,
      ?_⟩
  have h2 : ContinuousAt Td x :=
    (continuous_exp.sub continuous_const).continuousAt.div
      (continuous_exp.add continuous_const).continuousAt h1
  convert h2.tendsto using 2
  unfold Td; push_cast; rfl

section
variable {Φ : ℂ → ℂ} {a b h x₀ : ℝ}

/-- `Im Φ` in the half disc of radius `ρ` -/
lemma low_disc {ρ : ℝ} (h0 : 0 < ρ) (h2 : a ≤ x₀ - ρ) (h3 : x₀ + ρ ≤ b) (hh : 0 < h)
    (hd : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo 0 1))
    (hb : ∀ w ∈ Ioo a b ×ℂ Ioo 0 1, (Φ w).im ∈ Ioo 0 h)
    (hl : ∀ x ∈ Ioo a b, Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0))
    (hin : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im → (x₀ + ρ * ζ : ℂ) ∈ Ioo a b ×ℂ Ioo 0 1) :
    ∀ z ∈ S (π / 2), (Φ (x₀ + ρ * Td z)).im / h ≤ z.im / (π / 2) := fun z hz =>
  by
  have hκ : MapsTo (fun z => (x₀ + ρ * Td z : ℂ)) (S (π / 2)) (Ioo a b ×ℂ Ioo 0 1) :=
    fun z hz => hin _ (half_disc hz).2.2 (half_disc hz).2.1
  have kd : DifferentiableOn ℂ (fun z => Φ (x₀ + ρ * Td z) / h) (S (π / 2)) :=
    (hd.comp ((Td_diff.const_mul _).const_add _) hκ).div_const _
  have :=
    Surf.im_le (h := π / 2) (by positivity) kd
      (fun z hz => by rw [div_ofReal_im, div_le_one hh]; exact (hb _ (hκ hz)).2.le)
      (fun x => ?_) hz
  · rwa [div_ofReal_im] at this
  obtain ⟨σ, s1, s2⟩ := Td_real x
  have hsI : x₀ + ρ * σ ∈ Ioo a b :=
    by
    have k1 := mul_lt_mul_of_pos_left s1.1 h0
    have k2 := mul_lt_mul_of_pos_left s1.2 h0
    constructor <;> linarith
  have h5 :
    Tendsto (fun z => (x₀ + ρ * Td z : ℂ)) (𝓝[S (π / 2)] (x : ℂ))
      (𝓝 ((x₀ + ρ * σ : ℝ) : ℂ)) :=
    by push_cast; exact ((s2.const_mul _).const_add _).mono_left nhdsWithin_le_nhds
  have h4 :=
    (Ct.im_low hd hb hl hsI).comp
      (tendsto_nhdsWithin_iff.2
        ⟨h5, by filter_upwards [self_mem_nhdsWithin] with z hz using (hκ hz).2.1⟩)
  simpa [Function.comp_def, div_ofReal_im] using h4.div_const h

/-- `Im Φ` is at most linear in the distance to the base. -/
theorem low_lin (hd : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo 0 1))
    (hb : ∀ w ∈ Ioo a b ×ℂ Ioo 0 1, (Φ w).im ∈ Ioo 0 h)
    (hl : ∀ x ∈ Ioo a b, Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0))
    (hx : x₀ ∈ Ioo a b) :
    ∃ r > 0,
      ∃ C > 0,
        (∀ w : ℂ, |w.re - x₀| < 2 * r → w.im ∈ Ioo 0 (2 * r) → w ∈ Ioo a b ×ℂ Ioo 0 1) ∧
          ∀ w : ℂ, |w.re - x₀| < 2 * r → w.im ∈ Ioo 0 (2 * r) → (Φ w).im ≤ C * w.im :=
  by
  obtain ⟨ρ, h0, h1, h2, h3⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ a ≤ x₀ - ρ ∧ x₀ + ρ ≤ b :=
    ⟨min 1 (min (x₀ - a) (b - x₀)),
      lt_min one_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)), min_le_left _ _, by
      linarith [(min_le_right 1 (min (x₀ - a) (b - x₀))).trans (min_le_left _ _)], by
      linarith [(min_le_right 1 (min (x₀ - a) (b - x₀))).trans (min_le_right _ _)]⟩
  have hin : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 < ζ.im → (x₀ + ρ * ζ : ℂ) ∈ Ioo a b ×ℂ Ioo 0 1 :=
    fun ζ hζ hi => by
    have k1 := (abs_re_le_norm ζ).trans_lt hζ
    have k2 := (abs_im_le_norm ζ).trans_lt hζ
    rw [abs_lt] at k1 k2
    refine ⟨?_, ?_⟩
    · have : (x₀ + ρ * ζ : ℂ).re = x₀ + ρ * ζ.re := by simp
      rw [mem_preimage, this]; constructor <;> nlinarith
    · have : (x₀ + ρ * ζ : ℂ).im = ρ * ζ.im := by simp
      rw [mem_preimage, this]; constructor <;> nlinarith
  have hh : 0 < h :=
    by
    have := hb _ (hin (I / 2) (by simp; norm_num) (by simp))
    exact this.1.trans this.2
  have key := low_disc h0 h2 h3 hh hd hb hl hin
  have hin2 :
    ∀ w : ℂ,
      |w.re - x₀| < 2 * (ρ / 8) →
        w.im ∈ Ioo 0 (2 * (ρ / 8)) →
          ‖(w - x₀) / ρ‖ ≤ 1 / 2 ∧
            ((w - x₀) / ρ).im = w.im / ρ ∧ (x₀ + ρ * ((w - x₀) / ρ) : ℂ) = w :=
    fun w k1 k2 => by
    have hρ : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
    refine ⟨?_, by rw [div_ofReal_im]; simp, by field_simp; ring⟩
    rw [norm_div, norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
    have := norm_le_abs_re_add_abs_im (w - x₀)
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at this
    rw [abs_of_pos k2.1] at this; linarith [k2.2]
  refine
    ⟨ρ / 8, by positivity, 6 * h / (π * ρ), by positivity, fun w k1 k2 => ?_, fun w k1 k2 =>
      ?_⟩
  · obtain ⟨m1, m2, m3⟩ := hin2 w k1 k2
    rw [← m3]; exact hin _ (m1.trans_lt (by norm_num)) (by rw [m2]; exact div_pos k2.1 h0)
  · obtain ⟨m1, m2, m3⟩ := hin2 w k1 k2
    obtain ⟨z, hz, e1, e2⟩ := half_disc_inv m1 (by rw [m2]; exact div_pos k2.1 h0)
    have h5 := key z hz
    rw [e1, m3, div_le_iff₀ hh] at h5
    rw [m2] at e2
    have hπ := Real.pi_pos
    calc
      _ ≤ _ := h5
      _ ≤ (3 * (w.im / ρ)) / (π / 2) * h := by gcongr
      _ = _ := by field_simp; ring

/-- `E s = Φ (x₀ + i s)`, extended by reflection to `Re s ≤ 0` -/
structure Refl (Φ : ℂ → ℂ) (x₀ r : ℝ) (E : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ E (Ioo (-r) r ×ℂ Ioo (-r) r)
  eq : ∀ s ∈ Ioo (-r) r ×ℂ Ioo (-r) r, 0 < s.re → E s = Φ (x₀ + I * s)
  real : ∀ s ∈ Ioo (-r) r ×ℂ Ioo (-r) r, s.re = 0 → (E s).im = 0
  neg : ∀ s ∈ Ioo (-r) r ×ℂ Ioo (-r) r, s.re < 0 → (E s).im < 0

lemma rot_mem (s : ℂ) : (x₀ + I * s : ℂ).re = x₀ - s.im ∧ (x₀ + I * s : ℂ).im = s.re := by
  constructor <;> simp [sub_eq_add_neg]

/-- **`Φ` extends across the base.** -/
theorem exists_refl (hd : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo 0 1)) (hb : ∀ w ∈ Ioo a b ×ℂ Ioo 0
    1, (Φ w).im ∈ Ioo 0 h)
    (hl : ∀ x ∈ Ioo a b, Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0))
        (hx : x₀ ∈ Ioo a b) :
    ∃ r > 0, (∀ w : ℂ, |w.re - x₀| < r → w.im ∈ Ioo 0 r → w ∈ Ioo a b ×ℂ Ioo 0 1) ∧ ∃ E,
        Refl Φ x₀ r E := by
  obtain ⟨r, r0, C, C0, h1, h2⟩ := low_lin hd hb hl hx
  have hRo : IsOpen (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  set G : Set ℂ := Ioo (x₀ - r) (x₀ + r) ×ℂ Ioo 0 r with hG
  have Go : IsOpen G := isOpen_Ioo.reProdIm isOpen_Ioo
  have Gc : Convex ℝ G := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter ((convex_Ioo _
      _).linear_preimage Complex.imLm)
  have mG : ∀ w : ℂ, |w.re - x₀| < r → w.im ∈ Ioo 0 r → w ∈ G := fun w k1 k2 => ⟨by
      rw [abs_lt] at k1; constructor <;> linarith, k2⟩
  have Gr : ∀ w ∈ G, |w.re - x₀| < r := fun w hw => by have := hw.1; rw [abs_lt]; constructor <;>
      linarith [this.1, this.2]
  have GR : G ⊆ Ioo a b ×ℂ Ioo 0 1 := fun w hw => h1 w ((Gr w hw).trans (by linarith)) ⟨hw.2.1,
      by linarith [hw.2.2]⟩
  -- the derivative is bounded
  have bd : ∀ w ∈ G, ‖deriv Φ w‖ ≤ 2 * C := fun w hw => by
    have hball : ball w w.im ⊆ Ioo a b ×ℂ Ioo 0 1 := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      have k1 := (abs_re_le_norm (v - w)).trans_lt hv
      have k2 := (abs_im_le_norm (v - w)).trans_lt hv
      rw [sub_re] at k1; rw [sub_im, abs_lt] at k2
      have k3 := Gr w hw
      have k4 := hw.2.2
      refine h1 v ?_ ⟨by linarith, by linarith⟩
      calc |v.re - x₀| = |(v.re - w.re) + (w.re - x₀)| := by congr 1; ring
        _ ≤ |v.re - w.re| + |w.re - x₀| := abs_add_le _ _
        _ < 2 * r := by linarith
    have k5 := Harnack.norm_deriv_le (g := fun z => -I * Φ z) hw.2.1 ((hd.mono hball).const_mul _)
        fun v hv => by simpa using (hb v (hball hv)).1
    rw [deriv_const_mul _ (hd.differentiableAt (hRo.mem_nhds (GR hw))), norm_mul, norm_neg,
        norm_I, one_mul] at k5
    refine k5.trans ?_
    have k6 := h2 w ((Gr w hw).trans (by linarith)) ⟨hw.2.1, by linarith [hw.2.2]⟩
    have k7 : (-I * Φ w).re = (Φ w).im := by simp
    rw [div_le_iff₀ hw.2.1, k7]; linarith
  obtain ⟨F, Fc, Fd⟩ := Ct.exists_prim_ext Gc Go ((hd.deriv hRo).mono GR) bd
  have wG : (x₀ + ((r / 2 : ℝ) : ℂ) * I) ∈ G := mG _ (by simpa using r0) (by simpa using r0)
  obtain ⟨k, hk⟩ : ∃ k, ∀ w ∈ G, Φ w = F w + k := by
    refine ⟨Φ (x₀ + ((r / 2 : ℝ) : ℂ) * I) - F (x₀ + ((r / 2 : ℝ) : ℂ) * I), fun w hw => ?_⟩
    have := Gc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun w => Φ w - F w)
        (fun z hz => ((hd.differentiableAt (hRo.mem_nhds (GR hz))).sub (Fd z
        hz).differentiableAt).differentiableWithinAt) (fun z hz => by
      have e : HasDerivAt (fun w => Φ w - F w) (deriv Φ z - deriv Φ z) z := (hd.differentiableAt
          (hRo.mem_nhds (GR hz))).hasDerivAt.sub (Fd z hz)
      rw [sub_self] at e
      rw [e.hasFDerivAt.hasFDerivWithinAt.fderivWithin (Go.uniqueDiffWithinAt hz)]; ext; simp) hw wG
    linear_combination this
  -- the extension in the coordinate `s`
  let H : ℂ → ℂ := fun s => F (x₀ + I * s) + k
  have Hc : Continuous H := by fun_prop
  set R : Set ℂ := Ioo (-r) r ×ℂ Ioo (-r) r with hR
  have Ro : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have sG : ∀ s ∈ R, 0 < s.re → (x₀ + I * s : ℂ) ∈ G := fun s hs h => mG _ (by
      rw [(rot_mem s).1, abs_lt]; constructor <;> linarith [hs.2.1, hs.2.2])
      (by rw [(rot_mem s).2]; exact ⟨h, hs.1.2⟩)
  have Hp : ∀ s ∈ R, 0 < s.re → H s = Φ (x₀ + I * s) := fun s hs h => (hk _ (sG s hs h)).symm
  have cR : ∀ s ∈ R, -conj s ∈ R := fun s hs => ⟨⟨by simpa using hs.1.2,
      by simpa using neg_lt.1 hs.1.1⟩, by simpa using hs.2⟩
  have H0 : ∀ s ∈ R, s.re = 0 → (H s).im = 0 := fun s hs h => by
    have hxs : x₀ - s.im ∈ Ioo a b := by
      have := (h1 (((x₀ - s.im : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * I) (by
        have := hs.2.1; have := hs.2.2
        simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]; rw [abs_lt];
            constructor <;> linarith) (by
        simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]; constructor <;>
            linarith)).1
      simpa using this
    have l1 : Tendsto (fun y : ℝ => (H (y + s)).im) (𝓝[>] 0) (𝓝 (H s).im) :=
      ((by fun_prop : Continuous fun y : ℝ => (H (y + s)).im).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
    refine tendsto_nhds_unique l1 ((hl _ hxs).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT r0] with y hy
    have hy' : (y + s : ℂ).re = y := by simp [h]
    rw [Hp (y + s) ⟨by rw [mem_preimage, hy']; exact ⟨by linarith [hy.1], hy.2⟩, by simpa using
        hs.2⟩ (by rw [hy']; exact hy.1)]
    congr 2
    apply Complex.ext <;> simp [h]
    ring
  let E : ℂ → ℂ := fun s => if 0 ≤ s.re then H s else conj (H (-conj s))
  have Ep : ∀ s : ℂ, 0 ≤ s.re → E s = H s := fun s h => ite_eq_left h
  have En : ∀ s : ℂ, s.re < 0 → E s = conj (H (-conj s)) := fun s h => ite_eq_right (not_le.2 h)
  have E0 : ∀ s ∈ R, s.re = 0 → E s = conj (H (-conj s)) := fun s hs h => by
    have h3 : -conj s = s := by apply Complex.ext <;> simp [h]
    rw [Ep s h.ge, h3]; exact (conj_eq_iff_im.2 (H0 s hs h)).symm
  have Cc : Continuous fun s => conj (H (-conj s)) := continuous_conj.comp (Hc.comp
      continuous_conj.neg)
  have Ec : ContinuousOn E R := fun s hs => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy s.re 0 with h | h | h
    · refine Cc.continuousAt.congr ?_
      filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds h] with z hz using (En z hz).symm
    · rw [ContinuousAt, ← nhdsWithin_univ, ← compl_union_self {z : ℂ | 0 ≤ z.re}, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · rw [E0 s hs h]
        refine ((Cc.tendsto s).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (En z (not_le.1 hz)).symm
      · rw [Ep s h.ge]
        refine ((Hc.tendsto s).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (Ep z hz).symm
    · refine Hc.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re : IsOpen {z : ℂ | 0 <
          z.re}).mem_nhds h] with z hz using (Ep z (le_of_lt hz)).symm
  have Hd : ∀ s ∈ R, 0 < s.re → DifferentiableAt ℂ H s := fun s hs h => by
    have := (Fd _ (sG s hs h)).differentiableAt
    exact (this.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => (x₀ + I * s : ℂ))
        s)).add_const k
  refine ⟨r, r0, fun w k1 k2 => h1 w (k1.trans (by linarith)) ⟨k2.1, by linarith [k2.2]⟩, E,
      Harnack.differentiableOn_of_off_axis Ro Ec fun s hs h => ?_, fun s hs h => ?_,
      fun s hs h => ?_, fun s hs h => ?_⟩
  · rcases lt_or_gt_of_ne h with h | h
    · have h3 : DifferentiableAt ℂ (fun z => H (-z)) (conj s) := by
        have : DifferentiableAt ℂ H (-conj s) := Hd _ (cR s hs) (by simpa using h)
        exact this.comp (conj s) differentiableAt_id.neg
      have h4 := h3.conj_conj
      rw [conj_conj] at h4
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds h] with z hz using En z hz
    · refine (Hd s hs h).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re : IsOpen {z : ℂ | 0 <
          z.re}).mem_nhds h] with z hz using Ep z (le_of_lt hz)
  · rw [Ep s h.le, Hp s hs h]
  · rw [Ep s h.ge]; exact H0 s hs h
  · rw [En s h, Hp _ (cR s hs) (by simpa using h), conj_im, neg_lt_zero]
    exact (hb _ (GR (sG _ (cR s hs) (by simpa using h)))).1

namespace Refl
variable {r : ℝ} {E : ℂ → ℂ} (R : Refl Φ x₀ r E) (hr : 0 < r)

lemma ax {x : ℝ} (hx : |x - x₀| < r) : (((x₀ - x : ℝ) : ℂ) * I) ∈ Ioo (-r) r ×ℂ Ioo (-r) r := by
  rw [abs_lt] at hx
  exact ⟨by simp; linarith, by simp; constructor <;> linarith⟩

include R

/-- the boundary values -/
lemma lim {x : ℝ} (hx : |x - x₀| < r) :
    Tendsto Φ (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (E (((x₀ - x : ℝ) : ℂ) * I))) :=
  by
  have Ro : IsOpen (Ioo (-r) r ×ℂ Ioo (-r) r) := isOpen_Ioo.reProdIm isOpen_Ioo
  have h1 :
    Tendsto (fun w : ℂ => -I * (w - x₀)) (𝓝[{w | 0 < w.im}] (x : ℂ))
      (𝓝 (((x₀ - x : ℝ) : ℂ) * I)) :=
    ((by fun_prop : Continuous fun w : ℂ => -I * (w - x₀)).tendsto' _ _
          (by push_cast; ring)).mono_left
      nhdsWithin_le_nhds
  refine
    (((R.diff.continuousOn.continuousAt (Ro.mem_nhds (ax hx))).tendsto).comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_mem (Ro.mem_nhds (ax hx))] with w k1 k2
  rw [Function.comp_apply, R.eq _ k2 (by simpa using k1)]
  congr 1; linear_combination (-(w - x₀)) * I_mul_I

lemma im_zero {x : ℝ} (hx : |x - x₀| < r) : (E (((x₀ - x : ℝ) : ℂ) * I)).im = 0 :=
  R.real _ (ax hx) (by simp)

include hr in
lemma an : AnalyticAt ℂ E 0 :=
  R.diff.analyticAt
    ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨by simpa using hr, by simpa using hr⟩)

include hr in
/-- the derivative of the boundary values -/
lemma der : HasDerivAt (fun x : ℝ => (E (((x₀ - x : ℝ) : ℂ) * I)).re) (deriv E 0).im x₀ :=
  by
  have hE : HasDerivAt E (deriv E 0) (((x₀ - x₀ : ℝ) : ℂ) * I) := by
    rw [sub_self, ofReal_zero, zero_mul]; exact (R.an hr).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (((x₀ - x : ℝ) : ℂ) * I)) (((-1 : ℝ) : ℂ) * I) x₀ :=
    (((hasDerivAt_id x₀).const_sub x₀).ofReal_comp).mul_const I
  have h2 :
    HasDerivAt (fun x : ℝ => E (((x₀ - x : ℝ) : ℂ) * I)) (deriv E 0 * (((-1 : ℝ) : ℂ) * I))
      x₀ :=
    HasDerivAt.comp x₀ hE h1
  have h3 := reCLM.hasFDerivAt.comp_hasDerivAt x₀ h2
  have e : reCLM (deriv E 0 * (((-1 : ℝ) : ℂ) * I)) = (deriv E 0).im := by simp
  rw [e] at h3
  exact h3

lemma der_nonneg (hr : 0 < r)
    (hp : ∀ s ∈ Ioo (-r) r ×ℂ Ioo (-r) r, 0 < s.re → 0 < (E s).im) : 0 ≤ (deriv E 0).im :=
  by
  have h1 : HasDerivAt (fun t : ℝ => E t) (deriv E 0) 0 :=
    by
    have h2 : HasDerivAt E (deriv E 0) ((0 : ℝ) : ℂ) := by rw [ofReal_zero]; exact (R.an
        hr).differentiableAt.hasDerivAt
    exact h2.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (E t).im) (deriv E 0).im 0 :=
    imCLM.hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 :=
    (hasDerivAt_iff_tendsto_slope_zero.1 h2).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t (ht : 0 < t) => ht.ne'))
  refine ge_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have h4 : (E (0 : ℝ)).im = 0 := R.real _ ⟨by simpa using hr, by simpa using hr⟩ (by simp)
  rw [zero_add, h4, sub_zero, smul_eq_mul]
  exact
    mul_nonneg (inv_nonneg.2 ht.1.le)
      (hp t ⟨by simp; constructor <;> linarith [ht.1, ht.2], by simpa using hr⟩
          (by simpa using ht.1)).le

lemma not_const (hr : 0 < r)
    (hp : ∀ s ∈ Ioo (-r) r ×ℂ Ioo (-r) r, 0 < s.re → 0 < (E s).im) :
    ¬∀ᶠ s in 𝓝 (0 : ℂ), E s = E 0 := fun h =>
  by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h2, h3⟩ := ((h1.eventually h).and (Ioo_mem_nhdsGT hr)).exists
  have h4 :=
    hp t ⟨by simp; constructor <;> linarith [h3.1, h3.2], by simpa using hr⟩
      (by simpa using h3.1)
  rw [h2, R.real 0 ⟨by simpa using hr, by simpa using hr⟩ (by simp)] at h4
  exact lt_irrefl _ h4
end Refl

/-- **The boundary values of `Φ` at the base.** -/
theorem base_vals (hd : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo 0 1))
    (hb : ∀ w ∈ Ioo a b ×ℂ Ioo 0 1, (Φ w).im ∈ Ioo 0 h)
    (hl : ∀ x ∈ Ioo a b, Tendsto (fun y : ℝ => (Φ (x + y * I)).im) (𝓝[>] 0) (𝓝 0)) :
    ∃ β : ℝ → ℝ,
      StrictMonoOn β (Ioo a b) ∧
        ContinuousOn β (Ioo a b) ∧
          (∀ x ∈ Ioo a b, Tendsto Φ (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (β x : ℂ))) ∧
            ∀ x ∈ Ioo a b,
              ∀ N ∈ 𝓝 (x : ℂ),
                ∀ᶠ z in 𝓝[{w | 0 < w.im}] (β x : ℂ),
                  ∃ w ∈ N, w ∈ Ioo a b ×ℂ Ioo 0 1 ∧ Φ w = z :=
  by
  have H := fun x (hx : x ∈ Ioo a b) => exists_refl hd hb hl hx
  choose! r r0 r1 E R using H
  have hp :
    ∀ x ∈ Ioo a b, ∀ s ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x), 0 < s.re → 0 < (E x s).im :=
    fun x hx s hs h => by
    rw [(R x hx).eq s hs h]
    exact
      (hb _
          (r1 x hx _
            (by rw [(rot_mem s).1, abs_lt]; constructor <;> linarith [hs.2.1, hs.2.2])
            (by rw [(rot_mem s).2]; exact ⟨h, hs.1.2⟩))).1
  have nb : ∀ x : ℝ, NeBot (𝓝[{w : ℂ | 0 < w.im}] (x : ℂ)) := fun x =>
    (Ct.Strand.tendsto_line x).neBot
  let β : ℝ → ℝ := fun x => (E x 0).re
  have lim : ∀ x ∈ Ioo a b, Tendsto Φ (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝 (β x : ℂ)) :=
    fun x hx => by
    have h1 := (R x hx).lim (x := x) (by simpa using r0 x hx)
    have h2 := (R x hx).im_zero (x := x) (by simpa using r0 x hx)
    simp only [sub_self, ofReal_zero, zero_mul] at h1 h2
    have h3 : (β x : ℂ) = E x 0 := by apply Complex.ext <;> simp [β, h2]
    rwa [h3]
  have loc :
    ∀ x ∈ Ioo a b,
      ∀ x' ∈ Ioo a b, |x' - x| < r x → (β x' : ℂ) = E x (((x - x' : ℝ) : ℂ) * I) :=
    fun x hx x' hx' h =>
    have := nb x'
    tendsto_nhds_unique (lim x' hx') ((R x hx).lim h)
  have near : ∀ x ∈ Ioo a b, ∀ᶠ x' in 𝓝 x, x' ∈ Ioo a b ∧ |x' - x| < r x := fun x hx => by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, ball_mem_nhds x (r0 x hx)] with x' h1 h2 using
      ⟨h1, by rwa [mem_ball, Real.dist_eq] at h2⟩
  have hder : ∀ x ∈ Ioo a b, ∃ d, 0 ≤ d ∧ HasDerivAt β d x := fun x hx =>
    by
    refine
      ⟨_, (R x hx).der_nonneg (r0 x hx) (hp x hx),
        ((R x hx).der (r0 x hx)).congr_of_eventuallyEq ?_⟩
    filter_upwards [near x hx] with x' h3
    rw [← loc x hx x' h3.1 h3.2, ofReal_re]
  have hc : ContinuousOn β (Ioo a b) := fun x hx => by
    obtain ⟨d, -, h⟩ := hder x hx
    exact h.continuousAt.continuousWithinAt
  have hmono : MonotoneOn β (Ioo a b) :=
    by
    refine
          monotoneOn_of_deriv_nonneg (convex_Ioo a b) hc (fun x hx => ?_) fun x hx => ?_ <;>
        rw [interior_Ioo] at hx <;>
      obtain ⟨d, h1, h2⟩ := hder x hx
    exacts [h2.differentiableAt.differentiableWithinAt, by rwa [h2.deriv]]
  refine
    ⟨β, fun x hx x' hx' hlt => (hmono hx hx' hlt.le).lt_of_ne fun he => ?_, hc, lim,
      fun x hx N hN => ?_⟩
  · -- constant boundary values
    obtain ⟨m, m1, m2⟩ := exists_between hlt
    have hm : m ∈ Ioo a b := ⟨hx.1.trans m1, m2.trans hx'.2⟩
    have hconst : ∀ u ∈ Ioo x x', β u = β x := fun u hu =>
      by
      have hu' : u ∈ Ioo a b := ⟨hx.1.trans hu.1, hu.2.trans hx'.2⟩
      exact le_antisymm ((hmono hu' hx' hu.2.le).trans he.ge) (hmono hx hu' hu.1.le)
    rcases
      ((R m hm).an (r0 m hm)).eventually_eq_or_eventually_ne
        (analyticAt_const (v := E m 0)) with
      h1 | h1
    · exact (R m hm).not_const (r0 m hm) (hp m hm) h1
    · have h2 : Tendsto (fun u : ℝ => (((m - u : ℝ) : ℂ) * I)) (𝓝[>] m) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2
          ⟨((by fun_prop : Continuous fun u : ℝ => (((m - u : ℝ) : ℂ) * I)).tendsto' _ _
                  (by simp)).mono_left
              nhdsWithin_le_nhds,
            by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have : (m - u : ℝ) ≠ 0 := (sub_neg.2 hu).ne
            exact mul_ne_zero (ofReal_ne_zero.2 this) I_ne_zero⟩
      obtain ⟨u, h3, h4, h5, h6⟩ :=
        ((h2.eventually h1).and
            ((show ∀ᶠ u in 𝓝[>] m, u ∈ Ioo m x' from Ioo_mem_nhdsGT m2).and
              ((near m hm).filter_mono nhdsWithin_le_nhds))).exists
      refine h3 ?_
      have h7 := loc m hm m hm (by simpa using r0 m hm)
      rw [sub_self, ofReal_zero, zero_mul] at h7
      rw [← loc m hm u h5 h6, ← h7, hconst u ⟨m1.trans h4.1, h4.2⟩, hconst m ⟨m1, m2⟩]
  · -- the map is open at the base
    have h7 := loc x hx x hx (by simpa using r0 x hx)
    rw [sub_self, ofReal_zero, zero_mul] at h7
    have h1 :=
      ((R x hx).an (r0 x hx)).eventually_constant_or_nhds_le_map_nhds.resolve_left
        ((R x hx).not_const (r0 x hx) (hp x hx))
    have Ro : IsOpen (Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have h2 :
      ∀ᶠ s : ℂ in 𝓝 0, s ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x) ∧ (x + I * s : ℂ) ∈ N :=
      (show ∀ᶠ s : ℂ in 𝓝 0, s ∈ Ioo (-r x) (r x) ×ℂ Ioo (-r x) (r x) from
            Ro.mem_nhds ⟨by simpa using r0 x hx, by simpa using r0 x hx⟩).and
        ((by fun_prop : Continuous fun s : ℂ => (x + I * s : ℂ)).tendsto' 0 _ (by simp) hN)
    rw [← h7] at h1
    filter_upwards [nhdsWithin_le_nhds (h1 (image_mem_map h2)), self_mem_nhdsWithin] with z
      h3 h4
    obtain ⟨s, ⟨s1, s2⟩, rfl⟩ := h3
    have h5 : 0 < s.re := by
      by_contra! h
      rcases h.eq_or_lt with h | h
      · exact h4.ne' ((R x hx).real s s1 h)
      · exact lt_asymm h4 ((R x hx).neg s s1 h)
    exact
      ⟨_, s2,
        r1 x hx _ (by rw [(rot_mem s).1, abs_lt]; constructor <;> linarith [s1.2.1, s1.2.2])
          (by rw [(rot_mem s).2]; exact ⟨h5, s1.1.2⟩),
        ((R x hx).eq s s1 h5).symm⟩
end

end MLC.Wv
