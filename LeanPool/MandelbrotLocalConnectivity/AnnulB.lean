/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Thick
public import LeanPool.MandelbrotLocalConnectivity.LemmaA2

/-! chunk B: the quotient of the disk by one deck transformation is a strip modulo `2πi` -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real ComplexConjugate
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

/-! ## 4. Automorphisms of the disk without fixed point -/

/-- an affine map of the half-plane onto itself has real coefficients -/
lemma affine_real {α β : ℂ} (h1 : ∀ w : ℂ, 0 < w.im → 0 < (α * w + β).im)
    (h2 : ∀ w : ℂ, 0 < w.im → ∃ w', 0 < w'.im ∧ α * w' + β = w) :
    α.im = 0 ∧ 0 < α.re ∧ β.im = 0 :=
  by
  have e : ∀ x y : ℝ, (α * (x + y * I) + β).im = α.re * y + α.im * x + β.im := fun x y => by
    simp
  have h1' : ∀ x y : ℝ, 0 < y → 0 < α.re * y + α.im * x + β.im := fun x y hy => by
    rw [← e]
    exact h1 _ (by simpa using hy)
  have hi : α.im = 0 := by
    by_contra h
    have := h1' (-(α.re + β.im) / α.im) 1 one_pos
    rw [mul_div_cancel₀ _ h] at this; linarith
  simp only [hi, zero_mul, add_zero] at h1'
  have hb : 0 ≤ β.im := by
    by_contra! h
    have hd : 0 < |α.re| + 1 := by positivity
    have := h1' 0 (-β.im / (|α.re| + 1)) (div_pos (by linarith) hd)
    have h3 : α.re * (-β.im / (|α.re| + 1)) ≤ (|α.re| + 1) * (-β.im / (|α.re| + 1)) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith))
        (div_pos (by linarith) hd).le
    rw [mul_div_cancel₀ _ hd.ne'] at h3; linarith
  have ha : 0 ≤ α.re := by
    by_contra! h
    have := h1' 0 ((β.im + 1) / -α.re) (div_pos (by linarith) (by linarith))
    rw [show α.re * ((β.im + 1) / -α.re) = -(β.im + 1) by
        rw [div_neg, mul_neg, mul_div_cancel₀ _ h.ne]] at this;
    linarith
  have im' : ∀ w : ℂ, (α * w + β).im = α.re * w.im + β.im := fun w => by simp [hi]
  have hb' : β.im = 0 :=
    by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) hb
    obtain ⟨w', h3, h4⟩ := h2 (ε * I) (by simpa using hε)
    have := congrArg Complex.im h4
    rw [im'] at this; simp at this
    nlinarith [mul_nonneg ha h3.le]
  refine ⟨hi, lt_of_le_of_ne ha fun h => ?_, hb'⟩
  have := h1' 0 1 one_pos
  rw [← h, hb'] at this; simp at this

/-- the conformal map of the disk to the upper half-plane that sends `u` to `∞` -/
noncomputable def sg (u z : ℂ) : ℂ := -I + 2 * I * u / (u - z)
/-- its inverse -/
noncomputable def gs (u w : ℂ) : ℂ := u * (w - I) / (w + I)

variable {u : ℂ}

lemma sub_ne_of (hu : ‖u‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) : u - z ≠ 0 := fun h => by
  rw [sub_eq_zero.1 h] at hu; linarith

lemma add_I_ne {w : ℂ} (hw : 0 < w.im) : w + I ≠ 0 := fun h => by
  have := congrArg Complex.im h; simp at this; linarith

lemma sg_im (hu : ‖u‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) : 0 < (sg u z).im := by
  have h0 := sub_ne_of hu hz
  have h1 : sg u z = I * ((u + z) * conj (u - z)) / (normSq (u - z) : ℂ) := by
    rw [sg, normSq_eq_conj_mul_self]
    have : conj (u - z) ≠ 0 := (map_ne_zero _).2 h0
    field_simp; ring
  have h2 : ((u + z) * conj (u - z)).re = ‖u‖ ^ 2 - ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp; ring
  rw [h1, div_ofReal_im, mul_im, I_re, I_im, h2, hu]
  have h3 : 0 < normSq (u - z) := normSq_pos.2 h0
  have h4 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  simp only [zero_mul, zero_add, one_mul]
  exact div_pos (by linarith) h3

lemma gs_norm (hu : ‖u‖ = 1) {w : ℂ} (hw : 0 < w.im) : ‖gs u w‖ < 1 := by
  have h0 := add_I_ne hw
  rw [gs, norm_div, norm_mul, hu, one_mul, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp; nlinarith

lemma gs_sg (hu : ‖u‖ = 1) {z : ℂ} (hz : ‖z‖ < 1) : gs u (sg u z) = z := by
  have h0 := sub_ne_of hu hz
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h1 : sg u z + I = 2 * I * u / (u - z) := by rw [sg]; ring
  have h2 : sg u z - I = 2 * I * z / (u - z) := by rw [sg]; field_simp; ring
  rw [gs, h1, h2]; field_simp

lemma sg_gs (hu : ‖u‖ = 1) {w : ℂ} (hw : 0 < w.im) : sg u (gs u w) = w := by
  have h0 := add_I_ne hw
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h1 : u - gs u w = 2 * I * u / (w + I) := by rw [gs]; field_simp; ring
  rw [sg, h1]; field_simp; ring

lemma sg_diff (hu : ‖u‖ = 1) : DifferentiableOn ℂ (sg u) (ball 0 1) := fun z hz =>
  by
  have := sub_ne_of hu (mem_ball1.1 hz)
  unfold sg
  exact
    (by fun_prop (disch := assumption) :
        DifferentiableAt ℂ (fun z => -I + 2 * I * u / (u - z)) z).differentiableWithinAt

lemma gs_diff : DifferentiableOn ℂ (gs u) {w | 0 < w.im} := fun w hw =>
  by
  have := add_I_ne hw
  unfold gs
  exact
    (by fun_prop (disch := assumption) :
        DifferentiableAt ℂ (fun w => u * (w - I) / (w + I)) w).differentiableWithinAt

/--
An automorphism of the disk without a fixed point in the disk has a fixed point `u` on the circle;
in the half-plane with `u` at `∞` it is
affine. -/
lemma exists_affine {T S : ℂ → ℂ} (h : MLC.Ident.Aut T S)
    (hfix : ∀ z ∈ ball (0 : ℂ) 1, T z ≠ z) :
    ∃ u : ℂ,
      ‖u‖ = 1 ∧ ∃ α β : ℝ, 0 < α ∧ ∀ z ∈ ball (0 : ℂ) 1, sg u (T z) = α * sg u z + β :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨ω, hω, hF⟩ := h.formula
  set w := T 0 with hw
  have hw1 : ‖w‖ < 1 := by simpa using h.maps h00
  have hw0 : w ≠ 0 := hfix 0 h00
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  have hcw : conj w ≠ 0 := (map_ne_zero _).2 hw0
  have hden : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + conj w * (ω * z) ≠ 0 := fun z hz h0 =>
    by
    have h1 : ‖conj w * (ω * z)‖ = 1 := by
      rw [show conj w * (ω * z) = -1 by linear_combination h0]; simp
    rw [norm_mul, norm_mul, hω, one_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg w, norm_nonneg z]
      -- the roots of the fixed point equation
  obtain ⟨v, hu, hroot⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ conj w * ω * v ^ 2 + (1 - ω) * v + -w = 0 :=
    by
    obtain ⟨s, hs⟩ :=
      IsAlgClosed.exists_pow_nat_eq ((1 - ω) ^ 2 - 4 * (conj w * ω) * (-w)) (n := 2) two_pos
    set A := conj w * ω with hA
    have hA0 : A ≠ 0 := mul_ne_zero hcw hω0
    set r₁ := (-(1 - ω) + s) / (2 * A) with hr₁
    set r₂ := (-(1 - ω) - s) / (2 * A) with hr₂
    have hf : ∀ z : ℂ, A * z ^ 2 + (1 - ω) * z + -w = A * ((z - r₁) * (z - r₂)) := fun z =>
      by simp only [r₁, r₂]; field_simp; linear_combination hs
    have hr : ∀ r : ℂ, A * r ^ 2 + (1 - ω) * r + -w = 0 → 1 ≤ ‖r‖ := fun r h0 =>
      by
      by_contra! hc
      have hz := mem_ball1.2 hc
      refine hfix r hz (mul_right_cancel₀ (hden r hc.le) ?_)
      rw [hF r hz]; rw [hA] at h0; linear_combination -h0
    have h1 := hr r₁ (by rw [hf]; ring)
    have h2 := hr r₂ (by rw [hf]; ring)
    have h3 : ‖r₁‖ * ‖r₂‖ = 1 :=
      by
      have h4 : -w = A * (r₁ * r₂) := by have := hf 0; simp at this; linear_combination this
      have h5 := congrArg norm h4
      rw [norm_neg, norm_mul, norm_mul, norm_mul, hω, mul_one, RCLike.norm_conj] at h5
      exact mul_left_cancel₀ (norm_ne_zero_iff.2 hw0) (by rw [mul_one]; exact h5.symm)
    exact ⟨r₁, le_antisymm (by nlinarith) h1, by rw [hf]; ring⟩
  clear_value w
  clear hfix
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 + conj w * (ω * v) := ⟨_, rfl⟩
  have hκ0 : κ ≠ 0 := hκ ▸ hden v hu.le
  obtain ⟨N, hN⟩ : ∃ N : ℂ, N = 1 - w * conj w := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hN, mul_conj]; norm_cast
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have key :
    ∀ z ∈ ball (0 : ℂ) 1,
      sg v (T z) =
        κ ^ 2 / (ω * N) * sg v z +
          (κ ^ 2 / (ω * N) * I - I + 2 * I * v * (-(conj w * κ / N))) :=
    by
    intro z hz
    have hz' := mem_ball1.1 hz
    have d0 := hden z hz'.le
    have d1 := sub_ne_of hu hz'
    have d2 := sub_ne_of hu (mem_ball1.1 (h.maps hz))
    have e1 : (v - T z) * ((1 + conj w * (ω * z)) * κ) = ω * N * (v - z) :=
      by
      have e2 := hF z hz
      have e3 : v * κ = ω * v + w := by rw [hκ]; linear_combination hroot
      calc
        _ = (v * κ) * (1 + conj w * (ω * z)) - (T z * (1 + conj w * (ω * z))) * κ := by ring
        _ = _ := by rw [e2, e3, hκ, hN]; ring
    have e4 : 1 / (v - T z) = (1 + conj w * (ω * z)) * κ / (ω * N * (v - z)) := by
      rw [div_eq_div_iff d2 (mul_ne_zero (mul_ne_zero hω0 hN0) d1)]; linear_combination -e1
    have e5 : (1 + conj w * (ω * z)) = κ - conj w * ω * (v - z) := by rw [hκ]; ring
    rw [e5] at e4
    have e6 : ∀ t : ℂ, sg v t = -I + 2 * I * v * (1 / (v - t)) := fun t => by rw [sg]; ring
    rw [e6 (T z), e6 z, e4]
    field_simp; ring
  obtain ⟨g1, g2, g3⟩ :=
    affine_real (α := κ ^ 2 / (ω * N)) (β :=
      κ ^ 2 / (ω * N) * I - I + 2 * I * v * (-(conj w * κ / N)))
      (fun x hx => by
        have := key _ (mem_ball1.2 (gs_norm hu hx))
        rw [sg_gs hu hx] at this
        rw [← this]; exact sg_im hu (mem_ball1.1 (h.maps (mem_ball1.2 (gs_norm hu hx)))))
      (fun x hx => by
        have hb := h.maps' (mem_ball1.2 (gs_norm hu hx))
        refine ⟨sg v (S (gs v x)), sg_im hu (mem_ball1.1 hb), ?_⟩
        rw [← key _ hb, h.right _ (mem_ball1.2 (gs_norm hu hx)), sg_gs hu hx])
  refine
    ⟨v, hu, (κ ^ 2 / (ω * N)).re,
      (κ ^ 2 / (ω * N) * I - I + 2 * I * v * (-(conj w * κ / N))).re, g2, fun z hz => ?_⟩
  rw [key z hz]
  congr 1
  · congr 1; exact (Complex.ext (by simp) (by simpa using g1))
  · exact (Complex.ext (by simp) (by simpa using g3))

/-- the hyperbolic distance and the imaginary part in the half-plane -/
lemma log_im_le (hu : ‖u‖ = 1) {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1)
    (hy : y ∈ ball (0 : ℂ) 1) : |Real.log (sg u y).im - Real.log (sg u x).im| ≤ dd x y :=
  by
  let a : UpperHalfPlane := ⟨sg u x, sg_im hu (mem_ball1.1 hx)⟩
  let b : UpperHalfPlane := ⟨sg u y, sg_im hu (mem_ball1.1 hy)⟩
  have hd :
    DifferentiableOn ℂ (fun z => (sg u z - a) / (sg u z - conj (a : ℂ))) (ball 0 1) :=
    fun z hz =>
    (((sg_diff hu z hz).sub_const _).div ((sg_diff hu z hz).sub_const _)
      (MLC.FinOrb.conj_sub_ne ⟨sg u z, sg_im hu (mem_ball1.1 hz)⟩ a))
  have hm :
    MapsTo (fun z => (sg u z - a) / (sg u z - conj (a : ℂ))) (ball 0 1) (ball 0 1) :=
    fun z hz =>
    mem_ball1.2 (by exact MLC.FinOrb.norm_ycay_lt a ⟨sg u z, sg_im hu (mem_ball1.1 hz)⟩)
  have h1 := dd_map hd hm (mem_ball1.1 hx) (mem_ball1.1 hy)
  have e1 : (sg u x - (a : ℂ)) / (sg u x - conj (a : ℂ)) = 0 :=
    by
    have : (a : ℂ) = sg u x := rfl
    rw [this, sub_self, zero_div]
  have e2 : (sg u y - (a : ℂ)) / (sg u y - conj (a : ℂ)) = MLC.FinOrb.ycay a b := rfl
  simp only [e1, e2, MLC.FinOrb.dd_ycay] at h1
  exact (UpperHalfPlane.dist_log_im_le b a).trans h1

/-- the three forms of the annulus `ℍ / ⟨T⟩` -/
def Kind (J : Set ℝ) : Prop := (∃ h > 0, J = Ioo 0 h) ∨ J = Ioi 0 ∨ J = Iio 0

lemma Kind.isOpen {J : Set ℝ} (h : Kind J) : IsOpen J := by
  rcases h with ⟨h, -, rfl⟩ | rfl | rfl
  exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio]

lemma Kind.ordConnected {J : Set ℝ} (h : Kind J) : J.OrdConnected := by
  rcases h with ⟨h, -, rfl⟩ | rfl | rfl
  exacts [ordConnected_Ioo, ordConnected_Ioi, ordConnected_Iio]

/-- **The annular cover.** The quotient of the disk by an automorphism `T` without fixed points is
a strip (or a half-plane) modulo `2πi`; the
width of the strip is at least `2π²` divided by the displacement of `T` at any point. -/
theorem exists_strip {T S : ℂ → ℂ} (h : MLC.Ident.Aut T S) (hfix : ∀ z ∈ ball (0 : ℂ) 1, T z ≠ z) :
    ∃ J : Set ℝ, Kind J ∧ ∃ χ ξ : ℂ → ℂ, DifferentiableOn ℂ χ (re ⁻¹' J) ∧ MapsTo χ (re ⁻¹' J)
        (ball 0 1) ∧
      DifferentiableOn ℂ ξ (ball 0 1) ∧ MapsTo ξ (ball 0 1) (re ⁻¹' J) ∧ (∀ s ∈ re ⁻¹' J, ξ (χ s)
          = s) ∧ (∀ z ∈ ball (0 : ℂ) 1, χ (ξ z) = z) ∧
      (∀ s ∈ re ⁻¹' J, χ (s + 2 * π * I) = T (χ s)) ∧ ∀ h, J = Ioo 0 h → ∀ x ∈ ball (0 : ℂ) 1,
          2 * π ^ 2 ≤ h * dd x (T x) := by
  obtain ⟨u, hu, α, β, hα, hT⟩ := exists_affine h hfix
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  -- it suffices to have a model of the half-plane
  let G : Prop := ∃ J : Set ℝ, Kind J ∧ ∃ e d : ℂ → ℂ, DifferentiableOn ℂ e (re ⁻¹' J)
      ∧ (∀ s ∈ re ⁻¹' J, 0 < (e s).im) ∧
      DifferentiableOn ℂ d {w | 0 < w.im} ∧ (∀ w : ℂ, 0 < w.im → (d w).re ∈ J) ∧ (∀ s ∈ re ⁻¹' J,
          d (e s) = s) ∧
      (∀ w : ℂ, 0 < w.im → e (d w) = w) ∧ (∀ s ∈ re ⁻¹' J, e (s + 2 * π * I) = α * e s + β) ∧
      ∀ h, J = Ioo 0 h → ∀ x ∈ ball (0 : ℂ) 1, 2 * π ^ 2 ≤ h * dd x (T x)
  suffices H : G by
    obtain ⟨J, hJ, e, d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
    refine ⟨J, hJ, fun s => gs u (e s), fun z => d (sg u z), gs_diff.comp h1 h2, fun s hs =>
        mem_ball1.2 (gs_norm hu (h2 s hs)),
      h3.comp (sg_diff hu) fun z hz => sg_im hu (mem_ball1.1 hz), fun z hz => h4 _ (sg_im hu
          (mem_ball1.1 hz)), fun s hs => ?_, fun z hz => ?_,
      fun s hs => ?_, h8⟩
    · simp only [sg_gs hu (h2 s hs), h5 s hs]
    · simp only [h6 _ (sg_im hu (mem_ball1.1 hz)), gs_sg hu (mem_ball1.1 hz)]
    · have hb := mem_ball1.2 (gs_norm hu (h2 s hs))
      have := hT _ hb
      rw [sg_gs hu (h2 s hs), ← h7 s hs] at this
      simp only
      rw [← this, gs_sg hu (mem_ball1.1 (h.maps hb))]
  have h2pi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rcases eq_or_ne α 1 with h1 | h1
  · -- parabolic
    have hβ : β ≠ 0 := fun h0 => by
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      refine hfix 0 h00 ?_
      have := hT 0 h00
      rw [h1, h0] at this
      rw [← gs_sg hu (mem_ball1.1 (h.maps h00)), this]
      simpa using gs_sg hu (mem_ball1.1 h00)
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have him : ∀ s : ℂ, (β * s / (2 * π * I)).im = -(β * s.re / (2 * π)) := fun s => by
      rw [show (β * s / (2 * π * I) : ℂ) = ((β / (2 * π) : ℝ) : ℂ) * (-(I * s))
          by push_cast; field_simp; rw [I_sq]; ring, im_ofReal_mul]
      simp; ring
    have hre : ∀ w : ℂ, (2 * π * I * w / β).re = -(2 * π * w.im / β) := fun w => by
      rw [show (2 * π * I * w / β : ℂ) = ((2 * π / β : ℝ) : ℂ) * (I * w) by push_cast; field_simp,
          re_ofReal_mul]
      simp; ring
    have fin : ∀ J : Set ℝ, Kind J → (∀ h, J ≠ Ioo 0 h) → (∀ x ∈ J, 0 < -(β * x / (2 * π)))
        → (∀ y > 0, -(2 * π * y / β) ∈ J) → G :=
      fun J hJ hJ' a1 a2 => ⟨J, hJ, fun s => β * s / (2 * π * I), fun w => 2 * π * I * w / β,
          by fun_prop, fun s hs => by rw [him]; exact a1 _ hs,
        by fun_prop, fun w hw => by rw [hre]; exact a2 _ hw, fun s _ => by field_simp,
            fun w _ => by field_simp, fun s _ => by
          rw [h1]; field_simp; push_cast; ring, fun h hh => absurd hh (hJ' h)⟩
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · refine fin (Ioi 0) (Or.inr (Or.inl rfl)) (fun h hh => ?_) (fun x hx => ?_) fun y hy => ?_
      · have hpos : max h 0 + 1 ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; positivity
        have : (max h 0 + 1) ∈ Ioo 0 h := hh ▸ hpos
        linarith [this.2, le_max_left h 0]
      · have hx : 0 < x := hx
        rw [← neg_div]; exact div_pos (by nlinarith) (by positivity)
      · rw [mem_Ioi, ← div_neg]; exact div_pos (by positivity) (by linarith)
    · refine fin (Iio 0) (Or.inr (Or.inr rfl)) (fun h hh => ?_) (fun x hx => ?_) fun y hy => ?_
      · have : (-1 : ℝ) ∈ Ioo 0 h := hh ▸ (by simp : (-1 : ℝ) ∈ Iio (0 : ℝ))
        linarith [this.1]
      · have hx : x < 0 := hx
        rw [← neg_div]; exact div_pos (by nlinarith) (by positivity)
      · rw [mem_Iio, neg_lt_zero]; positivity
  · -- hyperbolic
    set l := Real.log α with hl
    have hl0 : l ≠ 0 := fun h0 => h1 (Real.eq_one_of_pos_of_log_eq_zero hα h0)
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0
    have hαc : (α : ℂ) = exp l := by rw [hl, ← ofReal_exp, Real.exp_log hα]
    have h1' : (1 - α : ℂ) ≠ 0 := by
      have : (1 - α : ℝ) ≠ 0 := sub_ne_zero.2 h1.symm
      exact_mod_cast this
    set x₀ : ℝ := β / (1 - α) with hx₀
    have hx₀' : (α : ℂ) * x₀ + β = x₀ := by rw [hx₀]; push_cast; field_simp; ring
    -- `ε = 0` if `l < 0` and `ε = 1` if `l > 0`
    have fin : ∀ ε : ℝ, (∀ t ∈ Ioo 0 (2 * π ^ 2 / |l|), -(l * t / (2 * π)) + ε * π ∈ Ioo 0 π) →
        (∀ a ∈ Ioo 0 π, -(2 * π * (a - ε * π) / l) ∈ Ioo 0 (2 * π ^ 2 / |l|)) → G := fun ε a1 a2 =>
      ⟨Ioo 0 (2 * π ^ 2 / |l|), Or.inl ⟨_, by positivity, rfl⟩, fun s => x₀ + exp (l * s / (2 * π
          * I) + ε * π * I),
        fun w => 2 * π * I * (log (w - x₀) - ε * π * I) / l, by
      have him : ∀ s : ℂ, (l * s / (2 * π * I) + ε * π * I).im = -(l * s.re / (2 * π)) + ε * π :=
          fun s => by
        rw [show (l * s / (2 * π * I) : ℂ) = ((l / (2 * π) : ℝ) : ℂ) * (-(I * s))
            by push_cast; field_simp; rw [I_sq]; ring, add_im, im_ofReal_mul]
        simp; ring
      have hre : ∀ w : ℂ, (2 * π * I * (log (w - x₀) - ε * π * I) / l).re = -(2 * π * ((log (w -
          x₀)).im - ε * π) / l) := fun w => by
        rw [show (2 * π * I * (log (w - x₀) - ε * π * I) / l : ℂ) = ((2 * π / l : ℝ) : ℂ)
            * (I * (log (w - x₀) - ε * π * I)) by push_cast; field_simp, re_ofReal_mul]
        simp; ring
      have hsub : ∀ w : ℂ, (w - x₀).im = w.im := fun w => by simp
      have harg : ∀ w : ℂ, 0 < w.im → (log (w - x₀)).im ∈ Ioo 0 π := fun w hw => by
        rw [log_im]
        rw [← hsub] at hw
        refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hw.le) fun h0 => ?_, lt_of_le_of_ne (arg_le_pi _)
            fun h0 => ?_⟩
        · exact hw.ne' (arg_eq_zero_iff.1 h0.symm).2.symm.symm
        · exact hw.ne' (arg_eq_pi_iff.1 h0).2
      have hslit : ∀ w : ℂ, 0 < w.im → w - x₀ ∈ slitPlane := fun w hw => Or.inr (by
          rw [hsub]; exact hw.ne')
      have hne : ∀ w : ℂ, 0 < w.im → w - x₀ ≠ 0 := fun w hw => slitPlane_ne_zero (hslit w hw)
      refine ⟨by fun_prop, fun s hs => ?_, fun w hw => ?_, fun w hw => ?_, fun s hs => ?_,
          fun w hw => ?_, fun s hs => ?_, fun h' hh x hx => ?_⟩
      · rw [add_im, ofReal_im, zero_add, exp_im, him]
        have := a1 s.re hs
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi this.1 this.2)
      · exact (((((differentiableAt_id.sub_const _).clog (hslit w hw)).sub_const _).const_mul
          _).div_const _).differentiableWithinAt
      · rw [hre]; exact a2 _ (harg w hw)
      · simp only [add_sub_cancel_left]
        have := a1 s.re hs
        rw [log_exp (by rw [him]; linarith [this.1]) (by rw [him]; exact this.2.le)]
        field_simp; ring
      · have e1 : (l * (2 * π * I * (log (w - x₀) - ε * π * I) / l) / (2 * π * I) + ε * π * I : ℂ)
          = log (w - x₀) := by field_simp; ring
        simp only [e1, exp_log (hne w hw)]; ring
      · have e1 : (l * (s + 2 * π * I) / (2 * π * I) + ε * π * I : ℂ) = l + (l * s / (2 * π * I)
          + ε * π * I) := by field_simp; ring
        simp only [e1]
        rw [exp_add, ← hαc]; linear_combination -hx₀'
      · have hh' : h' = 2 * π ^ 2 / |l| := by
          have h3 := congrArg sSup hh
          have h4 : 0 < 2 * π ^ 2 / |l| := by positivity
          have h5 : 0 < h' := by
            have h6 : (2 * π ^ 2 / |l| / 2) ∈ Ioo 0 h' := hh ▸ (by constructor <;> linarith)
            exact h6.1.trans h6.2
          rw [csSup_Ioo h4, csSup_Ioo h5] at h3; exact h3.symm
        have h3 := log_im_le hu hx (h.maps hx)
        have h4 := sg_im hu (mem_ball1.1 hx)
        rw [hT x hx, show ((α : ℂ) * sg u x + β).im = α * (sg u x).im by simp, Real.log_mul hα.ne'
            h4.ne', add_sub_cancel_right, ← hl] at h3
        rw [hh', div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hl0)]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)⟩
    rcases lt_or_gt_of_ne hl0 with hneg | hpos
    · refine fin 0 (fun t ht => ?_) fun a ha => ?_
      · rw [abs_of_neg hneg] at ht
        have h3 := (lt_div_iff₀ (by linarith : 0 < -l)).1 ht.2
        have e1 : -(l * t / (2 * π)) + 0 * π = -l * t / (2 * π) := by ring
        rw [e1]
        exact ⟨div_pos (mul_pos (by linarith) ht.1) (by positivity), (div_lt_iff₀ (by
            positivity)).2 (by nlinarith)⟩
      · rw [abs_of_neg hneg]
        have e1 : -(2 * π * (a - 0 * π) / l) = 2 * π * a / -l := by rw [div_neg]; ring
        rw [e1]
        exact ⟨div_pos (mul_pos (by positivity) ha.1) (by linarith), (div_lt_div_iff_of_pos_right
            (by linarith)).2 (by nlinarith [ha.2])⟩
    · refine fin 1 (fun t ht => ?_) fun a ha => ?_
      · rw [abs_of_pos hpos] at ht
        have h3 := (lt_div_iff₀ hpos).1 ht.2
        have h4 : l * t / (2 * π) < π := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
        have h5 : 0 < l * t / (2 * π) := div_pos (mul_pos hpos ht.1) (by positivity)
        constructor <;> linarith
      · rw [abs_of_pos hpos]
        have e1 : -(2 * π * (a - 1 * π) / l) = 2 * π * (π - a) / l := by ring
        rw [e1]
        exact ⟨div_pos (mul_pos (by positivity) (by linarith [ha.2])) hpos,
            (div_lt_div_iff_of_pos_right hpos).2 (by nlinarith [ha.1])⟩

end MLC.Annul
