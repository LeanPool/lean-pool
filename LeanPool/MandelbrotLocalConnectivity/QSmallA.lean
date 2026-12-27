/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QcCompB
public import LeanPool.MandelbrotLocalConnectivity.SchottkyProof

/-! # `Centers.QSmall`: a weak form of quasisymmetry, from the moduli of rings

A thick ring that separates `{p, q}` from `{b, ∞}` has `|q - p| ≤ |b - p| / 2` (`thick`): its
middle curve, seen in `ℂ ∖ {p, b}`, is so short that by Schottky's theorem it stays near one of
the points `p`, `∞`, or is nearly constant; this fixes its winding
numbers about `p`, `q`, `b`. For a quasiconformal map `h`, `thick` is applied to the image of the
ring `δ r < |w - a| < r`. -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.QcCompo
open MLC.CoverFacts MLC.MotionFacts MLC.FunnelFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.Annul MLC.Harnack
open MLC.ArmLoop (wind wind_eq wind_const)

section
variable {J : ℝ → ℂ}

/-- a closed curve in a disk about `p` does not wind about a point outside -/
lemma wind_small (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {p q : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t - p‖ < ‖q - p‖) : wind J q = 0 :=
  by
  have h0 : ‖q - p‖ ≠ 0 := ((norm_nonneg _).trans_lt (h 0 (by simp))).ne'
  have hq : q - p ≠ 0 := norm_ne_zero_iff.1 h0
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (J t - p) / (q - p) ∈ slitPlane := fun t ht =>
    by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖(J t - p) / (q - p)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hq)]
      exact h t ht
    rw [sub_re, one_re]; linarith [re_le_norm ((J t - p) / (q - p))]
  have h2 :=
    wind_eq (J := J) (q := q) (L := fun t => log (p - q) + log (1 - (J t - p) / (q - p)))
      (continuousOn_const.add
        ((continuousOn_const.sub ((hJ.sub continuousOn_const).div_const _)).clog hs))
      (fun t ht =>
        by
        rw [exp_add, exp_log (sub_ne_zero.2 (sub_ne_zero.1 hq).symm),
          exp_log (slitPlane_ne_zero (hs t ht))]
        field_simp; ring)
  rw [h01, sub_self] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left two_pi_I_ne_zero

/-- a closed curve outside the disk about `p` through `b` winds about `b` as about `p` -/
lemma wind_big (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {p b : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖b - p‖ < ‖J t - p‖) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1)) (hLe : ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - p) :
    wind J b = wind J p :=
  by
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, J t - p ≠ 0 := fun t ht =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (h t ht))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - (b - p) / (J t - p) ∈ slitPlane := fun t ht =>
    by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖(b - p) / (J t - p)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 t ht))]; exact h t ht
    rw [sub_re, one_re]; linarith [re_le_norm ((b - p) / (J t - p))]
  have h1 := wind_eq hL hLe
  have h2 :=
    wind_eq (J := J) (q := b) (L := fun t => L t + log (1 - (b - p) / (J t - p)))
      (hL.add
        ((continuousOn_const.sub
              (continuousOn_const.div (hJ.sub continuousOn_const) h0)).clog
          hs))
      (fun t ht => by
        have := h0 t ht
        rw [exp_add, hLe t ht, exp_log (slitPlane_ne_zero (hs t ht))]
        field_simp; ring)
  rw [h01] at h2
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [← h1, ← h2]; ring

end

/-- **Thick rings.** -/
theorem thick (hSch : Near.Schottky) : ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (K E : Set ℂ) (φ Θ P : ℂ → ℂ)
    (H : ℝ), Ext K φ Θ → IsClosed E → IsPreconnected E → (¬ Bornology.IsBounded E) → Disjoint K E →
    AC K (K ∪ E)ᶜ P H → H₀ ≤ H → ∀ p ∈ K, ∀ q ∈ K, ∀ b ∈ E, ‖q - p‖ ≤ ‖b - p‖ / 2 := by
  obtain ⟨S₀, hS₀⟩ := hSch 2
  set B := max S₀ 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨17 * B, by positivity, fun K E φ Θ P H X hE hEc hEb hd A hH p hp q hq b hb => ?_⟩
  by_contra! hlt
  have hbp : b - p ≠ 0 := sub_ne_zero.2 fun h => disjoint_left.1 hd hp (h ▸ hb)
  have hn := norm_pos_iff.2 hbp
  have hH0 : 0 < H := A.h_pos
  have hdY : Disjoint K (K ∪ E)ᶜ := disjoint_left.2 fun x hx h => h (Or.inl hx)
  have hKY : IsOpen (K ∪ (K ∪ E)ᶜ) := by
    have : K ∪ (K ∪ E)ᶜ = Eᶜ := by
      ext x
      have h1 : x ∈ K → x ∉ E := fun hx => disjoint_left.1 hd hx
      simp only [mem_union, mem_compl_iff]
      tauto
    rw [this]; exact hE.isOpen_compl
  -- the middle curve
  set z : ℝ → ℂ := fun t => ((H / 2 : ℝ) : ℂ) * I + t with hz
  have hzS : ∀ t, z t ∈ S H := fun t => by
    have : (z t).im = H / 2 := by simp [hz]
    change (z t).im ∈ Ioo 0 H; rw [this]; constructor <;> linarith
  have hzc : Continuous z := by fun_prop
  set J : ℝ → ℂ := fun t => P (z t) with hJ
  have hJc : ContinuousOn J (Icc 0 1) := (A.diff.continuousOn.comp_continuous hzc hzS).continuousOn
  have h01 : J 0 = J 1 := by
    have h1 : z 1 = z 0 + 1 := by simp [hz]
    simp only [hJ]; rw [h1, A.period _ (hzS 0)]
  have turn : ∀ x ∈ K, wind J x = -1 ∧ ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1)
      ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = J t - x := fun x hx => by
    obtain ⟨F, f1, f2, f3⟩ := AC_turn A X hdY hKY hx
    have hL1 : ContinuousOn (fun t => -(2 * π * I) * F (z t)) (Icc 0 1) :=
        (continuous_const.mul (f1.comp_continuous hzc hzS)).continuousOn
    have hL2 : ∀ t ∈ Icc (0 : ℝ) 1, exp (-(2 * π * I) * F (z t)) = J t - x :=
        fun t _ => by rw [← f2 _ (hzS t)]; unfold ex; rfl
    refine ⟨?_, _, hL1, hL2⟩
    have h1 : z 1 = z 0 + 1 := by simp [hz]
    have h2 := wind_eq hL1 hL2
    rw [h1, f3 _ (hzS 0)] at h2
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [← h2]; ring
  have hJY : ∀ t, J t ∉ K ∪ E := fun t => A.maps (hzS t)
  have hwb : wind J b = 0 := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hJc).isBounded.exists_norm_le
    obtain ⟨y, hy, hyC⟩ : ∃ y ∈ E, C + 2 * ‖p‖ < ‖y‖ := by
      by_contra! h; exact hEb (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
    rw [wind_const hJc h01 hEc (fun x hx t ht h => hJY t (Or.inr (h ▸ hx))) hb hy]
    refine wind_small hJc h01 (p := 0) fun t ht => ?_
    rw [sub_zero, sub_zero]
    exact (hC _ (mem_image_of_mem J ht)).trans_lt (by linarith [norm_nonneg p])
  obtain ⟨wp, L, hL, hLe⟩ := turn p hp
  have wq := (turn q hq).1
  -- not all points are near `p`, not all are far
  have h1 : ∃ t ∈ Icc (0 : ℝ) 1, ‖b - p‖ / 2 ≤ ‖J t - p‖ := by
    by_contra! h; rw [wind_small hJc h01 fun t ht => (h t ht).trans hlt] at wq; exact
        neg_ne_zero.2 one_ne_zero wq.symm
  have h2 : ∃ t ∈ Icc (0 : ℝ) 1, ‖J t - p‖ ≤ ‖b - p‖ := by
    by_contra! h; rw [wind_big hJc h01 h hL hLe, wp] at hwb; exact neg_ne_zero.2 one_ne_zero hwb
  have h3 : ∃ t ∈ Icc (0 : ℝ) 1, ‖b - p‖ / 2 ≤ ‖J t - p‖ ∧ ‖J t - p‖ ≤ ‖b - p‖ := by
    obtain ⟨s, hs, hs'⟩ := h1
    obtain ⟨t, ht, ht'⟩ := h2
    by_cases h : ‖J s - p‖ ≤ ‖b - p‖
    · exact ⟨s, hs, hs', h⟩
    · push Not at h
      obtain ⟨u, hu, hue⟩ := isPreconnected_Icc.intermediate_value ht hs (hJc.sub
          continuousOn_const).norm (show ‖b - p‖ ∈ Icc _ _ from ⟨ht', h.le⟩)
      have hue' : ‖J u - p‖ = ‖b - p‖ := hue
      exact ⟨u, hu, by linarith, hue'.le⟩
  obtain ⟨t₀, ht₀, k1, k2⟩ := h3
  -- Schottky's theorem on the disk of radius `H/2` about `z t₀`
  set f : ℂ → ℂ := fun v => (P v - p) / (b - p) with hf
  have hfd : DifferentiableOn ℂ f (S H) := (A.diff.sub_const p).div_const _
  have hf0 : ∀ v ∈ S H, f v ≠ 0 ∧ f v ≠ 1 := fun v hv => by
    have hv' := A.maps hv
    refine ⟨div_ne_zero (sub_ne_zero.2 fun h => hv' (Or.inl (h ▸ hp))) hbp,
        fun h => hv' (Or.inr ?_)⟩
    rw [hf] at h; beta_reduce at h; rw [div_eq_one_iff_eq hbp, sub_left_inj] at h; rw [h]; exact hb
  have hball : ∀ w ∈ ball (0 : ℂ) 1, z t₀ + (H / 2 : ℝ) * w ∈ S H := fun w hw => by
    have h4 := (abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
    have h5 : (z t₀ + (H / 2 : ℝ) * w).im = H / 2 + H / 2 * w.im := by simp [hz]
    change (_ : ℂ).im ∈ Ioo 0 H
    rw [h5]; rw [abs_lt] at h4; constructor <;> nlinarith
  have hbd : ∀ v ∈ ball (z t₀) (H / 4), ‖f v‖ ≤ B := fun v hv => by
    set w := (v - z t₀) / (H / 2 : ℝ) with hw
    have hH2 : ((H / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : H / 2 ≠ 0)
    have hvw : z t₀ + (H / 2 : ℝ) * w = v := by rw [hw, mul_div_cancel₀ _ hH2]; ring
    have hwn : ‖w‖ ≤ 1 / 2 := by
      rw [hw, norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      rw [mem_ball_iff_norm] at hv; linarith
    have := hS₀ (fun w => f (z t₀ + (H / 2 : ℝ) * w)) (hfd.comp (by fun_prop) hball)
        (fun w hw => hf0 _ (hball w hw)) (by
      rw [mul_zero, add_zero, hf]; beta_reduce
      rw [norm_div, div_le_iff₀ hn]; change ‖J t₀ - p‖ ≤ _; linarith) w hwn
    beta_reduce at this; rw [hvw] at this; exact this.trans (le_max_left _ _)
  have hsub : ball (z t₀) (H / 4) ⊆ S H := fun v hv => by
    have h4 := (abs_im_le_norm (v - z t₀)).trans_lt (mem_ball_iff_norm.1 hv)
    have h5 : (v - z t₀).im = v.im - H / 2 := by simp [hz]
    change v.im ∈ Ioo 0 H
    rw [h5, abs_lt] at h4; constructor <;> linarith
  have hosc : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t - J t₀‖ < ‖p - J t₀‖ := fun t ht => by
    have h4 : ‖z t - z t₀‖ ≤ 1 := by
      have : z t - z t₀ = ((t - t₀ : ℝ) : ℂ) := by simp [hz]
      rw [this, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1,
          ht.2, ht₀.1, ht₀.2]
    have h5 := Near.osc (hfd.mono hsub) hbd (show z t ∈ ball (z t₀) (H / 4)
        by rw [mem_ball_iff_norm]; linarith)
    have h6 : f (z t) - f (z t₀) = (J t - J t₀) / (b - p) := by simp only [hf, hJ]; ring
    rw [h6, norm_div, div_le_iff₀ hn] at h5
    have h7 : 2 * B / (H / 4) * ‖z t - z t₀‖ < 1 / 2 := by
      refine (mul_le_of_le_one_right (by positivity) h4).trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]; linarith
    rw [norm_sub_rev p]
    calc _ ≤ _ := h5
      _ < 1 / 2 * ‖b - p‖ := by gcongr
      _ ≤ _ := by linarith
  rw [wind_small hJc h01 hosc] at wp
  exact neg_ne_zero.2 one_ne_zero wp.symm

/-- the points with distance to `a` in an interval -/
lemma shell_conn (a : ℂ) {T : Set ℝ} (hT : IsPreconnected T) (h0 : ∀ r ∈ T, 0 ≤ r) :
    IsPreconnected {w : ℂ | ‖w - a‖ ∈ T} :=
  by
  have :
    {w : ℂ | ‖w - a‖ ∈ T} = (fun p : ℝ × ℝ => a + p.1 * exp (p.2 * I)) '' (T ×ˢ univ) :=
    by
    ext w
    constructor
    · intro hw
      refine ⟨(‖w - a‖, arg (w - a)), ⟨hw, mem_univ _⟩, ?_⟩
      change a + ‖w - a‖ * exp (arg (w - a) * I) = w
      rw [norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      simp only [mem_ofPred_eq, add_sub_cancel_left, norm_mul, norm_real,
        norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (h0 r hr)];
      exact hr
  rw [this]
  exact (hT.prod isPreconnected_univ).image _ (by fun_prop)

/-- **Weak quasisymmetry** -/
theorem qSmall (hRQ : RingQc) (hU : PlaneUnif) (hR : ExtRiemann) : Centers.QSmall := by
  obtain ⟨H₀, hH₀, hT⟩ := thick (Near.schottky hU)
  set m := 3 * H₀ with hm
  have hm0 : 0 < m := by positivity
  set δ := Real.exp (-(2 * π * m)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.pi_pos; nlinarith)
  have hδr : δ * rad m = 1 := by rw [hδ, rad, ← Real.exp_add]; simp
  refine ⟨δ, hδ0, hδ1, fun h hh a b z hz => ?_⟩
  by_cases hab : b = a
  · subst hab
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hz
    rw [hz]; simp
  set r := ‖b - a‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hδr0 : 0 < δ * r := by positivity
  have hne : ((δ * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hδr0.ne'
  set e : ℂ → ℂ := fun w => a + (δ * r : ℝ) * w with he
  have c : Chart e m := ⟨hm0, by fun_prop, fun x _ y _ hxy => mul_left_cancel₀ hne
      (add_left_cancel hxy)⟩
  set K := closedBall a (δ * r) with hK
  set E := {w : ℂ | ‖w - a‖ ∈ Ici r} with hE
  have hEcl : IsClosed E := isClosed_Ici.preimage (by fun_prop)
  have hδr1 : δ * r < r := by
    have : δ < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith [mul_pos this hm0])
    nlinarith
  have hd : Disjoint K E := disjoint_left.2 fun w h1 h2 => by
    rw [mem_closedBall_iff_norm] at h1; have h2' : r ≤ ‖w - a‖ := h2; linarith
  have hKE : (K ∪ E)ᶜ = e '' Ra m := by
    ext w
    constructor
    · intro hw
      rw [mem_compl_iff, mem_union, not_or] at hw
      have h1 : δ * r < ‖w - a‖ := by have := hw.1; rwa [hK, mem_closedBall_iff_norm, not_le]
          at this
      have h2 : ‖w - a‖ < r := not_le.1 hw.2
      have h3 : ‖(w - a) / (δ * r : ℝ)‖ = ‖w - a‖ / (δ * r) := by rw [norm_div, norm_real,
          Real.norm_of_nonneg hδr0.le]
      refine ⟨(w - a) / (δ * r : ℝ), ⟨?_, ?_⟩, by simp only [he]; rw [mul_div_cancel₀ _ hne]; ring⟩
      · rw [h3, lt_div_iff₀ hδr0, one_mul]; exact h1
      · rw [h3, div_lt_iff₀ hδr0]; change _ < rad m * _
        calc _ < r := h2
          _ = rad m * (δ * r) := by linear_combination (-r) * hδr
    · rintro ⟨v, hv, rfl⟩
      have h3 : ‖e v - a‖ = δ * r * ‖v‖ := by simp only [he]; rw [add_sub_cancel_left, norm_mul,
          norm_real, Real.norm_of_nonneg hδr0.le]
      rw [mem_compl_iff, mem_union, not_or]
      constructor
      · rw [mem_closedBall_iff_norm, h3, not_le]; nlinarith [hv.1]
      · change ¬ r ≤ _
        rw [h3, not_le]
        calc δ * r * ‖v‖ < δ * r * rad m := by gcongr; exact hv.2
          _ = r := by linear_combination r * hδr
  have hb : Bornology.IsBounded (e '' Ra m) := by
    rw [← hKE]; refine isBounded_ball.subset (t := ball a r) fun w hw => ?_
    rw [mem_ball_iff_norm]; by_contra! h1; exact hw (Or.inr h1)
  have hKn : K.Nontrivial := ⟨a, mem_closedBall_self hδr0.le, a + (δ * r : ℝ), by rw
      [mem_closedBall_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hδr0.le],
    fun h => hne (by simpa using h.symm)⟩
  have hKc : IsPreconnected Kᶜ := by
    have : Kᶜ = {w : ℂ | ‖w - a‖ ∈ Ioi (δ * r)} := by ext w; rw
        [mem_compl_iff, hK, mem_closedBall_iff_norm, not_le]; rfl
    rw [this]; exact shell_conn a isPreconnected_Ioi fun x hx => hδr0.le.trans (le_of_lt hx)
  have hKi : IsConnected K := (convex_closedBall _ _).isConnected ⟨a, mem_closedBall_self hδr0.le⟩
  have hEc : IsPreconnected E := shell_conn a isPreconnected_Ici fun x hx => hr0.le.trans hx
  -- the image ring
  have hY : (h '' K ∪ h '' E)ᶜ = h '' (e '' Ra m) := by rw [← image_union, ← hKE,
      image_compl_eq h.bijective]
  have hd' : Disjoint (h '' K) (h '' E) := (disjoint_image_iff h.injective).2 hd
  have hE' : IsClosed (h '' E) := h.isClosedMap _ hEcl
  have hc : IsConnected (h '' (e '' Ra m)) :=
    (IsConnected.image ⟨⟨_, ex_mem.2 (mid_mem hm0)⟩, Ra_conn m⟩ _ c.diff.continuousOn).image _
        h.continuous.continuousOn
  have hb' : Bornology.IsBounded (h '' (e '' Ra m)) := ((hb.isCompact_closure.image
      h.continuous).isBounded).subset (image_mono subset_closure)
  have k1 := (isCompact_closedBall a (δ * r)).image h.continuous
  obtain ⟨φ, Θ, X⟩ := hR (h '' K) k1 (hKi.image _ h.continuous.continuousOn)
      (by rw [← image_compl_eq h.bijective]; exact hKc.image _ h.continuous.continuousOn)
      (hKn.image h.injective)
  obtain ⟨P, H, A⟩ := exists_AC hU X k1 (hKn.image h.injective) hE' hd' (by rw [hY]; exact hc)
      (by rw [hY]; exact hb')
  obtain ⟨G, L, n, hn, g1, g2, g3, g4, g5, -⟩ := lift_ring c (hKi.nonempty.image h) hE' hd' hY X A
  have h1 : m ≤ 3 * H := ringS hRQ (by norm_num) hh hm0 A.h_pos c.q_diff c.q_ne (fun z _ =>
      Chart.q_per e z) A.diff A.deriv_ne A.period g1 g2 g3 g4 hn g5
  refine hT (h '' K) (h '' E) φ Θ P H X hE' (hEc.image _ h.continuous.continuousOn)
      (fun hbb => ?_) hd' A (by linarith) _ (mem_image_of_mem h (mem_closedBall_self hδr0.le))
    _ (mem_image_of_mem h (mem_closedBall_iff_norm.2 hz)) _ (mem_image_of_mem h (le_refl r))
  -- the outer set is unbounded
  have h2 : Bornology.IsBounded E := ((hbb.isCompact_closure.image
      h.symm.continuous).isBounded).subset fun w hw => ⟨h w, subset_closure (mem_image_of_mem h
      hw), h.symm_apply_apply w⟩
  obtain ⟨C, hC⟩ := h2.exists_norm_le
  have h3 := hC (a + ((r + |C| + ‖a‖ + 1 : ℝ) : ℂ)) (by
    change r ≤ _; rw [add_sub_cancel_left, norm_real]; exact le_trans (by
      have := abs_nonneg C; have := norm_nonneg a; linarith) (le_abs_self _))
  have h4 := norm_sub_le (a + ((r + |C| + ‖a‖ + 1 : ℝ) : ℂ)) a
  rw [add_sub_cancel_left, norm_real] at h4
  have h5 := le_abs_self (r + |C| + ‖a‖ + 1)
  rw [Real.norm_eq_abs] at h4
  linarith [le_abs_self C]

end MLC.QcCompo
