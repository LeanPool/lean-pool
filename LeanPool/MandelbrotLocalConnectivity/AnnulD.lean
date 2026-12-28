/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AnnulC

/-! chunk D: the loop length, and the homotopy classes of Jordan curves around `K` -/

@[expose] public section

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace MLC.Annul
open MLC.Harnack MLC.ArmLoop MLC.Cusp

/-! ## 8. Winding numbers -/

lemma z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
lemma z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

lemma wind_far {J : ℝ → ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) {q : ℂ}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ < ‖q‖) : wind J q = 0 :=
  by
  have hq0 : q ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hq 0 z0))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, 1 - J t / q ∈ slitPlane := fun t ht =>
    by
    left
    have h1 : ‖J t / q‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hq0)]; exact hq t ht
    have := re_le_norm (J t / q)
    rw [sub_re, one_re]; linarith
  have h :=
    wind_eq (J := J) (q := q) (L := fun t => log (-q) + log (1 - J t / q))
      (continuousOn_const.add ((continuousOn_const.sub (hJ.div_const q)).clog hs))
      (fun t ht => by
        rw [exp_add, exp_log (neg_ne_zero.2 hq0), exp_log (slitPlane_ne_zero (hs t ht))];
        field_simp; ring)
  simp only [h01, sub_self] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_pi_I_ne_zero

/-- a logarithm on the square -/
lemma exists_log_square {H : ℂ → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ℂ Icc 0 1))
    (h0 : ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, H z ≠ 0) :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (Icc 0 1 ×ℂ Icc 0 1) ∧ ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, exp (L z) = H z :=
  by
  set cl : ℂ → ℂ := fun z =>
    ((projIcc (0 : ℝ) 1 zero_le_one z.re : ℝ) : ℂ) +
      ((projIcc (0 : ℝ) 1 zero_le_one z.im : ℝ) : ℂ) * I with
    hcl
  have hc : Continuous cl :=
    by
    have a1 : Continuous fun z : ℂ => ((projIcc (0 : ℝ) 1 zero_le_one z.re : ℝ) : ℂ) :=
      continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_re))
    have a2 : Continuous fun z : ℂ => ((projIcc (0 : ℝ) 1 zero_le_one z.im : ℝ) : ℂ) :=
      continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_im))
    exact a1.add (a2.mul continuous_const)
  have hm : ∀ z, cl z ∈ Icc 0 1 ×ℂ Icc 0 1 := fun z => ⟨by simp [hcl], by simp [hcl]⟩
  have hid : ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, cl z = z := fun z hz => by
    simp only [hcl, projIcc_of_mem zero_le_one hz.1, projIcc_of_mem zero_le_one hz.2,
      re_add_im]
  have hsc : IsSimplyConnected (univ : Set ℂ) :=
    by
    have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ (g := fun z => H (cl z))
      (hH.comp_continuous hc hm).continuousOn (by rintro ⟨z, -, h⟩; exact h0 _ (hm z) h)
  exact
    ⟨L, h1.mono (subset_univ _), fun z hz => by have := h2 (mem_univ z); simp
        only [Function.comp, hid z hz] at this; exact this⟩

lemma sq_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (s + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 :=
  ⟨by simpa using hs, by simpa using ht⟩

/-- the winding number is invariant under free homotopy -/
lemma FreeHtpy.wind_eq {Y : Set ℂ} {a b : ℝ → ℂ} (h : FreeHtpy Y a b) {x : ℂ} (hx : x ∉ Y) :
    wind a x = wind b x := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨L, k1, k2⟩ :=
    exists_log_square (H := fun z => H z - x) (h1.sub continuousOn_const) fun z hz h0 =>
      hx (sub_eq_zero.1 h0 ▸ h2 hz)
  have m0 : ∀ t ∈ Icc (0 : ℝ) 1, (t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by
    simpa using sq_mem z0 ht
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun t ht => by
    simpa using sq_mem z1 ht
  have ms : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by
    simpa using sq_mem hs z0
  have ms' : ∀ s ∈ Icc (0 : ℝ) 1, (s + I : ℂ) ∈ Icc 0 1 ×ℂ Icc 0 1 := fun s hs => by
    simpa using sq_mem hs z1
  have e1 :=
    ArmLoop.wind_eq (J := a) (q := x) (L := fun t : ℝ => L (t * I))
      (k1.comp (by fun_prop) m0) fun t ht => by rw [k2 _ (m0 t ht), h3 t ht]
  have e2 :=
    ArmLoop.wind_eq (J := b) (q := x) (L := fun t : ℝ => L (1 + t * I))
      (k1.comp (by fun_prop) m1) fun t ht => by rw [k2 _ (m1 t ht), h4 t ht]
  have e3 :=
    log_unique (S := Icc (0 : ℝ) 1) isPreconnected_Icc (L₁ := fun s : ℝ => L (s + I)) (L₂ :=
      fun s : ℝ => L s) (k1.comp (by fun_prop) ms') (k1.comp (by fun_prop) ms)
      (fun s hs => by rw [k2 _ (ms' s hs), k2 _ (ms s hs), h5 s hs]) z0 z1
  simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, zero_add] at e1 e2 e3
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [← e1, ← e2]; linear_combination -e3

/-! ## 9. Loops in the complement of `K` -/

variable {K E : Set ℂ} {φ Θ : ℂ → ℂ}

lemma Ext.inj' (X : Ext K φ Θ) {w v : ℂ} (hw : 1 < ‖w‖) (hv : 1 < ‖v‖) (h : φ w = φ v) :
    w = v := by rw [← X.Θ_φ w hw, h, X.Θ_φ v hv]

/-- the logarithmic coordinate of a loop -/
structure LogLoop (φ : ℂ → ℂ) (a l : ℝ → ℂ) : Prop where
  cont : ContinuousOn l (Icc 0 1)
  pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (l t).re
  eq : ∀ t ∈ Icc (0 : ℝ) 1, φ (exp (l t)) = a t

lemma Ext.exists_logLoop (X : Ext K φ Θ) {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (haK : ∀ t ∈ Icc (0 : ℝ) 1, a t ∉ K) : ∃ l, LogLoop φ a l :=
  by
  obtain ⟨l, h1, h2⟩ :=
    exists_log_path (J := fun t => Θ (a t)) (q := 0) (X.Θ_contOn.comp ha haK) fun t ht h =>
      by have := X.Θ_norm _ (haK t ht); rw [h, norm_zero] at this; linarith
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, exp (l t) = Θ (a t) := fun t ht => by simpa using h2 t ht
  exact
    ⟨l, h1, fun t ht => by
      rw [← Real.one_lt_exp_iff, re_of_exp (h2 t ht)]
      exact X.Θ_norm _ (haK t ht), fun t ht => by rw [h2 t ht, X.φ_Θ _ (haK t ht)]⟩

/-- a logarithm of `(φ(w) - x) / w`, for `x ∈ K` -/
lemma Ext.exists_log (X : Ext K φ Θ) {x : ℂ} (hx : x ∈ K) :
    ∃ M : ℂ → ℂ,
      ContinuousOn M {w | 1 < ‖w‖} ∧ ∀ w : ℂ, 1 < ‖w‖ → exp (M w) * w = φ w - x :=
  by
  classical
  have inv_mem : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → 1 < ‖z⁻¹‖ := fun z h0 hz => by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hz
  have hne : ∀ w : ℂ, 1 < ‖w‖ → φ w - x ≠ 0 := fun w hw h =>
    X.φ_notMem w hw (sub_eq_zero.1 h ▸ hx)
  set ψ : ℂ → ℂ := fun z => if z = 0 then 0 else (φ z⁻¹ - x)⁻¹ with hψ
  have hψ0 : ψ 0 = 0 := by simp [hψ]
  have hψ1 : ∀ z, z ≠ 0 → ψ z = (φ z⁻¹ - x)⁻¹ := fun z hz => by simp [hψ, hz]
  have hb0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  have hd : DifferentiableOn ℂ ψ (ball 0 1) :=
    by
    refine
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb0).1
        ⟨fun z hz => ?_, ?_⟩
    · have hz0 : z ≠ 0 := hz.2
      have hz1 := inv_mem z hz0 (mem_ball1.1 hz.1)
      have h1 :=
        (X.φ_diff.differentiableAt (isOpen_ext.mem_nhds hz1)).comp z
          (differentiableAt_inv hz0)
      have h2 : DifferentiableAt ℂ (fun z => (φ z⁻¹ - x)⁻¹) z :=
        (h1.sub_const x).inv (hne _ hz1)
      refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy using hψ1 y hy
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hψ0]
      have h1 : Tendsto (fun z : ℂ => (φ z⁻¹ - x)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
        by
        refine tendsto_inv₀_cobounded.comp ?_
        have h2 := X.φ_inf.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
        rw [← tendsto_norm_atTop_iff_cobounded] at h2 ⊢
        refine
          tendsto_atTop_mono' _ (Eventually.of_forall fun z => ?_)
            (tendsto_atTop_add_const_right _ (-‖x‖) h2)
        have := norm_sub_norm_le (φ z⁻¹) x
        simp only [Function.comp]; linarith
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (hψ1 z hz).symm
  have hψne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ψ z ≠ 0 := fun z hz h0 => by
    rw [hψ1 z h0]
    exact inv_ne_zero (hne _ (inv_mem z h0 (mem_ball1.1 hz)))
  have hinj : InjOn ψ (ball 0 1) := fun z hz y hy h =>
    by
    rcases eq_or_ne z 0 with h0 | h0 <;> rcases eq_or_ne y 0 with h1 | h1
    · rw [h0, h1]
    · rw [h0, hψ0] at h; exact absurd h.symm (hψne y hy h1)
    · rw [h1, hψ0] at h; exact absurd h (hψne z hz h0)
    · rw [hψ1 z h0, hψ1 y h1] at h
      have :=
        X.inj' (inv_mem z h0 (mem_ball1.1 hz)) (inv_mem y h1 (mem_ball1.1 hy))
          (by linear_combination inv_injective h)
      exact inv_injective this
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdd : DifferentiableOn ℂ (dslope ψ 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope hb0).2 hd
  have hdne : ∀ z ∈ ball (0 : ℂ) 1, dslope ψ 0 z ≠ 0 := fun z hz =>
    by
    rcases eq_or_ne z 0 with h0 | h0
    · rw [h0, dslope_same]; exact MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hinj h00
    · rw [dslope_of_ne _ h0, slope_def_field, hψ0, sub_zero, sub_zero];
      exact div_ne_zero (hψne z hz h0) h0
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h00⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨M, hM, hMe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hdd.continuousOn
      (by rintro ⟨z, hz, h⟩; exact hdne z hz h)
  have hn0 : ∀ w : ℂ, 1 < ‖w‖ → w ≠ 0 := fun w hw h => by rw [h, norm_zero] at hw; linarith
  have hin : ∀ w : ℂ, 1 < ‖w‖ → w⁻¹ ∈ ball (0 : ℂ) 1 := fun w hw =>
    mem_ball1.2 (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw)
  refine
    ⟨fun w => -M w⁻¹,
      (ContinuousOn.comp (f := fun w : ℂ => w⁻¹) hM
          (continuousOn_inv₀.mono fun w hw => hn0 w hw) fun w hw => hin w hw).neg,
      fun w hw => ?_⟩
  have h1 : exp (M w⁻¹) = dslope ψ 0 w⁻¹ := hMe (hin w hw)
  have h2 := hn0 w hw
  have h3 := hne w hw
  rw [exp_neg, h1, dslope_of_ne _ (inv_ne_zero h2), slope_def_field, hψ0,
    hψ1 _ (inv_ne_zero h2), inv_inv]
  field_simp; ring

/-- the winding number in the logarithmic coordinate -/
lemma LogLoop.wind (X : Ext K φ Θ) {a l : ℝ → ℂ} (hl : LogLoop φ a l) (hcl : a 0 = a 1)
    {x : ℂ} (hx : x ∈ K) : l 1 - l 0 = 2 * π * I * wind a x :=
  by
  obtain ⟨M, h1, h2⟩ := X.exists_log hx
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, 1 < ‖exp (l t)‖ := fun t ht => by
    rw [Complex.norm_exp, Real.one_lt_exp_iff]; exact hl.pos t ht
  have h :=
    wind_eq (J := a) (q := x) (L := fun t => M (exp (l t)) + l t)
      ((h1.comp hl.cont.cexp fun t ht => by rw [mem_ofPred_eq]; exact hn t ht).add hl.cont)
      fun t ht => by rw [exp_add, h2 _ (hn t ht), hl.eq t ht]
  rw [← h]
  have : exp (l 0) = exp (l 1) :=
    X.inj' (hn 0 z0) (hn 1 z1) (by rw [hl.eq 0 z0, hl.eq 1 z1, hcl])
  simp only [this]; ring

lemma LogLoop.closed (X : Ext K φ Θ) {a l : ℝ → ℂ} (hl : LogLoop φ a l) (hcl : a 0 = a 1) :
    ∃ n : ℤ, l 1 = l 0 + n * (2 * π * I) :=
  by
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, 1 < ‖exp (l t)‖ := fun t ht => by
    rw [Complex.norm_exp, Real.one_lt_exp_iff]; exact hl.pos t ht
  exact
    exp_eq_exp_iff_exists_int.1
      (X.inj' (hn 0 z0) (hn 1 z1) (by rw [hl.eq 0 z0, hl.eq 1 z1, hcl])).symm

/-- the radial retraction to the closed unit disk -/
noncomputable def ret (z : ℂ) : ℂ := z / (max 1 ‖z‖ : ℝ)

lemma ret_cont : Continuous ret :=
  by
  have h1 : Continuous fun z : ℂ => ((max 1 ‖z‖ : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.max continuous_norm)
  have h2 : ∀ z : ℂ, ((max 1 ‖z‖ : ℝ) : ℂ) ≠ 0 := fun z =>
    ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'
  have h3 : Continuous fun z : ℂ => z * ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ :=
    continuous_id.mul (h1.inv₀ h2)
  have h4 : ret = fun z : ℂ => z * ((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ :=
    funext fun z => div_eq_mul_inv _ _
  rw [h4]; exact h3

lemma ret_of_le {z : ℂ} (h : ‖z‖ ≤ 1) : ret z = z := by simp [ret, max_eq_left h]

lemma norm_ret (z : ℂ) : ‖ret z‖ ≤ 1 :=
  by
  have : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [ret, norm_div, norm_real, Real.norm_of_nonneg this.le, div_le_one this];
  exact le_max_right _ _

lemma ret_eq {z : ℂ} : ‖z‖ ≤ 1 ∧ ret z = z ∨ ‖ret z‖ = 1 := by
  rcases le_or_gt ‖z‖ 1 with h | h
  · exact Or.inl ⟨h, ret_of_le h⟩
  · right
    rw [ret, max_eq_right h.le, norm_div, norm_real, norm_norm, div_self (by linarith)]

/--
Loops in the closed disk that wind the same number of times around `K` are freely homotopic in the
closed disk without `K`.
-/
lemma htpy_of_log (X : Ext K φ Θ) (hK : K ⊆ ball 0 1) {a b l m : ℝ → ℂ} (hl : LogLoop φ a l)
    (hm : LogLoop φ b m) (ha : a 0 = a 1) (ha1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ 1)
    (hb1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t‖ ≤ 1) (h : l 1 - l 0 = m 1 - m 0) :
    FreeHtpy (closedBall 0 1 \ K) a b :=
  by
  set F : ℂ → ℂ := fun z => (1 - z.re) * l z.im + z.re * m z.im with hF
  have hpos : ∀ z ∈ Icc 0 1 ×ℂ Icc 0 1, 1 < ‖exp (F z)‖ := fun z hz =>
    by
    have h1 := hl.pos _ hz.2
    have h2 := hm.pos _ hz.2
    have h3 : (F z).re = (1 - z.re) * (l z.im).re + z.re * (m z.im).re :=
      by
      rw [hF]
      have e : (1 - (z.re : ℂ)) = ((1 - z.re : ℝ) : ℂ) := by push_cast; ring
      simp only [e, add_re, re_ofReal_mul]
    rw [Complex.norm_exp, Real.one_lt_exp_iff, h3]
    have h4 : 0 ≤ z.re := hz.1.1
    have h5 : z.re ≤ 1 := hz.1.2
    rcases eq_or_lt_of_le h4 with h6 | h6
    · rw [← h6]; simpa using h1
    · have := mul_pos h6 h2
      have := mul_nonneg (sub_nonneg.2 h5) h1.le
      linarith
  have hFc : ContinuousOn F (Icc 0 1 ×ℂ Icc 0 1) :=
    by
    have e1 : ContinuousOn (fun z : ℂ => l z.im) (Icc 0 1 ×ℂ Icc 0 1) :=
      hl.cont.comp continuous_im.continuousOn fun z hz => hz.2
    have e2 : ContinuousOn (fun z : ℂ => m z.im) (Icc 0 1 ×ℂ Icc 0 1) :=
      hm.cont.comp continuous_im.continuousOn fun z hz => hz.2
    have e3 : ContinuousOn (fun z : ℂ => (z.re : ℂ)) (Icc 0 1 ×ℂ Icc 0 1) :=
      (by fun_prop : Continuous fun z : ℂ => (z.re : ℂ)).continuousOn
    exact ((continuousOn_const.sub e3).mul e1).add (e3.mul e2)
  refine
    ⟨fun z => ret (φ (exp (F z))),
      ret_cont.comp_continuousOn (X.φ_diff.continuousOn.comp hFc.cexp hpos), fun z hz =>
      ⟨by simpa using norm_ret _, fun hh => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun s hs =>
      ?_⟩
  · rcases ret_eq (z := φ (exp (F z))) with ⟨-, h1⟩ | h1
    · simp only [h1] at hh; exact X.φ_notMem _ (hpos z hz) hh
    · have := mem_ball1.1 (hK hh); linarith
  · have e : F (t * I) = l t := by simp [hF]
    simp only [e, hl.eq t ht, ret_of_le (ha1 t ht)]
  · have e : F (1 + t * I) = m t := by simp [hF]
    simp only [e, hm.eq t ht, ret_of_le (hb1 t ht)]
  · obtain ⟨n, hn⟩ := hl.closed X ha
    have e : F (s + I) = F s + n * (2 * π * I) :=
      by
      have h2 : m 1 = m 0 + n * (2 * π * I) := by linear_combination hn - h
      simp only [hF, add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add,
        hn, h2];
      ring
    simp only [e, exp_add_int_I]

lemma LogLoop.rev {a l : ℝ → ℂ} (hl : LogLoop φ a l) :
    LogLoop φ (fun t => a (1 - t)) (fun t => l (1 - t)) :=
  by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact
    ⟨hl.cont.comp (by fun_prop) h, fun t ht => hl.pos _ (h t ht), fun t ht =>
      hl.eq _ (h t ht)⟩

lemma FreeHtpy.map {Y Y' : Set ℂ} {a b : ℝ → ℂ} (h : FreeHtpy Y a b) {f : ℂ → ℂ}
    (hf : Continuous f) (hm : MapsTo f Y Y') :
    FreeHtpy Y' (fun t => f (a t)) (fun t => f (b t)) :=
  by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  exact
    ⟨fun z => f (H z), hf.comp_continuousOn h1, hm.comp h2, fun t ht => by
      simp only [h3 t ht], fun t ht => by simp only [h4 t ht], fun s hs => by
      simp only [h5 s hs]⟩

lemma FreeHtpy.refl {Y : Set ℂ} {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (hY : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Y) (h01 : a 0 = a 1) : FreeHtpy Y a a :=
  ⟨fun z => a z.im, ha.comp continuous_im.continuousOn fun _ hz => hz.2, fun _ hz =>
    hY _ hz.2, fun t _ => by simp, fun t _ => by simp, fun s _ => by simp [h01]⟩

/-! ## 10. The loop length [Jas26b, Definition 3.2] -/

/-- `J` is a simple closed curve in `ℂ \ (K ∪ E)` with `K` inside and `E` outside. -/
structure Encl (K E : Set ℂ) (J : ℝ → ℂ) : Prop where
  cont : ContinuousOn J (Icc 0 1)
  closed : J 0 = J 1
  inj : InjOn J (Ico 0 1)
  avoid : ∀ t ∈ Icc (0 : ℝ) 1, J t ∈ (K ∪ E)ᶜ
  inside : ∀ x ∈ K, wind J x = 1 ∨ wind J x = -1
  outside : ∀ x ∈ E, wind J x = 0

/--
`γ` is a closed curve in `ℂ \ (K ∪ E)` that is freely homotopic there to a simple closed curve
with `K` inside and `E` outside.
-/
structure Around (K E : Set ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : PwSmooth γ
  closed : γ 0 = γ 1
  avoid : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (K ∪ E)ᶜ
  htpy : ∃ J, Encl K E J ∧ FreeHtpy (K ∪ E)ᶜ γ J

/--
**The loop length** `𝓛` [Jas26b, Definition 3.2]: the infimum of the hyperbolic lengths, in `Y = ℂ
\ (K ∪ E)`, of the closed curves in `Y` that are freely
homotopic in `Y` to a simple closed curve with `K` inside and `E` outside. -/
noncomputable def loopLen (K E : Set ℂ) : ℝ :=
  (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ).toReal

lemma loopLen_nonneg (K E : Set ℂ) : 0 ≤ loopLen K E := ENNReal.toReal_nonneg

/-- A Jordan curve of length at most `B` around `K` bounds the loop length. -/
lemma loopLen_le {γ : ℝ → ℂ} (h : Encl K E γ) (hs : PwSmooth γ) {B : ℝ} (hB : 0 ≤ B)
    (hl : len (K ∪ E)ᶜ γ ≤ ENNReal.ofReal B) : loopLen K E ≤ B :=
  by
  have h1 : (⨅ γ ∈ {γ | Around K E γ}, len (K ∪ E)ᶜ γ) ≤ ENNReal.ofReal B :=
    (iInf₂_le γ ⟨hs, h.closed, h.avoid, γ, h, FreeHtpy.refl h.cont h.avoid h.closed⟩).trans
      hl
  exact ENNReal.toReal_le_of_le_ofReal hB h1

/--
PROVED (`schoenflies`; Schoenflies theorem, textbook; e.g. Pommerenke, Boundary Behaviour of
Conformal Maps, Corollary 2.9): a homeomorphism of the plane takes the unit circle to a given
simple closed curve. -/
def Schoenflies : Prop :=
  ∀ J : ℝ → ℂ,
    ContinuousOn J (Icc 0 1) →
      J 0 = J 1 → InjOn J (Ico 0 1) → ∃ h : ℂ ≃ₜ ℂ, h '' sphere 0 1 = J '' Icc 0 1

/-- the core curve of the collar -/
noncomputable def core (φ : ℂ → ℂ) (r : ℝ) (t : ℝ) : ℂ := φ (exp (r + t * (2 * π * I)))

lemma core_log {r : ℝ} (hr : 0 < r) : LogLoop φ (core φ r) (fun t => r + t * (2 * π * I)) :=
  ⟨by fun_prop, fun t _ => by simpa using hr, fun t _ => rfl⟩

lemma core_closed (r : ℝ) : core φ r 0 = core φ r 1 := by
  have := exp_add_int_I (r : ℂ) 1
  simp only [core]; push_cast at this ⊢; rw [this]; simp

lemma norm_core_exp (r t : ℝ) : ‖exp (r + t * (2 * π * I))‖ = Real.exp r := by
  rw [Complex.norm_exp]; simp

lemma core_inj (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) : InjOn (core φ r) (Ico 0 1) :=
  fun s hs t ht h =>
  by
  have hn : ∀ t : ℝ, 1 < ‖exp (r + t * (2 * π * I))‖ := fun t => by
    rw [norm_core_exp]
    exact Real.one_lt_exp_iff.2 hr
  obtain ⟨n, hn'⟩ := exp_eq_exp_iff_exists_int.1 (X.inj' (hn s) (hn t) h)
  have h1 : ((s : ℂ) - t - n) * (2 * π * I) = 0 := by linear_combination hn'
  have h2 := (mul_eq_zero.1 h1).resolve_right two_pi_I_ne_zero
  have h3 : s - t = n := by exact_mod_cast (sub_eq_zero.1 h2)
  have h4 : (n : ℝ) < 1 := by rw [← h3]; linarith [hs.2, ht.1]
  have h5 : (-1 : ℝ) < n := by rw [← h3]; linarith [hs.1, ht.2]
  have h6 : n = 0 := by
    have : n < 1 := by exact_mod_cast h4
    have : -1 < n := by exact_mod_cast h5
    omega
  rw [h6] at h3; simp at h3; linarith

lemma core_notMem (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) (t : ℝ) : core φ r t ∉ K :=
  X.φ_notMem _ (by rw [norm_core_exp]; exact Real.one_lt_exp_iff.2 hr)

lemma core_cont (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) : Continuous (core φ r) :=
  by
  have h : ∀ t : ℝ, 1 < ‖exp (r + t * (2 * π * I))‖ := fun t => by
    rw [norm_core_exp]
    exact Real.one_lt_exp_iff.2 hr
  exact
    X.φ_diff.continuousOn.comp_continuous (f := fun t : ℝ => exp (r + t * (2 * π * I)))
      (continuous_exp.comp (continuous_const.add (continuous_ofReal.mul continuous_const)))
      h

lemma core_wind (X : Ext K φ Θ) {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ∈ K) :
    wind (core φ r) x = 1 :=
  by
  have h := (core_log (φ := φ) hr).wind X (core_closed r) hx
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [← h]; push_cast; ring

/-- **The simple closed curves around `K`.** A simple closed curve with `K` inside and `E` outside
is freely homotopic in `ℂ \ (K ∪ E)` to the core curve of a thin
collar of `K`, up to orientation. The paper uses this without comment ("any two such curves are
freely homotopic", Definition 3.2). -/
theorem Encl.htpy_core (hS : Schoenflies) (hJI : JordanIndex) (hR : ExtRiemann) (hKc : IsCompact
    K) (hKn : IsConnected K) (hKf : IsPreconnected Kᶜ)
    (hKt : K.Nontrivial) (X : Ext K φ Θ) {J : ℝ → ℂ} (h : Encl K E J) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → FreeHtpy (K ∪ E)ᶜ J (core φ r) ∨ FreeHtpy (K ∪ E)ᶜ J (fun t =>
        core φ r (1 - t)) := by
  obtain ⟨g, hg⟩ := hS J h.cont h.closed h.inj
  obtain ⟨x, hx⟩ := hKn.nonempty
  have hoff : ∀ q : ℂ, ‖q‖ ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ g q := fun q hq t ht he => by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [he] at hy'
    rw [g.injective hy', mem_sphere_zero_iff_norm] at hy; exact hq hy
  have hsph : ∀ q : ℂ, ‖q‖ = 1 → g q ∈ (K ∪ E)ᶜ := fun q hq => by
    obtain ⟨t, ht, he⟩ : g q ∈ J '' Icc 0 1 := hg ▸ mem_image_of_mem g (mem_sphere_zero_iff_norm.2
        hq)
    rw [← he]; exact h.avoid t ht
  have hwne : ∀ y ∈ K, wind J y ≠ 0 := fun y hy => by rcases h.inside y hy with h | h <;> rw [h]
      <;> simp
  -- the exterior
  have hext : ∀ q : ℂ, 1 < ‖q‖ → wind J (g q) = 0 := by
    have hc : IsPreconnected (g '' {w : ℂ | 1 < ‖w‖}) := by
      have h1 : {w : ℂ | 1 < ‖w‖} = exp '' {z : ℂ | 0 < z.re} := by
        ext w; constructor
        · intro hw
          have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
          exact ⟨log w, by rw [mem_ofPred_eq, log_re]; exact Real.log_pos hw, exp_log h0⟩
        · rintro ⟨z, hz, rfl⟩; rw [mem_ofPred_eq, Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hz
      rw [h1]
      exact ((convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn).image
          _ g.continuous.continuousOn
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 1).image g.continuous).isBounded.exists_norm_le
    obtain ⟨B', hB'⟩ := (isCompact_Icc.image_of_continuousOn h.cont).isBounded.exists_norm_le
    set p : ℂ := ((|B| + |B'| + 1 : ℝ) : ℂ) with hp
    have hpn : ‖p‖ = |B| + |B'| + 1 := by rw [hp, norm_real, Real.norm_of_nonneg (by positivity)]
    have hp1 : 1 < ‖g.symm p‖ := by
      by_contra! hc'
      have := hB (g (g.symm p)) (mem_image_of_mem g (by simpa using hc'))
      rw [g.apply_symm_apply, hpn] at this
      linarith [le_abs_self B, abs_nonneg B']
    have h2 : wind J p = 0 := wind_far h.cont h.closed fun t ht => by
      have := hB' _ (mem_image_of_mem J ht)
      rw [hpn]; linarith [le_abs_self B', abs_nonneg B]
    intro q hq
    rw [← h2]
    refine wind_const h.cont h.closed hc ?_ (mem_image_of_mem g hq) ⟨g.symm p, hp1,
        g.apply_symm_apply p⟩
    rintro _ ⟨q', hq', rfl⟩ t ht
    exact hoff q' (ne_of_gt hq') t ht
  set K' : Set ℂ := g ⁻¹' K with hK'
  have hK'e : K' = g.symm '' K := (g.symm.image_eq_preimage_symm K).symm
  have hK'b : K' ⊆ ball 0 1 := fun q hq => by
    rw [mem_ball1]
    by_contra! hc
    rcases eq_or_lt_of_le hc with h1 | h1
    · exact hsph q h1.symm (Or.inl hq)
    · exact hwne _ hq (hext q h1)
  have hin : ∀ q : ℂ, ‖q‖ < 1 → wind J (g q) ≠ 0 := fun q hq => by
    have hx' : g.symm x ∈ ball (0 : ℂ) 1 := hK'b (by
      rw [hK', mem_preimage, g.apply_symm_apply]
      exact hx)
    have := wind_const h.cont h.closed ((convex_ball (0 : ℂ) 1).isPreconnected.image g
        g.continuous.continuousOn) (by
      rintro _ ⟨q', hq', rfl⟩ t ht
      exact hoff q' (ne_of_lt (mem_ball1.1 hq')) t ht) (mem_image_of_mem g (mem_ball1.2 hq))
          (mem_image_of_mem g hx')
    rw [this, g.apply_symm_apply]; exact hwne x hx
  have hmap : MapsTo g (closedBall 0 1 \ K') (K ∪ E)ᶜ := fun q hq hh => by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hq.1) with h1 | h1
    · exact hsph q h1 hh
    · rcases hh with hh | hh
      · exact hq.2 hh
      · exact hin q h1 (h.outside _ hh)
  obtain ⟨φ', Θ', X'⟩ := hR K' (hK'e ▸ hKc.image g.symm.continuous) (hK'e ▸ hKn.image _
      g.symm.continuous.continuousOn) (by
      have : K'ᶜ = g.symm '' Kᶜ := by rw [hK'e, image_compl_eq g.symm.bijective]
      rw [this]; exact hKf.image _ g.symm.continuous.continuousOn) (hK'e ▸ hKt.image
          g.symm.injective)
  have hx'K : g.symm x ∈ K' := by rw [hK', mem_preimage, g.apply_symm_apply]; exact hx
  -- a simple closed curve in the disk that winds around `x`
  have key : ∀ a : ℝ → ℂ, ContinuousOn a (Icc 0 1) → a 0 = a 1 → InjOn a (Ico 0 1)
      → (∀ t ∈ Icc (0 : ℝ) 1, a t ∉ K) → wind a x ≠ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖g.symm (a t)‖ ≤ 1) → ∃ l ε : _, LogLoop φ' (fun t => g.symm (a t))
          l ∧ (ε = 1 ∨ ε = -1) ∧ l 1 - l 0 = 2 * π * I * ε := by
    intro a ha1 ha2 ha3 ha4 ha5 ha6
    have hc : ContinuousOn (fun t => g.symm (a t)) (Icc 0 1) :=
        g.symm.continuous.comp_continuousOn ha1
    have hoffK : ∀ t ∈ Icc (0 : ℝ) 1, g.symm (a t) ∉ K' := fun t ht hh => by
        rw [hK', mem_preimage, g.apply_symm_apply] at hh; exact ha4 t ht hh
    obtain ⟨l, hl⟩ := X'.exists_logLoop hc hoffK
    obtain ⟨ε, hε, hind⟩ := hJI _ hc (by simp only [ha2]) fun s hs t ht he => ha3 hs ht
        (g.symm.injective he)
    have h1 := hl.wind X' (by simp only [ha2]) hx'K
    refine ⟨l, ε, hl, hε, ?_⟩
    rcases hind _ (fun t ht he => hoffK t ht (he ▸ hx'K)) with h2 | h2
    · exfalso
      rw [h2, mul_zero] at h1
      have hcl : LogLoop φ' (fun _ => g.symm (a 0)) (fun _ => l 0) := ⟨continuousOn_const,
          fun _ _ => hl.pos 0 z0, fun _ _ => hl.eq 0 z0⟩
      have h3 := htpy_of_log X' hK'b hl hcl (by simp only [ha2]) ha6 (fun _ _ => ha6 0 z0)
          (by rw [h1]; simp)
      have h4 := (h3.map g.continuous (Y' := Kᶜ) fun q hq => hq.2).wind_eq (x := x) (fun h => h hx)
      simp only [g.apply_symm_apply] at h4
      refine ha5 (h4.trans ?_)
      have h5 : a 0 - x ≠ 0 := fun h => ha4 0 z0 (sub_eq_zero.1 h ▸ hx)
      have h6 := wind_eq (J := fun _ => a 0) (q := x) (L := fun _ => log (a 0 - x))
          continuousOn_const fun _ _ => exp_log h5
      rw [sub_self] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left two_pi_I_ne_zero
    · rw [h1, h2]
  have hJ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖g.symm (J t)‖ ≤ 1 := fun t ht => by
    obtain ⟨y, hy, hy'⟩ : J t ∈ g '' sphere 0 1 := hg ▸ mem_image_of_mem J ht
    rw [← hy', g.symm_apply_apply]; exact (mem_sphere_zero_iff_norm.1 hy).le
  obtain ⟨l, ε, hl, hε, hlε⟩ := key J h.cont h.closed h.inj (fun t ht hh => h.avoid t ht (Or.inl
      hh)) (hwne x hx) hJ1
  obtain ⟨r₀, hr₀, hfar⟩ := X.far (O := g '' ball 0 1) (g.isOpenMap _ isOpen_ball)
      fun y hy => ⟨g.symm y, hK'b (by rw [hK', mem_preimage, g.apply_symm_apply]; exact hy),
      g.apply_symm_apply y⟩
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  have hb1 : ∀ t : ℝ, ‖g.symm (core φ r t)‖ ≤ 1 := fun t => by
    obtain ⟨y, hy, hy'⟩ := hfar (exp (r + t * (2 * π * I)))
      (by rw [norm_core_exp]; exact Real.one_lt_exp_iff.2 hr)
      (by rw [norm_core_exp]; exact Real.exp_lt_exp.2 hrr)
    rw [core, ← hy', g.symm_apply_apply]; exact (mem_ball1.1 hy).le
  obtain ⟨m, δ, hm, hδ, hmδ⟩ := key (core φ r) (core_cont X hr).continuousOn (core_closed r)
      (core_inj X hr) (fun t _ => core_notMem X hr t)
    (by rw [core_wind X hr hx]; exact one_ne_zero) fun t _ => hb1 t
  have fin : ε = δ ∨ ε = -δ := by rcases hε with h | h <;> rcases hδ with h' | h' <;> simp [h, h']
  rcases fin with h1 | h1
  · left
    have := (htpy_of_log X' hK'b hl hm (by simp only [h.closed]) hJ1 (fun t _ => hb1 t)
        (by rw [hlε, hmδ, h1])).map g.continuous hmap
    simpa only [g.apply_symm_apply] using this
  · right
    have := (htpy_of_log X' hK'b hl hm.rev (by simp only [h.closed]) hJ1 (fun t _ => hb1 _) (by
      simp only [sub_self, sub_zero]; rw [hlε, h1]; linear_combination hmδ)).map g.continuous hmap
    simpa only [g.apply_symm_apply] using this

end MLC.Annul
