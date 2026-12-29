/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverA

/-! ## 2. Lifts, and the covering property -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.Annul MLC.Harnack MLC.ArmLoop MLC.Cusp MLC.Funnel

lemma convex_S (h : ℝ) : Convex ℝ (S h) := (convex_Ioo 0 h).linear_preimage Complex.imLm

namespace AC
variable {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h)
include A

lemma strict {z : ℂ} (hz : z ∈ S h) : HasStrictDerivAt P (deriv P z) z :=
  (A.diff.analyticAt ((isOpen_S h).mem_nhds hz)).hasStrictDerivAt

lemma inj_near {z : ℂ} (hz : z ∈ S h) : ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn P V :=
  by
  have h1 := (A.strict hz).hasStrictFDerivAt_equiv (A.deriv_ne z hz)
  exact
    ⟨_, (h1.toOpenPartialHomeomorph P).open_source, h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph P).injOn⟩

lemma uniq {T : Type*} [TopologicalSpace T] {C : Set T} (hC : IsPreconnected C)
    {f g : T → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C) (hfm : MapsTo f C (S h))
    (he : ∀ t ∈ C, P (f t) = P (g t)) {t₀ : T} (ht₀ : t₀ ∈ C) (h0 : f t₀ = g t₀) :
    ∀ t ∈ C, f t = g t :=
  lift_eq hC hf hg (fun _ ht => A.inj_near (hfm ht)) he ht₀ h0

lemma lift_diff {C : Set ℂ} (hC : IsOpen C) {g G : ℂ → ℂ} (hg : DifferentiableOn ℂ g C)
    (hG : ContinuousOn G C) (hm : MapsTo G C (S h)) (he : ∀ y ∈ C, P (G y) = g y) :
    DifferentiableOn ℂ G C :=
  differentiableOn_of_lift hC hg hG he fun _ hs =>
    ⟨_, A.deriv_ne _ (hm hs), A.strict (hm hs)⟩

theorem covering (hY : IsOpen Y) : IsCoveringMap A.maps.restrict := by
  classical
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  rintro ⟨y, hy⟩ -
  obtain ⟨r, hr, hrY⟩ := Metric.isOpen_iff.1 hY y hy
  let ι := { z : ℂ // z ∈ S h ∧ P z = y }
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hyb : y ∈ ball y r := mem_ball_self hr
  have hbc : IsPreconnected (ball y r) := (convex_ball y r).isPreconnected
  have hne : Nonempty ι := by obtain ⟨z, h1, h2⟩ := A.surj y hy; exact ⟨⟨z, h1, h2⟩⟩
  have hY1 : Nonempty Y := ⟨⟨y, hy⟩⟩
  have hE1 : Nonempty (S h) := by obtain ⟨z, h1, h2⟩ := A.surj y hy; exact ⟨⟨z, h1⟩⟩
  have hsec := fun i : ι =>
    A.lift (ball y r) (convex_ball y r) (fun v => v) continuousOn_id hrY y hyb i.val i.property.1
      i.property.2
  choose G g1 g2 g3 g4 using hsec
  let f : S h → Y := A.maps.restrict
  have hfv : ∀ e : S h, (f e : ℂ) = P e := fun e => rfl
  let V : Set Y := Subtype.val ⁻¹' ball y r
  let U : ι → Set (S h) := fun i => {e | P e ∈ ball y r ∧ G i (P e) = e}
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    isOpen_iff_mem_nhds.2 fun e he =>
      by
      obtain ⟨W, w1, w2, w3⟩ := A.inj_near e.property
      have hPc : ContinuousAt (fun e : S h => P e) e :=
        (A.diff.continuousOn.continuousAt ((isOpen_S h).mem_nhds e.property)).comp
          continuous_subtypeVal.continuousAt
      have h1 : ∀ᶠ e' : S h in 𝓝 e, P e' ∈ ball y r :=
        hPc.eventually_mem (isOpen_ball.mem_nhds he.1)
      have h2 : ContinuousAt (fun e : S h => G i (P e)) e :=
        ContinuousAt.comp (g := G i) (f := fun e : S h => P e)
          ((g1 i).continuousAt (isOpen_ball.mem_nhds he.1)) hPc
      have h3 : ∀ᶠ e' : S h in 𝓝 e, G i (P e') ∈ W :=
        h2.eventually_mem (w1.mem_nhds (by rw [he.2]; exact w2))
      have h4 : ∀ᶠ e' : S h in 𝓝 e, (e' : ℂ) ∈ W :=
        continuous_subtypeVal.continuousAt.eventually_mem (w1.mem_nhds w2)
      filter_upwards [h1, h3, h4] with e' k1 k3 k4 using ⟨k1, w3 k3 k4 (g3 i _ k1)⟩
  have hGU : ∀ i, ∀ v ∈ ball y r, ∀ hv : G i v ∈ S h, (⟨G i v, hv⟩ : S h) ∈ U i :=
    fun i v hv hm => by refine ⟨?_, ?_⟩ <;> simp only [g3 i v hv]; exact hv
  have hfc : Continuous f := (A.diff.continuousOn.domRestrict).codRestrict _
  refine
    (IsEvenlyCovered.of_trivialization (I := ι) (t :=
        IsOpen.trivializationDiscrete (f := f) U V
          (isOpen_ball.preimage continuous_subtypeVal)
          (fun i W hW => ⟨fun hWo => ?_, fun hWo => ?_⟩) (fun i e he e' he' hee => ?_)
          (fun i v hv => ?_) (fun i j hij => ?_) (fun e he => ?_))
        ?_).to_isEvenlyCovered_preimage
  · exact (hWo.preimage hfc).inter (hUo i)
  · have hc : Continuous fun v : V => (⟨G i v.val, g2 i v.property⟩ : S h) :=
      (ContinuousOn.comp_continuous (g1 i)
            (continuous_subtypeVal.comp continuous_subtypeVal) fun v => v.property).subtype_mk
        _
    have h1 := hWo.preimage hc
    have h2 :=
      (isOpen_ball.preimage continuous_subtypeVal : IsOpen V).isOpenMap_subtypeVal _ h1
    convert h2 using 1
    ext v; constructor
    · intro hv
      exact
        ⟨⟨v, hW hv⟩,
          ⟨by change f _ ∈ W; convert hv; exact Subtype.ext (g3 i _ (hW hv)),
            hGU i _ (hW hv) _⟩,
          rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have h3 : f ⟨G i v.val, g2 i v.property⟩ ∈ W := hv.1
      convert h3; exact Subtype.ext (g3 i _ v.property).symm
  · have h1 : P e = P e' := congrArg Subtype.val hee
    exact Subtype.ext (by rw [← he.2, ← he'.2, h1])
  · exact ⟨⟨G i v, g2 i hv⟩, hGU i _ hv _, Subtype.ext (g3 i _ hv)⟩
  · rw [Function.onFun, disjoint_left]
    intro e he he'
    refine hij (Subtype.ext ?_)
    have :=
      A.uniq hbc (g1 i) (g1 j) (g2 i) (fun t ht => by rw [g3 i t ht, g3 j t ht]) he.1
        (he.2.trans he'.2.symm) y hyb
    rw [g4, g4] at this; exact this
  · have he : P e ∈ ball y r := he
    obtain ⟨H, h1, h2, h3, h4⟩ :=
      A.lift (ball y r) (convex_ball y r) (fun v => v) continuousOn_id hrY (P e) he e e.property
        rfl
    have h5 :=
      A.uniq hbc (g1 ⟨H y, h2 hyb, h3 y hyb⟩) h1 (g2 _)
        (fun t ht => by rw [g3 _ t ht, h3 t ht]) hyb (g4 _)
    exact mem_iUnion.2 ⟨⟨H y, h2 hyb, h3 y hyb⟩, he, by rw [h5 _ he, h4]⟩
  · exact hyb

end AC

/-! ## 3. The lower halves of two annular covers -/

lemma disk_half {ω a z : ℂ} (hω : ‖ω‖ = 1) (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hz0 : 0 < z.re)
    (h : 0 < ((ω * z + a) / (1 + conj a * (ω * z))).re) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 0 < ζ.re ∧ 0 < ((ω * ζ + a) / (1 + conj a * (ω * ζ))).re :=
  by
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + conj a * (ω * z) ≠ 0 := fun z hz h0 =>
    by
    have h1 : ‖conj a * (ω * z)‖ < 1 := by
      rw [norm_mul, norm_mul, hω, one_mul, RCLike.norm_conj];
      nlinarith [norm_nonneg a, norm_nonneg z]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  have key :
    ∀ z : ℂ,
      ‖z‖ ≤ 1 →
        (0 < ((ω * z + a) / (1 + conj a * (ω * z))).re ↔
          0 < a.re * (1 + ‖z‖ ^ 2) + ((1 + conj a ^ 2) * ω * z).re) :=
    fun z hz =>
    by
    have h1 : 0 < normSq (1 + conj a * (ω * z)) := normSq_pos.2 (hD z hz)
    have h2 :
      ((ω * z + a) / (1 + conj a * (ω * z))).re =
        (a.re * (1 + ‖z‖ ^ 2) + ((1 + conj a ^ 2) * ω * z).re) /
          normSq (1 + conj a * (ω * z)) :=
      by
      have h3 : ‖z‖ ^ 2 = ‖ω * z‖ ^ 2 := by rw [norm_mul, hω, one_mul]
      rw [h3, mul_assoc _ ω z]
      generalize ω * z = v
      rw [div_re, ← add_div, Complex.sq_norm]
      congr 1
      simp [normSq_apply, pow_two]; ring
    rw [h2, lt_div_iff₀ h1, zero_mul]
  rw [key z hz.le] at h
  set γ := (1 + conj a ^ 2) * ω with hγ
  set r2 := 1 + ‖z‖ ^ 2 with hr2
  have hr2p : 0 < r2 := by positivity
  set x := 2 * z.re / r2 with hx
  have hx0 : 0 < x := by positivity
  have hzz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  set y := 2 * z.im / r2 with hy
  have hxy : x ^ 2 + y ^ 2 < 1 :=
    by
    rw [hx, hy, div_pow, div_pow, ← add_div, div_lt_one (by positivity)]
    have h2 : (2 * z.re) ^ 2 + (2 * z.im) ^ 2 = 4 * ‖z‖ ^ 2 := by rw [hzz]; ring
    have h3 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [h2, hr2]; nlinarith [sq_pos_of_pos (sub_pos.2 h3)]
  have hL : 0 < 2 * a.re + (γ.re * x - γ.im * y) :=
    by
    have h2 : 2 * a.re + (γ.re * x - γ.im * y) = (2 / r2) * (a.re * r2 + (γ * z).re) :=
      by
      have h3 : (γ * z).re = γ.re * z.re - γ.im * z.im := mul_re _ _
      rw [h3, hx, hy]; field_simp
    rw [h2]; positivity
  set s := √(1 - x ^ 2) with hs
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg y])
  have hys : |y| ≤ s := Real.abs_le_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have fin :
    ∀ σ : ℝ,
      σ ^ 2 = s ^ 2 →
        γ.im * σ ≤ γ.im * y →
          ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ 0 < ζ.re ∧ 0 < ((ω * ζ + a) / (1 + conj a * (ω * ζ))).re :=
    fun σ h1 h2 =>
    by
    have hn : ‖(⟨x, σ⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, normSq_apply]; nlinarith
    have hn1 : ‖(⟨x, σ⟩ : ℂ)‖ = 1 := by nlinarith [norm_nonneg (⟨x, σ⟩ : ℂ)]
    refine ⟨⟨x, σ⟩, hn1, hx0, (key _ hn1.le).2 ?_⟩
    rw [hn, mul_re]; simp only []; linarith
  rcases le_total 0 γ.im with hg | hg
  · exact fin (-s) (by ring) (mul_le_mul_of_nonneg_left (by linarith [neg_abs_le y]) hg)
  · exact fin s rfl (mul_le_mul_of_nonpos_left (by linarith [le_abs_self y]) hg)

/-- the strip and the disk -/
noncomputable def cs (h : ℝ) (z : ℂ) : ℂ := I * (exp (π * z / h) - I) / (exp (π * z / h) + I)
/-- The Möbius coordinate used to send the disk to a half-plane. -/
noncomputable def wd (u : ℂ) : ℂ := (1 - I * u) / (u - I)
/-- The logarithmic strip coordinate of height `h` obtained from `wd`. -/
noncomputable def ds (h : ℝ) (u : ℂ) : ℂ := h / π * log (wd u)

lemma wd_eq (u : ℂ) :
    wd u =
      (((2 * u.re / normSq (u - I) : ℝ)) : ℂ) + ((1 - ‖u‖ ^ 2) / normSq (u - I) : ℝ) * I :=
  by
  have h1 :
    (1 - I * u) * conj (u - I) = ((2 * u.re : ℝ) : ℂ) + ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.sq_norm, normSq_apply] <;> ring
  rw [wd, div_eq_mul_inv, inv_def, ← mul_assoc, h1]; push_cast; ring

lemma sub_I_ne {u : ℂ} (hu : ‖u‖ < 1) : u - I ≠ 0 := fun h => by
  rw [sub_eq_zero.1 h, norm_I] at hu; exact lt_irrefl _ hu

lemma wd_im {u : ℂ} (hu : ‖u‖ < 1) : 0 < (wd u).im :=
  by
  rw [wd_eq];
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_add,
    add_zero]
  exact div_pos (by nlinarith [norm_nonneg u]) (normSq_pos.2 (sub_I_ne hu))

lemma wd_re {u : ℂ} : (wd u).re = 2 * u.re / normSq (u - I) := by
  rw [wd_eq]; simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul,
      sub_self,
    add_zero]

lemma ds_im {h : ℝ} (u : ℂ) : (ds h u).im = h / π * arg (wd u) := by
  rw [ds, show ((h : ℂ) / π) = ((h / π : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, log_im]

lemma ds_mem {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : ds h u ∈ S h :=
  by
  have hp := Real.pi_pos
  have h1 := wd_im (mem_ball_zero_iff.1 hu)
  have h2 : 0 < arg (wd u) :=
    lt_of_le_of_ne (arg_nonneg_iff.2 h1.le) fun h => by
      have := (arg_eq_zero_iff.1 h.symm).2; linarith
  have h3 : arg (wd u) < π :=
    lt_of_le_of_ne (arg_le_pi _) fun h => by have := (arg_eq_pi_iff.1 h).2; linarith
  refine ⟨?_, ?_⟩ <;> rw [ds_im]
  · positivity
  · calc
      h / π * arg (wd u) < h / π * π := by gcongr
      _ = h := by field_simp

lemma ds_diff (h : ℝ) : DifferentiableOn ℂ (ds h) (ball 0 1) := fun u hu => by
  have h1 := sub_I_ne (mem_ball_zero_iff.1 hu)
  have h2 : wd u ∈ slitPlane := Or.inr (wd_im (mem_ball_zero_iff.1 hu)).ne'
  have h3 : DifferentiableAt ℂ wd u := by unfold wd; fun_prop (disch := assumption)
  exact ((h3.clog h2).const_mul _).differentiableWithinAt

lemma exp_im {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) :
    0 < (exp (π * z / h)).im ∧ (π * z / h).im ∈ Ioo 0 π :=
  by
  have hp := Real.pi_pos
  have e : (π * z / h : ℂ).im = π * z.im / h := by rw [div_ofReal_im, im_ofReal_mul]
  have h1 : (π * z / h : ℂ).im ∈ Ioo 0 π := by
    rw [e]; exact ⟨div_pos (mul_pos hp hz.1) hh, by rw [div_lt_iff₀ hh]; have := hz.2; gcongr⟩
  exact
    ⟨by rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo h1),
      h1⟩

lemma cs_mem {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : cs h z ∈ ball (0 : ℂ) 1 :=
  by
  have h1 := (exp_im hh hz).1
  have h0 := add_I_ne h1
  rw [mem_ball_zero_iff, cs, norm_div, norm_mul, norm_I, one_mul,
    div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply];
  simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]; nlinarith

lemma wd_cs {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : wd (cs h z) = exp (π * z / h) := by
  have h0 := add_I_ne (exp_im hh hz).1
  rw [wd, div_eq_iff (sub_I_ne (mem_ball_zero_iff.1 (cs_mem hh hz))), cs]
  generalize exp (π * z / h) = w at *
  field_simp
  linear_combination (I + w) * I_sq

lemma ds_cs {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : ds h (cs h z) = z := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 := (exp_im hh hz).2
  rw [ds, wd_cs hh hz, log_exp (by linarith [h1.1, Real.pi_pos]) h1.2.le]; field_simp

lemma cs_ds {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : cs h (ds h u) = u :=
  by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have h1 := wd_im (mem_ball_zero_iff.1 hu)
  have h2 := sub_I_ne (mem_ball_zero_iff.1 hu)
  have h3 : exp (π * ds h u / h) = wd u := by
    rw [ds, show (π * (h / π * log (wd u)) / h : ℂ) = log (wd u) by field_simp,
      exp_log fun h => by rw [h] at h1; simp at h1]
  have h0 := add_I_ne h1
  rw [cs, h3, div_eq_iff h0, wd]
  field_simp
  linear_combination (I - u) * I_sq

lemma cs_diff {h : ℝ} (hh : 0 < h) : DifferentiableOn ℂ (cs h) (S h) := fun z hz =>
  by
  have h0 := add_I_ne (exp_im hh hz).1
  unfold cs
  exact
    (by fun_prop (disch := assumption) :
        DifferentiableAt ℂ (fun z => I * (exp (π * z / h) - I) / (exp (π * z / h) + I))
          z).differentiableWithinAt

lemma cs_re {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ S (h / 2)) : 0 < (cs h z).re :=
  by
  have hz' : z ∈ S h := S_mono (by linarith) hz
  have hp := Real.pi_pos
  have h1 := ds_im (h := h) (cs h z)
  rw [ds_cs hh hz'] at h1
  have h2 : arg (wd (cs h z)) < π / 2 :=
    by
    have h3 := hz.2
    rw [h1] at h3
    have h4 : h / π * arg (wd (cs h z)) < h / π * (π / 2) := by
      rw [show h / π * (π / 2) = h / 2 by field_simp]; exact h3
    exact lt_of_mul_lt_mul_left h4 (by positivity)
  have h5 := wd_im (mem_ball_zero_iff.1 (cs_mem hh hz'))
  have h6 : 0 < (wd (cs h z)).re :=
    by
    rcases
      abs_arg_lt_pi_div_two_iff.1
        (show |arg (wd (cs h z))| < π / 2 by
          rw [abs_of_nonneg (arg_nonneg_iff.2 h5.le)]; exact h2) with
      h | h
    · exact h
    · rw [h] at h5; simp at h5
  rw [wd_re] at h6
  by_contra! hc
  exact
    absurd h6
      (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (normSq_nonneg _)))

/-- at the right half of the circle the height tends to zero -/
lemma ds_tendsto (h : ℝ) {ζ : ℂ} (h1 : ‖ζ‖ = 1) (h2 : 0 < ζ.re) :
    Tendsto (fun u => (ds h u).im) (𝓝 ζ) (𝓝 0) :=
  by
  have h0 : ζ - I ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at h2; simp at h2
  have h3 : 0 < (wd ζ).re := by rw [wd_re]; exact div_pos (by linarith) (normSq_pos.2 h0)
  have h4 : (wd ζ).im = 0 := by rw [wd_eq, h1]; simp
  have h5 : ContinuousAt wd ζ := by unfold wd; fun_prop (disch := assumption)
  have h6 : ContinuousAt (fun u => h / π * arg (wd u)) ζ :=
    continuousAt_const.mul (ContinuousAt.comp (g := arg) (continuousAt_arg (Or.inl h3)) h5)
  have h7 : h / π * arg (wd ζ) = 0 := by rw [arg_eq_zero_iff.2 ⟨h3.le, h4⟩, mul_zero]
  have h8 := h6.tendsto
  rw [h7] at h8
  exact h8.congr fun u => (ds_im u).symm

/--
A conformal isomorphism of strips that maps a point of the lower half into the lower half maps
points of arbitrarily small height to such points.
-/
lemma low_points {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {T T' : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (S h)) (hTm : MapsTo T (S h) (S h'))
    (hT' : DifferentiableOn ℂ T' (S h')) (hTm' : MapsTo T' (S h') (S h))
    (hl : ∀ z ∈ S h, T' (T z) = z) (hr : ∀ w ∈ S h', T (T' w) = w) {z : ℂ}
    (hz : z ∈ S (h / 2)) (hTz : T z ∈ S (h' / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' ∈ S h, z'.im < ε ∧ (T z').im < ε :=
  by
  have hz' : z ∈ S h := S_mono (by linarith) hz
  have hm1 : MapsTo (cs h) (S h) (ball 0 1) := fun z hz => cs_mem hh hz
  have hm1' : MapsTo (cs h') (S h') (ball 0 1) := fun z hz => cs_mem hh' hz
  have hm2 : MapsTo (ds h) (ball 0 1) (S h) := fun z hz => ds_mem hh hz
  have hm2' : MapsTo (ds h') (ball 0 1) (S h') := fun z hz => ds_mem hh' hz
  have hA : MLC.Ident.Aut (fun u => cs h' (T (ds h u))) (fun u => cs h (T' (ds h' u))) :=
    ⟨(cs_diff hh').comp (hT.comp (ds_diff h) hm2) (hTm.comp hm2), fun u hu =>
      hm1' (hTm (hm2 hu)), (cs_diff hh).comp (hT'.comp (ds_diff h') hm2') (hTm'.comp hm2'),
      fun u hu => hm1 (hTm' (hm2' hu)), fun u hu => by
      rw [ds_cs hh' (hTm (hm2 hu)), hl _ (hm2 hu), cs_ds hh hu], fun u hu => by
      rw [ds_cs hh (hTm' (hm2' hu)), hr _ (hm2' hu), cs_ds hh' hu]⟩
  obtain ⟨ω, hω, hF⟩ := hA.formula
  set a := cs h' (T (ds h 0)) with ha
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hm1' (hTm (hm2 (mem_ball_self one_pos))))
  have hD : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 + conj a * (ω * z) ≠ 0 := fun z hz h0 =>
    by
    have h1 : ‖conj a * (ω * z)‖ < 1 := by
      rw [norm_mul, norm_mul, hω, one_mul, RCLike.norm_conj];
      nlinarith [norm_nonneg a, norm_nonneg z]
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  have hF' :
    ∀ u ∈ ball (0 : ℂ) 1, cs h' (T (ds h u)) = (ω * u + a) / (1 + conj a * (ω * u)) :=
    fun u hu => by rw [eq_div_iff (hD u (mem_ball_zero_iff.1 hu).le)]; exact hF u hu
  have k1 := hm1 hz'
  obtain ⟨ζ, hζ, hζ0, hζ1⟩ :=
    disk_half (z := cs h z) hω ha1 (mem_ball_zero_iff.1 k1) (cs_re hh hz)
      (by rw [← hF' _ k1, ds_cs hh hz']; exact cs_re hh' hTz)
  have hn : ‖(ω * ζ + a) / (1 + conj a * (ω * ζ))‖ = 1 :=
    by
    have h1 : ‖ω * ζ‖ = 1 := by rw [norm_mul, hω, hζ, one_mul]
    have h2 : 1 + conj a * (ω * ζ) = (ω * ζ) * conj (ω * ζ + a) :=
      by
      have h3 : (ω * ζ) * conj (ω * ζ) = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1]; simp
      rw [map_add, mul_add, h3]; ring
    have h4 : ‖1 + conj a * (ω * ζ)‖ = ‖ω * ζ + a‖ := by
      rw [h2, norm_mul, h1, one_mul, RCLike.norm_conj]
    rw [norm_div, h4, div_self]; rw [← h4]; exact norm_ne_zero_iff.2 (hD ζ hζ.le)
  have hc : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) :=
    by
    have : ContinuousAt (fun r : ℝ => (r : ℂ) * ζ) 1 := by fun_prop
    have h1 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)); simpa using h1
  have l1 := (ds_tendsto h hζ hζ0).comp hc
  have hc2 :
    Tendsto (fun u : ℂ => (ω * u + a) / (1 + conj a * (ω * u))) (𝓝 ζ)
      (𝓝 ((ω * ζ + a) / (1 + conj a * (ω * ζ)))) :=
    by
    have h1 := hD ζ hζ.le
    exact
      (by fun_prop (disch := assumption) :
        ContinuousAt (fun u : ℂ => (ω * u + a) / (1 + conj a * (ω * u))) ζ)
  have l2 := (ds_tendsto h' hn hζ1).comp (hc2.comp hc)
  obtain ⟨r, ⟨h1, h2⟩, h3⟩ :=
    (((l1.eventually_lt_const hε).and (l2.eventually_lt_const hε)).and
        (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hrb : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, norm_real, Real.norm_of_nonneg h3.1.le];
    exact h3.2
  refine ⟨ds h (r * ζ), hm2 hrb, h1, ?_⟩
  have h4 : T (ds h (r * ζ)) = ds h' ((ω * (r * ζ) + a) / (1 + conj a * (ω * (r * ζ)))) :=
    by rw [← hF' _ hrb, ds_cs hh' (hTm (hm2 hrb))]
  rw [h4]; exact h2

namespace AC
variable {K K' Y : Set ℂ} {P P' : ℂ → ℂ} {h h' : ℝ}

/-- the comparison of two annular covers of the same domain -/
lemma compare (A : AC K Y P h) (B : AC K' Y P' h') {z w : ℂ} (hz : z ∈ S (h / 2))
    (hw : w ∈ S (h' / 2)) (he : P z = P' w) :
    ∃ T : ℂ → ℂ,
      ContinuousOn T (S h) ∧
        MapsTo T (S h) (S h') ∧
          (∀ x ∈ S h, P' (T x) = P x) ∧
            T z = w ∧ ∀ ε > 0, ∃ z' ∈ S h, z'.im < ε ∧ (T z').im < ε :=
  by
  have hz' : z ∈ S h := S_mono (by linarith [A.h_pos]) hz
  have hw' : w ∈ S h' := S_mono (by linarith [B.h_pos]) hw
  obtain ⟨T, t1, t2, t3, t4⟩ :=
    B.lift _ (convex_S h) P A.diff.continuousOn A.maps z hz' w hw' he.symm
  obtain ⟨T', s1, s2, s3, s4⟩ :=
    A.lift _ (convex_S h') P' B.diff.continuousOn B.maps w hw' z hz' he
  refine
    ⟨T, t1, t2, t3, t4, fun ε hε =>
      low_points A.h_pos B.h_pos (B.lift_diff (isOpen_S h) A.diff t1 t2 t3) t2
        (A.lift_diff (isOpen_S h') B.diff s1 s2 s3) s2 ?_ ?_ hz (by rw [t4]; exact hw) hε⟩
  · exact
      A.uniq (convex_S h).isPreconnected (s1.comp t1 t2) continuousOn_id (s2.comp t2)
        (fun x hx => by rw [s3 _ (t2 hx), t3 x hx]) hz' (by rw [t4, s4])
  · exact
      B.uniq (convex_S h').isPreconnected (t1.comp s1 s2) continuousOn_id (t2.comp s2)
        (fun x hx => by rw [t3 _ (s2 hx), s3 x hx]) hw' (by rw [s4, t4])

/--
**The lower half of the annular cover is embedded.** The paper uses that the core geodesic is
simple; here two overlapping lifts of the lower side would give a point near `K` with two
preimages of small height. -/
theorem inj_half (A : AC K Y P h) {z w : ℂ} (hz : z ∈ S (h / 2)) (hw : w ∈ S (h / 2))
    (he : P z = P w) : ∃ n : ℤ, w = z + n :=
  by
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := A.compare A hz hw he
  obtain ⟨ε, hε, h1⟩ := A.inj
  obtain ⟨z', h2, h3, h4⟩ := t5 ε hε
  obtain ⟨n, hn⟩ := h1 z' h2 (T z') (t2 h2) h3 h4 (t3 z' h2).symm
  refine ⟨n, ?_⟩
  rw [← t4]
  refine
    A.uniq (convex_S h).isPreconnected t1 (g := fun x => x + (n : ℂ)) (by fun_prop) t2
      (fun x hx => ?_) h2 hn z (S_mono (by linarith [A.h_pos]) hz)
  rw [t3 x hx, per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) hx];
  ring

/-- **The lower halves of the annular covers at disjoint ends are disjoint.** -/
theorem disj_half (A : AC K Y P h) (B : AC K' Y P' h') (hK : IsCompact K)
    (hK' : IsCompact K') (hd : Disjoint K K') {z w : ℂ} (hz : z ∈ S (h / 2))
    (hw : w ∈ S (h' / 2)) : P z ≠ P' w := fun he =>
  by
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := A.compare B hz hw he
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := SeparatedNhds.of_isCompact_isCompact hK hK' hd
  obtain ⟨ε, hε, h1⟩ := A.low O o1 o3
  obtain ⟨ε', hε', h2⟩ := B.low O' o2 o4
  obtain ⟨z', h3, h4, h5⟩ := t5 (min ε ε') (lt_min hε hε')
  refine disjoint_left.1 o5 (h1 z' h3 (h4.trans_le (min_le_left _ _))) ?_
  rw [← t3 z' h3]; exact h2 _ (t2 h3) (h5.trans_le (min_le_right _ _))

/-- the lower half as a collar of `K` -/
theorem collar (A : AC K Y P h) (hK : IsCompact K) (hKc : IsConnected K)
    (hd : Disjoint K Y) : Collar K P (h / 2) :=
  by
  have hs : S (h / 2) ⊆ S h := S_mono (by linarith [A.h_pos])
  have hopen : ∀ O ⊆ S h, IsOpen O → IsOpen (P '' O) := fun O hO ho =>
    isOpen_iff_mem_nhds.2
      (by
        rintro _ ⟨z, hz, rfl⟩
        rw [← (A.strict (hO hz)).map_nhds_eq (A.deriv_ne z (hO hz))];
        exact image_mem_map (ho.mem_nhds hz))
  refine
    ⟨hK, hKc, A.diff.continuousOn.mono hs, fun O hO ho => hopen O (hO.trans hs) ho,
      fun z hz => A.period z (hs hz), fun z hz w hw he => A.inj_half hz hw he, fun z hz h =>
      disjoint_left.1 hd h (A.maps (hs hz)), fun t ht htH =>
      isOpen_iff_mem_nhds.2 fun x hx => ?_, fun O hO hKO => ?_⟩
  · have hsub : S t ⊆ S h := S_mono (by linarith [A.h_pos])
    rcases hx with hx | hx
    · obtain ⟨O, o1, o2, o3⟩ := A.onto t ht
      filter_upwards [o1.mem_nhds (o2 hx)] with u hu
      by_cases h : u ∈ K
      · exact Or.inl h
      · obtain ⟨z, h1, h2, h3⟩ := o3 u hu h
        exact Or.inr ⟨z, ⟨h1.1, h2⟩, h3⟩
    · exact mem_of_superset ((hopen _ hsub (isOpen_S t)).mem_nhds hx) subset_union_right
  · obtain ⟨ε, h1, h2⟩ := A.low O hO hKO
    exact ⟨ε, h1, fun z hz h => h2 z (hs hz) h⟩

end AC
end MLC.CoverFacts
