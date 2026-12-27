/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoreAC
public import LeanPool.MandelbrotLocalConnectivity.Canonical
public import LeanPool.MandelbrotLocalConnectivity.GaussE

/-!
# The convex core, part D: the integral and `CanonProof.CoreArea`

See Section 3 of the upstream `notes-review/CoreArea-proof.md`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.CoreA
open MLC.CoverFacts MLC.CanonProof
open MLC.Funnel hiding ex ex_inj ex_surj W
open MLC.Gauss (W W_congr W_comp W_real W_re W_sub W_const)

/-! ## 1. The integrand in the coordinate of an annular cover -/

lemma W_im (z : ℂ) : W (fun x => x.im) z = -I := by
  have h1 : HasFDerivAt (fun x : ℂ => x.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  rw [W, h1.fderiv]; simp

lemma diff_im (z : ℂ) : DifferentiableAt ℝ (fun x : ℂ => x.im) z := Complex.imCLM.differentiableAt

/-- the geodesic curvature term of the horizontal lines -/
noncomputable def ct (h y : ℝ) : ℝ := π / h * (Real.cos (π * y / h) / Real.sin (π * y / h))

lemma sin_pos' {h y : ℝ} (hy : 0 < y) (hyh : y < h) : 0 < Real.sin (π * y / h) := by
  have hh := hy.trans hyh
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hh]; nlinarith [Real.pi_pos]

section
variable {ι : Type*} {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ} {η : ℝ}

/-- `V = u_x - i u_y` for `u = log λ` -/
noncomputable def Vf (Y : Set ℂ) : ℂ → ℂ := W fun y => Real.log (Cusp.lam Y y)

lemma V_comp (H : Sys Y F P h) (hY : IsOpen Y) (hYc : IsPreconnected Y) (e : ι) {l : ℂ → ℂ}
    (hl : DifferentiableOn ℂ l (S (h e))) (hle : ∀ z ∈ S (h e), exp (l z) = deriv (P e) z)
    {z : ℂ} (hz : z ∈ S (h e)) :
    Vf Y (P e z) * deriv (P e) z = I * ct (h e) z.im - deriv l z :=
  by
  have A := H.af e
  have hh := A.h_pos
  have Sn : S (h e) ∈ 𝓝 z := (isOpen_S _).mem_nhds hz
  have hs := sin_pos' hz.1 hz.2
  have h1 :=
    W_comp (A.diff.differentiableAt Sn).hasDerivAt
      (Gauss.lam_curv A.univ hY hYc (A.maps hz)).2.2.1
  rw [Vf, ← h1]
  have h2 :
    (fun x => Real.log (Cusp.lam Y (P e x))) =ᶠ[𝓝 z] fun x =>
      (Real.log (π / h e) - Real.log (Real.sin (π * x.im / h e))) - (l x).re :=
    by
    filter_upwards [Sn] with x hx
    have k1 := A.lam hY hx
    have k2 : ‖deriv (P e) x‖ = Real.exp (l x).re := by rw [← hle x hx, norm_exp]
    have k3 := (Gauss.lam_curv A.univ hY hYc (A.maps hx)).1
    have k4 := sin_pos' hx.1 hx.2
    rw [k2, th] at k1
    have k5 := congrArg Real.log k1
    rw [Real.log_mul k3.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by positivity) k4.ne'] at k5
    linarith
  have hk :
    HasDerivAt (fun y : ℝ => Real.log (π / h e) - Real.log (Real.sin (π * y / h e)))
      (-(ct (h e) z.im)) z.im :=
    by
    have k1 : HasDerivAt (fun y : ℝ => π * y / h e) (π / h e) z.im := by
      simpa using ((hasDerivAt_id' z.im).const_mul π).div_const (h e)
    have k2 := (k1.sin.log hs.ne').const_sub (Real.log (π / h e))
    refine k2.congr_deriv ?_
    rw [ct]; ring
  have hl' := (hl.differentiableAt Sn).hasDerivAt
  have d1 :
    DifferentiableAt ℝ
      (fun x : ℂ => Real.log (π / h e) - Real.log (Real.sin (π * x.im / h e))) z :=
    hk.differentiableAt.comp z (diff_im z)
  have d2 : DifferentiableAt ℝ (fun x : ℂ => (l x).re) z :=
    Complex.reCLM.differentiableAt.comp z (hl'.differentiableAt.restrictScalars ℝ)
  rw [W_congr h2, W_sub d1 d2, W_re hl', W_real (diff_im z) hk, W_im]
  push_cast; ring

lemma WPh_comp (H : Sys Y F P h) (e : ι) {z : ℂ} (hz : z ∈ S (h e / 2)) :
    W (Ph Y P h η) (P e z) * deriv (P e) z = -(I * deriv (cut (h e) η) z.im) :=
  by
  have hz' := half_sub (H.pos e) hz
  have h1 :=
    W_comp ((H.af e).diff.differentiableAt ((isOpen_S _).mem_nhds hz')).hasDerivAt
      ((cd_half (η := η) H hz).differentiableAt one_ne_zero)
  rw [← h1, W_congr (Ph_comp H hz), W_real (diff_im z) (cut_hd _ _ _), W_im]; ring

/-- the integrand in the coordinate -/
noncomputable def Gf (h η : ℝ) (l : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((deriv (cut h η) z.im * ct h z.im : ℝ) : ℂ) - I * deriv (cut h η) z.im * deriv l z

lemma integrand (H : Sys Y F P h) (hY : IsOpen Y) (hYc : IsPreconnected Y) (e : ι)
    {l : ℂ → ℂ} (hl : DifferentiableOn ℂ l (S (h e)))
    (hle : ∀ z ∈ S (h e), exp (l z) = deriv (P e) z) {z : ℂ} (hz : z ∈ S (h e / 2)) :
    ‖deriv (P e) z‖ ^ 2 • (conj (W (Ph Y P h η) (P e z)) * Vf Y (P e z)) = Gf (h e) η l z :=
  by
  have h1 := V_comp H hY hYc e hl hle (half_sub (H.pos e) hz)
  have h2 := congrArg conj (WPh_comp (η := η) H e hz)
  rw [map_mul, map_neg, map_mul, conj_I, conj_ofReal] at h2
  rw [Complex.real_smul, Gf]; push_cast
  rw [← Complex.conj_mul']
  calc
    conj (deriv (P e) z) * deriv (P e) z * (conj (W (Ph Y P h η) (P e z)) * Vf Y (P e z)) =
        (conj (W (Ph Y P h η) (P e z)) * conj (deriv (P e) z)) *
          (Vf Y (P e z) * deriv (P e) z) :=
      by ring
    _ = _ := by rw [h1, h2]; linear_combination (deriv (cut (h e) η) z.im * ct (h e) z.im : ℂ)
        * I_sq
end

/-! ## 2. The integral over a box -/

section
variable {h η : ℝ}

/-- a fundamental domain for the part of the annulus where the cutoff varies -/
noncomputable def Bx (h η : ℝ) : Set ℂ :=
  {z | z.re ∈ Ico (0 : ℝ) 1 ∧ z.im ∈ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h)}

lemma Bx_sub (hh : 0 < h) (hη : 0 < η) (hη' : η < 1 / 4) : Bx h η ⊆ S (h / 2) := fun z hz =>
  ⟨(mul_pos (by linarith) hh).trans_le hz.2.1, hz.2.2.trans_lt (by nlinarith)⟩

lemma Bx_meas (h η : ℝ) : MeasurableSet (Bx h η) :=
  (measurable_re measurableSet_Ico).inter (measurable_im measurableSet_Icc)

lemma box_fubini {a b : ℝ} {G : ℂ → ℂ} (hG : ContinuousOn G {z | z.im ∈ Icc a b}) :
    ∫ z in {z : ℂ | z.re ∈ Ico (0 : ℝ) 1 ∧ z.im ∈ Icc a b}, G z =
      ∫ y in Icc a b, ∫ x in Ico (0 : ℝ) 1, G (x + y * I) :=
  by
  have h1 :=
    Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun q : ℝ × ℝ => G (q.1 + q.2 * I)) (Ico (0 : ℝ) 1 ×ˢ Icc a b)
  have h2 :
    (Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Icc a b)) =
      {z : ℂ | z.re ∈ Ico (0 : ℝ) 1 ∧ z.im ∈ Icc a b} :=
    by ext z; simp [Complex.measurableEquivRealProd_apply]
  have h3 :
    ∀ z : ℂ,
      G
          ((Complex.measurableEquivRealProd z).1 +
            (Complex.measurableEquivRealProd z).2 * I) =
        G z :=
    fun z => by simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [h2] at h1
  simp only [h3] at h1
  have hi :
    IntegrableOn (fun q : ℝ × ℝ => G (q.1 + q.2 * I)) (Icc (0 : ℝ) 1 ×ˢ Icc a b)
      (volume.prod volume) :=
    by
    refine
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (hG.comp (by fun_prop) fun q hq => ?_)
    simpa using hq.2
  have hi' :
    IntegrableOn (fun q : ℝ × ℝ => G (q.2 + q.1 * I)) (Icc a b ×ˢ Ico (0 : ℝ) 1)
      (volume.prod volume) :=
    (hi.mono_set (prod_mono_left Ico_subset_Icc_self)).swap
  rw [h1, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    show (fun z : ℝ × ℝ => G (z.swap.1 + z.swap.2 * I)) = fun q : ℝ × ℝ => G (q.2 + q.1 * I)
      from rfl,
    setIntegral_prod _ hi']

lemma ct_cont (hh : 0 < h) (hη : 0 < η) (hη' : η < 1 / 4) :
    ContinuousOn (ct h) (Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h)) :=
  by
  unfold ct
  refine
    continuousOn_const.mul
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy =>
        (sin_pos' ((mul_pos (by linarith) hh).trans_le hy.1)
            (hy.2.trans_lt (by nlinarith))).ne')

/-- the remaining curvature term -/
noncomputable def Ce (h η : ℝ) : ℝ :=
  ∫ y in Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h), deriv (cut h η) y * ct h y

lemma dcut_int (hh : 0 < h) (hη : 0 < η) :
    ∫ y in Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h), deriv (cut h η) y = 1 :=
  by
  have hab : (1 / 2 - 2 * η) * h ≤ (1 / 2 - η) * h := by nlinarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => cut_hd h η y)
      ((dcut_cont h η).intervalIntegrable _ _),
    cut_one hh hη le_rfl, cut_zero hh hη le_rfl, sub_zero]

lemma box_val (hh : 0 < h) (hη : 0 < η) (hη' : η < 1 / 4) {l : ℂ → ℂ} {N : ℝ}
    (hl : DifferentiableOn ℂ l (S h)) (hN : ∀ z ∈ S h, l (z + 1) = l z + 2 * π * I * N) :
    ∫ z in Bx h η, Gf h η l z = ((-Ce h η + 2 * π * N : ℝ) : ℂ) :=
  by
  have hyS : ∀ {y : ℝ}, y ∈ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h) → 0 < y ∧ y < h :=
    fun hy => ⟨(mul_pos (by linarith) hh).trans_le hy.1, hy.2.trans_lt (by nlinarith)⟩
  have hdl : ContinuousOn (deriv l) (S h) := (hl.deriv (isOpen_S h)).continuousOn
  have hdc := dcut_cont h η
  have hcc := ct_cont hh hη hη'
  have hG :
    ContinuousOn (Gf h η l) {z | z.im ∈ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h)} :=
    by
    unfold Gf
    refine
      ContinuousOn.sub
        (ContinuousOn.neg
          (continuous_ofReal.comp_continuousOn
            ((hdc.comp continuous_im).continuousOn.mul
              (hcc.comp continuous_im.continuousOn fun z hz => hz))))
        ?_
    exact
      ((continuous_const.mul
              (continuous_ofReal.comp (hdc.comp continuous_im))).continuousOn).mul
        (hdl.mono fun z hz => hyS hz)
  rw [Bx, box_fubini hG]
  have h1 :
    ∀ y ∈ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h),
      ∫ x in Ico (0 : ℝ) 1, Gf h η l (x + y * I) =
        ((-(deriv (cut h η) y * ct h y) + 2 * π * N * deriv (cut h η) y : ℝ) : ℂ) :=
    fun y hy => by
    obtain ⟨y0, y1⟩ := hyS hy
    have hc : Continuous fun x : ℝ => deriv l (x + y * I) :=
      hdl.comp_continuous (by fun_prop) fun x => line_mem y0 y1 x
    have k1 : ∫ x in (0 : ℝ)..1, deriv l (x + y * I) = 2 * π * I * N :=
      by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => l (x + y * I))
          (fun x _ => ?_) (hc.intervalIntegrable _ _)]
      · have := hN _ (line_mem y0 y1 0)
        have e : ((1 : ℝ) : ℂ) + y * I = ((0 : ℝ) : ℂ) + y * I + 1 := by push_cast; ring
        rw [e, this]; ring
      · have :=
          (hl.differentiableAt
                ((isOpen_S h).mem_nhds (line_mem y0 y1 x))).hasDerivAt.comp_add_const
            (x : ℂ) (y * I)
        exact this.comp_ofReal
    have k2 :
      ∀ x : ℝ,
        Gf h η l (x + y * I) =
          -((deriv (cut h η) y * ct h y : ℝ) : ℂ) -
            I * deriv (cut h η) y * deriv l (x + y * I) :=
      fun x => by
      have : (x + y * I : ℂ).im = y := by simp
      rw [Gf, this]
    simp only [k2]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        ((hc.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, k1]
    push_cast
    rw [sub_zero, one_smul]
    linear_combination (-(2 * π * N * deriv (cut h η) y) : ℂ) * I_sq
  rw [setIntegral_congr_fun measurableSet_Icc h1, integral_complex_ofReal]
  congr 1
  rw [integral_add, integral_neg, integral_const_mul, dcut_int hh hη, mul_one, Ce]
  · exact ((hdc.continuousOn.mul hcc).integrableOn_compact isCompact_Icc).neg
  · exact ((hdc.continuousOn).integrableOn_compact isCompact_Icc).const_mul _

lemma Ce_le (hh : 0 < h) (hη : 0 < η) (hη' : η < 1 / 4) :
    Ce h η ≤ π / h * Real.tan (2 * π * η) :=
  by
  have hdc := dcut_cont h η
  have hcc := ct_cont hh hη hη'
  have hpi := Real.pi_pos
  have c0 : 0 < Real.cos (2 * π * η) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h1 :
    ∀ y ∈ Icc ((1 / 2 - 2 * η) * h) ((1 / 2 - η) * h),
      deriv (cut h η) y * ct h y ≤ deriv (cut h η) y * (π / h * Real.tan (2 * π * η)) :=
    fun y hy => by
    refine mul_le_mul_of_nonneg_left ?_ (dcut_nonneg hh hη y)
    rw [ct]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : π / 2 - 2 * π * η ≤ π * y / h := by rw [le_div_iff₀ hh]; nlinarith [hy.1]
    have a2 : π * y / h ≤ π / 2 := by rw [div_le_iff₀ hh]; nlinarith [hy.2, mul_pos hη hh]
    have b1 : Real.cos (π * y / h) ≤ Real.sin (2 * π * η) := by
      rw [← Real.cos_pi_div_two_sub];
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith) a1
    have b2 : Real.cos (2 * π * η) ≤ Real.sin (π * y / h) := by
      rw [← Real.sin_pi_div_two_sub];
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) a2 a1
    have b3 : 0 ≤ Real.sin (2 * π * η) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).le
    rw [Real.tan_eq_sin_div_cos]
    exact div_le_div₀ b3 b1 c0 b2
  have h2 :=
    setIntegral_mono_on (μ := volume)
      ((hdc.continuousOn.mul hcc).integrableOn_compact isCompact_Icc)
      (((hdc.mul continuous_const).continuousOn).integrableOn_compact isCompact_Icc)
      measurableSet_Icc h1
  simp only [Pi.mul_apply] at h2
  rw [integral_mul_const, dcut_int hh hη, one_mul] at h2
  exact h2
end

/-! ## 3. The area -/

section
variable {ι : Type*} [Fintype ι] {Y : Set ℂ} {F : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
  {η : ℝ} {N : ι → ℝ}

lemma cutoff_int [Nonempty ι] (H : Sys Y F P h) (hY : IsOpen Y) (hYc : IsPreconnected Y)
    (hF : ∀ e, ∀ w ∈ Y, Disjoint (F e) (𝓝 w)) (hN : ∀ e, Turn (P e) (h e) (N e))
    (hη : 0 < η) (hη' : η < 1 / 4) (hC : IsCompact (Cp Y P h η)) :
    ∫ z, Ph Y P h η z * Cusp.lam Y z ^ 2 = ∑ e, (Ce (h e) η - 2 * π * N e) :=
  by
  obtain ⟨e₀⟩ := ‹Nonempty ι›
  have L := fun {z : ℂ} (hz : z ∈ Y) => Gauss.lam_curv (H.af e₀).univ hY hYc hz
  have hcd := Ph_cd H hY hF hη hC.isClosed
  have hsC := Ph_supp H hη hC.isClosed
  have hs : tsupport (Ph Y P h η) ⊆ Y := hsC.trans sdiff_subset
  have hcs : HasCompactSupport (Ph Y P h η) :=
    hC.of_isClosed_subset (isClosed_tsupport _) hsC
  have hVc : ContinuousOn (Vf Y) Y := fun z hz => (L hz).2.1.continuousAt.continuousWithinAt
  have h1 := Gauss.by_parts hY hcd hcs hs (F := Vf Y) fun z hz => (L hz).2.1
  have h2 :
    ∀ z,
      (Ph Y P h η z : ℂ) * (fderiv ℝ (Vf Y) z 1 + I * fderiv ℝ (Vf Y) z I) =
        ((Ph Y P h η z * Cusp.lam Y z ^ 2 : ℝ) : ℂ) :=
    fun z => by
    by_cases hz : z ∈ Y
    · rw [Vf, (L hz).2.2.2]; push_cast; ring
    · rw [Ph_out H hz]; simp
  simp only [h2] at h1
  rw [integral_complex_ofReal] at h1
  set g : ℂ → ℂ := fun z => conj (W (Ph Y P h η) z) * Vf Y z with hg
  have W0 : ∀ {x : ℂ} {c : ℝ}, Ph Y P h η =ᶠ[𝓝 x] (fun _ => c) → W (Ph Y P h η) x = 0 :=
    fun {x c} hx => by rw [W_congr hx, W_const]
  have hgi : Integrable g :=
    by
    have a : tsupport (fun z => conj (W (Ph Y P h η) z)) ⊆ tsupport (Ph Y P h η) :=
      by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
      by_contra h3
      exact
        hx
          (by beta_reduce; rw [W0 (c := 0) (notMem_tsupport_iff_eventuallyEq.1 h3), map_zero])
    exact
      Gauss.int_mul hY (continuous_conj.comp (Gauss.cont_W hcd)) hVc
        (hcs.of_isClosed_subset (isClosed_tsupport _) a) (a.trans hs)
  have hB := fun e => Bx_sub (H.pos e) hη hη'
  have hinj : ∀ e, InjOn (P e) (Bx (h e) η) := fun e z hz w hw he =>
    by
    obtain ⟨-, n, hn⟩ := embed H (hB e hz) (hB e hw) he
    have k := congrArg Complex.re hn
    simp only [add_re, intCast_re] at k
    have k1 : (n : ℝ) < 1 := by linarith [hz.1.1, hw.1.2]
    have k2 : (-1 : ℝ) < n := by linarith [hz.1.2, hw.1.1]
    have k3 : n < 1 := by exact_mod_cast k1
    have k4 : -1 < n := by exact_mod_cast k2
    obtain rfl : n = 0 := by omega
    rw [hn]; simp
  have hM := fun e =>
    (H.af e).meas_image (Bx_meas (h e) η) ((hB e).trans (half_sub (H.pos e))) (hinj e)
  have hdis : Pairwise (Disjoint on fun e => P e '' Bx (h e) η) := fun e f hef =>
    disjoint_left.2
      (by
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
        exact hef (embed H (hB e hz) (hB f hw) he.symm).1)
  have h3 : ∫ z, g z = ∑ e, ∫ z in P e '' Bx (h e) η, g z :=
    by
    rw [← integral_iUnion_fintype hM hdis fun e => hgi.integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : W (Ph Y P h η) x = 0 := by
      by_cases hxY : x ∈ Y
      · by_cases h4 : ∃ e, ∃ z ∈ S (h e / 2), P e z = x
        · obtain ⟨e, z, hz, rfl⟩ := h4
          have h5 := WPh_comp (η := η) H e hz
          have hz' := half_sub (H.pos e) hz
          rw [dcut_zero (H.pos e) hη, ofReal_zero, mul_zero, neg_zero] at h5
          · exact (mul_eq_zero.1 h5).resolve_right ((H.af e).deriv_ne z hz')
          · intro h6
            refine
              hx
                (mem_iUnion.2
                  ⟨e, z + (-⌊z.re⌋ : ℤ), ⟨?_, by simpa using h6⟩, (H.af e).per hz' _⟩)
            have a := Int.floor_le z.re
            have b := Int.lt_floor_add_one z.re
            constructor <;> simp <;> linarith
        · push Not at h4
          exact W0 (Ph_near H hY hF hη hxY fun e z hz _ => h4 e z hz)
      · exact W0 (c := 0) (notMem_tsupport_iff_eventuallyEq.1 fun h => hxY (hs h))
    rw [hg]; beta_reduce; rw [this, map_zero, zero_mul]
  have h4 : ∀ e, ∫ z in P e '' Bx (h e) η, g z = ((-Ce (h e) η + 2 * π * N e : ℝ) : ℂ) :=
    fun e => by
    obtain ⟨l, l1, l2, l3⟩ := hN e
    have hd :
      ∀ z ∈ Bx (h e) η,
        HasFDerivWithinAt (P e)
          ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (P e) z)).restrictScalars ℝ)
          (Bx (h e) η) z :=
      fun z hz =>
      (((H.af e).diff.differentiableAt
              ((isOpen_S (h e)).mem_nhds
                (half_sub (H.pos e) (hB e hz)))).hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (Bx_meas (h e) η) hd (hinj e),
      ← box_val (H.pos e) hη hη' l1 l3]
    refine setIntegral_congr_fun (Bx_meas (h e) η) fun z hz => ?_
    rw [det_smulRight, hg]; exact integrand H hY hYc e l1 l2 (hB e hz)
  rw [h3, Finset.sum_congr rfl fun e _ => h4 e, ← ofReal_sum, ← ofReal_neg] at h1
  rw [ofReal_injective h1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem core_le [Nonempty ι] (H : Sys Y F P h) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hF : ∀ e,
    ∀ w ∈ Y, Disjoint (F e) (𝓝 w)) (hN : ∀ e, Turn (P e) (h e) (N e)) (hη : 0 < η) (hη' : η < 1 / 4)
    (hC : IsCompact (Cp Y P h η)) : ∫⁻ z in core Y P h, ENNReal.ofReal (Cusp.lam Y z ^ 2)
        ≤ ENNReal.ofReal (∑ e, (π / h e * Real.tan (2 * π * η) - 2 * π * N e)) := by
  obtain ⟨e₀⟩ := ‹Nonempty ι›
  have L := fun {z : ℂ} (hz : z ∈ Y) => Gauss.lam_curv (H.af e₀).univ hY hYc hz
  have hcd := Ph_cd H hY hF hη hC.isClosed
  have hsC := Ph_supp H hη hC.isClosed
  have hs : tsupport (Ph Y P h η) ⊆ Y := hsC.trans sdiff_subset
  have hcs : HasCompactSupport (Ph Y P h η) := hC.of_isClosed_subset (isClosed_tsupport _) hsC
  have hlc : ContinuousOn (fun z => Cusp.lam Y z ^ 2) Y := fun z hz => by
    have h2 : (fun y => Real.exp (Real.log (Cusp.lam Y y)) ^ 2) =ᶠ[𝓝 z] fun z => Cusp.lam Y z ^ 2
        := by
      filter_upwards [hY.mem_nhds hz] with y hy
      rw [Real.exp_log (L hy).1]
    exact (((L hz).2.2.1.continuousAt.rexp.pow 2).congr h2).continuousWithinAt
  have hc : Continuous fun z => Ph Y P h η z * Cusp.lam Y z ^ 2 := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (Ph Y P h η)
    · exact hcd.continuous.continuousAt.mul (hlc.continuousAt (hY.mem_nhds (hs hz)))
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hcore : MeasurableSet (core Y P h) := hY.measurableSet.diff (isOpen_iUnion fun e =>
      image_open (H.af e) (isOpen_S _) (half_sub (H.pos e))).measurableSet
  calc ∫⁻ z in core Y P h, ENNReal.ofReal (Cusp.lam Y z ^ 2) = ∫⁻ z in core Y P h,
      ENNReal.ofReal (Ph Y P h η z * Cusp.lam Y z ^ 2) :=
        setLIntegral_congr_fun hcore fun z hz => by rw [Ph_core hz, one_mul]
    _ ≤ ∫⁻ z, ENNReal.ofReal (Ph Y P h η z * Cusp.lam Y z ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ z, Ph Y P h η z * Cusp.lam Y z ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hcs.mul_right)
            (Eventually.of_forall fun z => mul_nonneg (Ph_mem Y P h η z).1 (sq_nonneg _))).symm
    _ ≤ _ := by
        rw [cutoff_int H hY hYc hF hN hη hη' hC]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun e _ => sub_le_sub_right (Ce_le
            (H.pos e) hη hη') _)
end

/-- **Gauss-Bonnet for the convex core of a disk with `p` holes** (`≤`) -/
theorem coreArea (hR : Annul.ExtRiemann) : CanonProof.CoreArea :=
  by
  intro U p _ K h P h₀ P₀ H hA hO
  have hY := H.isOpen
  have hYc := H.preconn hR
  have Sy := sys H hR hA hO
  set N : Option (ZMod p) → ℝ := fun e => e.elim 1 fun _ => -1 with hN
  have hT : ∀ e, Turn (allP P P₀ e) (allh h h₀ e) (N e) :=
    by
    rintro (_ | i)
    · have := turn_outer H hR hO
      rwa [← ofReal_one] at this
    · have := turn_hole H hR (hA i)
      rwa [← ofReal_one, ← ofReal_neg] at this
  have hset :
    (U \ ⋃ i, K i) \ ((⋃ i, P i '' S (h i / 2)) ∪ P₀ '' S (h₀ / 2)) =
      core (U \ ⋃ i, K i) (allP P P₀) (allh h h₀) :=
    by rw [core, iUnion_option, union_comm]; rfl
  rw [hset]
  have hlim :
    Tendsto
      (fun η : ℝ =>
        ENNReal.ofReal (∑ e, (π / allh h h₀ e * Real.tan (2 * π * η) - 2 * π * N e)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * π * (p - 1)))) :=
    by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : 2 * π * ((p : ℝ) - 1) = ∑ e, (π / allh h h₀ e * 0 - 2 * π * N e) :=
      by
      rw [Fintype.sum_option]
      simp only [hN, Option.elim, mul_zero, zero_sub, mul_one, mul_neg, neg_neg,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [h1]
    refine tendsto_finsetSum _ fun e _ => (Tendsto.const_mul _ ?_).sub_const _
    have h2 : ContinuousAt (fun η : ℝ => Real.tan (2 * π * η)) 0 :=
      by
      have h3 : ContinuousAt Real.tan (2 * π * 0) := Real.continuousAt_tan.2 (by simp)
      exact h3.comp (f := fun η : ℝ => 2 * π * η) (by fun_prop)
    have h4 := h2.tendsto
    rw [mul_zero, Real.tan_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη
  exact core_le Sy hY hYc (ends_disj H) hT hη.1 hη.2 (compl_compact H hR hA hO hη.1 hη.2)

end MLC.CoreA
