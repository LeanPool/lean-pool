/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import LeanPool.MandelbrotLocalConnectivity.Multiplier
public import LeanPool.MandelbrotLocalConnectivity.Cylinder
public import LeanPool.MandelbrotLocalConnectivity.Loop

/-! # Proposition 3.7 of [Jas26b]: the linearizing map `E`

Constructs the map `E` that `MLC.Cyl.multiplier_bound` takes as a hypothesis, and concludes the
Proposition.

1. `koenigs`, `koenigs_inverse`: Koenigs' theorem.
2. `boundary_coordinate`: the linearizing coordinate of the circle map at a repelling fixed point
on the circle,
   which takes the outside of the circle to the upper half-plane.
3. `tendstoLocallyUniformlyOn_const` (the normality argument, proved) and `CycleData.tendsto_orb`.
4. `periodic_curve_meets_translate` (planar topology) and `CycleData.dvd_of_fix`, which is Lemma
3.5(b).
5. `CycleData.exists_E`, `E_props`, `E_inj`, `exists_E_log`: the map `E` and its logarithm.
6. `nu_eq_of_ccw` (the integer `a`), `CycleData.prop_3_7`, `prop_3_7_of_annulus`.

All hypotheses are in the structure `CycleData`, except the counterclockwise order of the rays,
`CcwOrder`, which
is stated in the logarithm of the linearizing coordinate. -/

@[expose] public section

open Set Filter Topology Complex Metric
open scoped Real
namespace MLC.Lin

/-! ## 1. Koenigs' theorem -/

/-- Analytic local inverse, in the form used below. -/
lemma exists_local_inverse {f : ℂ → ℂ} {a b d : ℂ} (hf : AnalyticAt ℂ f a) (hb : f a = b)
    (hd : HasDerivAt f d a) (hd0 : d ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ g b = a ∧ HasDerivAt g d⁻¹ b ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ ∀ᶠ y in 𝓝 b, f (g y) = y := by
  subst hb
  have h0 : deriv f a ≠ 0 := by rwa [hd.deriv]
  have hs := hf.hasStrictDerivAt
  have hl := (hs.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have hr := (hs.hasStrictFDerivAt_equiv h0).eventually_right_inverse
  have h3 := (hs.to_localInverse h0).hasDerivAt
  have h4 : (deriv f a)⁻¹ = d⁻¹ := by rw [hd.deriv]
  exact ⟨_, hf.analyticAt_localInverse h0, hl.self_of_nhds, h4 ▸ h3, hl, hr⟩

/-- A map with contracting derivative at the fixed point `0` contracts small disks. -/
lemma exists_contraction {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) {μ : ℂ}
    (hμ : HasDerivAt h μ 0) {c : ℝ} (hc : ‖μ‖ < c) (hc1 : c < 1) :
    ∃ r > 0, ∃ C ≥ 0, DifferentiableOn ℂ h (ball 0 r) ∧
      ∀ w ∈ ball (0 : ℂ) r, ‖h w - μ * w‖ ≤ C * ‖w‖ ^ 2 ∧ ∀ n : ℕ, ‖h^[n] w‖ ≤ c ^ n * ‖w‖ := by
  have hg := hh.dslope 0
  have hk := hg.dslope 0
  set g := dslope h 0
  set k := dslope g 0
  have hg0 : g 0 = μ := by simp [g, dslope_same, hμ.deriv]
  have e1 : ∀ w, h w = w * g w := fun w => by
    have := sub_smul_dslope h 0 w; simp [h0] at this; exact this.symm
  have e2 : ∀ w, h w - μ * w = w ^ 2 * k w := fun w => by
    have := sub_smul_dslope g 0 w
    rw [hg0, sub_zero, smul_eq_mul] at this
    rw [e1, sq, mul_assoc]; change _ = w * (w * dslope g 0 w); rw [this]; ring
  have a1 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ < c :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hg0])
  have a2 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖k w‖ < ‖k 0‖ + 1 :=
    hk.continuousAt.norm.eventually_lt continuousAt_const (by linarith)
  have a3 : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ h w :=
    hh.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a1.and (a2.and a3))
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc.le
  refine ⟨r, hr, ‖k 0‖ + 1, by positivity, fun w hw => (hb w hw).2.2.differentiableWithinAt,
    fun w hw => ⟨?_, fun n => ?_⟩⟩
  · rw [e2, norm_mul, norm_pow, mul_comm]
    gcongr; exact (hb w hw).2.1.le
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hmem : h^[n] w ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff] at hw ⊢
        refine (ih.trans ?_).trans_lt hw
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1.le)
      rw [e1, norm_mul, pow_succ]
      calc _ ≤ (c ^ n * ‖w‖) * c := by gcongr; exact (hb _ hmem).1.le
        _ = _ := by ring

/-- **Koenigs' theorem**, attracting case, with the limit formula. -/
theorem koenigs_attracting {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) {μ : ℂ}
    (hμ : HasDerivAt h μ 0) (hμ0 : μ ≠ 0) (hμ1 : ‖μ‖ < 1) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ HasDerivAt ψ 1 0 ∧
      (∀ᶠ w in 𝓝 0, ψ (h w) = μ * ψ w) ∧
      ∀ᶠ w in 𝓝 0, Tendsto (fun n : ℕ => (μ⁻¹) ^ n * h^[n] w) atTop (𝓝 (ψ w)) := by
  have hμp : 0 < ‖μ‖ := norm_pos_iff.2 hμ0
  -- `‖μ‖ < c < 1` with `c² < ‖μ‖`
  obtain ⟨c, hc, hcs⟩ : ∃ c, ‖μ‖ < c ∧ c < √‖μ‖ := exists_between (by
    rw [Real.lt_sqrt (norm_nonneg _)]; nlinarith)
  have hc0 : 0 < c := hμp.trans hc
  have hc2 : c ^ 2 < ‖μ‖ := (Real.lt_sqrt hc0.le).1 hcs
  have hc1 : c < 1 := by nlinarith
  obtain ⟨r, hr, C, hC, hdiff, hb⟩ := exists_contraction hh h0 hμ hc hc1
  have hit : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) r, h^[n] w ∈ ball (0 : ℂ) r := fun n w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    refine (((hb w (by simpa using hw)).2 n).trans ?_).trans_lt hw
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0.le hc1.le)
  let t : ℕ → ℂ → ℂ := fun n w => (μ⁻¹) ^ (n + 1) * h^[n + 1] w - (μ⁻¹) ^ n * h^[n] w
  let q := c ^ 2 / ‖μ‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hμp).2 hc2
  have ht : ∀ n, ∀ w ∈ ball (0 : ℂ) r, ‖t n w‖ ≤ (‖μ‖⁻¹ * C * ‖w‖ ^ 2) * q ^ n := by
    intro n w hw
    have e : t n w = (μ⁻¹) ^ (n + 1) * (h (h^[n] w) - μ * h^[n] w) := by
      simp only [t, Function.iterate_succ_apply', mul_sub, pow_succ]
      field_simp
    rw [e, norm_mul, norm_pow, norm_inv]
    have h1 := (hb _ (hit n w hw)).1
    have h2 := (hb w hw).2 n
    calc _ ≤ ‖μ‖⁻¹ ^ (n + 1) * (C * (c ^ n * ‖w‖) ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by simp only [q, div_pow, inv_pow, pow_succ]; field_simp; ring
  have hsum : Summable fun n => (‖μ‖⁻¹ * C * r ^ 2) * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have htr : ∀ n, ∀ w ∈ ball (0 : ℂ) r, ‖t n w‖ ≤ (‖μ‖⁻¹ * C * r ^ 2) * q ^ n := by
    intro n w hw
    refine (ht n w hw).trans ?_
    have := (mem_ball_zero_iff.1 hw).le
    gcongr
  have hhn : ∀ n : ℕ, DifferentiableOn ℂ (h^[n]) (ball 0 r) := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ']; exact hdiff.comp ih (hit n)
  have htd : ∀ n, DifferentiableOn ℂ (t n) (ball 0 r) := fun n =>
    ((hhn (n + 1)).const_mul _).sub ((hhn n).const_mul _)
  have hψd := differentiableOn_tsum_of_summable_norm hsum htd isOpen_ball htr
  let ψ : ℂ → ℂ := fun w => w + ∑' n, t n w
  have hlim : ∀ w ∈ ball (0 : ℂ) r,
      Tendsto (fun n : ℕ => (μ⁻¹) ^ n * h^[n] w) atTop (𝓝 (ψ w)) := by
    intro w hw
    have hs : Summable fun n => t n w := .of_norm_bounded hsum fun n => htr n w hw
    have := (hs.hasSum.tendsto_sum_nat).const_add w
    refine this.congr fun n => ?_
    rw [Finset.sum_range_sub (fun n => (μ⁻¹) ^ n * h^[n] w)]
    simp
  have h0n : ∀ n : ℕ, h^[n] 0 = 0 := fun n => Function.iterate_fixed h0 n
  have hψ0 : ψ 0 = 0 := by simp only [ψ, t, h0n]; simp
  have hball : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds _ hr
  have hψb : ∀ w ∈ ball (0 : ℂ) r, ‖ψ w - w‖ ≤ (‖μ‖⁻¹ * C * (1 - q)⁻¹) * ‖w‖ ^ 2 := by
    intro w hw
    have := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _)
      (fun n => ht n w hw)
    simp only [ψ, add_sub_cancel_left]
    exact this.trans (le_of_eq (by ring))
  refine ⟨ψ, ?_, hψ0, ?_, ?_, eventually_of_mem hball hlim⟩
  · exact (differentiableOn_id.add hψd).analyticAt hball
  · rw [hasDerivAt_iff_isLittleO]
    simp only [hψ0, sub_zero, smul_eq_mul, mul_one]
    have hO : (fun w => ψ w - w) =O[𝓝 0] fun w : ℂ => w ^ 2 :=
      Asymptotics.IsBigO.of_bound (‖μ‖⁻¹ * C * (1 - q)⁻¹)
        (eventually_of_mem hball fun w hw => by rw [norm_pow]; exact hψb w hw)
    exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · refine eventually_of_mem hball fun w hw => ?_
    have h1 := hlim (h w) (hit 1 w hw)
    have h2 := ((hlim w hw).comp (tendsto_add_atTop_nat 1)).const_mul μ
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp, Function.iterate_succ_apply, pow_succ]
    field_simp

/-- **Koenigs' theorem**, repelling case: the linearizing coordinate `ψ` at a repelling fixed point,
together with its local inverse `χ`. -/
theorem koenigs {g : ℂ → ℂ} {z lam : ℂ} (hg : AnalyticAt ℂ g z) (hz : g z = z)
    (hd : HasDerivAt g lam z) (hlam : 1 < ‖lam‖) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z ∧ ψ z = 0 ∧ HasDerivAt ψ 1 z ∧
      ∀ᶠ w in 𝓝 z, ψ (g w) = lam * ψ w := by
  have hl0 : lam ≠ 0 := fun h => by simp [h] at hlam; linarith
  obtain ⟨k, hk, hkz, hkd, hkl, hkr⟩ := exists_local_inverse hg hz hd hl0
  let h : ℂ → ℂ := fun w => k (w + z) - z
  have hsh : AnalyticAt ℂ (fun w : ℂ => w + z) 0 := by fun_prop
  have hh : AnalyticAt ℂ h 0 :=
    (hk.comp_of_eq hsh (by simp)).sub analyticAt_const
  have hhd : HasDerivAt h lam⁻¹ 0 := by
    have : HasDerivAt (fun w => k (w + z)) lam⁻¹ 0 :=
      HasDerivAt.comp_add_const 0 z (by simpa using hkd)
    exact this.sub_const z
  obtain ⟨ψ, h1, h2, h3, h4, -⟩ := koenigs_attracting hh (by simp [h, hkz]) hhd (inv_ne_zero hl0)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlam)
  have ht : Tendsto (fun w => g w - z) (𝓝 z) (𝓝 0) := by
    have : Tendsto g (𝓝 z) (𝓝 z) := by simpa [ContinuousAt, hz] using hg.continuousAt
    simpa using this.sub_const z
  refine ⟨fun w => ψ (w - z), ?_, by simp [h2], ?_, ?_⟩
  · exact h1.comp_of_eq (f := fun w : ℂ => w - z) (by fun_prop) (by simp)
  · exact HasDerivAt.comp_sub_const z z (by simpa using h3)
  · filter_upwards [ht.eventually h4, hkl] with w hw hkw
    simp only [h, sub_add_cancel, hkw] at hw
    rw [hw, mul_inv_cancel_left₀ hl0]

/-- The inverse of the linearizing coordinate (germ of the Poincaré function). -/
theorem koenigs_inverse {g : ℂ → ℂ} {z lam : ℂ} (hg : AnalyticAt ℂ g z) (hz : g z = z)
    (hd : HasDerivAt g lam z) (hlam : 1 < ‖lam‖) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = z ∧ HasDerivAt χ 1 0 ∧
      ∀ᶠ v in 𝓝 0, g (χ v) = χ (lam * v) := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := koenigs hg hz hd hlam
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
  have t1 : Tendsto χ (𝓝 0) (𝓝 z) := by simpa [ContinuousAt, c2] using c1.continuousAt
  have t2 : Tendsto (fun v => g (χ v)) (𝓝 0) (𝓝 z) := by
    have : Tendsto g (𝓝 z) (𝓝 z) := by simpa [ContinuousAt, hz] using hg.continuousAt
    exact this.comp t1
  refine ⟨χ, c1, c2, by simpa using c3, ?_⟩
  filter_upwards [t1.eventually h4, t2.eventually c4, c5] with v a1 a2 a3
  rw [a1, a3] at a2
  exact a2.symm

/-! ## 2. The linearizing coordinate at a boundary fixed point -/

lemma _root_.AnalyticAt.tendsto {f : ℂ → ℂ} {a b : ℂ} (hf : AnalyticAt ℂ f a) (h : f a = b) :
    Tendsto f (𝓝 a) (𝓝 b) := h ▸ hf.continuousAt

/-- An analytic germ that is real on the real axis and has a derivative with positive real part
preserves the sign of the imaginary part. -/
lemma sign_im {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hreal : ∀ᶠ x : ℝ in 𝓝 0, (f x).im = 0)
    {d : ℂ} (hd : HasDerivAt f d 0) (hd0 : 0 < d.re) :
    ∀ᶠ s in 𝓝 (0 : ℂ), (0 < (f s).im ↔ 0 < s.im) ∧ ((f s).im = 0 ↔ s.im = 0) := by
  have a1 : ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (deriv f s).re := by
    have : ContinuousAt (fun s => (deriv f s).re) 0 :=
      continuous_re.continuousAt.comp hf.deriv.continuousAt
    exact continuousAt_const.eventually_lt this (by rwa [hd.deriv])
  have a2 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ f s :=
    hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a1.and a2)
  obtain ⟨r', hr', hb'⟩ := Metric.eventually_nhds_iff_ball.1 hreal
  refine Metric.eventually_nhds_iff_ball.2 ⟨min r r', lt_min hr hr', fun s hs => ?_⟩
  have hsn := mem_ball_zero_iff.1 hs
  let S : Set ℝ := {t | (s.re : ℂ) + t * I ∈ ball (0 : ℂ) r}
  have hS : Convex ℝ S := by
    intro t ht u hu a b ha hb hab
    have := (convex_ball (0 : ℂ) r) ht hu ha hb hab
    simp only [S, mem_ofPred_eq]
    convert this using 1
    apply Complex.ext
    · simp; linear_combination (-s.re) * hab
    · simp
  have hder : ∀ t ∈ S, HasDerivAt (fun t : ℝ => (f (s.re + t * I)).im)
      (deriv f (s.re + t * I)).re t := by
    intro t ht
    have h1 := (hb _ ht).2.hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => (s.re : ℂ) + u * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (s.re : ℂ)
    have h3 := (HasDerivAt.comp (t : ℂ) h1 h2).comp_ofReal
    have h4 := imCLM.hasFDerivAt.comp_hasDerivAt t h3
    simpa using! h4
  have hmono : StrictMonoOn (fun t : ℝ => (f (s.re + t * I)).im) S :=
    strictMonoOn_of_deriv_pos hS (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      fun t ht => by
        have hi : t ∈ S := interior_subset ht
        rw [(hder t hi).deriv]; exact (hb _ hi).1
  have hre : |s.re| < min r r' := (abs_re_le_norm s).trans_lt hsn
  have m0 : (0 : ℝ) ∈ S := by
    simp only [S, mem_ofPred_eq, mem_ball_zero_iff]
    simpa using hre.trans_le (min_le_left _ _)
  have m1 : s.im ∈ S := by
    simp only [S, mem_ofPred_eq, mem_ball_zero_iff, re_add_im]
    exact hsn.trans_le (min_le_left _ _)
  have e0 : (f (s.re + (0 : ℝ) * I)).im = 0 := by
    simpa using hb' s.re (by simpa using hre.trans_le (min_le_right _ _))
  have e1 : (f (s.re + s.im * I)).im = (f s).im := by rw [re_add_im]
  have k1 := hmono.lt_iff_lt m0 m1
  have k2 := hmono.injOn.eq_iff m1 m0
  simp only [e0, e1] at k1 k2
  exact ⟨k1, k2⟩

/-- Koenigs' coordinate of a germ that is real on the real axis, with its inverse. -/
lemma koenigs_real {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) (h0 : b 0 = 0) {D : ℝ} (hD : 1 < D)
    (hd : HasDerivAt b (D : ℂ) 0) (hreal : ∀ᶠ x : ℝ in 𝓝 0, (b x).im = 0) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ HasDerivAt χ 1 0 ∧
      (∀ᶠ v in 𝓝 0, b (χ v) = χ (D * v)) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), (0 < (χ v).im ↔ 0 < v.im) ∧ ((χ v).im = 0 ↔ v.im = 0) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  have hnorm : ‖((D : ℂ))⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hD
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := exists_local_inverse hb h0 hd hD0
  have tR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuous_ofReal.continuousAt (x := (0 : ℝ)))
  have th : Tendsto h (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, h2] using h1.continuousAt
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, h0] using hb.continuousAt
  -- `h` is real on the axis
  have hR : ∀ᶠ s in 𝓝 (0 : ℂ), s.im = 0 → (h s).im = 0 := by
    filter_upwards [th.eventually (sign_im hb hreal hd (by simpa using by linarith)), h5]
      with s hs hs' him
    rw [hs'] at hs; exact hs.2.1 him
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := koenigs_attracting h1 h2 h3 (inv_ne_zero hD0) hnorm
  obtain ⟨c, hc, hc1⟩ := exists_between hnorm
  obtain ⟨r, hr, C, -, -, hcon⟩ := exists_contraction h1 h2 h3 hc hc1
  obtain ⟨r', hr', hR'⟩ := Metric.eventually_nhds_iff_ball.1 hR
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc.le
  have hψR : ∀ᶠ s in 𝓝 (0 : ℂ), s.im = 0 → (ψ s).im = 0 := by
    filter_upwards [p5, ball_mem_nhds (0 : ℂ) (lt_min hr hr')] with s hs hsb him
    have hsn := mem_ball_zero_iff.1 hsb
    have hit : ∀ n : ℕ, (h^[n] s).im = 0 := by
      intro n
      induction n with
      | zero => exact him
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine hR' _ ?_ ih
        rw [mem_ball_zero_iff]
        refine (((hcon s (mem_ball_zero_iff.2 (hsn.trans_le (min_le_left _ _)))).2 n).trans
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0 hc1.le))).trans_lt
          (hsn.trans_le (min_le_right _ _))
    have h6 := (continuous_im.tendsto _).comp hs
    refine tendsto_nhds_unique h6 (tendsto_const_nhds.congr fun n => ?_)
    have : ((D : ℂ)⁻¹⁻¹) ^ n = ((D ^ n : ℝ) : ℂ) := by rw [inv_inv]; push_cast; rfl
    simp only [Function.comp, this, im_ofReal_mul, hit n, mul_zero]
  have hsψ := sign_im p1 (tR.eventually hψR |>.mono fun x hx => hx (by simp)) p3 (by simp)
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_local_inverse p1 p2 p3 one_ne_zero
  have tχ : Tendsto χ (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, c2] using c1.continuousAt
  refine ⟨χ, c1, c2, by simpa using c3, ?_, ?_⟩
  · filter_upwards [(tb.comp tχ).eventually p4, (tb.comp tχ).eventually c4, c5, tχ.eventually h4]
      with v a1 a2 a3 a4
    simp only [Function.comp] at a1 a2
    rw [a4, a3] at a1
    rw [← a2, ← (eq_inv_mul_iff_mul_eq₀ hD0).1 a1]
  · filter_upwards [tχ.eventually hsψ, c5] with v a1 a2
    rw [a2] at a1
    exact ⟨a1.1.symm, a1.2.symm⟩

/-- **Step 2.** `G` is analytic at a point `y` of the unit circle, fixes `y` with `|G'(y)| > 1`, and
preserves the circle near `y`; some points outside the circle, arbitrarily near `y`, are mapped to
points outside. Then `G'(y)` is real and positive, and there is a coordinate `M` with
`G (M w) = M (D w)`, taking the upper half-plane near `0` to the outside of the circle near `y`. -/
theorem boundary_coordinate {G : ℂ → ℂ} {y : ℂ} (hG : AnalyticAt ℂ G y) (hy : ‖y‖ = 1)
    (hGy : G y = y) (hc : ∀ᶠ w in 𝓝 y, ‖w‖ = 1 → ‖G w‖ = 1) (hexp : 1 < ‖deriv G y‖)
    (hout : ∃ᶠ w in 𝓝 y, 1 < ‖w‖ ∧ 1 < ‖G w‖) :
    deriv G y = (‖deriv G y‖ : ℝ) ∧
    ∃ M : ℂ → ℂ, AnalyticAt ℂ M 0 ∧ M 0 = y ∧ (∃ d ≠ 0, HasDerivAt M d 0) ∧
      (∀ᶠ w in 𝓝 0, G (M w) = M ((‖deriv G y‖ : ℝ) * w)) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), (1 < ‖M w‖ ↔ 0 < w.im) ∧ (‖M w‖ = 1 ↔ w.im = 0) := by
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  set δ := deriv G y
  have hGd : HasDerivAt G δ y := hG.differentiableAt.hasDerivAt
  let M₀ : ℂ → ℂ := fun s => y * exp (-I * s)
  have hM₀ : ∀ s, ‖M₀ s‖ = Real.exp s.im := fun s => by
    simp [M₀, hy, Complex.norm_exp]
  have hM₀0 : M₀ 0 = y := by simp [M₀]
  have hM₀a : ∀ s, AnalyticAt ℂ M₀ s := fun s => by fun_prop
  have hM₀d : HasDerivAt M₀ (y * -I) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => -I * s) (-I) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-I)
    exact (h1.cexp.const_mul y).congr_deriv (by simp)
  have tM₀ : Tendsto M₀ (𝓝 0) (𝓝 y) := (hM₀a 0).tendsto hM₀0
  have tG : Tendsto G (𝓝 y) (𝓝 y) := by simpa [ContinuousAt, hGy] using hG.continuousAt
  let q : ℂ → ℂ := fun s => G (M₀ s) / y
  let b : ℂ → ℂ := fun s => I * log (q s)
  have hq0 : q 0 = 1 := by simp [q, hM₀0, hGy, hy0]
  have hqa : AnalyticAt ℂ q 0 := (hG.comp_of_eq (hM₀a 0) hM₀0).div_const
  have hqd : HasDerivAt q (δ * (y * -I) / y) 0 := by
    have : HasDerivAt G δ (M₀ 0) := by rwa [hM₀0]
    exact (this.comp 0 hM₀d).div_const y
  have hba : AnalyticAt ℂ b 0 := analyticAt_const.mul (hqa.clog (by simp [hq0]))
  have hb0 : b 0 = 0 := by simp [b, hq0]
  have hbd : HasDerivAt b δ 0 := by
    have := (hqd.clog (by simp [hq0])).const_mul I
    refine this.congr_deriv ?_
    rw [hq0]; field_simp; rw [I_sq]; ring
  have hbim : ∀ s, (b s).im = Real.log ‖G (M₀ s)‖ := fun s => by
    simp [b, q, log_re, hy]
  have hMb : ∀ᶠ s in 𝓝 0, M₀ (b s) = G (M₀ s) := by
    have : ∀ᶠ s in 𝓝 0, q s ≠ 0 := hqa.continuousAt.eventually_ne (by simp [hq0])
    filter_upwards [this] with s hs
    have e : -I * (I * log (q s)) = log (q s) := by rw [← mul_assoc]; simp
    simp only [M₀, b] at hs ⊢
    rw [e, exp_log hs]
    simp only [q, M₀]; field_simp
  have tR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuous_ofReal.continuousAt (x := (0 : ℝ)))
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, (b x).im = 0 := by
    filter_upwards [(tM₀.comp tR).eventually hc] with x hx
    have h1 : ‖M₀ x‖ = 1 := by simp [hM₀]
    have h2 : ‖G (M₀ x)‖ = 1 := hx h1
    rw [hbim, h2, Real.log_one]
  -- the derivative is real
  have hδim : δ.im = 0 := by
    have h1 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.comp_ofReal (z := 0) (by simpa using hbd))
    have h2 : HasDerivAt (fun x : ℝ => (b x).im) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hreal
    simpa using h1.unique h2
  have hδre : 0 < δ.re := by
    by_contra hneg
    have hlt : δ.re < 0 := by
      refine lt_of_le_of_ne (not_lt.1 hneg) fun h => ?_
      have : δ = 0 := Complex.ext h hδim
      rw [this, norm_zero] at hexp; linarith
    have hs := sign_im hba.neg (hreal.mono fun x hx => by simp [hx]) hbd.neg (by simpa using hlt)
    have ts : Tendsto (fun w => I * log (w / y)) (𝓝 y) (𝓝 0) := by
      have : ContinuousAt (fun w => I * log (w / y)) y :=
        continuousAt_const.mul ((continuousAt_id.div_const y).clog (by simp [hy0]))
      simpa [ContinuousAt, hy0] using this
    obtain ⟨w, ⟨hw1, hw2⟩, hw3, hw4⟩ := (hout.and_eventually ((ts.eventually hs).and
      (continuousAt_id.eventually_ne hy0))).exists
    change w ≠ 0 at hw4
    have e : M₀ (I * log (w / y)) = w := by
      have : -I * (I * log (w / y)) = log (w / y) := by rw [← mul_assoc]; simp
      simp only [M₀]
      rw [this, exp_log (div_ne_zero hw4 hy0)]; field_simp
    have h1 : 0 < (I * log (w / y)).im := by
      rw [I_mul_im, log_re, norm_div, hy, div_one]
      exact Real.log_pos hw1
    have h2 := hw3.1.2 h1
    have h3 := hbim (I * log (w / y))
    rw [e] at h3
    simp only [Pi.neg_apply, neg_im] at h2
    linarith [Real.log_pos hw2]
  have hδ : δ = (‖δ‖ : ℝ) := by
    have h1 : δ = (δ.re : ℂ) := Complex.ext (by simp) (by simp [hδim])
    have h2 : ‖δ‖ = δ.re := by
      conv_lhs => rw [h1]
      rw [Complex.norm_real, Real.norm_of_nonneg hδre.le]
    rw [h2]; exact h1
  refine ⟨hδ, ?_⟩
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := koenigs_real hba hb0 hexp (hδ ▸ hbd) hreal
  have tχ : Tendsto χ (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, c2] using c1.continuousAt
  refine ⟨fun w => M₀ (χ w), (hM₀a _).comp_of_eq c1 rfl, by simp [c2, hM₀0],
    ⟨y * -I * 1, by simp [hy0], ?_⟩, ?_, ?_⟩
  · have : HasDerivAt M₀ (y * -I) (χ 0) := by rwa [c2]
    exact this.comp 0 c3
  · filter_upwards [c4, tχ.eventually hMb] with w h1 h2
    rw [← h1, h2]
  · filter_upwards [c5] with w hw
    rw [hM₀, Real.one_lt_exp_iff, Real.exp_eq_one_iff]; exact hw

/-! ## 3. Normality (Montel, in the form of the Vitali–Porter theorem) -/

lemma equiLipschitz_at {f : ℕ → ℂ → ℂ} {x : ℂ} {r B : ℝ} (hr : 0 < r)
    (h : ∀ᶠ j in atTop, DifferentiableOn ℂ (f j) (ball x r) ∧ ∀ w ∈ ball x r, ‖f j w‖ ≤ B) :
    ∀ᶠ j in atTop, ∀ w ∈ ball x r, dist (f j w) (f j x) ≤ (2 * B + 1) / r * dist w x := by
  filter_upwards [h] with j ⟨h1, h2⟩ w hw
  refine dist_le_div_mul_dist_of_mapsTo_ball h1 (fun u hu => ?_) hw
  rw [mem_closedBall, dist_eq_norm]
  have := norm_sub_le (f j u) (f j x)
  have h3 := h2 u hu
  have h4 := h2 x (mem_ball_self hr)
  linarith

/--
A locally bounded sequence of holomorphic functions on a connected open set, which converges to a
constant on a set with an accumulation point, converges to it locally uniformly. (Each function
only needs to be defined on a given disk from some index on.) -/
theorem tendstoLocallyUniformlyOn_const {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℕ → ℂ → ℂ} {c : ℂ}
    (hb :
      ∀ x ∈ U,
        ∃ r > 0,
          ∃ B : ℝ,
            ∀ᶠ j in atTop,
              DifferentiableOn ℂ (f j) (ball x r) ∧ ∀ w ∈ ball x r, ‖f j w‖ ≤ B)
    {S : Set ℂ} {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hS : ∃ᶠ x in 𝓝[≠] x₀, x ∈ S)
    (hc : ∀ x ∈ S, Tendsto (fun j => f j x) atTop (𝓝 c)) :
    TendstoLocallyUniformlyOn f (fun _ => c) atTop U :=
  by
  choose! r hr B hB using hb
  have hB0 : ∀ x ∈ U, 0 ≤ B x := fun x hx =>
    by
    obtain ⟨j, hj⟩ := (hB x hx).exists
    exact (norm_nonneg _).trans (hj.2 x (mem_ball_self (hr x hx)))
  let C : ℂ → ℝ := fun x => (2 * B x + 1) / r x
  have hC : ∀ x ∈ U, 0 < C x := fun x hx => by have := hB0 x hx; have := hr x hx; positivity
  have hL :
    ∀ x ∈ U, ∀ᶠ j in atTop, ∀ w ∈ ball x (r x), dist (f j w) (f j x) ≤ C x * dist w x :=
    fun x hx =>
    equiLipschitz_at (hr x hx)
      (hB x hx)
        -- the pointwise limit is `c`
  have hpt : ∀ x ∈ U, Tendsto (fun j => f j x) atTop (𝓝 c) :=
    by
    intro x hx
    rw [tendsto_iff_ultrafilter]
    intro 𝒰 h𝒰
    have hlim : ∀ u ∈ U, ∃ l, Tendsto (fun j => f j u) 𝒰 (𝓝 l) :=
      by
      intro u hu
      have h1 : ∀ᶠ j in (𝒰 : Filter ℕ), f j u ∈ closedBall (0 : ℂ) (B u) :=
        h𝒰 ((hB u hu).mono fun j hj => by simpa using hj.2 u (mem_ball_self (hr u hu)))
      obtain ⟨l, -, hl⟩ :=
        (isCompact_closedBall (0 : ℂ) (B u)).ultrafilter_le_nhds (𝒰.map fun j => f j u)
          (le_principal_iff.2 (Ultrafilter.mem_map.2 h1))
      exact ⟨l, hl⟩
    choose! g hg using hlim
    have hgL : ∀ u ∈ U, ∀ w ∈ U, w ∈ ball u (r u) → dist (g w) (g u) ≤ C u * dist w u :=
      fun u hu w hw hwu =>
      le_of_tendsto ((hg w hw).dist (hg u hu)) (h𝒰 ((hL u hu).mono fun j hj => hj w hwu))
    have hgd : DifferentiableOn ℂ g U := by
      intro u hu
      obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU u hu
      have hmin : 0 < min ρ (r u) := lt_min hρ (hr u hu)
      have hloc : TendstoLocallyUniformlyOn f g 𝒰 (ball u (min ρ (r u))) :=
        by
        rw [Metric.tendstoLocallyUniformlyOn_iff]
        intro ε hε v hv
        have hvU : v ∈ U := hρU (ball_subset_ball (min_le_left _ _) hv)
        have hCv := hC v hvU
        have hδ : 0 < min (r v) (ε / (3 * C v)) := lt_min (hr v hvU) (by positivity)
        refine
          ⟨ball v (min (r v) (ε / (3 * C v))) ∩ ball u (min ρ (r u)),
            inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin,
            ?_⟩
        filter_upwards [h𝒰 (hL v hvU),
          (hg v hvU).eventually (ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 3))] with j
          h1 h2 w hw
        have hw1 : w ∈ ball v (r v) := ball_subset_ball (min_le_left _ _) hw.1
        have hwU : w ∈ U := hρU (ball_subset_ball (min_le_left _ _) hw.2)
        have hw2 : C v * dist w v < ε / 3 :=
          by
          have := (mem_ball.1 hw.1).trans_le (min_le_right _ _)
          calc
            C v * dist w v < C v * (ε / (3 * C v)) := by gcongr
            _ = ε / 3 := by field_simp
        have h3 := h1 w hw1
        have h4 := hgL v hvU w hwU hw1
        have h5 := h2
        have h6 := dist_triangle4 (g w) (g v) (f j v) (f j w)
        rw [dist_comm (g v) (f j v), dist_comm (f j v) (f j w)] at h6
        linarith
      have :=
        hloc.differentiableOn
          (h𝒰 ((hB u hu).mono fun j hj => hj.1.mono (ball_subset_ball (min_le_right _ _))))
          isOpen_ball
      exact (this.differentiableAt (ball_mem_nhds _ hmin)).differentiableWithinAt
    have hfr : ∃ᶠ u in 𝓝[≠] x₀, g u = c :=
      (hS.and_eventually (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx₀))).mono fun u hu =>
        tendsto_nhds_unique (hg u hu.2) ((hc u hu.1).mono_left h𝒰)
    have :=
      (hgd.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (g := fun _ => c)
        analyticOnNhd_const hUc hx₀ hfr hx
    simp only at this
    rw [← this]; exact hg x hx
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hCx := hC x hx
  have hδ : 0 < min (r x) (ε / (2 * C x)) := lt_min (hr x hx) (by positivity)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), ?_⟩
  filter_upwards [hL x hx, (hpt x hx).eventually (ball_mem_nhds _ (half_pos hε))] with j h1
    h2 w hw
  have h3 := h1 w (ball_subset_ball (min_le_left _ _) hw)
  have h4 : C x * dist w x < ε / 2 :=
    by
    have := (mem_ball.1 hw).trans_le (min_le_right _ _)
    calc
      C x * dist w x < C x * (ε / (2 * C x)) := by gcongr
      _ = ε / 2 := by field_simp
  have h5 := h2
  have h6 := dist_triangle (f j w) (f j x) c
  rw [dist_comm]; linarith

/-- A holomorphic function without zeros on a convex open set has a holomorphic logarithm. -/
lemma exists_log {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hne : U.Nonempty) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (h0 : ∀ s ∈ U, f s ≠ 0) :
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l U ∧ ∀ s ∈ U, exp (l s) = f s := by
  have hct : ContractibleSpace U := hUc.contractibleSpace hne
  have hsc : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨l, hl, he⟩ := exists_continuousOn_eqOn_exp_comp hsc hU
    hf.continuousOn (by rintro ⟨s, hs, h⟩; exact h0 s hs h)
  exact ⟨l, MLC.Harnack.differentiableOn_of_lift (p := exp) hU hf hl he
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩, he⟩

/-! ## 4. A periodic curve meets its horizontal translates -/

lemma log_mul_I {v : ℂ} (hv : 0 < v.re) : log (v * I) = log v + (π / 2 : ℝ) * I := by
  have h0 : v ≠ 0 := fun h => by simp [h] at hv
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hv))
  have e : v * I = exp (log v + (π / 2 : ℝ) * I) := by
    rw [exp_add, exp_log h0]; push_cast; rw [exp_pi_div_two_mul_I]
  rw [e, log_exp]
  · simp [log_im]; linarith [Real.pi_pos]
  · simp [log_im]; linarith [Real.pi_pos]

lemma log_mul_neg_I {v : ℂ} (hv : 0 < v.re) : log (v * -I) = log v - (π / 2 : ℝ) * I := by
  have h0 : v ≠ 0 := fun h => by simp [h] at hv
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hv))
  have e : v * -I = exp (log v - (π / 2 : ℝ) * I) := by
    rw [exp_sub, exp_log h0]; push_cast; rw [exp_pi_div_two_mul_I, div_I]; ring
  rw [e, log_exp]
  · simp [log_im]; linarith [Real.pi_pos]
  · simp [log_im]; linarith [Real.pi_pos]

/-- Two continuous logarithms of proportional functions differ by a constant on a connected set. -/
lemma lift_sub_log {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {L v : X → ℂ} (hL : ContinuousOn L S) (hv : ContinuousOn v S) (hvs : ∀ x ∈ S, v x ∈ slitPlane)
    {κ : ℂ} (he : ∀ x ∈ S, exp (L x) = κ * v x) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    L x - log (v x) = L y - log (v y) := by
  have hd : DiscreteTopology (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
    NormedSpace.discreteTopology_zmultiples _
  have h1 : ∀ z ∈ S, exp (L z - log (v z)) = κ := fun z hz => by
    have := slitPlane_ne_zero (hvs z hz)
    rw [exp_sub, he z hz, exp_log this, mul_div_cancel_right₀ _ this]
  have hκ : κ ≠ 0 := h1 x hx ▸ exp_ne_zero _
  have := hS.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ)) ⟨hd⟩
    (f := fun z => L z - log (v z) - (L x - log (v x)))
    ((hL.sub (hv.clog hvs)).sub continuousOn_const) (fun z hz => by
      have h2 : exp (L z - log (v z) - (L x - log (v x))) = 1 := by
        rw [exp_sub, h1 z hz, h1 x hx, div_self hκ]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp only [hn]; simp⟩) hx hy
  exact sub_left_injective this

/-- The planar Poincaré–Miranda theorem, for a complex-valued function on a rectangle. -/
lemma exists_zero_of_signs {h : ℝ × ℝ → ℂ} {t₀ t₁ b₀ b₁ : ℝ} (hb : b₀ ≤ b₁)
    (hh : ContinuousOn h (uIcc t₀ t₁ ×ˢ Icc b₀ b₁))
    (hl : ∀ t ∈ uIcc t₀ t₁, (h (t, b₀)).re < 0) (hr : ∀ t ∈ uIcc t₀ t₁, 0 < (h (t, b₁)).re)
    (h0 : ∀ s ∈ Icc b₀ b₁, 0 ≤ (h (t₀, s)).im) (h1 : ∀ s ∈ Icc b₀ b₁, (h (t₁, s)).im ≤ 0) :
    ∃ t ∈ uIcc t₀ t₁, ∃ s ∈ Icc b₀ b₁, h (t, s) = 0 := by
  by_contra! hne
  set Q := uIcc t₀ t₁ ×ˢ Icc b₀ b₁ with hQ
  -- extend to the plane by clamping
  let cl : ℝ × ℝ → ℝ × ℝ := fun x =>
    (projIcc (min t₀ t₁) (max t₀ t₁) min_le_max x.1, projIcc b₀ b₁ hb x.2)
  have hclc : Continuous cl := by fun_prop
  have hclQ : ∀ x, cl x ∈ Q := fun x => ⟨Subtype.prop _, Subtype.prop _⟩
  have hclid : ∀ x ∈ Q, cl x = x := fun x hx => by
    ext
    · simp only [cl]; rw [projIcc_of_mem _ hx.1]
    · simp only [cl]; rw [projIcc_of_mem _ hx.2]
  have hct : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
  have hsc : IsSimplyConnected (univ : Set (ℝ × ℝ)) :=
    inferInstanceAs (SimplyConnectedSpace (univ : Set (ℝ × ℝ)))
  obtain ⟨L, hLc, hLe⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_univ (g := h ∘ cl)
    (hh.comp hclc.continuousOn fun x _ => hclQ x)
    (by rintro ⟨x, -, hx⟩; exact hne _ (hclQ x).1 _ (hclQ x).2 hx)
  have hL : ContinuousOn L Q := hLc.mono (subset_univ _)
  have hLe : ∀ x ∈ Q, exp (L x) = h x := fun x hx => by
    have := hLe (mem_univ x)
    simpa [hclid x hx] using this
  have m0 := left_mem_uIcc (a := t₀) (b := t₁)
  have m1 := right_mem_uIcc (a := t₀) (b := t₁)
  have n0 := left_mem_Icc.2 hb
  have n1 := right_mem_Icc.2 hb
  have key : ∀ {S : Set (ℝ × ℝ)}, S ⊆ Q → IsPreconnected S → ∀ κ : ℂ, κ ≠ 0 →
      (∀ x ∈ S, h x * κ ∈ slitPlane) → ∀ x ∈ S, ∀ y ∈ S,
      L x - log (h x * κ) = L y - log (h y * κ) := fun {S} hSQ hS κ hκ hsl x hx y hy =>
    lift_sub_log (κ := κ⁻¹) hS (hL.mono hSQ) (v := fun x => h x * κ)
      ((hh.mono hSQ).mul continuousOn_const) hsl
      (fun x hx => by rw [hLe x (hSQ hx)]; field_simp) hx hy
  have eL := key (S := uIcc t₀ t₁ ×ˢ {b₀}) (prod_mono_right (by simpa using hb))
    (isPreconnected_uIcc.prod isPreconnected_singleton) (-1) (by simp)
    (by rintro ⟨t, s⟩ ⟨ht, rfl⟩; left; simpa using hl t ht) (t₀, b₀) ⟨m0, rfl⟩ (t₁, b₀) ⟨m1, rfl⟩
  have eR := key (S := uIcc t₀ t₁ ×ˢ {b₁}) (prod_mono_right (by simpa using hb))
    (isPreconnected_uIcc.prod isPreconnected_singleton) 1 (by simp)
    (by rintro ⟨t, s⟩ ⟨ht, rfl⟩; left; simpa using hr t ht) (t₀, b₁) ⟨m0, rfl⟩ (t₁, b₁) ⟨m1, rfl⟩
  have e0 := key (S := {t₀} ×ˢ Icc b₀ b₁) (prod_mono_left (by simp))
    (isPreconnected_singleton.prod isPreconnected_Icc) (-I) (by simp)
    (by
      rintro ⟨t, s⟩ ⟨rfl, hs⟩
      rcases (h0 s hs).lt_or_eq with hh' | hh'
      · left; simpa using hh'
      · right
        have : (h (t, s)).re ≠ 0 := fun h' => hne t m0 s hs (Complex.ext h' hh'.symm)
        simpa using this) (t₀, b₀) ⟨rfl, n0⟩ (t₀, b₁) ⟨rfl, n1⟩
  have e1 := key (S := {t₁} ×ˢ Icc b₀ b₁) (prod_mono_left (by simp))
    (isPreconnected_singleton.prod isPreconnected_Icc) I (by simp)
    (by
      rintro ⟨t, s⟩ ⟨rfl, hs⟩
      rcases (h1 s hs).lt_or_eq with hh' | hh'
      · left; simpa using hh'
      · right
        have : (h (t, s)).re ≠ 0 := fun h' => hne t m1 s hs (Complex.ext h' hh')
        simpa using this) (t₁, b₀) ⟨rfl, n0⟩ (t₁, b₁) ⟨rfl, n1⟩
  have p0 : 0 < (h (t₀, b₀) * -1).re := by simpa using hl _ m0
  have p1 : 0 < (h (t₁, b₀) * -1).re := by simpa using hl _ m1
  have f1 : h (t₀, b₀) * -I = h (t₀, b₀) * -1 * I := by ring
  have f2 : h (t₁, b₀) * I = h (t₁, b₀) * -1 * -I := by ring
  rw [f1, log_mul_I p0, log_mul_neg_I (hr _ m0)] at e0
  rw [f2, log_mul_neg_I p1, log_mul_I (hr _ m1)] at e1
  rw [mul_one, mul_one] at eR
  have : (2 * π : ℝ) * I = 0 := by push_cast at *; linear_combination eL - eR - e0 + e1
  simp [Real.pi_ne_zero] at this

/-- A curve with `s (t+1) = s t - b` meets each of its horizontal translates. -/
theorem periodic_curve_meets_translate {s : ℝ → ℂ} {T b : ℝ} (hs : ContinuousOn s (Ici T))
    (hb : 0 < b) (hper : ∀ t ≥ T, s (t + 1) = s t - b) (τ : ℝ) :
    ∃ t ≥ T, ∃ t' ≥ T, s t = s t' + τ :=
  by
  have hpern : ∀ n : ℕ, ∀ t ≥ T, s (t + n) = s t - n * b :=
    by
    intro n t ht
    induction n with
    | zero => simp
    | succ n
      ih =>
      have := hper (t + n) (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
      rw [ih] at this
      push_cast at this ⊢
      rw [← add_assoc, this]; ring
  have hsub : Icc T (T + 1) ⊆ Ici T := Icc_subset_Ici_self
  have hne : (Icc T (T + 1)).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨a, ha, hamax⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_im.comp_continuousOn (hs.mono hsub))
  obtain ⟨c, hc, hcmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_im.comp_continuousOn (hs.mono hsub))
  obtain ⟨B, hB⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hs.mono hsub)
        -- every `t ≥ T` reduces to the first period
  have hred : ∀ t ≥ T, ∃ u ∈ Icc T (T + 1), ∃ n : ℕ, t = u + n :=
    by
    intro t ht
    refine ⟨t - ⌊t - T⌋₊, ⟨?_, ?_⟩, ⌊t - T⌋₊, by ring⟩
    · have := Nat.floor_le (sub_nonneg.2 ht); linarith
    · have := Nat.lt_floor_add_one (t - T); linarith
  have him : ∀ t ≥ T, (s t).im ≤ (s a).im ∧ (s c).im ≤ (s t).im :=
    by
    intro t ht
    obtain ⟨u, hu, n, rfl⟩ := hred t ht
    rw [hpern n u hu.1]
    have h1 := hamax hu
    have h2 := hcmin hu
    simpa using And.intro h1 h2
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * B + |τ|) / b)
  have hN' : 2 * B + |τ| < N * b := (div_lt_iff₀ hb).1 hN
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hτ := abs_le.1 (le_refl |τ|)
  have hre : ∀ u ∈ Icc T (T + 1), |(s u).re| ≤ B := fun u hu =>
    (abs_re_le_norm _).trans (hB u hu)
  have hTm : T ∈ Icc T (T + 1) := left_mem_Icc.2 (by linarith)
  have huI : ∀ t ∈ uIcc (a + N) (c + N), t - N ∈ Icc T (T + 1) :=
    by
    intro t ht
    have : uIcc (a + N) (c + N) ⊆ Icc (T + N) (T + 1 + N) :=
      uIcc_subset_Icc ⟨by linarith [ha.1], by linarith [ha.2]⟩
        ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have := this ht
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hst : ∀ t ∈ uIcc (a + N) (c + N), (s t).re = (s (t - N)).re - N * b :=
    by
    intro t ht
    have := hpern N (t - N) (huI t ht).1
    rw [sub_add_cancel] at this
    rw [this]; simp
  obtain ⟨t, ht, t', ht', h⟩ :=
    exists_zero_of_signs (h := fun x => s x.1 - s x.2 - τ) (t₀ := a + N) (t₁ := c + N)
      (b₀ := T) (b₁ := T + (2 * N : ℕ)) (by simp)
      (by
        have c1 :
          ContinuousOn (fun x : ℝ × ℝ => s x.1)
            (uIcc (a + N) (c + N) ×ˢ Icc T (T + (2 * N : ℕ))) :=
          hs.comp continuousOn_fst fun x hx =>
            by
            have := (huI _ hx.1).1
            change T ≤ x.1; linarith
        have c2 :
          ContinuousOn (fun x : ℝ × ℝ => s x.2)
            (uIcc (a + N) (c + N) ×ˢ Icc T (T + (2 * N : ℕ))) :=
          hs.comp continuousOn_snd fun x hx => hx.2.1
        exact (c1.sub c2).sub continuousOn_const)
      (fun t ht => by
        have h1 := abs_le.1 (hre _ (huI t ht)); have h2 := abs_le.1 (hre T hTm)
        simp only [sub_re, hst t ht, ofReal_re]; linarith)
      (fun t ht => by
        have h1 := abs_le.1 (hre _ (huI t ht)); have h2 := abs_le.1 (hre T hTm)
        simp only [sub_re, hst t ht, ofReal_re, hpern _ T le_rfl]
        push_cast; simp; linarith)
      (fun t' ht' => by
        have h1 := (him t' ht'.1).1
        have h2 := hpern N a ha.1
        simp only [h2]; simpa using h1)
      (fun t' ht' => by
        have h1 := (him t' ht'.1).2
        have h2 := hpern N c hc.1
        simp only [h2]; simpa using h1)
  exact ⟨t, by have := (huI t ht).1; linarith, t', ht'.1, by linear_combination h⟩

/-! ## 5. The dynamical data -/

/-- The data of Proposition 3.7 of [Jas26b]. `F` is the return `fⁿ`, `K` the small filled Julia set,
`φ : {|w| > 1} → ℂ \ K` the exterior coordinate with inverse `Θ`, `A` the circle map, `z` the
periodic
point with multiplier `lam` for `F^m`, `R j` the `p` rays landing at `z` (index modulo `p`), and
`γ` is
the ray `R 0` in the exterior coordinate, parametrized so that `A^{mp}` moves the parameter by
`1`; `y` is
its direction.

Sources. ACCEPTED: everything about `K`, `φ`, `Θ`, `A` (polynomial-like maps and external map,
Douady–Hubbard;
Proposition 3.1(a) of the paper quotes it), `expand` (the external map expands), `z_*` and `R_*`
(external rays are disjoint and permuted; `R_perm` is the hypothesis of the Proposition).
NEW: `γ_lim`, that the ray converges to a point of the circle in the exterior coordinate, is Lemma
3.5(a) of the
paper (compare [Lev20, Lemma 2.1]). Lemma 3.5(b) is NOT assumed; it is proved below.
PROVED where used (`Bound.RayData.exists_cycleData`); the labels give the origin. -/
structure CycleData (F Θ φ A : ℂ → ℂ) (K U : Set ℂ) (z lam y : ℂ) (γ : ℝ → ℂ) (R : ℤ → Set ℂ)
    (m p : ℕ) (a : ℤ) : Prop where
  F_diff : Differentiable ℂ F
  U_open : IsOpen U
  K_sub : K ⊆ U
  K_inv : ∀ u ∈ K, F u ∈ K
  K_back : ∀ u ∈ U, F u ∈ K → u ∈ K
  φ_diff : DifferentiableOn ℂ φ {w | 1 < ‖w‖}
  φ_notMem : ∀ w : ℂ, 1 < ‖w‖ → φ w ∉ K
  φ_bdd : ∃ B : ℝ, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → ‖φ w‖ ≤ B
  Θ_norm : ∀ u ∉ K, 1 < ‖Θ u‖
  Θ_φ : ∀ w : ℂ, 1 < ‖w‖ → Θ (φ w) = w
  φ_Θ : ∀ u ∉ K, φ (Θ u) = u
  conj : ∀ u ∈ U \ K, A (Θ u) = Θ (F u)
  A_an : ∀ w : ℂ, ‖w‖ = 1 → AnalyticAt ℂ A w
  A_circle : ∀ w : ℂ, ‖w‖ = 1 → ‖A w‖ = 1
  z_mem : z ∈ K
  z_fix : F^[m] z = z
  z_deriv : HasDerivAt F^[m] lam z
  lam_gt : 1 < ‖lam‖
  p_pos : 0 < p
  coprime : IsCoprime a (p : ℤ)
  R_per : ∀ j, R (j + p) = R j
  R_disj : ∀ i j, ¬ (p : ℤ) ∣ i - j → Disjoint (R i) (R j)
  R_perm : ∀ j, ∀ᶠ u in 𝓝 z, (u ∈ R j ↔ F^[m] u ∈ R (j + a))
  y_norm : ‖y‖ = 1
  γ_cont : ContinuousOn γ (Ici 0)
  γ_out : ∀ t ≥ 0, 1 < ‖γ t‖
  γ_ray : ∀ t ≥ 0, φ (γ t) ∈ R 0
  γ_dyn : ∀ t ≥ 0, A^[m * p] (γ (t + 1)) = γ t
  γ_lim : Tendsto γ atTop (𝓝 y)
  γ_land : Tendsto (fun t => φ (γ t)) atTop (𝓝 z)
  expand : 1 < ‖deriv A^[m * p] y‖

/--
A linearizing coordinate `M`, with local inverse `N`, of `A^n` at the point `y` of the circle.
-/
structure Coord (A : ℂ → ℂ) (n : ℕ) (y : ℂ) (D : ℝ) (M N : ℂ → ℂ) : Prop where
  D_gt : 1 < D
  M_an : AnalyticAt ℂ M 0
  M_zero : M 0 = y
  N_an : AnalyticAt ℂ N y
  N_y : N y = 0
  NM : ∀ᶠ w in 𝓝 0, N (M w) = w
  MN : ∀ᶠ u in 𝓝 y, M (N u) = u
  dyn : ∀ᶠ w in 𝓝 0, A^[n] (M w) = M (D * w)
  out : ∀ᶠ w in 𝓝 (0 : ℂ), (1 < ‖M w‖ ↔ 0 < w.im) ∧ (‖M w‖ = 1 ↔ w.im = 0)

/-- The upper half-plane. -/
def uhp : Set ℂ := {w | 0 < w.im}

lemma isOpen_uhp : IsOpen uhp := isOpen_lt continuous_const continuous_im

section
variable {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam y : ℂ} {γ : ℝ → ℂ} {R : ℤ → Set ℂ} {m p : ℕ} {a : ℤ}

lemma iterate_circle (hA : ∀ w : ℂ, ‖w‖ = 1 → AnalyticAt ℂ A w)
    (hA1 : ∀ w : ℂ, ‖w‖ = 1 → ‖A w‖ = 1) (n : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    AnalyticAt ℂ A^[n] w ∧ ‖A^[n] w‖ = 1 := by
  induction n with
  | zero => exact ⟨analyticAt_id, hw⟩
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ⟨(hA _ ih.2).comp ih.1, hA1 _ ih.2⟩

lemma CycleData.y_fix (H : CycleData F Θ φ A K U z lam y γ R m p a) : A^[m * p] y = y := by
  have h1 := (iterate_circle H.A_an H.A_circle (m * p) H.y_norm).1.continuousAt.tendsto.comp
    (H.γ_lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
  refine tendsto_nhds_unique h1 (H.γ_lim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (H.γ_dyn t ht).symm

/-- `D = (A^{mp})'(y)` is real, and the linearizing coordinate exists. -/
theorem CycleData.exists_coord (H : CycleData F Θ φ A K U z lam y γ R m p a) :
    deriv A^[m * p] y = (‖deriv A^[m * p] y‖ : ℝ) ∧
      ∃ M N, Coord A (m * p) y ‖deriv A^[m * p] y‖ M N := by
  obtain ⟨h1, M, h2, h3, ⟨d, hd, h4⟩, h5, h6⟩ := boundary_coordinate
    (iterate_circle H.A_an H.A_circle (m * p) H.y_norm).1 H.y_norm H.y_fix
    (Eventually.of_forall fun w hw => (iterate_circle H.A_an H.A_circle (m * p) hw).2) H.expand (by
      refine (H.γ_lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).frequently
        (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [Function.comp, id]
      rw [H.γ_dyn t ht]
      exact ⟨H.γ_out _ (by linarith), H.γ_out t ht⟩)
  obtain ⟨N, n1, n2, -, n4, n5⟩ := exists_local_inverse h2 h3 h4 hd
  exact ⟨h1, M, N, H.expand, h2, h3, n1, n2, n4, n5, h5, h6⟩

/-- Near `z`, off `K`, the exterior coordinate conjugates `F^n` to `A^n`. -/
lemma CycleData.conj_iterate (H : CycleData F Θ φ A K U z lam y γ R m p a) (n : ℕ) :
    ∀ᶠ u in 𝓝 z, u ∉ K → F^[n] u ∉ K ∧ Θ (F^[n] u) = A^[n] (Θ u) := by
  induction n with
  | zero => exact Eventually.of_forall fun u hu => ⟨hu, rfl⟩
  | succ n ih =>
    have hz : F^[n] z ∈ K := by
      clear ih
      induction n with
      | zero => exact H.z_mem
      | succ n ih => rw [Function.iterate_succ_apply']; exact H.K_inv _ ih
    have hU : ∀ᶠ u in 𝓝 z, F^[n] u ∈ U :=
      (H.F_diff.continuous.iterate n).continuousAt.eventually (H.U_open.mem_nhds (H.K_sub hz))
    filter_upwards [ih, hU] with u h1 h2 hu
    obtain ⟨h3, h4⟩ := h1 hu
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h4]
    exact ⟨fun h => h3 (H.K_back _ h2 h), (H.conj _ ⟨h2, h3⟩).symm⟩

/-- Contraction by `D⁻ʲ`, uniformly near a point. -/
lemma shrink_eventually {D : ℝ} (hD : 1 < D) (w : ℂ) {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ j : ℕ in atTop, ∀ w' ∈ ball w 1, ((D : ℂ)⁻¹) ^ j * w' ∈ V := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
  have h1 : Tendsto (fun j : ℕ => D⁻¹ ^ j * (‖w‖ + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hD)).mul_const (‖w‖ + 1)
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with j hj w' hw'
  refine hb (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hj))
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  gcongr
  have := norm_sub_norm_le w' w
  rw [mem_ball, dist_eq_norm] at hw'
  linarith

lemma im_shrink {D : ℝ} (hD : 1 < D) (j : ℕ) (w : ℂ) :
    0 < (((D : ℂ)⁻¹) ^ j * w).im ↔ 0 < w.im := by
  have h : ((D : ℂ)⁻¹) ^ j = ((D⁻¹ ^ j : ℝ) : ℂ) := by push_cast; rfl
  have hp : 0 < D⁻¹ ^ j := by positivity
  rw [h, im_ofReal_mul]
  exact mul_pos_iff_of_pos_left hp

/-- The ray in the linearizing coordinate. -/
lemma CycleData.exists_arc (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) : ∃ T ≥ (0 : ℝ), ContinuousOn (fun t => N (γ t)) (Ici T) ∧
      ∀ t ≥ T, M (N (γ t)) = γ t ∧ 0 < (N (γ t)).im ∧ N (γ (t + 1)) = (D : ℂ)⁻¹ * N (γ t) := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith [C.D_gt] : D ≠ 0)
  have tW : Tendsto (fun t => N (γ t)) atTop (𝓝 0) := (C.N_an.tendsto C.N_y).comp H.γ_lim
  have ts : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have tDW : Tendsto (fun t => (D : ℂ) * N (γ (t + 1))) atTop (𝓝 0) := by
    simpa using (tW.comp ts).const_mul (D : ℂ)
  have hNc : ∀ᶠ u in 𝓝 y, ContinuousAt N u :=
    C.N_an.eventually_analyticAt.mono fun _ h => h.continuousAt
  have hev := (eventually_ge_atTop (0 : ℝ)).and ((H.γ_lim.eventually C.MN).and
    ((tW.eventually C.out).and ((tDW.eventually C.NM).and (((tW.comp ts).eventually C.dyn).and
    (((H.γ_lim.comp ts).eventually C.MN).and (H.γ_lim.eventually hNc))))))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨T, (hT T le_rfl).1, fun t ht => ?_, fun t ht => ?_⟩
  · have h0 : (0 : ℝ) ≤ t := (hT t ht).1
    have h1 : ContinuousWithinAt γ (Ici T) t :=
      (H.γ_cont t h0).mono (Ici_subset_Ici.2 (hT T le_rfl).1)
    exact ContinuousAt.comp_continuousWithinAt (g := N) (hT t ht).2.2.2.2.2.2 h1
  · obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hT t ht
    simp only [Function.comp] at h3 h4 h5
    refine ⟨h1, h2.1.1 (by rw [h1]; exact H.γ_out t h0), ?_⟩
    rw [h5, H.γ_dyn t h0] at h4
    rw [← h4] at h3
    rw [eq_inv_mul_iff_mul_eq₀ hD0]
    exact h3.symm

end

/-! ## 6. The map `Φ (D⁻ʲ w)` tends to `z`, and the linearizing map `E` -/

section
variable {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam y : ℂ} {γ : ℝ → ℂ} {R : ℤ → Set ℂ} {m p : ℕ} {a : ℤ}

/-- `u j w = Φ (D⁻ʲ w)`, with `Φ = φ ∘ M`. -/
noncomputable def orb (φ M : ℂ → ℂ) (D : ℝ) (j : ℕ) (w : ℂ) : ℂ := φ (M (((D : ℂ)⁻¹) ^ j * w))

/-- **Step 3.** `Φ (D⁻ʲ w) → z` locally uniformly on the half-plane. -/
theorem CycleData.tendsto_orb (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ}
    {M N : ℂ → ℂ} (C : Coord A (m * p) y D M N) :
    TendstoLocallyUniformlyOn (orb φ M D) (fun _ => z) atTop uhp ∧
      ∀ w ∈ uhp, ∃ r > 0, ∀ᶠ j in atTop, DifferentiableOn ℂ (orb φ M D j) (ball w r) :=
  by
  have hD := C.D_gt
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  obtain ⟨B, hB⟩ := H.φ_bdd
  have hM2 : ∀ᶠ w in 𝓝 0, ‖M w‖ < 2 :=
    C.M_an.continuousAt.norm.eventually_lt continuousAt_const
      (by rw [C.M_zero, H.y_norm]; norm_num)
  have hMd : ∀ᶠ w in 𝓝 0, DifferentiableAt ℂ M w :=
    C.M_an.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hloc :
    ∀ w ∈ uhp,
      ∃ r > 0,
        ∃ B : ℝ,
          ∀ᶠ j in atTop,
            DifferentiableOn ℂ (orb φ M D j) (ball w r) ∧
              ∀ w' ∈ ball w r, ‖orb φ M D j w'‖ ≤ B :=
    by
    intro w hw
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_uhp w hw
    refine ⟨min r 1, lt_min hr one_pos, B, ?_⟩
    filter_upwards [shrink_eventually hD w (hM2.and (hMd.and C.out))] with j hj
    have hout : ∀ w' ∈ ball w (min r 1), 1 < ‖M (((D : ℂ)⁻¹) ^ j * w')‖ := fun w' hw' =>
      (hj w' (ball_subset_ball (min_le_right _ _) hw')).2.2.1.2
        ((im_shrink hD j w').2 (hrU (ball_subset_ball (min_le_left _ _) hw')))
    refine
      ⟨fun w' hw' => ?_, fun w' hw' =>
        hB _ (hout w' hw') (hj w' (ball_subset_ball (min_le_right _ _) hw')).1⟩
    have h1 := (hj w' (ball_subset_ball (min_le_right _ _) hw')).2.1
    have h2 : DifferentiableAt ℂ φ (M (((D : ℂ)⁻¹) ^ j * w')) :=
      H.φ_diff.differentiableAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds (hout w' hw'))
    have h3 : DifferentiableAt ℂ (fun v : ℂ => ((D : ℂ)⁻¹) ^ j * v) w' := by fun_prop
    exact (h2.comp w' (h1.comp w' h3)).differentiableWithinAt
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨T, hT0, hTc, hT⟩ := H.exists_arc C
    have hTn : ∀ t ≥ T, ∀ j : ℕ, N (γ (t + j)) = ((D : ℂ)⁻¹) ^ j * N (γ t) :=
      by
      intro t ht j
      induction j with
      | zero => simp
      | succ j
        ih =>
        have := (hT (t + j) (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)).2.2
        push_cast
        rw [← add_assoc, this, ih, pow_succ]; ring
    let S : Set ℂ := (fun t => N (γ t)) '' Icc T (T + 1)
    have hSc : IsPreconnected S := isPreconnected_Icc.image _ (hTc.mono Icc_subset_Ici_self)
    have m0 : N (γ T) ∈ S := mem_image_of_mem _ (left_mem_Icc.2 (by linarith))
    have m1 : N (γ (T + 1)) ∈ S := mem_image_of_mem _ (right_mem_Icc.2 (by linarith))
    have hne : N (γ (T + 1)) ≠ N (γ T) := by
      intro h
      have h1 := (hT T le_rfl).2.2
      have h2 := (hT T le_rfl).2.1
      rw [h, eq_inv_mul_iff_mul_eq₀ hD0] at h1
      have h3 := congrArg Complex.im h1
      rw [im_ofReal_mul] at h3
      nlinarith
    have hacc := hSc.preperfect_of_nontrivial ⟨_, m1, _, m0, hne⟩ _ m0
    refine
      tendstoLocallyUniformlyOn_const isOpen_uhp ((convex_halfSpace_im_gt 0).isPreconnected)
        hloc (S := S) (x₀ := N (γ T)) (hT T le_rfl).2.1 (accPt_iff_frequently_nhdsNE.1 hacc)
        ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : Tendsto (fun j : ℕ => t + (j : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    refine (H.γ_land.comp h1).congr fun j => ?_
    have h2 := (hT (t + j) (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith [ht.1])).1
    simp only [Function.comp, orb]
    rw [← hTn t ht.1 j, h2]
  · obtain ⟨r, hr, B, h⟩ := hloc w hw
    exact ⟨r, hr, h.mono fun j hj => hj.1⟩

lemma CycleData.orb_mem (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) {w : ℂ} (hw : w ∈ uhp) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∃ t ∈ 𝓝 w, ∀ᶠ j in atTop, ∀ w' ∈ t, orb φ M D j w' ∈ V := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨t, ht, h⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 (H.tendsto_orb C).1 ε hε w hw
  rw [nhdsWithin_eq_nhds.2 (isOpen_uhp.mem_nhds hw)] at ht
  exact ⟨t, ht, h.mono fun j hj w' hw' => hb (by rw [mem_ball, dist_comm]; exact hj w' hw')⟩

/-- The points `Φ (D⁻ʲ w)` lie off `K`, `Θ` returns `M (D⁻ʲ w)`, and `F^{mp}` shifts `j`. -/
lemma CycleData.orb_step (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) {w : ℂ} (hw : w ∈ uhp) :
    ∃ t ∈ 𝓝 w, ∀ᶠ j in atTop, ∀ w' ∈ t, orb φ M D j w' ∉ K ∧
      Θ (orb φ M D j w') = M (((D : ℂ)⁻¹) ^ j * w') ∧
      F^[m * p] (orb φ M D (j + 1) w') = orb φ M D j w' := by
  have hD := C.D_gt
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  obtain ⟨t, ht, h1⟩ := H.orb_mem C hw (H.conj_iterate (m * p))
  have h2 := shrink_eventually hD w (C.out.and C.dyn)
  refine ⟨t ∩ (ball w 1 ∩ uhp), inter_mem ht (inter_mem (ball_mem_nhds _ one_pos)
    (isOpen_uhp.mem_nhds hw)), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h1, h2,
    (tendsto_add_atTop_nat 1).eventually h2] with j a1 a2 a3 w' hw'
  have b1 := (a2 w' hw'.2.1).1.1.2 ((im_shrink hD j w').2 hw'.2.2)
  have b2 := (a3 w' hw'.2.1).1.1.2 ((im_shrink hD _ w').2 hw'.2.2)
  have c1 := H.φ_notMem _ b1
  have c2 := H.φ_notMem _ b2
  refine ⟨c1, H.Θ_φ _ b1, ?_⟩
  obtain ⟨d1, d2⟩ := a1 w' hw'.1 c2
  have e1 : (D : ℂ) * (((D : ℂ)⁻¹) ^ (j + 1) * w') = ((D : ℂ)⁻¹) ^ j * w' := by
    rw [pow_succ]; field_simp
  have d3 : Θ (orb φ M D (j + 1) w') = M (((D : ℂ)⁻¹) ^ (j + 1) * w') := H.Θ_φ _ b2
  rw [d3, (a3 w' hw'.2.1).2, e1] at d2
  rw [← H.φ_Θ _ d1, d2]; rfl

/-- A linearizing coordinate `ψ` of `F^m` at `z`, with its inverse `χ`. -/
structure LinCoord (F : ℂ → ℂ) (m : ℕ) (z lam : ℂ) (ψ χ : ℂ → ℂ) : Prop where
  ψ_an : AnalyticAt ℂ ψ z
  ψ_z : ψ z = 0
  χ_an : AnalyticAt ℂ χ 0
  χ_zero : χ 0 = z
  χψ : ∀ᶠ u in 𝓝 z, χ (ψ u) = u
  dyn : ∀ᶠ u in 𝓝 z, ψ (F^[m] u) = lam * ψ u

lemma LinCoord.iterate {ψ χ : ℂ → ℂ} (hF : Continuous F) (hz : F^[m] z = z)
    (P : LinCoord F m z lam ψ χ) (n : ℕ) :
    ∀ᶠ u in 𝓝 z, ψ (F^[m * n] u) = lam ^ n * ψ u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz' : F^[m * n] z = z := by rw [Function.iterate_mul]; exact Function.iterate_fixed hz n
    have h1 : Tendsto F^[m * n] (𝓝 z) (𝓝 z) := by
      have := (hF.iterate (m * n)).tendsto z
      rwa [hz'] at this
    filter_upwards [ih, h1.eventually P.dyn] with u h2 h3
    rw [mul_add, mul_one, add_comm, Function.iterate_add_apply, h3, h2, pow_succ]; ring

/-- **Step 4.** The maps `λ^{pj} ψ (Φ (D⁻ʲ w))` stabilize locally. -/
theorem CycleData.exists_E (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) {ψ χ : ℂ → ℂ} (P : LinCoord F m z lam ψ χ) :
    ∃ E : ℂ → ℂ, ∀ w ∈ uhp, ∃ t ∈ 𝓝 w, ∀ᶠ j in atTop, ∀ w' ∈ t,
      E w' = (lam ^ p) ^ j * ψ (orb φ M D j w') := by
  have hstab : ∀ w ∈ uhp, ∃ t ∈ 𝓝 w, ∃ J : ℕ, ∀ j ≥ J, ∀ w' ∈ t,
      (lam ^ p) ^ j * ψ (orb φ M D j w') = (lam ^ p) ^ J * ψ (orb φ M D J w') := by
    intro w hw
    obtain ⟨t₁, ht₁, h1⟩ := H.orb_mem C hw (P.iterate H.F_diff.continuous H.z_fix p)
    obtain ⟨t₂, ht₂, h2⟩ := H.orb_step C hw
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and h2)
    refine ⟨t₁ ∩ t₂, inter_mem ht₁ ht₂, J, fun j hj w' hw' => ?_⟩
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [← ih]
      have a1 : ψ (F^[m * p] (orb φ M D (j + 1) w')) = lam ^ p * ψ (orb φ M D (j + 1) w') :=
        (hJ (j + 1) (by omega)).1 w' hw'.1
      rw [((hJ j hj).2 w' hw'.2).2.2] at a1
      rw [a1, pow_succ]; ring
  choose! t ht J hJ using hstab
  refine ⟨fun w => (lam ^ p) ^ (J w) * ψ (orb φ M D (J w) w), fun w hw =>
    ⟨t w ∩ uhp, inter_mem (ht w hw) (isOpen_uhp.mem_nhds hw), ?_⟩⟩
  filter_upwards [eventually_ge_atTop (J w)] with j hj w' hw'
  have h1 := hJ w hw _ (le_max_left (J w) (J w')) w' hw'.1
  have h2 := hJ w' hw'.2 _ (le_max_right (J w) (J w')) w' (mem_of_mem_nhds (ht w' hw'.2))
  have h3 := hJ w hw j hj w' hw'.1
  rw [h3, ← h1, h2]

/-- `E` is holomorphic without zeros and semiconjugates `w ↦ D w` to multiplication by `λᵖ`. -/
theorem CycleData.E_props (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) {ψ χ : ℂ → ℂ} (P : LinCoord F m z lam ψ χ) {E : ℂ → ℂ}
    (hE : ∀ w ∈ uhp, ∃ t ∈ 𝓝 w, ∀ᶠ j in atTop, ∀ w' ∈ t,
      E w' = (lam ^ p) ^ j * ψ (orb φ M D j w')) :
    DifferentiableOn ℂ E uhp ∧ (∀ w ∈ uhp, E w ≠ 0) ∧ ∀ w ∈ uhp, E (D * w) = lam ^ p * E w := by
  have hD := C.D_gt
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  have hl0 : lam ≠ 0 := fun h => by have := H.lam_gt; simp [h] at this; linarith
  refine ⟨fun w hw => ?_, fun w hw h0 => ?_, fun w hw => ?_⟩
  · obtain ⟨t, ht, h1⟩ := hE w hw
    obtain ⟨r, hr, h2⟩ := (H.tendsto_orb C).2 w hw
    obtain ⟨t₂, ht₂, h3⟩ := H.orb_mem C hw P.ψ_an.eventually_analyticAt
    obtain ⟨j, a1, a2, a3⟩ := (h1.and (h2.and h3)).exists
    have b1 := (a3 w (mem_of_mem_nhds ht₂)).differentiableAt
    have b2 := a2.differentiableAt (ball_mem_nhds w hr)
    exact (((b1.comp w b2).const_mul _).congr_of_eventuallyEq
      (eventually_of_mem ht a1)).differentiableWithinAt
  · obtain ⟨t, ht, h1⟩ := hE w hw
    obtain ⟨t₂, ht₂, h2⟩ := H.orb_mem C hw P.χψ
    obtain ⟨t₃, ht₃, h3⟩ := H.orb_step C hw
    obtain ⟨j, a1, a2, a3⟩ := (h1.and (h2.and h3)).exists
    have b1 := a1 w (mem_of_mem_nhds ht)
    have b2 : χ (ψ (orb φ M D j w)) = orb φ M D j w := a2 w (mem_of_mem_nhds ht₂)
    rw [h0, eq_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_ne_zero _ hl0))] at b1
    rw [b1, P.χ_zero] at b2
    exact (a3 w (mem_of_mem_nhds ht₃)).1 (b2 ▸ H.z_mem)
  · have hDw : (D : ℂ) * w ∈ uhp := by
      change 0 < ((D : ℂ) * w).im
      rw [im_ofReal_mul]; exact mul_pos (by linarith) hw
    obtain ⟨t, ht, h1⟩ := hE w hw
    obtain ⟨t₂, ht₂, h2⟩ := hE _ hDw
    obtain ⟨j, a1, a2⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually h2)).exists
    have e : orb φ M D (j + 1) (D * w) = orb φ M D j w := by
      simp only [orb]; congr 2; rw [pow_succ]; field_simp
    rw [a2 _ (mem_of_mem_nhds ht₂), e, a1 _ (mem_of_mem_nhds ht), pow_succ]; ring

end

/-! ## 7. Lemma 3.5(b): the rays have different directions -/

/-- A germ that commutes with `w ↦ D w`, `D > 1`, is linear. -/
lemma linear_of_commute {k : ℂ → ℂ} (hk : AnalyticAt ℂ k 0) (h0 : k 0 = 0) {D : ℝ} (hD : 1 < D)
    (hc : ∀ᶠ w in 𝓝 0, k (D * w) = D * k w) : ∀ᶠ w in 𝓝 0, k w = deriv k 0 * w := by
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  have hDn : ‖(D : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_lt_one_of_one_lt₀ hD
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hc
  refine eventually_of_mem (ball_mem_nhds _ hr) fun w hw => ?_
  have hmem : ∀ n : ℕ, ((D : ℂ)⁻¹) ^ n * w ∈ ball (0 : ℂ) r := fun n => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hDn.le)).trans_lt hw
  have h1 : ∀ n : ℕ, k w = (D : ℂ) ^ n * k (((D : ℂ)⁻¹) ^ n * w) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hb _ (hmem (n + 1))
      have e : (D : ℂ) * (((D : ℂ)⁻¹) ^ (n + 1) * w) = ((D : ℂ)⁻¹) ^ n * w := by
        rw [pow_succ]; field_simp
      rw [e] at this
      rw [ih, this, pow_succ]; ring
  have h2 : ∀ n : ℕ, k w = w * dslope k 0 (((D : ℂ)⁻¹) ^ n * w) := by
    intro n
    have := sub_smul_dslope k 0 (((D : ℂ)⁻¹) ^ n * w)
    simp only [sub_zero, h0, smul_eq_mul] at this
    rw [h1 n, ← this, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD0, one_pow, one_mul]
  have t1 : Tendsto (fun n : ℕ => ((D : ℂ)⁻¹) ^ n * w) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hDn).mul_const w
  have t2 := (((hk.dslope 0).continuousAt.tendsto.comp t1).const_mul w)
  rw [dslope_same] at t2
  rw [mul_comm]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr h2) t2

section
variable {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam y : ℂ} {γ : ℝ → ℂ} {R : ℤ → Set ℂ} {m p : ℕ} {a : ℤ}

/-- `F^{mi}` maps the ray `R j` near `z` into `R (j + i a)`. -/
lemma CycleData.ray_iterate (H : CycleData F Θ φ A K U z lam y γ R m p a) (i : ℕ) :
    ∀ᶠ u in 𝓝 z, u ∈ R 0 → F^[m * i] u ∈ R (i * a) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : F^[m * i] z = z := by
      rw [Function.iterate_mul]; exact Function.iterate_fixed H.z_fix i
    have h1 : Tendsto F^[m * i] (𝓝 z) (𝓝 z) := by
      have := (H.F_diff.continuous.iterate (m * i)).tendsto z
      rwa [hz] at this
    filter_upwards [ih, h1.eventually (H.R_perm (i * a))] with u h2 h3 hu
    rw [mul_add, mul_one, add_comm (m * i) m, Function.iterate_add_apply]
    have := h3.1 (h2 hu)
    convert this using 2; push_cast; ring

/-- **Lemma 3.5(b)**: if `A^{mi}` fixes the direction of a ray, then `p` divides `i`. So the `p`
rays have `p`
different directions, permuted by `A^m` as the rays by `F^m`. -/
theorem CycleData.dvd_of_fix (H : CycleData F Θ φ A K U z lam y γ R m p a) {i : ℕ}
    (hi : A^[m * i] y = y) : (p : ℤ) ∣ i := by
  obtain ⟨-, M, N, C⟩ := H.exists_coord
  set D := ‖deriv A^[m * p] y‖
  have hD := C.D_gt
  have hAi := (iterate_circle H.A_an H.A_circle (m * i) H.y_norm).1
  have tM := C.M_an.tendsto C.M_zero
  have tA : Tendsto A^[m * i] (𝓝 y) (𝓝 y) := hAi.tendsto hi
  have tN := C.N_an.tendsto C.N_y
  -- `A^{mi}` in the linearizing coordinate of `A^{mp}`
  let k : ℂ → ℂ := fun w => N (A^[m * i] (M w))
  have hka : AnalyticAt ℂ k 0 := C.N_an.comp_of_eq (hAi.comp_of_eq C.M_an C.M_zero) (by
    simp [C.M_zero, hi])
  have hk0 : k 0 = 0 := by simp only [k, C.M_zero, hi, C.N_y]
  have tk : Tendsto k (𝓝 0) (𝓝 0) := hka.tendsto hk0
  have hMk : ∀ᶠ w in 𝓝 0, M (k w) = A^[m * i] (M w) := (tA.comp tM).eventually C.MN
  have hcomm : ∀ᶠ w in 𝓝 0, k (D * w) = D * k w := by
    have tD : Tendsto (fun w : ℂ => (D : ℂ) * k w) (𝓝 0) (𝓝 0) := by
      simpa using tk.const_mul (D : ℂ)
    filter_upwards [hMk, C.dyn, tk.eventually C.dyn, tD.eventually C.NM] with w h1 h2 h3 h4
    simp only [k] at h1 h3 h4 ⊢
    rw [h1] at h3
    rw [← h2, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h3, h4]
  have hlin := linear_of_commute hka hk0 hD hcomm
  set c := deriv k 0
  -- the multiplier of `A^{mi}` is real
  have hcim : c.im = 0 := by
    have tR : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_ofReal.tendsto (0 : ℝ))
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨x, hx, h1, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and ((tR.eventually C.out).and
      ((tR.eventually hMk).and ((tR.eventually (tk.eventually C.out)).and
        (tR.eventually hlin))))).exists
    have h5 := h1.2.2 (by simp)
    have h6 := (iterate_circle H.A_an H.A_circle (m * i) h5).2
    rw [← h2, h3.2, h4, im_mul_ofReal] at h6
    exact (mul_eq_zero.1 h6).resolve_right (ne_of_gt hx)
  have hcre : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hcim])
  obtain ⟨T₀, hT₀, hTc, hT⟩ := H.exists_arc C
  have tW : Tendsto (fun t => N (γ t)) atTop (𝓝 0) := tN.comp H.γ_lim
  have hev := (H.γ_land.eventually (H.conj_iterate (m * i))).and
    ((H.γ_land.eventually (H.ray_iterate i)).and ((tW.eventually hMk).and
      ((tW.eventually hlin).and (tW.eventually (tk.eventually C.out)))))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  set T := max T₀ T₁
  -- the image of a point of the ray
  have himg : ∀ t ≥ T, M (c * N (γ t)) = A^[m * i] (γ t) ∧
      Θ (F^[m * i] (φ (γ t))) = A^[m * i] (γ t) ∧ F^[m * i] (φ (γ t)) ∉ K ∧
      F^[m * i] (φ (γ t)) ∈ R (i * a) ∧ 0 < (c * N (γ t)).im := by
    intro t ht
    have ht0 := le_of_max_le_left ht
    have hout := H.γ_out t (hT₀.trans ht0)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hT₁ t (le_of_max_le_right ht)
    obtain ⟨h6, h7⟩ := h1 (H.φ_notMem _ hout)
    rw [H.Θ_φ _ hout] at h7
    rw [(hT t ht0).1] at h3
    rw [h4] at h3 h5
    refine ⟨h3, h7, h6, h2 (H.γ_ray t (hT₀.trans ht0)), h5.1.1 ?_⟩
    rw [h3, ← h7]; exact H.Θ_norm _ h6
  have hcpos : 0 < c.re := by
    have h1 := (himg T le_rfl).2.2.2.2
    rw [hcre, im_ofReal_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 (hT T (le_max_left _ _)).2.1
  -- the ray meets its image
  have hWim : ∀ t ≥ T, 0 < (N (γ t)).im := fun t ht => (hT t (le_of_max_le_left ht)).2.1
  have hW0 : ∀ t ≥ T, N (γ t) ≠ 0 := fun t ht h => by have := hWim t ht; simp [h] at this
  obtain ⟨t, ht, t', ht', he⟩ := periodic_curve_meets_translate (s := fun t => log (N (γ t)))
    (T := T) (b := Real.log D)
    ((hTc.mono (Ici_subset_Ici.2 (le_max_left _ _))).clog fun t ht =>
      Or.inr (hWim t ht).ne') (Real.log_pos hD) (fun t ht => by
        have h1 : (D : ℂ)⁻¹ = ((D⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [(hT t (le_of_max_le_left ht)).2.2, h1, log_ofReal_mul (by positivity) (hW0 t ht),
          Real.log_inv]
        push_cast; ring) (Real.log c.re)
  have he' : N (γ t) = c * N (γ t') := by
    have h1 := congrArg exp he
    rw [exp_add, exp_log (hW0 t ht), exp_log (hW0 t' ht'), ← ofReal_exp, Real.exp_log hcpos,
      ← hcre] at h1
    rw [h1]; ring
  obtain ⟨g1, g2, g3, g4, -⟩ := himg t' ht'
  have h1 : γ t = Θ (F^[m * i] (φ (γ t'))) := by
    rw [g2, ← g1, ← he', (hT t (le_of_max_le_left ht)).1]
  have h2 : φ (γ t) = F^[m * i] (φ (γ t')) := by rw [h1, H.φ_Θ _ g3]
  have h3 : φ (γ t) ∈ R 0 := H.γ_ray t (hT₀.trans (le_of_max_le_left ht))
  have h4 : (p : ℤ) ∣ 0 - i * a := by
    by_contra hnd
    exact Set.disjoint_left.1 (H.R_disj 0 (i * a) hnd) h3 (h2 ▸ g4)
  rw [zero_sub, dvd_neg] at h4
  exact H.coprime.symm.dvd_of_dvd_mul_right h4

/-! ## 8. `E` embeds the cylinder in the torus -/

/-- **Step 4, injectivity**: `E w / E w' ∈ λ^ℤ` only if `w / w' ∈ D^ℤ`. -/
theorem CycleData.E_inj (H : CycleData F Θ φ A K U z lam y γ R m p a) {D : ℝ} {M N : ℂ → ℂ}
    (C : Coord A (m * p) y D M N) {ψ χ : ℂ → ℂ} (P : LinCoord F m z lam ψ χ) {E : ℂ → ℂ}
    (hE : ∀ w ∈ uhp, ∃ t ∈ 𝓝 w, ∀ᶠ j in atTop, ∀ w' ∈ t,
      E w' = (lam ^ p) ^ j * ψ (orb φ M D j w')) (hE0 : ∀ w ∈ uhp, E w ≠ 0) :
    ∀ w w' : ℂ, 0 < w.im → 0 < w'.im → ∀ j : ℤ, E w / E w' = lam ^ j →
      ∃ k : ℤ, w / w' = (D : ℂ) ^ k := by
  have hD := C.D_gt
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by linarith : D ≠ 0)
  have hl0 : lam ≠ 0 := fun h => by have := H.lam_gt; simp [h] at this; linarith
  have main : ∀ w ∈ uhp, ∀ w' ∈ uhp, ∀ n : ℕ, E w = lam ^ n * E w' →
      ∃ q : ℕ, w = (D : ℂ) ^ q * w' := by
    intro w hw w' hw' n he
    obtain ⟨t₁, ht₁, h1⟩ := hE w hw
    obtain ⟨t₂, ht₂, h2⟩ := hE w' hw'
    obtain ⟨t₃, ht₃, h3⟩ := H.orb_mem C hw P.χψ
    have hFz : Tendsto F^[m * n] (𝓝 z) (𝓝 z) := by
      have h := (H.F_diff.continuous.iterate (m * n)).tendsto z
      have hz : F^[m * n] z = z := by
        rw [Function.iterate_mul]; exact Function.iterate_fixed H.z_fix n
      rwa [hz] at h
    obtain ⟨t₄, ht₄, h4⟩ := H.orb_mem C hw' ((P.iterate H.F_diff.continuous H.z_fix n).and
      ((hFz.eventually P.χψ).and (H.conj_iterate (m * n))))
    obtain ⟨t₅, ht₅, h5⟩ := H.orb_step C hw
    obtain ⟨t₆, ht₆, h6⟩ := H.orb_step C hw'
    -- in the exterior coordinate one point is the image of the other under `A^{mn}`
    have hrel : ∀ᶠ j : ℕ in atTop,
        M (((D : ℂ)⁻¹) ^ j * w) = A^[m * n] (M (((D : ℂ)⁻¹) ^ j * w')) := by
      filter_upwards [h1, h2, h3, h4, h5, h6] with j a1 a2 a3 a4 a5 a6
      have b1 := a1 w (mem_of_mem_nhds ht₁)
      have b2 := a2 w' (mem_of_mem_nhds ht₂)
      have b3 : χ (ψ (orb φ M D j w)) = orb φ M D j w := a3 w (mem_of_mem_nhds ht₃)
      obtain ⟨b4, b5, b6⟩ := a4 w' (mem_of_mem_nhds ht₄)
      have b7 := a5 w (mem_of_mem_nhds ht₅)
      have b8 := a6 w' (mem_of_mem_nhds ht₆)
      have hψ : ψ (orb φ M D j w) = ψ (F^[m * n] (orb φ M D j w')) := by
        have hne := pow_ne_zero j (pow_ne_zero p hl0)
        rw [b4]; apply mul_left_cancel₀ hne
        rw [← b1, he, b2]; ring
      have hF : orb φ M D j w = F^[m * n] (orb φ M D j w') := by rw [← b3, hψ, b5]
      rw [← b7.2.1, ← b8.2.1, hF]
      exact (b6 b8.1).2
    have t0 : ∀ v : ℂ, Tendsto (fun j : ℕ => ((D : ℂ)⁻¹) ^ j * v) atTop (𝓝 0) := fun v => by
      have : ‖(D : ℂ)⁻¹‖ < 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact inv_lt_one_of_one_lt₀ hD
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul_const v
    have tM := C.M_an.tendsto C.M_zero
    have hAn := (iterate_circle H.A_an H.A_circle (m * n) H.y_norm).1
    have hfix : A^[m * n] y = y :=
      tendsto_nhds_unique ((hAn.continuousAt.tendsto.comp (tM.comp (t0 w'))).congr'
        (hrel.mono fun j hj => hj.symm)) (tM.comp (t0 w))
    obtain ⟨q, hq⟩ := H.dvd_of_fix hfix
    lift q to ℕ using by
      have hp : (0 : ℤ) < p := by exact_mod_cast H.p_pos
      by_contra hneg
      have : (p : ℤ) * q < 0 := mul_neg_of_pos_of_neg hp (not_le.1 hneg)
      omega
    have hnq : n = p * q := by exact_mod_cast hq
    refine ⟨q, ?_⟩
    -- iterates of `A^{mp}` in the coordinate
    have hit : ∀ q : ℕ, ∀ᶠ v in 𝓝 0, A^[m * (p * q)] (M v) = M ((D : ℂ) ^ q * v) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have tq : Tendsto (fun v : ℂ => (D : ℂ) ^ q * v) (𝓝 0) (𝓝 0) := by
          simpa using tendsto_id.const_mul ((D : ℂ) ^ q) (x := 𝓝 (0 : ℂ)) (f := fun v => v)
        filter_upwards [ih, tq.eventually C.dyn] with v h1 h2
        rw [show m * (p * (q + 1)) = m * p + m * (p * q) by ring, Function.iterate_add_apply, h1,
          h2, pow_succ]
        congr 1; ring
    obtain ⟨j, a1, a2, a3, a4⟩ := (hrel.and (((t0 w').eventually (hit q)).and
      (((t0 w).eventually C.NM).and ((t0 ((D : ℂ) ^ q * w')).eventually C.NM)))).exists
    rw [hnq, a2, show (D : ℂ) ^ q * (((D : ℂ)⁻¹) ^ j * w') = ((D : ℂ)⁻¹) ^ j * ((D : ℂ) ^ q * w')
      by ring] at a1
    rw [a1, a4] at a3
    exact (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hD0)) a3).symm
  intro w w' hw hw' j he
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hw0' : w' ≠ 0 := fun h => by simp [h] at hw'
  rw [div_eq_iff (hE0 w' hw')] at he
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · obtain ⟨q, hq⟩ := main w hw w' hw' n (by simpa using he)
    exact ⟨q, by rw [hq]; field_simp; simp⟩
  · obtain ⟨q, hq⟩ := main w' hw' w hw n (by rw [he]; simp [hl0])
    exact ⟨-q, by rw [hq, zpow_neg, zpow_natCast]; field_simp⟩

end

/-! ## 9. The counterclockwise order and the root of unity -/

/--
`B` lies below `C`: they are disjoint, and some point `c` of `C` can be joined to all sufficiently
high
points `c + i Y` by connected sets that avoid `B`. -/
def Below (B C : Set ℂ) : Prop :=
  Disjoint B C ∧
    ∃ c ∈ C,
      ∃ Y : ℝ,
        ∀ Y' ≥ Y, ∃ T : Set ℂ, IsPreconnected T ∧ Disjoint T B ∧ c ∈ T ∧ c + Y' * I ∈ T

/--
The curves `S j ⊆ ℂ \ {0}` (index modulo `p`) are in counterclockwise order around `0`: the
components
of their preimages under `exp` can be numbered `β j`, `j ∈ ℤ`, upwards, so that `β j` lies over `S
j` and
`β (j + p) = β j + 2πi`. -/
def CcwOrder (p : ℕ) (S : ℤ → Set ℂ) : Prop :=
  ∃ β : ℤ → Set ℂ,
    (∀ j, ∃ x, exp x ∈ S j ∧ β j = connectedComponentIn (exp ⁻¹' S j) x) ∧
      (∀ j x, exp x ∈ S j → ∃ n : ℤ, x ∈ β (j + n * p)) ∧
        (∀ j, β (j + p) = (fun x => x + 2 * π * I) '' β j) ∧
          ∀ i j, Below (β i) (β j) ↔ i < j

lemma Below.translate {B C : Set ℂ} (h : Below B C) (τ : ℂ) :
    Below ((fun x => x + τ) '' B) ((fun x => x + τ) '' C) := by
  have hinj : Function.Injective fun x : ℂ => x + τ := add_left_injective τ
  obtain ⟨h1, c, hc, Y, hY⟩ := h
  refine ⟨(disjoint_image_iff hinj).2 h1, c + τ, mem_image_of_mem _ hc, Y, fun Y' hY' => ?_⟩
  obtain ⟨T, t1, t2, t3, t4⟩ := hY Y' hY'
  exact ⟨(fun x => x + τ) '' T, t1.image _ (by fun_prop), (disjoint_image_iff hinj).2 t2,
    mem_image_of_mem _ t3, ⟨_, t4, by ring⟩⟩

lemma image_add_add (B : Set ℂ) (σ τ : ℂ) :
    (fun x => x + τ) '' ((fun x => x + σ) '' B) = (fun x => x + (σ + τ)) '' B := by
  rw [image_image]; simp only [add_assoc]

lemma below_translate_iff {B C : Set ℂ} (τ : ℂ) :
    Below ((fun x => x + τ) '' B) ((fun x => x + τ) '' C) ↔ Below B C := by
  refine ⟨fun h => ?_, fun h => h.translate τ⟩
  have := h.translate (-τ)
  rw [image_add_add, image_add_add, add_neg_cancel] at this
  simpa only [add_zero, image_id'] using this

/-- Translations map components to components. -/
lemma component_translate {P Q : Set ℂ} {τ : ℂ} (h : ∀ x, x ∈ P ↔ x + τ ∈ Q) {x : ℂ} (hx : x ∈ P) :
    (fun x => x + τ) '' connectedComponentIn P x = connectedComponentIn Q (x + τ) := by
  have h1 := (Homeomorph.addRight τ).image_connectedComponentIn hx
  have h2 : (Homeomorph.addRight τ) '' P = Q := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (h u).1 hu
    · intro hv
      exact ⟨v - τ, (h _).2 (by simpa using hv), by simp⟩
  rw [h2] at h1
  exact h1

/-- **The integer in Proposition 3.7.** If the curves `S j` are in counterclockwise order,
multiplication by `λ` maps `S j` to `S (j + a)`, and the translation by `ν`, `exp ν = λᵖ`,
preserves a component
over `S 0`, then `ν` is a value of `p log λ - 2πi a`. -/
theorem nu_eq_of_ccw {p : ℕ} (hp : 0 < p) {a : ℤ} {S : ℤ → Set ℂ} (hS : CcwOrder p S)
    (hper : ∀ j, S (j + p) = S j) {lam : ℂ} (hl : lam ≠ 0)
    (hmul : ∀ j v, v ∈ S j ↔ lam * v ∈ S (j + a)) {ν : ℂ} (hν : exp ν = lam ^ p) {x₀ : ℂ}
    (hx₀ : exp x₀ ∈ S 0) (hcomp : x₀ + ν ∈ connectedComponentIn (exp ⁻¹' S 0) x₀) :
    ∃ k : ℤ, ν = p * (log lam + 2 * π * I * k) - 2 * π * I * a := by
  obtain ⟨β, b1, b2, b3, b4⟩ := hS
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  -- index shifts
  have hperZ : ∀ n j : ℤ, S (j + n * p) = S j := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => intro j; rw [← ih j, ← hper (j + n * p)]; congr 1; ring
    | pred n ih => intro j; rw [← ih j, ← hper (j + (-n - 1) * p)]; congr 1; ring
  have b3Z : ∀ n j : ℤ, β (j + n * p) = (fun x => x + 2 * π * I * n) '' β j := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro j
      rw [show j + ((n : ℤ) + 1) * p = j + n * p + p by ring, b3, ih, image_add_add]
      congr 1; ext x; push_cast; ring
    | pred n ih =>
      intro j
      have h1 := b3 (j + (-n - 1) * p)
      rw [show j + (-(n : ℤ) - 1) * p + p = j + -n * p by ring, ih] at h1
      have h2 := congrArg (fun B => (fun x : ℂ => x + -(2 * π * I)) '' B) h1
      simp only [image_add_add] at h2
      simp only [add_neg_cancel, add_zero, image_id'] at h2
      rw [← h2]
      congr 1; ext x; push_cast; ring
  have βinj : ∀ i j, β i = β j → i = j := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · have := (b4 i j).2 h1; rw [h] at this; exact absurd ((b4 j j).1 this) (lt_irrefl _)
    · exact h1
    · have := (b4 j i).2 h1; rw [h] at this; exact absurd ((b4 j j).1 this) (lt_irrefl _)
  -- a component over `S j` that contains `x` is `β i` for some `i ≡ j`
  have hβ : ∀ j x, exp x ∈ S j → ∃ n : ℤ, connectedComponentIn (exp ⁻¹' S j) x = β (j + n * p) := by
    intro j x hx
    obtain ⟨n, hn⟩ := b2 j x hx
    obtain ⟨x', -, hx'⟩ := b1 (j + n * p)
    rw [hperZ] at hx'
    refine ⟨n, ?_⟩
    rw [hx'] at hn ⊢
    exact (connectedComponentIn_eq hn).symm
  -- a translation compatible with the curves permutes the `β j`
  have hshift : ∀ (τ : ℂ) (c : ℤ), (∀ j v, v ∈ S j ↔ exp τ * v ∈ S (j + c)) →
      ∀ j, ∃ n : ℤ, (fun x => x + τ) '' β j = β (j + c + n * p) := by
    intro τ c h j
    obtain ⟨x, hx, hx'⟩ := b1 j
    have hP : ∀ x, x ∈ exp ⁻¹' S j ↔ x + τ ∈ exp ⁻¹' S (j + c) := fun x => by
      simp only [mem_preimage]; rw [h j, exp_add, mul_comm]
    rw [hx', component_translate hP hx]
    exact hβ _ _ ((hP x).1 hx)
  set Λ := log lam
  have hΛ : exp Λ = lam := exp_log hl
  choose f hf using hshift Λ a (by rw [hΛ]; exact hmul)
  choose g hg using hshift (-Λ) (-a) (fun j v => by
    rw [hmul (j + -a), exp_neg, hΛ, mul_inv_cancel_left₀ hl, neg_add_cancel_right])
  let f' : ℤ → ℤ := fun j => j + a + f j * p
  let g' : ℤ → ℤ := fun j => j + -a + g j * p
  have hfg : ∀ j, f' (g' j) = j := fun j => βinj _ _ (by
    have h1 := hf (g' j)
    rw [← hg j, image_add_add] at h1
    simpa using h1.symm)
  have hmono : ∀ i j, f' i < f' j ↔ i < j := fun i j => by
    rw [← b4, ← b4, ← hf i, ← hf j]; exact below_translate_iff _
  have hsucc : ∀ j, f' (j + 1) = f' j + 1 := by
    intro j
    have h1 := (hmono j (j + 1)).2 (by omega)
    have h2 : j < g' (f' j + 1) := by rw [← hmono, hfg]; omega
    have h3 : ¬ f' j + 1 < f' (j + 1) := by
      intro h
      rw [← hfg (f' j + 1), hmono] at h
      omega
    omega
  have hconst : ∀ j, f' j = j + f' 0 := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ n ih => rw [hsucc, ih]; ring
    | pred n ih =>
      have := hsucc (-n - 1)
      rw [sub_add_cancel, ih] at this
      omega
  set c := f' 0
  have hiter : ∀ (k : ℕ) (j : ℤ), (fun x => x + k * Λ) '' β j = β (j + k * c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j
      have h1 : (fun x => x + Λ) '' β (j + k * c) = β (f' (j + k * c)) := hf _
      rw [← ih j, image_add_add, hconst] at h1
      rw [show ((k + 1 : ℕ) : ℂ) * Λ = k * Λ + Λ by push_cast; ring, h1]
      congr 1; push_cast; ring
  -- the component through `x₀`
  obtain ⟨n₀, hn₀⟩ := hβ 0 x₀ hx₀
  have hmulk : ∀ (k : ℕ) v, v ∈ S 0 ↔ lam ^ k * v ∈ S (k * a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [ih, hmul, pow_succ', mul_assoc]
      congr! 2; push_cast; ring
  have hmulp : ∀ v, v ∈ S 0 ↔ exp ν * v ∈ S 0 := fun v => by
    rw [hν, hmulk p v, ← hperZ a 0]; congr! 2; ring
  have hfixν : (fun x => x + ν) '' β (0 + n₀ * p) = β (0 + n₀ * p) := by
    have hP : ∀ x, x ∈ exp ⁻¹' S 0 ↔ x + ν ∈ exp ⁻¹' S 0 := fun x => by
      simp only [mem_preimage]; rw [hmulp, exp_add, mul_comm]
    rw [← hn₀, component_translate hP hx₀]
    exact (connectedComponentIn_eq hcomp).symm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ν = p * Λ + n * (2 * π * I) := by
    rw [← exp_eq_exp_iff_exists_int, hν, exp_natCast_mul, hΛ]
  have h1 := hiter p (0 + n₀ * p)
  have h2 := b3Z n (0 + n₀ * p + p * c)
  rw [← h1, image_add_add, show (p : ℂ) * Λ + 2 * π * I * n = ν by rw [hn]; ring, hfixν] at h2
  have h3 := βinj _ _ h2
  have h4 : (p : ℤ) * (n + c) = 0 := by linear_combination h3
  have h5 : n + c = 0 := (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast hp.ne')
  have h6 : c = a + f 0 * p := by simp [c, f']
  refine ⟨-f 0, ?_⟩
  have h7 : (n : ℂ) = -(a + f 0 * p) := by
    have : n = -(a + f 0 * p) := by omega
    rw [this]; push_cast; ring
  rw [hn, h7]; push_cast; ring

/--
The full curve in the linearizing plane that belongs to a germ of curve `R` at `z`, invariant under
multiplication by `κ`: the points `v` such that `χ (κ⁻ᵏ v)` lies in `R` for all large `k`.
-/
def linRay (χ : ℂ → ℂ) (κ : ℂ) (R : Set ℂ) : Set ℂ :=
  {v | ∀ᶠ k : ℕ in atTop, χ (κ⁻¹ ^ k * v) ∈ R}

/-! ## 10. Proposition 3.7 -/

section
variable {F Θ φ A : ℂ → ℂ} {K U : Set ℂ} {z lam y : ℂ} {γ : ℝ → ℂ} {R : ℤ → Set ℂ} {m p : ℕ} {a : ℤ}

/-- The local inverse of the Poincaré germ is a linearizing coordinate. -/
lemma exists_linCoord {χ : ℂ → ℂ}
    (h1 : AnalyticAt ℂ χ 0) (h2 : χ 0 = z) (h3 : HasDerivAt χ 1 0)
    (h4 : ∀ᶠ v in 𝓝 0, F^[m] (χ v) = χ (lam * v)) : ∃ ψ, LinCoord F m z lam ψ χ := by
  obtain ⟨ψ, p1, p2, -, p4, p5⟩ := exists_local_inverse h1 h2 h3 one_ne_zero
  have tψ := p1.tendsto p2
  refine ⟨ψ, p1, p2, h1, h2, p5, ?_⟩
  have tl : Tendsto (fun u => lam * ψ u) (𝓝 z) (𝓝 0) := by simpa using tψ.const_mul lam
  filter_upwards [p5, tψ.eventually h4, tl.eventually p4] with u a1 a2 a3
  rw [a1] at a2
  rw [a2, a3]

lemma exp_mem_uhp {s : ℂ} (hs : s ∈ MLC.Cyl.strip) : exp s ∈ uhp := by
  change 0 < (exp s).im
  rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)

/-- **Steps 1–5**: all hypotheses about `E` and `ℓ` of `MLC.Cyl.multiplier_bound` hold. The last
two clauses
record the ray: `P` is a connected set of values of `ℓ`, over the linearized ray, that joins `x₀`
to `x₀ - ν`
for the period `ν` of `ℓ`. -/
theorem CycleData.exists_E_log (H : CycleData F Θ φ A K U z lam y γ R m p a) {χ : ℂ → ℂ}
    (h1 : AnalyticAt ℂ χ 0) (h2 : χ 0 = z) (h3 : HasDerivAt χ 1 0)
    (h4 : ∀ᶠ v in 𝓝 0, F^[m] (χ v) = χ (lam * v)) :
    ∃ E ℓ : ℂ → ℂ, (∀ w : ℂ, 0 < w.im → E w ≠ 0) ∧
      (∀ w : ℂ, 0 < w.im → E ((‖deriv A^[m * p] y‖ : ℝ) * w) = lam ^ p * E w) ∧
      (∀ w w' : ℂ, 0 < w.im → 0 < w'.im → ∀ j : ℤ, E w / E w' = lam ^ j →
        ∃ k : ℤ, w / w' = ((‖deriv A^[m * p] y‖ : ℝ) : ℂ) ^ k) ∧
      DifferentiableOn ℂ ℓ MLC.Cyl.strip ∧ (∀ s ∈ MLC.Cyl.strip, exp (ℓ s) = E (exp s)) ∧
      ∃ s ∈ MLC.Cyl.strip, ∃ P : Set ℂ, IsPreconnected P ∧
        P ⊆ exp ⁻¹' linRay χ (lam ^ p) (R 0) ∧ ℓ s ∈ P ∧
        ℓ (s - Real.log ‖deriv A^[m * p] y‖) ∈ P := by
  obtain ⟨-, M, N, C⟩ := H.exists_coord
  obtain ⟨ψ, P⟩ := exists_linCoord h1 h2 h3 h4
  obtain ⟨E, hE⟩ := H.exists_E C P
  obtain ⟨e1, e2, e3⟩ := H.E_props C P hE
  have hl0 : lam ≠ 0 := fun h => by have := H.lam_gt; simp [h] at this; linarith
  set D := ‖deriv A^[m * p] y‖
  have hD := C.D_gt
  have hpi := Real.pi_pos
  have hconv : Convex ℝ MLC.Cyl.strip := (convex_Ioo 0 π).linear_preimage Complex.imLm
  have hs0 : ((π / 2 : ℝ) * I : ℂ) ∈ MLC.Cyl.strip := by constructor <;> simp <;> linarith
  obtain ⟨ℓ, l1, l2⟩ := exists_log MLC.Cyl.isOpen_strip hconv ⟨_, hs0⟩
    (f := fun s => E (exp s)) (e1.comp differentiable_exp.differentiableOn fun s hs => exp_mem_uhp
        hs)
    fun s hs => e2 _ (exp_mem_uhp hs)
  obtain ⟨T, hT0, hTc, hT⟩ := H.exists_arc C
  have hlog : ∀ t ≥ T, log (N (γ t)) ∈ MLC.Cyl.strip := fun t ht => by
    have him := (hT t ht).2.1
    constructor
    · rw [log_im]
      exact lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h =>
        him.ne' (arg_eq_zero_iff.1 h.symm).2
    · rw [log_im]
      exact lt_of_le_of_ne (arg_le_pi _) fun h => him.ne' (arg_eq_pi_iff.1 h).2
  have hne : ∀ t ≥ T, N (γ t) ≠ 0 := fun t ht h => by have := (hT t ht).2.1; simp [h] at this
  have hTn : ∀ t ≥ T, ∀ j : ℕ, N (γ (t + j)) = ((D : ℂ)⁻¹) ^ j * N (γ t) := by
    intro t ht j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hT (t + j) (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)).2.2
      push_cast
      rw [← add_assoc, this, ih, pow_succ]; ring
  have hray : ∀ t ≥ T, E (N (γ t)) ∈ linRay χ (lam ^ p) (R 0) := by
    intro t ht
    have hw : N (γ t) ∈ uhp := (hT t ht).2.1
    obtain ⟨t₁, ht₁, a1⟩ := hE _ hw
    obtain ⟨t₂, ht₂, a2⟩ := H.orb_mem C hw P.χψ
    change ∀ᶠ k : ℕ in atTop, χ (((lam ^ p)⁻¹) ^ k * E (N (γ t))) ∈ R 0
    filter_upwards [a1, a2] with k b1 b2
    have b3 := b1 _ (mem_of_mem_nhds ht₁)
    have b4 : χ (ψ (orb φ M D k (N (γ t)))) = orb φ M D k (N (γ t)) := b2 _ (mem_of_mem_nhds ht₂)
    rw [b3, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hl0), one_pow, one_mul, b4]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [orb]
    rw [← hTn t ht k, (hT (t + k) (by linarith)).1]
    exact H.γ_ray _ (by linarith)
  refine ⟨E, ℓ, e2, e3, H.E_inj C P hE e2, l1, l2, log (N (γ T)), hlog T le_rfl,
    (fun t => ℓ (log (N (γ t)))) '' Icc T (T + 1), ?_, ?_, ?_, ?_⟩
  · refine isPreconnected_Icc.image _ ?_
    have c1 : ContinuousOn (fun t => log (N (γ t))) (Icc T (T + 1)) :=
      (hTc.mono Icc_subset_Ici_self).clog fun t ht => Or.inr (hT t ht.1).2.1.ne'
    exact l1.continuousOn.comp c1 fun t ht => hlog t ht.1
  · rintro _ ⟨t, ht, rfl⟩
    simp only [mem_preimage]
    rw [l2 _ (hlog t ht.1), exp_log (hne t ht.1)]
    exact hray t ht.1
  · exact mem_image_of_mem _ (left_mem_Icc.2 (by linarith))
  · refine ⟨T + 1, right_mem_Icc.2 (by linarith), ?_⟩
    have g1 : (D : ℂ)⁻¹ = ((D⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    simp only
    rw [(hT T le_rfl).2.2, g1, log_ofReal_mul (by positivity) (hne T le_rfl), Real.log_inv]
    congr 1; push_cast; ring

/-- `log D ≤ m p (12π+1)(1+L)`, from the bound of Lemma 3.4 on the circle. -/
lemma CycleData.log_D_le (H : CycleData F Θ φ A K U z lam y γ R m p a) {L : ℝ}
    (h0 : ∀ w : ℂ, ‖w‖ = 1 → 0 < ‖deriv A w‖)
    (hL : ∀ w : ℂ, ‖w‖ = 1 → Real.log ‖deriv A w‖ ≤ (12 * π + 1) * (1 + L)) :
    Real.log ‖deriv A^[m * p] y‖ ≤ (m * p : ℕ) * ((12 * π + 1) * (1 + L)) := by
  obtain ⟨-, d, hd, -, h⟩ := MLC.Harnack.log_deriv_iterate_le
    (fun w hw => (H.A_an w hw).differentiableAt) H.A_circle h0 hL (m * p) H.y_norm
  rw [hd.deriv]; exact h

/-- **Proposition 3.7** of [Jas26b], with `C = 24π + 2`. `χ` is the inverse of the linearizing
coordinate of
`F^m` at `z` (it exists by `koenigs_inverse`), and `hccw` says that the rays `R 0, …, R (p-1)`
land at `z` in
counterclockwise order. The bound `hL` is the conclusion of Lemma 3.4
(`MLC.Harnack.lemma_3_4_of_annulus`). -/
theorem CycleData.prop_3_7 (H : CycleData F Θ φ A K U z lam y γ R m p a) {χ : ℂ → ℂ}
    (h1 : AnalyticAt ℂ χ 0) (h2 : χ 0 = z) (h3 : HasDerivAt χ 1 0)
    (h4 : ∀ᶠ v in 𝓝 0, F^[m] (χ v) = χ (lam * v))
    (hccw : CcwOrder p fun j => linRay χ (lam ^ p) (R j)) {D : ℝ} (hD : D = ‖deriv A^[m * p] y‖) :
    deriv A^[m * p] y = D ∧ 1 < D ∧
    (∃ (ν : ℂ) (k : ℤ), ν = p * (log lam + 2 * π * I * k) - 2 * π * I * a ∧
      ‖ν‖ ^ 2 ≤ 2 * Real.log ‖lam‖ * Real.log D) ∧
    ∀ L : ℝ, (∀ w : ℂ, ‖w‖ = 1 → 0 < ‖deriv A w‖) →
      (∀ w : ℂ, ‖w‖ = 1 → Real.log ‖deriv A w‖ ≤ (12 * π + 1) * (1 + L)) →
      ‖lam - exp (2 * π * I * (a / p))‖ ≤ Real.exp ((24 * π + 2) * m * (1 + L) / p) - 1 := by
  have hl0 : lam ≠ 0 := fun h => by have := H.lam_gt; simp [h] at this; linarith
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast H.p_pos.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast H.p_pos
  subst hD
  obtain ⟨E, ℓ, e1, e2, e3, e4, e5, s, hs, P, p1, p2, p3, p4⟩ := H.exists_E_log h1 h2 h3 h4
  obtain ⟨ν, hν1, hν2, hν3⟩ := MLC.Cyl.lemma_3_6 H.expand H.lam_gt p e1 e2 e3 e4 e5
  set b := Real.log ‖deriv A^[m * p] y‖
  have hs' : s - b ∈ MLC.Cyl.strip := by simpa [MLC.Cyl.strip] using hs
  have hshift : ℓ s = ℓ (s - b) + ν := by
    have := hν1 _ hs'; rwa [sub_add_cancel] at this
  -- the linearized rays are permuted by multiplication by `λ`
  have hκ : ‖(lam ^ p)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pow]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ H.lam_gt H.p_pos.ne')
  have hmul : ∀ j v, v ∈ linRay χ (lam ^ p) (R j) ↔ lam * v ∈ linRay χ (lam ^ p) (R (j + a)) := by
    intro j v
    have t0 : Tendsto (fun k : ℕ => ((lam ^ p)⁻¹) ^ k * v) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκ).mul_const v
    refine eventually_congr ?_
    filter_upwards [t0.eventually h4, ((h1.tendsto h2).comp t0).eventually (H.R_perm j)]
        with k a1 a2
    simp only [Function.comp] at a2
    rw [a2, a1]; congr! 2; ring
  obtain ⟨k, hk⟩ := nu_eq_of_ccw H.p_pos hccw (fun j => by simp only [H.R_per]) hl0 hmul hν2
    (x₀ := ℓ (s - b)) (p2 p4) (by rw [← hshift]; exact p1.subset_connectedComponentIn p4 p2 p3)
  refine ⟨H.exists_coord.1, H.expand, ⟨ν, k, hk, hν3⟩, fun L h0 hL => ?_⟩
  have hre : p * Real.log ‖lam‖ = ν.re := by
    have := congrArg (fun z => Real.log ‖z‖) hν2
    simp only [Complex.norm_exp, Real.log_exp, norm_pow, Real.log_pow] at this
    exact this.symm
  have hb := MLC.Cyl.nu_bound hpr (Real.log_pos H.expand).le hν3 hre
  have hζn : ‖exp (2 * π * I * (a / p))‖ = 1 := by
    have : (2 * π * I * (a / p) : ℂ) = ((2 * π * (a / p) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have hlam : lam = exp (2 * π * I * (a / p)) * exp (ν / p) := by
    have : 2 * π * I * (a / p) + ν / p = log lam + k * (2 * π * I) := by
      rw [hk]; field_simp; ring
    rw [← exp_add, this, exp_add, exp_log hl0, exp_int_mul_two_pi_mul_I, mul_one]
  have hle : ‖ν / p‖ ≤ (24 * π + 2) * m * (1 + L) / p := by
    rw [norm_div, Complex.norm_natCast]
    gcongr
    refine hb.trans ?_
    rw [div_le_iff₀ hpr]
    have := H.log_D_le h0 hL
    push_cast at this
    linarith
  calc ‖lam - exp (2 * π * I * (a / p))‖
      = ‖exp (ν / p) - 1‖ := by
        conv_lhs => rw [hlam]
        rw [show exp (2 * π * I * (a / p)) * exp (ν / p) - exp (2 * π * I * (a / p))
          = exp (2 * π * I * (a / p)) * (exp (ν / p) - 1) by ring, norm_mul, hζn, one_mul]
    _ ≤ Real.exp ‖ν / p‖ - 1 := by
        simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (ν / p) 1
    _ ≤ _ := by gcongr

/-- **Proposition 3.7 joined to Lemma 3.4**: `F` is a polynomial with the data
`MLC.Harnack.Return` and an annulus
of modulus `π / L` around `K` (`MLC.Harnack.Annulus`). `hA0`, that `A` has no critical point on
the circle, is ACCEPTED
(`A` is an unbranched covering of the circle). -/
theorem prop_3_7_of_annulus {f : Polynomial ℂ} {K E V V' U : Set ℂ} {Θ φ A B q g : ℂ → ℂ} {ρ L : ℝ}
    (Q : MLC.Harnack.Return f K E V V' Θ A B ρ) (hL : 0 < L)
    (Ann : MLC.Harnack.Annulus K E V Θ q g (2 * π ^ 2 / L))
    (H : CycleData (fun w => f.eval w) Θ φ A K U z lam y γ R m p a)
    (hA0 : ∀ w : ℂ, ‖w‖ = 1 → deriv A w ≠ 0) {χ : ℂ → ℂ}
    (h1 : AnalyticAt ℂ χ 0) (h2 : χ 0 = z) (h3 : HasDerivAt χ 1 0)
    (h4 : ∀ᶠ v in 𝓝 0, (fun w => f.eval w)^[m] (χ v) = χ (lam * v))
    (hccw : CcwOrder p fun j => linRay χ (lam ^ p) (R j)) :
    ‖lam - exp (2 * π * I * (a / p))‖ ≤ Real.exp ((24 * π + 2) * m * (1 + L) / p) - 1 :=
  (H.prop_3_7 h1 h2 h3 h4 hccw rfl).2.2.2 L (fun w hw => norm_pos_iff.2 (hA0 w hw))
    fun _ hw => MLC.Harnack.lemma_3_4_of_annulus Q hL Ann hw

end

/-! ## 11. Sanity check: `F = w²`, `K` the closed unit disk, `z = 1` with the ray `(1, ∞)`

Here `m = p = 1`, `a = 0`, `λ = D = 2` and `χ = exp`. All hypotheses of `CycleData.prop_3_7` hold.
-/

end MLC.Lin
