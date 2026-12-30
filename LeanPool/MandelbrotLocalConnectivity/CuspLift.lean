/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit

/-! # Lifts to the cusp coverings, for [Jas26b, Section 6]

`Y` is a plane domain with an isolated puncture `w`, `p` its universal covering by `ℍ` normalized
at `w` (`FinOrb.Cusp`), and `B` a
univalent map of the disk with `B 0 = w` into `Y ∪ {w}` (the inverse of the internal coordinate of
a basin).
* `exists_form`: a bounded periodic function is a function of `e(z)`.
* `exists_L`: `B ∘ e` lifts to `L z = z + τ (e z)`, `Im τ ≥ 0`.
* `exists_foot`: if `B` has a radial limit at `1` in `Y`, then `L (i s)` has a limit in `ℍ` as `s
  → 0`.
* `inverse_lift`: an inverse lift `J` with `J a = a'` maps `L z` to `L' (z / e)`, and has the form
  `z / e + h (e (z / e))`. -/

@[expose] public section

open Set Filter Topology Metric Complex UpperHalfPlane
open scoped Real ComplexConjugate

namespace MLC.FinOrb

lemma exists_form {K : ℍ → ℂ} (hK : Hol K) (hp : ∀ z, K (tr 1 z) = K z) {H M : ℝ}
    (hb : ∀ z : ℍ, H < z.im → ‖K z‖ ≤ M) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ ∀ z : ℍ, K z = h (ee z) :=
  by
  have hvp : ∀ z : ℍ, K (((1 : ℝ)) +ᵥ z) = K z := fun z =>
    by
    have e0 : tr 1 z = (1 : ℝ) +ᵥ z := by simp [tr]
    rw [← e0]; exact hp z
  have hper := UpperHalfPlane.periodic_comp_ofComplex (h := 1) hvp
  set V := Function.Periodic.cuspFunction 1 (K ∘ UpperHalfPlane.ofComplex)
  have hVv : ∀ z : ℍ, K z = V (ee z) := fun z =>
    by
    rw [← ee_eq]
    exact ((Function.Periodic.eq_cuspFunction one_ne_zero hper z).trans (by simp)).symm
  have hIinf : ∀ᶠ z in comap Complex.im atTop, max H 0 < z.im :=
    tendsto_comap.eventually_gt_atTop _
  have hId :
    ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ (K ∘ UpperHalfPlane.ofComplex) z :=
    hIinf.mono fun z hz => hK ⟨z, (le_max_right _ _).trans_lt hz⟩
  have hbd : BoundedAtFilter (comap Complex.im atTop) (K ∘ UpperHalfPlane.ofComplex) :=
    by
    refine Asymptotics.IsBigO.of_bound M (hIinf.mono fun z hz => ?_)
    have hz0 : 0 < z.im := (le_max_right _ _).trans_lt hz
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
    simpa using hb ⟨z, hz0⟩ ((le_max_left _ _).trans_lt hz)
  refine ⟨V, fun t ht => DifferentiableAt.differentiableWithinAt ?_, hVv⟩
  rcases eq_or_ne t 0 with rfl | h0
  · exact Function.Periodic.differentiableAt_cuspFunction_zero one_pos hper hId hbd
  · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
    rw [← ee_eq]
    exact Function.Periodic.differentiableAt_cuspFunction one_ne_zero hper (hK z)

lemma ee_add (z v : ℂ) : ee (z + v) = ee z * ee v := by
  rw [ee, ee, ee, ← exp_add]; ring_nf

/-- a self-map of `ℍ` of the form `z + h (e z)` moves points up -/
lemma form_im {J : ℍ → ℍ} {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hJ : ∀ z : ℍ, (J z : ℂ) = z + h (ee z)) : ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (h t).im :=
  by
  have hre0 : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → 0 ≤ (h t).im :=
    by
    set W : ℂ → ℂ := fun t => t * ee (h t)
    have hWm : MapsTo W (ball 0 1) (closedBall 0 1) := fun t ht =>
      by
      rcases eq_or_ne t 0 with rfl | h0
      · simp [W]
      · obtain ⟨z, rfl⟩ := exists_ee h0 (by simpa using ht)
        have : W (ee z) = ee (J z) := by rw [hJ, ee_add]
        rw [this]; exact ball_subset_closedBall (ee_mem _)
    intro t ht h0
    have e1 :=
      norm_le_norm_of_mapsTo_ball (f := W) (z := t)
        (differentiableOn_id.mul (differentiable_ee.comp_differentiableOn hd)) hWm
        (by simp [W]) (by simpa using ht)
    rw [norm_mul, norm_ee] at e1
    have e2 : Real.exp (-(2 * π * (h t).im)) ≤ 1 :=
      by
      by_contra hcon
      push Not at hcon
      nlinarith [norm_pos_iff.2 h0]
    rw [Real.exp_le_one_iff] at e2
    have := Real.pi_pos
    by_contra! h3
    nlinarith [mul_pos_of_neg_of_neg h3 (neg_lt_zero.2 this)]
  intro t ht
  rcases eq_or_ne t 0 with rfl | h0
  · have h1 : ContinuousAt h 0 :=
      (hd.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    have e1 : Tendsto (fun t => (h t).im) (𝓝[≠] 0) (𝓝 (h 0).im) :=
      (Complex.continuous_im.continuousAt.comp h1).tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto e1 ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with t h1 h2
    exact hre0 t h2 h1
  · exact hre0 t (by simpa using ht) h0

lemma im_nhds {H : ℝ} {z : ℍ} (hz : H < z.im) : ∀ᶠ z' : ℍ in 𝓝 z, H < z'.im :=
  UpperHalfPlane.continuous_im.continuousAt.eventually_const_lt hz

/-- a lift that has the form `z + U (e z)` high up has it everywhere -/
lemma form_of_high {L : ℍ → ℍ} (hL : Hol (up L)) {U : ℂ → ℂ} {ρ M : ℝ} (_hρ : 0 < ρ)
    (hU : DifferentiableOn ℂ U (ball 0 ρ)) (hM : ∀ t ∈ ball (0 : ℂ) ρ, ‖U t‖ ≤ M) {H : ℝ}
    (hH : 0 < H) (hs : ∀ z : ℂ, H < z.im → ‖ee z‖ < ρ) {z₀ : ℍ} (hz₀ : H < z₀.im)
    (h : ∀ᶠ z in 𝓝 z₀, (L z : ℂ) = z + U (ee z)) :
    ∃ τ : ℂ → ℂ,
      DifferentiableOn ℂ τ (ball 0 1) ∧
        (∀ z : ℍ, (L z : ℂ) = z + τ (ee z)) ∧ ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (τ t).im :=
  by
  set v : ℍ → ℂ := fun z => (L z : ℂ) - z
  have hv : Hol v := fun z => (hL z).sub (hol_coe z)
  have hUd : ∀ z : ℂ, H < z.im → DifferentiableAt ℂ (U ∘ ee) z := fun z hz =>
    DifferentiableAt.comp z
      (hU.differentiableAt (isOpen_ball.mem_nhds (by simpa using hs z hz)))
      (differentiable_ee z)
  have hvU : ∀ z : ℍ, H < z.im → v z = U (ee z) :=
    by
    have hO : IsOpen {z : ℂ | H < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hHp : ∀ z : ℂ, H < z.im → 0 < z.im := fun z hz => hH.trans hz
    have a1 : AnalyticOnNhd ℂ (v ∘ UpperHalfPlane.ofComplex) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hv ⟨z, hHp z hz⟩).differentiableWithinAt)
        hO
    have a2 : AnalyticOnNhd ℂ (U ∘ ee) {z : ℂ | H < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => (hUd z hz).differentiableWithinAt) hO
    have a3 :=
      a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_halfSpace_im_gt H).isPreconnected
        (show (z₀ : ℂ) ∈ {z : ℂ | H < z.im} from hz₀)
        (eventually_coe
          (h.mono fun z e1 => by
            simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, v, e1,
              add_sub_cancel_left]))
    intro z hz
    simpa using a3 hz
  have hvp : ∀ z : ℍ, v (tr 1 z) = v z := fun z =>
    by
    have :=
      Hol.eq_of_eventuallyEq (hv.comp (hol_tr 1)) hv (z₀ := z₀)
        ((im_nhds hz₀).mono fun z hz => by
          rw [Function.comp_apply, hvU _ (by simpa using hz), hvU z hz, coe_tr, ee_add_int])
    exact congrFun this z
  obtain ⟨τ, h1, h2⟩ :=
    exists_form hv hvp (H := H) (M := M) fun z hz => by
      rw [hvU z hz]
      exact hM _ (by simpa using hs z hz)
  have h3 : ∀ z : ℍ, (L z : ℂ) = z + τ (ee z) := fun z => by rw [← h2]; simp [v]
  exact ⟨τ, h1, h3, form_im h1 h3⟩

/-- the lift of the internal coordinate to the cusp covering -/
theorem Cusp.exists_L {Y : Set ℂ} {w : ℂ} {p : ℍ → ℂ} (h : Cusp Y w p) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (ball 0 1))
    (hB' : deriv B 0 ≠ 0) (h0 : B 0 = w) (hY : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B t ∈ Y) :
    ∃ (L : ℍ → ℍ) (τ : ℂ → ℂ), Hol (up L) ∧ (∀ z : ℍ, p (L z) = B (ee z)) ∧ DifferentiableOn ℂ τ
        (ball 0 1) ∧
      (∀ z : ℍ, (L z : ℂ) = z + τ (ee z)) ∧ ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (τ t).im := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.chart
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have ha : AnalyticAt ℂ φ 0 := h1.analyticAt (ball_mem_nhds _ one_pos)
  have hBa : AnalyticAt ℂ B 0 := hB.analyticAt (ball_mem_nhds _ one_pos)
  obtain ⟨g, hg, hg0, hg', -, hg2⟩ := Lin.exists_local_inverse ha h2
      ha.differentiableAt.hasDerivAt h3
  -- `s = φ⁻¹ ∘ B`
  set s := g ∘ B with hs
  have hsa : AnalyticAt ℂ s 0 := AnalyticAt.comp (by rw [h0]; exact hg) hBa
  have hs0 : s 0 = 0 := by simp [hs, h0, hg0]
  have hs' : HasDerivAt s ((deriv φ 0)⁻¹ * deriv B 0) 0 :=
    HasDerivAt.comp (h₂ := g) (h := B) 0 (by rw [h0]; exact hg') hBa.differentiableAt.hasDerivAt
  set M := (deriv φ 0)⁻¹ * deriv B 0 with hM
  have hM0 : M ≠ 0 := mul_ne_zero (inv_ne_zero h3) hB'
  have hs2 : ∀ᶠ t in 𝓝 0, φ (s t) = B t := by
    have : Tendsto B (𝓝 0) (𝓝 w) := by have := hBa.continuousAt.tendsto; rwa [h0] at this
    exact this.eventually hg2
  set q := dslope s 0 with hq
  have hqa : AnalyticAt ℂ q 0 := by
    obtain ⟨S, hS, hsd⟩ := (hsa.eventually_analyticAt.mono fun x hx =>
        hx.differentiableAt).exists_mem
    exact DifferentiableOn.analyticAt (s := S) ((differentiableOn_dslope hS).2 fun x hx =>
      (hsd x hx).differentiableWithinAt) hS
  have hq0 : q 0 = M := by rw [show q 0 = deriv s 0 from dslope_same _ _, hs'.deriv]
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set U : ℂ → ℂ := fun t => (log M + log (q t / M)) / (2 * π * Complex.I) with hU
  have hUa : AnalyticAt ℂ U 0 := by
    refine (analyticAt_const.add ((hqa.div analyticAt_const hM0).clog ?_)).div analyticAt_const h2pi
    simp [hq0, hM0]
  have hsU : ∀ᶠ t in 𝓝 0, s t = t * ee (U t) := by
    have : ∀ᶠ t in 𝓝 0, q t ≠ 0 := hqa.continuousAt.eventually_ne (by rw [hq0]; exact hM0)
    filter_upwards [this] with t ht
    have e1 : ee (U t) = q t := by
      rw [ee, hU, mul_div_cancel₀ _ h2pi, exp_add, exp_log hM0, exp_log (div_ne_zero ht hM0)]
      field_simp
    have := sub_smul_dslope s 0 t
    rw [e1]
    simpa [hs0] using this.symm
  have hUK : ∀ᶠ t in 𝓝 0, ‖U t‖ < ‖U 0‖ + 1 := hUa.continuousAt.norm.eventually_lt_const (by
      linarith)
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff.1
    ((hUa.eventually_analyticAt.and hUK).and (hs2.and hsU))
  obtain ⟨H₀, hH₀, hsm⟩ := small_ee hρ
  set H := max H₀ (‖U 0‖ + 1) with hH
  have hH0 : 0 < H := by rw [hH]; positivity
  have hsm' : ∀ z : ℂ, H < z.im → ‖ee z‖ < ρ := fun z hz => hsm z ((le_max_left _ _).trans_lt hz)
  have hall' : ∀ z : ℂ, H < z.im → ‖U (ee z)‖ < ‖U 0‖ + 1 ∧ φ (ee (z + U (ee z))) = B (ee z) :=
      fun z hz => by
    obtain ⟨⟨a, b⟩, c, d⟩ := hall (y := ee z) (by simpa using hsm' z hz)
    exact ⟨b, by rw [ee_add, ← d, c]⟩
  have hGim : ∀ z : ℂ, H < z.im → 0 < (z + U (ee z)).im := fun z hz => by
    have e1 := (hall' z hz).1
    have e2 := (abs_le.1 (Complex.abs_im_le_norm (U (ee z)))).1
    have e3 := (le_max_right _ _).trans_lt hz
    rw [add_im]; linarith
  set J₀ : ℍ → ℍ := fun z => UpperHalfPlane.ofComplex (z + U (ee z)) with hJ0
  have hJ₀ : ∀ z : ℍ, H < z.im → (J₀ z : ℂ) = z + U (ee z) := fun z hz => by
    simp only [hJ0, UpperHalfPlane.ofComplex_apply_of_im_pos (hGim z hz)]
  have hJ₀2 : ∀ z : ℍ, H < z.im → p (J₀ z) = B (ee z) := fun z hz => by
    rw [h4, hJ₀ z hz]; exact (hall' z hz).2
  set z₀ : ℍ := ⟨⟨0, H + 1⟩, by positivity⟩ with hz0
  have hz₀ : H < z₀.im := by change H < H + 1; linarith
  have hBe : Hol fun z : ℍ => B (ee z) := hol_of (g := B ∘ ee) (fun z => DifferentiableAt.comp _
    (hB.differentiableAt (isOpen_ball.mem_nhds (ee_mem z))) (differentiable_ee z)) fun z => rfl
  obtain ⟨L, hL, hL1, hL2⟩ := h.toCov.lift hBe (fun z => hY _ (by simpa using ee_mem z) (ee_ne z))
      (a := z₀) (b := J₀ z₀) (hJ₀2 z₀ hz₀)
  have hJ₀c : ContinuousAt J₀ z₀ := by
    rw [UpperHalfPlane.isEmbedding_coe.continuousAt_iff]
    have e0 : ContinuousAt U (ee z₀) := (hall (y := ee z₀)
      (by simpa using hsm' z₀ hz₀)).1.1.continuousAt
    have e1 : ContinuousAt (fun z : ℂ => z + U (ee z)) (z₀ : ℂ) :=
      continuousAt_id.add (ContinuousAt.comp (g := U) (f := ee) e0 (differentiable_ee
          _).continuousAt)
    have e2 : ContinuousAt (fun z : ℍ => (z : ℂ) + U (ee z)) z₀ :=
      ContinuousAt.comp (g := fun z : ℂ => z + U (ee z)) e1
          UpperHalfPlane.continuous_coe.continuousAt
    exact e2.congr ((im_nhds hz₀).mono fun z hz => (hJ₀ z hz).symm)
  -- near `z₀` the lifts agree
  have hinj := injOn_nhds_of_dh_ne h.hol (h.dh_ne (L z₀))
  obtain ⟨N, hN, hNi⟩ := hinj
  have hnear : ∀ᶠ z in 𝓝 z₀, (L z : ℂ) = z + U (ee z) := by
    have c1 : ∀ᶠ z in 𝓝 z₀, L z ∈ N := hL.upc.continuousAt hN
    have c2 : ∀ᶠ z in 𝓝 z₀, J₀ z ∈ N := hJ₀c (by rw [← hL2]; exact hN)
    filter_upwards [c1, c2, im_nhds hz₀] with z e1 e2 e3
    rw [hNi e1 e2 (by rw [hL1, hJ₀2 z e3]), hJ₀ z e3]
  obtain ⟨τ, t1, t2, t3⟩ := form_of_high hL hρ (U := U) (M := ‖U 0‖ + 1)
    (fun t ht => (hall (y := t) (by simpa using ht)).1.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hall (y := t) (by simpa using ht)).1.2.le) hH0 hsm' hz₀ hnear
  exact ⟨L, τ, hL, hL1, t1, t2, t3⟩

/-! ## The foot of the arm -/

/-- the point `i s` of `ℍ` (junk for `s ≤ 0`) -/
noncomputable def ii (s : ℝ) : ℍ := UpperHalfPlane.ofComplex (Complex.I * s)

lemma coe_ii {s : ℝ} (hs : 0 < s) : (ii s : ℂ) = Complex.I * s := by
  rw [ii, UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hs)]

lemma ii_im {s : ℝ} (hs : 0 < s) : (ii s).im = s := by
  rw [← UpperHalfPlane.coe_im, coe_ii hs]; simp

lemma ee_ii {s : ℝ} (hs : 0 < s) : ee (ii s) = (Real.exp (-(2 * π * s)) : ℝ) := by
  rw [coe_ii hs, ee, ofReal_exp]; congr 1; push_cast;
  linear_combination (2 * π * s : ℂ) * Complex.I_sq

lemma continuousOn_ii : ContinuousOn ii (Ioi 0) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuousOn_iff]
  have h : ContinuousOn (fun s : ℝ => Complex.I * (s : ℂ)) (Ioi 0) := by fun_prop
  exact h.congr fun s hs => coe_ii hs

lemma Cov.locInj {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) : IsLocallyInjective p := by
  rw [isLocallyInjective_iff_nhds]
  exact fun z => injOn_nhds_of_dh_ne h.hol (h.dh_ne z)

/-- the lifted arm ends at a point of `ℍ` -/
theorem Cov.exists_foot {Y : Set ℂ} {p : ℍ → ℂ} (h : Cov Y p) {B : ℂ → ℂ}
    (hB : ContinuousOn B (ball 0 1)) (hY : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → B t ∈ Y) {L : ℍ → ℍ}
    (hL : Continuous L) (hLB : ∀ z : ℍ, p (L z) = B (ee z)) {v : ℂ} (hv : v ∈ Y)
    (hlim : Tendsto (fun t : ℝ => B t) (𝓝[<] 1) (𝓝 v)) :
    ∃ a : ℍ, p a = v ∧ Tendsto (fun s : ℝ => L (ii s)) (𝓝[>] 0) (𝓝 a) :=
  by
  set r : ℝ → ℝ := fun s => Real.exp (-(2 * π * s)) with hr
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hr1 : ∀ s, 0 < s → r s < 1 := fun s hs => by
    rw [hr, Real.exp_lt_one_iff]; have := Real.pi_pos; have := mul_pos this hs; linarith
  have hr0 : ∀ s, 0 < r s := fun s => Real.exp_pos _
  have hrn : ∀ s, 0 < s → ‖(r s : ℂ)‖ < 1 ∧ (r s : ℂ) ≠ 0 := fun s hs =>
    ⟨by rw [norm_real, Real.norm_of_nonneg (hr0 s).le]; exact hr1 s hs, by
      exact_mod_cast (hr0 s).ne'⟩
      -- the arm, extended by its end
  set γ : ℝ → ℂ := fun s => if 0 < s then B (r s) else v with hγ
  have hpos : ∀ s, 0 < s → γ s = B (r s) := fun s hs => ite_eq_left hs
  have hneg : ∀ s, s ≤ 0 → γ s = v := fun s hs => ite_eq_right (not_lt.2 hs)
  have hlim' : Tendsto (fun s => B (r s)) (𝓝[>] 0) (𝓝 v) :=
    by
    refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto r (𝓝 0) (𝓝 (r 0)) := hrc.continuousAt
      rw [show r 0 = 1 by simp [hr]] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using hr1 s hs
  have hγc : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact continuousAt_const.congr ((gt_mem_nhds hs).mono fun t ht => (hneg t ht.le).symm)
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · exact
          (continuousWithinAt_const (b := v)).congr (fun t ht => hneg t (le_of_lt ht))
            (hneg 0 le_rfl)
      · rw [ContinuousWithinAt, hneg 0 le_rfl]
        exact
          hlim'.congr'
            (by filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).symm)
    · have h1 : ContinuousAt (fun s : ℝ => B (r s)) s :=
        ContinuousAt.comp (g := B) (f := fun s : ℝ => (r s : ℂ))
          (hB.continuousAt (isOpen_ball.mem_nhds (by simpa using (hrn s hs).1)))
          (continuous_ofReal.comp hrc).continuousAt
      exact h1.congr ((lt_mem_nhds hs).mono fun t ht => (hpos t ht).symm)
  have hγY : ∀ s, γ s ∈ Y := fun s =>
    by
    rcases lt_or_ge 0 s with hs | hs
    · rw [hpos s hs]; exact hY _ (hrn s hs).1 (hrn s hs).2
    · rw [hneg s hs]; exact hv
  have hLγ : ∀ s, 0 < s → p (L (ii s)) = γ s := fun s hs => by rw [hLB, ee_ii hs, hpos s hs]
  obtain ⟨Γ, ⟨h1, h2⟩, -⟩ :=
    h.cov.existsUnique_continuousMap_lifts (⟨γ, hγc⟩ : C(ℝ, ℂ)) (a₀ := 1) (e₀ := L (ii 1))
      (hLγ 1 one_pos) hγY
  have h3 : ∀ s, p (Γ s) = γ s := fun s => congrFun h2 s
  have h4 : EqOn (fun s => L (ii s)) Γ (Ioi 0) :=
    (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn h.locInj isPreconnected_Ioi
      (hL.comp_continuousOn continuousOn_ii) Γ.continuous.continuousOn
      (fun s hs => by simp only [Function.comp_apply]; rw [hLγ s hs, h3])
      (mem_Ioi.2 (one_pos : (0 : ℝ) < 1)) h1.symm
  refine ⟨Γ 0, by rw [h3, hneg 0 le_rfl], ?_⟩
  have h5 : Tendsto Γ (𝓝[>] 0) (𝓝 (Γ 0)) :=
    (Γ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  exact h5.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (h4 hs).symm)

/-! ## Inverse lifts and arms -/

/-- `z ↦ z / e` on `ℍ` -/
noncomputable def dv (e : ℕ) (z : ℍ) : ℍ := UpperHalfPlane.ofComplex ((z : ℂ) / e)

lemma coe_dv {e : ℕ} (he : 0 < e) (z : ℍ) : (dv e z : ℂ) = z / e := by
  have : (0 : ℝ) < e := by exact_mod_cast he
  rw [dv, UpperHalfPlane.ofComplex_apply_of_im_pos]
  rw [← ofReal_natCast, div_ofReal_im]; exact div_pos z.im_pos this

lemma hol_dv {e : ℕ} (he : 0 < e) : Hol (up (dv e)) :=
  hol_of (g := fun z => z / e) (fun _ => by fun_prop) fun z => coe_dv he z

lemma ee_dv {e : ℕ} (he : 0 < e) (z : ℍ) : ee (dv e z) ^ e = ee z := by
  have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [coe_dv he, ee, ee, ← exp_natCast_mul]; congr 1; field_simp

lemma dv_ii {e : ℕ} (he : 0 < e) {s : ℝ} (hs : 0 < s) : dv e (ii s) = ii (s / e) := by
  have : (0 : ℝ) < e := by exact_mod_cast he
  refine UpperHalfPlane.ext ?_
  rw [coe_dv he, coe_ii hs, coe_ii (by positivity)]; push_cast; ring

/-- An inverse lift `J` of `P` that takes the foot of one arm to the foot of another one takes the
arm to the arm: here
`P (B' t) = B (t ^ e)`. -/
theorem intertwine {Q p : ℍ → ℂ} {P B B' : ℂ → ℂ} {J L L' : ℍ → ℍ} {a a' : ℍ} {e : ℕ} (he : 0 < e)
    (hP : Differentiable ℂ P)
    (hQ : Hol Q) (hp0 : ∀ z, dh p z ≠ 0) (hJ : Hol (up J)) (hJp : ∀ z, P (Q (J z)) = p z)
        (hJa : J a = a')
    (hL : Hol (up L)) (hLB : ∀ z : ℍ, p (L z) = B (ee z)) (hL' : Hol (up L')) (hLB' : ∀ z : ℍ,
        Q (L' z) = B' (ee z))
    (hPB : ∀ t : ℂ, ‖t‖ < 1 → P (B' t) = B (t ^ e)) (hf : Tendsto (fun s : ℝ => L (ii s)) (𝓝[>] 0)
        (𝓝 a))
    (hf' : Tendsto (fun s : ℝ => L' (ii s)) (𝓝[>] 0) (𝓝 a')) : ∀ z, J (L z) = L' (dv e z) := by
  have hPQ : Hol (P ∘ Q) := hQ.post fun z => hP _
  have h1 : ∀ z, (P ∘ Q) (J (L z)) = p (L z) := fun z => hJp _
  have h2 : ∀ z, (P ∘ Q) (L' (dv e z)) = p (L z) := fun z => by
    rw [Function.comp_apply, hLB', hPB _ (by simpa using ee_mem (dv e z)), ee_dv he, hLB]
  have hd : dh (P ∘ Q) a' ≠ 0 := fun h0 => hp0 a (by
    have : (P ∘ Q) ∘ J = p := funext hJp
    rw [← this, dh_comp hPQ hJ, hJa, h0, zero_mul])
  obtain ⟨N, hN, hNi⟩ := injOn_nhds_of_dh_ne hPQ hd
  -- close to the feet the two lifts agree
  have h3 : Tendsto (fun s : ℝ => J (L (ii s))) (𝓝[>] 0) (𝓝 a') := by
    have := (hJ.upc.tendsto a).comp hf; rwa [hJa] at this
  have h4 : Tendsto (fun s : ℝ => L' (dv e (ii s))) (𝓝[>] 0) (𝓝 a') := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have h5 : Tendsto (fun s : ℝ => s / e) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s / e) (𝓝 0) (𝓝 (0 / e)) := (continuous_id.div_const
          _).tendsto 0
        rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs he'
    refine (hf'.comp h5).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Function.comp_apply, dv_ii he hs]
  have h5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), J (L (ii s)) = L' (dv e (ii s)) := by
    filter_upwards [h3 hN, h4 hN] with s e1 e2
    exact hNi e1 e2 ((h1 _).trans (h2 _).symm)
  -- so they agree on an interval of the imaginary axis, hence everywhere
  obtain ⟨δ, hδ, hall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 h5)
  have hδ0 : 0 < δ := hδ
  have key : up (J ∘ L) = up (L' ∘ dv e) := by
    have a1 : AnalyticOnNhd ℂ (up (J ∘ L) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => ((hJ.up_comp hL) ⟨z, hz⟩).differentiableWithinAt)
        (isOpen_lt continuous_const Complex.continuous_im)
    have a2 : AnalyticOnNhd ℂ (up (L' ∘ dv e) ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
      DifferentiableOn.analyticOnNhd (fun z hz => ((hL'.up_comp (hol_dv he)) ⟨z,
          hz⟩).differentiableWithinAt)
        (isOpen_lt continuous_const Complex.continuous_im)
    have a3 := a1.eqOn_of_preconnected_of_frequently_eq a2 (convex_halfSpace_im_gt 0).isPreconnected
      (z₀ := Complex.I * (δ / 2 : ℝ)) (by simp [hδ0]) (by
        have h6 : Tendsto (fun s : ℝ => Complex.I * (s : ℂ)) (𝓝[≠] (δ / 2)) (𝓝[≠]
            (Complex.I * (δ / 2 : ℝ))) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun s : ℝ => Complex.I * (s : ℂ) := by fun_prop
            exact (this.tendsto _).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs h7
            exact hs (by have h8 := congrArg Complex.im h7; simpa using h8)
        refine h6.frequently (Eventually.frequently ?_)
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show 0 < δ / 2 by linarith)
            (show δ / 2 < δ by linarith))] with s hs
        have := hall hs
        simp only [mem_ofPred_eq] at this
        change ((J (L (ii s)) : ℍ) : ℂ) = (L' (dv e (ii s)) : ℂ)
        rw [this])
    funext z
    have := a3 (show (z : ℂ) ∈ {z : ℂ | 0 < z.im} from z.im_pos)
    simpa using this
  exact fun z => UpperHalfPlane.ext (congrFun key z)

/-- a function of the disk is bounded high up in `ℍ` -/
lemma bdd_high {τ : ℂ → ℂ} (hτ : DifferentiableOn ℂ τ (ball 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 ≤ z.im → ‖τ (ee z)‖ ≤ M :=
  by
  have h1 : ContinuousOn τ (closedBall 0 (1 / 2)) :=
    hτ.continuousOn.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn h1
  refine ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun z hz => hM _ ?_⟩
  rw [mem_closedBall_zero_iff, norm_ee, Real.exp_neg]
  have h2 := Real.add_one_le_exp (2 * π * z.im)
  have h3 : (2 : ℝ) ≤ Real.exp (2 * π * z.im) := by nlinarith [Real.pi_gt_three]
  rw [one_div]; exact inv_anti₀ two_pos h3

/-- `z + τ (e z)` takes every value high up, at a bounded distance -/
lemma onto_high {L : ℍ → ℍ} {τ : ℂ → ℂ} (hL : Hol (up L))
    (hτ : DifferentiableOn ℂ τ (ball 0 1)) (hf : ∀ z : ℍ, (L z : ℂ) = z + τ (ee z)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ x : ℍ, H < x.im → ∃ z : ℍ, 1 ≤ z.im ∧ L z = x :=
  by
  obtain ⟨M, hM0, hM⟩ := bdd_high hτ
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  refine ⟨max 1 ((1 + 20 * M) * Real.exp 1), le_max_left _ _, fun x hx => ?_⟩
  have hx1 := (le_max_right _ _).trans_lt hx
  have him : ∀ z : ℍ, dist z x ≤ 1 → 1 + 20 * M ≤ z.im := fun z hz =>
    by
    have h1 := UpperHalfPlane.im_div_exp_dist_le x z
    rw [dist_comm] at hz
    have h2 : Real.exp (dist x z) ≤ Real.exp 1 := Real.exp_le_exp.2 hz
    have h3 : x.im / Real.exp 1 ≤ x.im / Real.exp (dist x z) :=
      div_le_div_of_nonneg_left x.im_pos.le (Real.exp_pos _) h2
    have h4 : 1 + 20 * M ≤ x.im / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos _)]
      exact hx1.le
    linarith
  obtain ⟨z, hz, hzx⟩ :=
    exists_preimage hL (x := x) fun z hz =>
      by
      have h1 := him z hz
      have h2 := hM z (by rw [UpperHalfPlane.coe_im]; linarith)
      have h3 : dist (z : ℂ) (L z) ≤ M := by rw [hf, dist_self_add_right]; exact h2
      have h4 :=
        dist_le_of_im_le (z := z) (w := L z)
          (by
            have := form_im hτ hf (ee z) (by simpa using ee_mem z)
            rw [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_im, hf, add_im]; linarith)
      refine h4.trans ?_
      rw [div_le_iff₀ z.im_pos]; linarith
  exact ⟨z, by linarith [him z (by linarith)], hzx⟩

/-- `z ↦ e z` on `ℍ` -/
noncomputable def ml (e : ℕ) (z : ℍ) : ℍ := UpperHalfPlane.ofComplex ((e : ℂ) * z)

lemma coe_ml {e : ℕ} (he : 0 < e) (z : ℍ) : (ml e z : ℂ) = e * z := by
  have : (0 : ℝ) < e := by exact_mod_cast he
  rw [ml, UpperHalfPlane.ofComplex_apply_of_im_pos]
  rw [← ofReal_natCast, im_ofReal_mul]; exact mul_pos this z.im_pos

lemma hol_ml {e : ℕ} (he : 0 < e) : Hol (up (ml e)) :=
  hol_of (g := fun z => e * z) (fun _ => by fun_prop) fun z => coe_ml he z

lemma ml_dv {e : ℕ} (he : 0 < e) (z : ℍ) : ml e (dv e z) = z := by
  have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine UpperHalfPlane.ext ?_
  rw [coe_ml he, coe_dv he]; field_simp

/-- **The form of an inverse lift at a cusp**: `J z = z / e + h (e (z / e))`, `Im h ≥ 0`. -/
theorem form_of_intertwine {J L L' : ℍ → ℍ} {τ τ' : ℂ → ℂ} {e : ℕ} (he : 0 < e)
    (hJ : Hol (up J)) (hL : Hol (up L)) (hτ : DifferentiableOn ℂ τ (ball 0 1))
    (hf : ∀ z : ℍ, (L z : ℂ) = z + τ (ee z)) (hτ' : DifferentiableOn ℂ τ' (ball 0 1))
    (hf' : ∀ z : ℍ, (L' z : ℂ) = z + τ' (ee z)) (h : ∀ z, J (L z) = L' (dv e z)) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) ∧
        (∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (g t).im) ∧ ∀ z : ℍ, (J z : ℂ) = z / e + g (ee (z / e)) :=
  by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨H, hH, honto⟩ := onto_high hL hτ hf
  obtain ⟨M, hM0, hM⟩ := bdd_high hτ
  obtain ⟨M', hM0', hM'⟩ := bdd_high (τ := τ') hτ'
  have hLt : ∀ z : ℍ, L (tr e z) = tr e (L z) := fun z =>
    UpperHalfPlane.ext (by rw [hf, coe_tr, coe_tr, hf, ee_add_int]; ring)
  have hLt' : ∀ z : ℍ, L' (tr 1 z) = tr 1 (L' z) := fun z =>
    UpperHalfPlane.ext (by rw [hf', coe_tr, coe_tr, hf', ee_add_int]; ring)
  have hdt : ∀ z : ℍ, dv e (tr e z) = tr 1 (dv e z) := fun z =>
    UpperHalfPlane.ext
      (by rw [coe_dv he, coe_tr, coe_tr, coe_dv he]; push_cast; field_simp)
        -- periodicity
  have hJt : ∀ z : ℍ, J (tr e z) = tr 1 (J z) :=
    by
    have h1 : ∀ x : ℍ, H < x.im → J (tr e x) = tr 1 (J x) := fun x hx =>
      by
      obtain ⟨z, -, rfl⟩ := honto x hx
      rw [← hLt, h, hdt, hLt', h]
    set z₀ : ℍ := ⟨⟨0, H + 1⟩, by positivity⟩
    have hz₀ : H < z₀.im := by change H < H + 1; linarith
    have h2 :=
      Hol.eq_of_eventuallyEq (hJ.up_comp (hol_tr e)) ((hol_tr 1).up_comp hJ) (z₀ := z₀)
        ((im_nhds hz₀).mono fun z hz => congrArg _ (h1 z hz))
    exact fun z => UpperHalfPlane.ext (congrFun h2 z)
  set J' : ℍ → ℍ := J ∘ ml e with hJ'
  have hJ'h : Hol (up J') := hJ.up_comp (hol_ml he)
  have hmt : ∀ z : ℍ, ml e (tr 1 z) = tr e (ml e z) := fun z =>
    UpperHalfPlane.ext (by rw [coe_ml he, coe_tr, coe_tr, coe_ml he]; push_cast; ring)
  obtain ⟨g, hg, hg1⟩ :=
    exists_form (K := fun z => (J' z : ℂ) - z) (fun z => (hJ'h z).sub (hol_coe z))
      (fun z => by
        simp only [hJ', Function.comp_apply]
        rw [hmt, hJt, coe_tr, coe_tr]; ring)
      (H := H + e + M) (M := M' + M) fun z hz =>
      by
      have hz1 : H < (ml e z).im :=
        by
        rw [← UpperHalfPlane.coe_im, coe_ml he, ← ofReal_natCast, im_ofReal_mul,
          UpperHalfPlane.coe_im]
        nlinarith [z.im_pos]
      obtain ⟨x, hx, hxz⟩ := honto _ hz1
      have h1 : (x : ℂ) = e * z - τ (ee x) :=
        by
        have := congrArg (fun z : ℍ => (z : ℂ)) hxz
        simp only [hf, coe_ml he] at this
        linear_combination this
      have hτx := hM x hx
      have hxim : (e : ℝ) ≤ x.im :=
        by
        have h2 := congrArg Complex.im h1
        rw [sub_im, ← ofReal_natCast, im_ofReal_mul, UpperHalfPlane.coe_im,
          UpperHalfPlane.coe_im] at h2
        have h3 := (abs_le.1 ((abs_im_le_norm (τ (ee x))).trans hτx)).2
        nlinarith [z.im_pos]
      have h2 : 1 ≤ (dv e x : ℂ).im := by
        rw [coe_dv he, ← ofReal_natCast, div_ofReal_im, le_div_iff₀ he', one_mul];
        exact hxim
      have h3 : (J' z : ℂ) - z = τ' (ee (dv e x)) - τ (ee x) / e :=
        by
        have h4 : (x : ℂ) / e = z - τ (ee x) / e := by
          rw [div_eq_iff he0, sub_mul, div_mul_cancel₀ _ he0]; linear_combination h1
        rw [hJ', Function.comp_apply, ← hxz, h, hf', coe_dv he]; linear_combination h4
      rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add (hM' _ h2) ?_)
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) he1).trans hτx
  have hg2 : ∀ z : ℍ, (J' z : ℂ) = z + g (ee z) := fun z => by rw [← hg1]; ring
  refine ⟨g, hg, form_im hg hg2, fun z => ?_⟩
  have := hg2 (dv e z)
  rwa [hJ', Function.comp_apply, ml_dv he, coe_dv he] at this

end MLC.FinOrb
