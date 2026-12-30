/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import LeanPool.MandelbrotLocalConnectivity.BersRB
public import LeanPool.MandelbrotLocalConnectivity.QcCompA

/-! # The ring definition of quasiconformality, 2: length-area, and the test rings

* `cs_area`: the length-area inequality, `λ² ≤ κ · area Φ(Q) · area Q`.
* `ring_area`: a ring whose essential curves have diameter at least `d` has modulus at most `area
  / 4d²`.
* `test_ring`: thin rings about a doubled segment, with explicit conformal charts, for which this
  estimate is almost sharp.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate

namespace MLC.RingD
open MLC.CoverFacts MLC.QcCompo MLC.Gehr MLC.BersR
open MLC.Funnel (S isOpen_S)

/-! ## 1. Length and area -/

/-- **the length-area inequality** -/
theorem cs_area {Φ : ℂ → ℂ} {Q : Set ℂ} (hQ : MeasurableSet Q) (hi : InjOn Φ Q)
    {κ A q lam : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hq : 0 < q) (hl : 0 < lam)
    (hd :
      ∀ᵐ z : ℂ,
        z ∈ Q → DifferentiableAt ℝ Φ z ∧ ‖fderiv ℝ Φ z 1‖ ^ 2 ≤ κ * |(fderiv ℝ Φ z).det|)
    (hvQ : volume Q ≤ ENNReal.ofReal q) (hvA : volume (Φ '' Q) ≤ ENNReal.ofReal A)
    (hlow : ENNReal.ofReal lam ≤ ∫⁻ z in Q, ENNReal.ofReal ‖fderiv ℝ Φ z 1‖) :
    lam ^ 2 ≤ κ * A * q := by
  set t := lam / q with ht'
  have ht : 0 < t := by positivity
  have h1 : ∫⁻ z in Q, ENNReal.ofReal |(fderiv ℝ Φ z).det| ≤ ENNReal.ofReal A :=
    by
    set s := Q ∩ {z | DifferentiableAt ℝ Φ z}
    have hs : MeasurableSet s := hQ.inter (measurableSet_of_differentiableAt ℝ Φ)
    have e1 : s =ᵐ[volume] Q := by
      filter_upwards [hd] with z hz
      exact ⟨fun h => h.1, fun h => ⟨h, (hz h).1⟩⟩
    rw [← setLIntegral_congr e1,
      lintegral_abs_det_fderiv_eq_addHaar_image volume hs
        (fun z hz => hz.2.hasFDerivAt.hasFDerivWithinAt) (hi.mono inter_subset_left)]
    exact (measure_mono (image_mono inter_subset_left)).trans hvA
  have h2 :
    ∀ᵐ z : ℂ,
      z ∈ Q →
        ENNReal.ofReal ‖fderiv ℝ Φ z 1‖ ≤
          ENNReal.ofReal (1 / (2 * t) * κ) * ENNReal.ofReal |(fderiv ℝ Φ z).det| +
            ENNReal.ofReal (t / 2) :=
    by
    filter_upwards [hd] with z hz hzQ
    obtain ⟨-, h3⟩ := hz hzQ
    rw [← ENNReal.ofReal_mul (by positivity), ←
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set g := ‖fderiv ℝ Φ z 1‖
    have h4 : 1 / (2 * t) * g ^ 2 + t / 2 - g = (g - t) ^ 2 / (2 * t) := by field_simp; ring
    have h5 : 0 ≤ (g - t) ^ 2 / (2 * t) := by positivity
    have h6 : 1 / (2 * t) * g ^ 2 ≤ 1 / (2 * t) * (κ * |(fderiv ℝ Φ z).det|) := by gcongr
    linarith
  have h3 : ENNReal.ofReal lam ≤ ENNReal.ofReal (1 / (2 * t) * κ * A + t / 2 * q) :=
    by
    refine (hlow.trans (setLIntegral_mono_ae' hQ h2)).trans ?_
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (2 * t) * κ)]; gcongr
    · rw [ENNReal.ofReal_mul (by positivity : 0 ≤ t / 2)]; gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  have h5 : 1 / (2 * t) * κ * A + t / 2 * q = (κ * A * q / lam + lam) / 2 := by rw [ht']; field_simp
  rw [h5] at h4
  have h6 : lam ≤ κ * A * q / lam := by linarith
  rw [le_div_iff₀ hl] at h6
  linarith

/-- the open rectangle -/
def Box (a b c d : ℝ) : Set ℂ := {z | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d}

lemma Box_open (a b c d : ℝ) : IsOpen (Box a b c d) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

lemma ln_mem_Box {a b c d x y : ℝ} : ln y x ∈ Box a b c d ↔ x ∈ Ioo a b ∧ y ∈ Ioo c d := by
  simp [Box]

lemma Box_volume {a b : ℝ} (c d : ℝ) (hab : a ≤ b) :
    volume (Box a b c d) = ENNReal.ofReal ((b - a) * (d - c)) :=
  by
  rw [← ln_mp.measure_preimage (Box_open a b c d).measurableSet.nullMeasurableSet]
  have : (fun p : ℝ × ℝ => ln p.1 p.2) ⁻¹' Box a b c d = Ioo c d ×ˢ Ioo a b := by
    ext p; rw [mem_preimage, ln_mem_Box, mem_prod, and_comm]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ENNReal.ofReal_mul (by linarith), mul_comm]

lemma box_low {g : ℂ → ℝ≥0∞} (hg : Measurable g) {a b c d ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ᵐ y : ℝ, y ∈ Ioo c d → ENNReal.ofReal ℓ ≤ ∫⁻ x in Ioo a b, g (ln y x)) :
    ENNReal.ofReal (ℓ * (d - c)) ≤ ∫⁻ z in Box a b c d, g z :=
  by
  have hB := (Box_open a b c d).measurableSet
  have hm := hg.indicator hB
  rw [← lintegral_indicator hB, ← ln_mp.lintegral_comp hm, Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × ℝ => (Box a b c d).indicator g (ln p.1 p.2))
      (hm.comp ln_mp.measurable).aemeasurable]
  calc
    ENNReal.ofReal (ℓ * (d - c)) = ∫⁻ _ in Ioo c d, ENNReal.ofReal ℓ := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hℓ]
    _ ≤ ∫⁻ y in Ioo c d, ∫⁻ x, (Box a b c d).indicator g (ln y x) :=
      by
      refine setLIntegral_mono_ae' measurableSet_Ioo ?_
      filter_upwards [h] with y hy hyI
      refine (hy hyI).trans (le_of_eq ?_)
      rw [← lintegral_indicator measurableSet_Ioo]
      congr 1; funext x
      by_cases hx : x ∈ Ioo a b
      · rw [indicator_of_mem hx, indicator_of_mem (ln_mem_Box.2 ⟨hx, hyI⟩)]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (ln_mem_Box.1 h).1]
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma hasDerivAt_ln (y x : ℝ) : HasDerivAt (ln y) 1 x := by
  have e : ln y = fun x => ofRealCLM x + (y : ℂ) * I := rfl
  rw [e]; simpa using (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)

/-- the real derivative of a holomorphic function -/
lemma fderiv_hol {P : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt P d z) :
    DifferentiableAt ℝ P z ∧ fderiv ℝ P z 1 = d ∧ (fderiv ℝ P z).det = ‖d‖ ^ 2 :=
  by
  have h1 : HasFDerivAt P (wir d 0) z :=
    (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [wir_apply, mul_comm])
  refine ⟨h1.differentiableAt, ?_, ?_⟩
  · rw [h1.fderiv, wir_apply]; simp
  · rw [h1.fderiv, det_wir]; simp

/-- a closed curve is at least twice as long as the distance of two of its points -/
lemma closed_curve {γ γ' : ℝ → ℂ} (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' x) x)
    (hc : ContinuousOn γ' (Icc 0 1)) (h01 : γ 1 = γ 0) {x₁ x₂ : ℝ} (h1 : x₁ ∈ Icc (0 : ℝ) 1)
    (h2 : x₂ ∈ Icc (0 : ℝ) 1) :
    ENNReal.ofReal (2 * ‖γ x₁ - γ x₂‖) ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖γ' x‖ := by
  wlog h12 : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [norm_sub_rev]; exact this h2 h1 (le_of_not_ge h12)
  have hci : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable γ' volume a b := fun h0 h h1 =>
    (hc.mono (by rw [uIcc_of_le h]; exact Icc_subset_Icc h0 h1)).intervalIntegrable
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → ‖γ b - γ a‖ ≤ ∫ x in a..b, ‖γ' x‖ := fun {a b}
      h0 hab h1 => by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) (hci h0 hab h1)]
    · exact intervalIntegral.norm_integral_le_integral_norm hab
    · rw [uIcc_of_le hab] at hx; exact h _ ⟨h0.trans hx.1, hx.2.trans h1⟩
  have k1 := key le_rfl h1.1 (h12.trans h2.2)
  have k2 := key h1.1 h12 h2.2
  have k3 := key h2.1 h2.2 le_rfl
  have k4 : (∫ x in (0 : ℝ)..1, ‖γ' x‖) = (∫ x in (0 : ℝ)..x₁, ‖γ' x‖) + (∫ x in x₁..x₂, ‖γ' x‖)
      + ∫ x in x₂..1, ‖γ' x‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hci le_rfl h1.1 (h12.trans h2.2)).norm
        (hci h1.1 h12 h2.2).norm,
      intervalIntegral.integral_add_adjacent_intervals (hci le_rfl h2.1 h2.2).norm (hci h2.1 h2.2
          le_rfl).norm]
  have k5 : ‖γ x₁ - γ x₂‖ ≤ ‖γ x₁ - γ 0‖ + ‖γ 1 - γ x₂‖ := by
    rw [h01]; have := norm_add_le (γ x₁ - γ 0) (γ 0 - γ x₂); rwa [sub_add_sub_cancel] at this
  have k6 : 2 * ‖γ x₁ - γ x₂‖ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖γ' x‖ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, k4]
    rw [norm_sub_rev (γ x₂)] at k2; linarith
  refine (ENNReal.ofReal_le_ofReal k6).trans (le_of_eq ?_)
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun x => norm_nonneg _)
  exact ((hc.norm.integrableOn_Icc).mono_set Ioo_subset_Icc_self)

/--
**a ring whose essential curves have diameter at least `d` has modulus at most `area / 4d²`**
-/
theorem ring_area {e : ℂ → ℂ} {H : ℝ} (c : Chart e H) {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A)
    (hpt :
      ∀ y ∈ Ioo 0 H,
        ∃ x₁ ∈ Icc (0 : ℝ) 1,
          ∃ x₂ ∈ Icc (0 : ℝ) 1, d ≤ ‖e (ex (ln y x₁)) - e (ex (ln y x₂))‖)
    (hv : volume (e '' Ra H) ≤ ENNReal.ofReal A) : 4 * d ^ 2 * H ≤ A :=
  by
  have hH := c.pos
  set P : ℂ → ℂ := fun z => e (ex z)
  have hPd : ∀ z ∈ S H, HasDerivAt P (deriv P z) z := fun z hz =>
    (c.q_diff.differentiableAt ((isOpen_S H).mem_nhds hz)).hasDerivAt
  have hsub : Box 0 1 0 H ⊆ S H := fun z hz => hz.2
  have hS : ∀ {y : ℝ}, y ∈ Ioo 0 H → ∀ x : ℝ, ln y x ∈ S H := fun hy x => by
    change _ < (ln _ x).im ∧ (ln _ x).im < _; rw [ln_im]; exact hy
  have h1 : (2 * d * H) ^ 2 ≤ 1 * A * H :=
    by
    refine
      cs_area (Φ := P) (Box_open 0 1 0 H).measurableSet (fun z hz w hw h => ?_) zero_le_one
        hA hH (by positivity) (ae_of_all _ fun z hz => ?_)
        (by rw [Box_volume _ _ zero_le_one]; simp) ((measure_mono ?_).trans hv) ?_
    · obtain ⟨n, hn⟩ := ex_eq.1 (c.inj (ex_mem.2 (hsub hz)) (ex_mem.2 (hsub hw)) h)
      have h2 : w.re = z.re + n := by rw [hn]; simp
      have h3 : (-1 : ℝ) < n := by linarith [hz.1.2, hw.1.1]
      have h4 : (n : ℝ) < 1 := by linarith [hz.1.1, hw.1.2]
      have h5 : n = 0 := by
        have h6 : -1 < n := by exact_mod_cast h3
        have h7 : n < 1 := by exact_mod_cast h4
        omega
      rw [hn, h5]; simp
    · obtain ⟨k1, k2, k3⟩ := fderiv_hol (hPd z (hsub hz))
      refine ⟨k1, by rw [k2, k3, one_mul, abs_of_nonneg (by positivity)]⟩
    · rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem e (ex_mem.2 (hsub hz))
    · have :=
        box_low (g := fun z => ENNReal.ofReal ‖fderiv ℝ P z 1‖) (a := 0) (b := 1) (c := 0)
          (d := H) (ℓ := 2 * d) (measurable_fderiv_apply_const ℝ P 1).norm.ennreal_ofReal
          (by positivity) (ae_of_all _ fun y hy => ?_)
      · rwa [sub_zero] at this
      · obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := hpt y hy
        have hder : ∀ x : ℝ, HasDerivAt (fun x => P (ln y x)) (deriv P (ln y x)) x :=
          fun x => by
          have := (hPd _ (hS hy x)).scomp x (hasDerivAt_ln y x)
          rw [one_smul] at this; exact this
        have hdc : ContinuousOn (deriv P) (S H) :=
          (c.q_diff.deriv (isOpen_S H)).continuousOn
        have h2 :=
          closed_curve (γ := fun x => P (ln y x)) (fun x _ => hder x)
            (hdc.comp (ln_cont y).continuousOn fun x _ => hS hy x)
            (by simp only [P]; rw [← ex_add_one (ln y 0)]; congr 2; simp [ln]; ring) hx₁ hx₂
        refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (h2.trans (le_of_eq ?_))
        refine lintegral_congr fun x => ?_
        rw [(fderiv_hol (hPd _ (hS hy x))).2.1]
  have h2 : H * (4 * d ^ 2 * H) ≤ H * A := by linarith
  exact le_of_mul_le_mul_left h2 hH

/-! ## 2. The test rings -/

/-- `arcsin`, holomorphic in the unit disk -/
lemma exists_asn :
    ∃ a : ℂ → ℂ, ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt a ((1 - u ^ 2) ^ (-(1 / 2) : ℂ)) u :=
  by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (1 - u ^ 2) ^ (-(1 / 2) : ℂ)) (ball 0 1) :=
    fun u hu =>
    by
    refine
      (DifferentiableAt.cpow (by fun_prop) (by fun_prop) (Or.inl ?_)).differentiableWithinAt
    have h2 : ‖u ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hu) two_ne_zero
    have h3 := (abs_le.1 (abs_re_le_norm (u ^ 2))).2
    rw [sub_re, one_re]; linarith
  obtain ⟨a, ha⟩ := h1.isExactOn_ball
  exact ⟨a, ha⟩

lemma asn_deriv_real {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - (x : ℂ) ^ 2) ^ (-(1 / 2) : ℂ) = ((1 / √(1 - x ^ 2) : ℝ) : ℂ) :=
  by
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h2 : 1 / √(1 - x ^ 2) = (1 - x ^ 2) ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg h1.le, one_div]
  rw [h2, ofReal_cpow h1.le]; push_cast; rfl

lemma asn_real {a : ℂ → ℂ}
    (ha : ∀ u ∈ ball (0 : ℂ) 1, HasDerivAt a ((1 - u ^ 2) ^ (-(1 / 2) : ℂ)) u) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : a x = a 0 + Real.arcsin x :=
  by
  have h1 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => a x - (Real.arcsin x : ℂ)) 0 x :=
    fun x hx =>
    by
    have h2 :=
      (ha x (by
        rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
        exact hx)).comp_ofReal
    have h3 := (Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).ofReal_comp
    rw [asn_deriv_real hx] at h2
    have h4 := h2.sub h3
    rw [sub_self] at h4; exact h4
  have h2 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (h1 x hx).deriv) hx (y := 0) (by simp)
  simp only [ofReal_zero, Real.arcsin_zero, sub_zero] at h2
  rw [← h2]; ring

/-- the annulus `e⁻ᵗ < |w| < eᵗ` -/
def Uan (t : ℝ) : Set ℂ := {w | Real.exp (-t) < ‖w‖ ∧ ‖w‖ < Real.exp t}

lemma Uan_open (t : ℝ) : IsOpen (Uan t) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

lemma Uan_volume (t : ℝ) :
    volume (Uan t) ≤ ENNReal.ofReal (π * (Real.exp (2 * t) - Real.exp (-(2 * t)))) :=
  by
  have h1 : Uan t = ball 0 (Real.exp t) \ closedBall 0 (Real.exp (-t)) := by
    ext w; rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, and_comm]; rfl
  rcases le_or_gt t 0 with ht | ht
  · have : Uan t = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro w hw
      have := Real.exp_le_exp.2 (show t ≤ -t by linarith)
      linarith [hw.1, hw.2]
    rw [this]; simp
  rw [h1,
    measure_sdiff (closedBall_subset_ball (Real.exp_lt_exp.2 (by linarith)))
      measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
    Complex.volume_ball, Complex.volume_closedBall]
  have e1 :
    ∀ s : ℝ,
      ENNReal.ofReal (Real.exp s) ^ 2 * NNReal.pi = ENNReal.ofReal (π * Real.exp (2 * s)) :=
    fun s =>
    by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm π,
      ENNReal.ofReal_mul (Real.exp_pos _).le];
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  rw [e1, e1, ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [show 2 * -t = -(2 * t) by ring]; ring

lemma Uan_thin {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ w ∈ Uan t, |‖w‖ - 1| < ε :=
  by
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp t < 1 + ε :=
    (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).eventually_lt_const (by linarith)
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), 1 - ε < Real.exp (-t) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto' 0 1 (by simp)).eventually_const_lt
      (by linarith)
  filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3] with t h2 h3 w hw
  rw [abs_lt]; constructor <;> linarith [hw.1, hw.2]

/-- a neighbourhood of the unit circle contains the thin annuli -/
lemma Uan_sub {V : Set ℂ} (hV : IsOpen V) (h : sphere (0 : ℂ) 1 ⊆ V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Uan t ⊆ V :=
  by
  obtain ⟨ε, hε, h1⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hV h
  filter_upwards [Uan_thin hε] with t ht w hw
  refine h1 (mem_thickening_iff.2 ?_)
  have hw0 : 0 < ‖w‖ := (Real.exp_pos _).trans hw.1
  have hwc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
  refine
    ⟨w / ‖w‖, by
      rw [mem_sphere_zero_iff_norm, norm_div, norm_real, norm_norm, div_self hw0.ne'], ?_⟩
  have h4 : w - w / ‖w‖ = ((‖w‖ - 1 : ℝ) : ℂ) * (w / ‖w‖) := by push_cast; field_simp
  rw [dist_eq_norm, h4, norm_mul, norm_div, norm_real, norm_real, norm_norm,
    div_self hw0.ne', mul_one, Real.norm_eq_abs]
  exact ht w hw

lemma exp_thin {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (2 * t) - Real.exp (-(2 * t)) ≤ 4 * t * (1 + τ) :=
  by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t) - Real.exp (-(2 * t))) 4 0 :=
    by
    have k1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    have k2 := k1.exp.sub k1.neg.exp
    refine k2.congr_deriv ?_
    norm_num
  have h2 := (hasDerivAt_iff_isLittleO.1 h1).def (show 0 < 4 * τ by positivity)
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  simp only [mul_zero, neg_zero, sub_self, sub_zero, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos ht0'] at ht
  have := (abs_le.1 ht).2
  linarith

/-- **The test rings.** Thin rings about a doubled segment of length about `π`, with a chart whose
derivative is almost bounded by `1`. -/
theorem test_ring {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) : ∃ t : ℝ, 0 < t ∧ ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F (Uan t) ∧ InjOn F (Uan t) ∧ volume (F '' Uan t) ≤ ENNReal.ofReal (4 * π *
    t * (1 + τ)) ∧
    ∀ ρ ρ' : ℝ, 0 < ρ → 0 < ρ' → (ρ : ℂ) * I ∈ Uan t → -((ρ' : ℂ) * I) ∈ Uan t → ‖F (ρ * I)
        - F (-(ρ' * I)) - π‖ ≤ τ := by
  obtain ⟨a, ha⟩ := exists_asn
  -- the constants
  obtain ⟨k, hk0, hk1, hk⟩ : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ |2 * Real.arcsin k - π| < τ / 3 := by
    have h1 : Tendsto (fun k => 2 * Real.arcsin k - π) (𝓝[<] 1) (𝓝 0) := by
      have : Continuous fun k => 2 * Real.arcsin k - π := by fun_prop
      exact (this.tendsto' 1 0 (by rw [Real.arcsin_one]; ring)).mono_left nhdsWithin_le_nhds
    have h2 := h1.eventually (Metric.ball_mem_nhds 0 (show 0 < τ / 3 by positivity))
    obtain ⟨k, k1, k2⟩ := (h2.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    exact ⟨k, k2.1, k2.2, by simpa [Real.dist_eq] using k1⟩
  set δ := √(τ / 8) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = τ / 8 := Real.sq_sqrt (by positivity)
  set u : ℂ → ℂ := fun w => k * ((w - w⁻¹) / (2 * I)) with hu
  set F : ℂ → ℂ := fun w => a (u w) + δ * I * ((w + w⁻¹) / 2) with hF
  set F' : ℂ → ℂ := fun w => (1 - u w ^ 2) ^ (-(1 / 2) : ℂ) * (k * ((1 + (w ^ 2)⁻¹) / (2 * I)))
      + δ * I * ((1 - (w ^ 2)⁻¹) / 2) with hF'
  have hder : ∀ w : ℂ, w ≠ 0 → u w ∈ ball (0 : ℂ) 1 → HasDerivAt F (F' w) w := fun w hw huw => by
    have h1 := hasDerivAt_inv hw
    have h2 : HasDerivAt u (k * ((1 - -(w ^ 2)⁻¹) / (2 * I))) w := (((hasDerivAt_id w).sub
        h1).div_const _).const_mul _
    have h3 := ((ha _ huw).comp w h2).add ((((hasDerivAt_id w).add h1).div_const 2).const_mul (δ *
        I))
    refine h3.congr_deriv ?_
    simp only [hF']; ring
  -- on the circle
  have hcirc : ∀ w ∈ sphere (0 : ℂ) 1, w⁻¹ = conj w := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [inv_def, normSq_eq_norm_sq, hw]; simp
  have hucirc : ∀ w ∈ sphere (0 : ℂ) 1, u w = ((k * w.im : ℝ) : ℂ) := fun w hw => by
    simp only [hu]; rw [hcirc w hw, sub_conj]; push_cast; field_simp
  have himc : ∀ w ∈ sphere (0 : ℂ) 1, k * w.im ∈ Ioo (-1 : ℝ) 1 := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    have := abs_le.1 (abs_im_le_norm w); rw [hw] at this
    constructor <;> nlinarith [this.1, this.2]
  have hub : ∀ w ∈ sphere (0 : ℂ) 1, u w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [hucirc w hw, mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact himc w hw
  have hFc : ∀ w ∈ sphere (0 : ℂ) 1, F w = a 0 + Real.arcsin (k * w.im) + (δ * w.re : ℝ) * I :=
      fun w hw => by
    simp only [hF]; rw [hucirc w hw, asn_real ha (himc w hw), hcirc w hw, add_conj]; push_cast; ring
  have hs0 : ∀ w ∈ sphere (0 : ℂ) 1, w ≠ 0 := fun w hw h => by rw [h] at hw; simp at hw
  have hF'c : ∀ w ∈ sphere (0 : ℂ) 1, F' w ≠ 0 ∧ ‖F' w‖ ^ 2 ≤ 1 + δ ^ 2 := fun w hw => by
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hw0 := hs0 w hw
    have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hw1, normSq_apply] at this
      linarith
    have hpos : 0 < 1 - (k * w.im) ^ 2 := by have := himc w hw; nlinarith [this.1, this.2]
    set g := 1 / √(1 - (k * w.im) ^ 2) with hg
    have hg0 : 0 < g := by positivity
    have hg2 : g ^ 2 = 1 / (1 - (k * w.im) ^ 2) := by rw [hg, div_pow, Real.sq_sqrt hpos.le,
        one_pow]
    have h1 : w * F' w = ((-(δ * w.im) : ℝ) : ℂ) + ((-(g * k * w.re) : ℝ) : ℂ) * I := by
      have e1 : w * F' w = (1 - u w ^ 2) ^ (-(1 / 2) : ℂ) * (k * ((w + w⁻¹) / (2 * I)))
          + δ * I * ((w - w⁻¹) / 2) := by simp only [hF']; field_simp
      rw [e1, hucirc w hw, asn_deriv_real (himc w hw), hcirc w hw, add_conj, sub_conj, ← hg]
      push_cast; field_simp; ring_nf; rw [show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring];
          ring_nf; rw [I_sq]; ring
    have h2 : ‖F' w‖ ^ 2 = δ ^ 2 * w.im ^ 2 + g ^ 2 * k ^ 2 * w.re ^ 2 := by
      have : ‖w * F' w‖ ^ 2 = ‖F' w‖ ^ 2 := by rw [norm_mul, hw1, one_mul]
      rw [← this, h1, Complex.sq_norm, normSq_add_mul_I]; ring
    have h3 : g ^ 2 * k ^ 2 * w.re ^ 2 ≤ 1 := by
      rw [hg2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hpos]; nlinarith
    constructor
    · intro h
      rw [h, norm_zero, zero_pow two_ne_zero] at h2
      have p1 : 0 ≤ δ ^ 2 * w.im ^ 2 := by positivity
      have p2 : 0 ≤ g ^ 2 * k ^ 2 * w.re ^ 2 := by positivity
      have q1 : w.im ^ 2 = 0 := by
        have : δ ^ 2 * w.im ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      have q2 : w.re ^ 2 = 0 := by
        have : g ^ 2 * k ^ 2 * w.re ^ 2 = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    · rw [h2]; nlinarith [sq_nonneg w.re, sq_nonneg δ]
  -- continuity near the circle
  have hF'cont : ∀ w ∈ sphere (0 : ℂ) 1, ContinuousAt F' w := fun w hw => by
    have hw0 := hs0 w hw
    have hu1 : ContinuousAt u w := by
      simp only [hu]
      exact continuousAt_const.mul ((continuousAt_id.sub (continuousAt_inv₀ hw0)).div_const _)
    have h1 : 1 - u w ^ 2 ∈ slitPlane := by
      left; rw [hucirc w hw, ← ofReal_pow, sub_re, one_re, ofReal_re]
      have := himc w hw; nlinarith [this.1, this.2]
    have hi : ContinuousAt (fun w : ℂ => (w ^ 2)⁻¹) w := (continuousAt_id.pow 2).inv₀ (pow_ne_zero
        2 hw0)
    simp only [hF']
    exact ((((continuousAt_const.sub (hu1.pow 2)).cpow continuousAt_const h1)).mul
        (continuousAt_const.mul ((continuousAt_const.add hi).div_const _))).add
      (continuousAt_const.mul ((continuousAt_const.sub hi).div_const _))
  have hucont : ∀ w ∈ sphere (0 : ℂ) 1, ContinuousAt u w := fun w hw => by
    simp only [hu]; exact continuousAt_const.mul ((continuousAt_id.sub (continuousAt_inv₀ (hs0 w
        hw))).div_const _)
  -- injectivity near the circle
  have hinj : InjOn F (sphere 0 1) := fun w hw w' hw' h => by
    rw [hFc w hw, hFc w' hw', add_assoc, add_assoc] at h
    have h1 := add_left_cancel h
    have h2 := congrArg re h1
    have h3 := congrArg im h1
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, zero_add, add_zero] at h2 h3
    have h4 := himc w hw; have h5 := himc w' hw'
    have h6 := Real.injOn_arcsin ⟨h4.1.le, h4.2.le⟩ ⟨h5.1.le, h5.2.le⟩ h2
    exact Complex.ext (mul_left_cancel₀ hδ0.ne' h3) (mul_left_cancel₀ hk0.ne' h6)
  have hev : ∀ w ∈ sphere (0 : ℂ) 1, ∀ᶠ v in 𝓝 w, HasDerivAt F (F' v) v := fun w hw => by
    filter_upwards [isOpen_ne.mem_nhds (hs0 w hw), (hucont w hw).eventually_mem
        (isOpen_ball.mem_nhds (hub w hw))] with v h1 h2 using hder v h1 h2
  obtain ⟨V₁, hV₁o, hV₁, hV₁i⟩ := hinj.exists_isOpen_superset (isCompact_sphere 0 1)
      (fun w hw => (hev w hw).self_of_nhds.continuousAt) fun w hw => by
    have h1 : HasStrictDerivAt F (F' w) w := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (hev w
        hw) (hF'cont w hw)
    have h2 := (h1.hasStrictFDerivAt_equiv (hF'c w hw).1).eventually_left_inverse
    exact ⟨_, h2, fun x hx y hy hxy => by
      rw [mem_ofPred_eq] at hx hy; rw [← hx, hxy]; exact hy⟩
  -- the neighbourhood where all estimates hold
  set V₂ := interior {v : ℂ | HasDerivAt F (F' v) v ∧ ‖F' v‖ ^ 2 < 1 + τ / 4} with hV₂
  have hV₂s : sphere (0 : ℂ) 1 ⊆ V₂ := fun w hw => by
    rw [hV₂, mem_interior_iff_mem_nhds]
    exact (hev w hw).and (((hF'cont w hw).norm.pow 2).eventually_lt_const (by
        have := (hF'c w hw).2; rw [hδ2] at this; change ‖F' w‖ ^ 2 < _; linarith))
  have hI : (I : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hI' : (-I : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨ε₁, hε₁, n1⟩ := Metric.continuousAt_iff.1 (hev I hI).self_of_nhds.continuousAt (τ / 3)
      (by positivity)
  obtain ⟨ε₂, hε₂, n2⟩ := Metric.continuousAt_iff.1 (hev (-I) hI').self_of_nhds.continuousAt (τ /
      3) (by positivity)
  obtain ⟨t, t1, t2, t3, t4, t5, ht⟩ := ((Uan_sub hV₁o hV₁).and ((Uan_sub isOpen_interior
      hV₂s).and ((Uan_thin hε₁).and ((Uan_thin hε₂).and
    ((exp_thin (show 0 < τ / 3 by positivity)).and self_mem_nhdsWithin))))).exists
  have ht0 : 0 < t := ht
  have hd : ∀ w ∈ Uan t, HasDerivAt F (F' w) w ∧ ‖F' w‖ ^ 2 < 1 + τ / 4 := fun w hw =>
      interior_subset (t2 hw)
  refine ⟨t, ht0, F, fun w hw => (hd w hw).1.differentiableAt.differentiableWithinAt,
      hV₁i.mono t1, ?_, fun ρ ρ' hρ hρ' h1 h2 => ?_⟩
  · rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (Uan_open t).measurableSet (fun w hw =>
      (fderiv_hol (hd w hw).1).1.hasFDerivAt.hasFDerivWithinAt) (hV₁i.mono t1)]
    calc ∫⁻ w in Uan t, ENNReal.ofReal |(fderiv ℝ F w).det| ≤ ∫⁻ _ in Uan t, ENNReal.ofReal (1 + τ
        / 4) := by
          refine setLIntegral_mono' (Uan_open t).measurableSet fun w hw =>
              ENNReal.ofReal_le_ofReal ?_
          rw [(fderiv_hol (hd w hw).1).2.2, abs_of_nonneg (by positivity)]; exact (hd w hw).2.le
      _ = ENNReal.ofReal (1 + τ / 4) * volume (Uan t) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 + τ / 4) * ENNReal.ofReal (π * (4 * t * (1 + τ / 3))) := by
          gcongr; exact (Uan_volume t).trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal ((1 + τ / 4) * (π * (4 * t * (1 + τ / 3)))) := (ENNReal.ofReal_mul (by
          positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 + τ / 4) * (1 + τ / 3) ≤ 1 + τ := by nlinarith
          calc (1 + τ / 4) * (π * (4 * t * (1 + τ / 3))) = 4 * π * t * ((1 + τ / 4) * (1 + τ / 3))
              := by ring
            _ ≤ _ := by gcongr
  · have e1 : F I - F (-I) = ((2 * Real.arcsin k : ℝ) : ℂ) := by
      rw [hFc I hI, hFc (-I) hI']; simp; ring
    have m1 : dist ((ρ : ℂ) * I) I < ε₁ := by
      have := t3 _ h1
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hρ.le] at this
      rwa [dist_eq_norm, show (ρ : ℂ) * I - I = ((ρ - 1 : ℝ) : ℂ) * I by push_cast; ring,
          norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have m2 : dist (-((ρ' : ℂ) * I)) (-I) < ε₂ := by
      have := t4 _ h2
      rw [norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hρ'.le] at this
      rwa [dist_neg_neg, dist_eq_norm, show (ρ' : ℂ) * I - I = ((ρ' - 1 : ℝ) : ℂ)
          * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have k1 := n1 m1; have k2 := n2 m2
    rw [dist_eq_norm] at k1 k2
    have k3 : ‖F I - F (-I) - π‖ < τ / 3 := by
      rw [e1, ← ofReal_sub, norm_real]; exact hk
    have k4 : F (ρ * I) - F (-(ρ' * I)) - π = (F (ρ * I) - F I) - (F (-(ρ' * I)) - F (-I))
        + (F I - F (-I) - π) := by ring
    rw [k4]
    have k5 := norm_add_le ((F (ρ * I) - F I) - (F (-(ρ' * I)) - F (-I))) (F I - F (-I) - π)
    have k6 := norm_sub_le (F (ρ * I) - F I) (F (-(ρ' * I)) - F (-I))
    linarith

end MLC.RingD
