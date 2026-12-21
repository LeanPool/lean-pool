/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.DobnerAux
public import LeanPool.DeBruijnNewman.XiGauss
import LeanPool.DeBruijnNewman.Xi

/-!
# Dobner's main theorem (milestones B2'–B5')

`Ξ_κ(J(s))/γ_t(s) → F_κ(s)` in a vertical strip.

On the line `Re z = 2` we have `ξ(z) = γξ(z) ζ(z)`. We approximate `γξ(z)` by
`γ̂(z) = γξ(s) e^{L(s)(z−s)}`:
* the main term is exact: `(πκ)^{−1/2} ∫ γ̂ ζ e^{(J−z)²/κ} = γ_t(s) F_κ(s)` (Gaussian integrals);
* the error is bounded pointwise by `η · C e^{c|u| − u²/(2κ)}`, where `u = Im z − Im s`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric

noncomputable section

namespace DBN

/-! ### Algebra -/

/-- `γξ(s) e^{L(z−s)} e^{(J−z)²/κ} = γ_t(s) e^{(z−s)²/κ}`. -/
lemma gammaHat_mul_G {κ : ℝ} (hκ : 0 < κ) (s z : ℂ) :
    γξ s * cexp (Lξ s * (z - s)) * cexp ((Jξ κ s - z) ^ 2 / κ) =
      γt κ s * cexp ((z - s) ^ 2 / κ) := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  unfold γt
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr! 2
  unfold Jξ
  push_cast
  field_simp
  ring

lemma one_div_cpow_eq (n : ℕ) (z : ℂ) :
    1 / ((n : ℂ) + 1) ^ z = cexp (-(Real.log ((n : ℝ) + 1) : ℂ) * z) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [h1, cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le, one_div, ← Complex.exp_neg]
  ring_nf

lemma cpow_neg_eq (n : ℕ) (s : ℂ) :
    ((n : ℂ) + 1) ^ (-s) = cexp (-(Real.log ((n : ℝ) + 1) : ℂ) * s) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [h1, cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le]
  ring_nf

/-- The `n`-th summand of the main term, as a Gaussian in `v`. -/
lemma term_eq {κ : ℝ} (hκ : 0 < κ) (s : ℂ) (n : ℕ) (v : ℝ) :
    γξ s * cexp (Lξ s * (2 + I * v - s)) * (1 / ((n : ℂ) + 1) ^ (2 + I * v)) *
      cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ) =
    γξ s * cexp ((-(κ : ℂ)⁻¹) * (v : ℂ) ^ 2 +
      (I * (2 * (2 - s) / κ - Real.log ((n : ℝ) + 1))) * v +
      ((2 - s) ^ 2 / κ + κ / 4 * Lξ s ^ 2 - 2 * Real.log ((n : ℝ) + 1))) := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [one_div_cpow_eq, mul_assoc (γξ s), mul_assoc (γξ s),
    ← Complex.exp_add, ← Complex.exp_add]
  congr! 2
  unfold Jξ
  push_cast
  field_simp
  linear_combination 16 * (v : ℂ) ^ 2 * I_sq

lemma hb_neg {κ : ℝ} (hκ : 0 < κ) : (-(κ : ℂ)⁻¹).re < 0 := by
  have : (-(κ : ℂ)⁻¹).re = -κ⁻¹ := by simp
  rw [this]; exact neg_neg_of_pos (inv_pos.mpr hκ)

lemma sqrt_pi_kappa_eq {κ : ℝ} (hκ : 0 < κ) :
    ((Real.pi : ℂ) / -(-(κ : ℂ)⁻¹)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi * κ) : ℂ) := by
  rw [neg_neg, div_inv_eq_mul, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * κ)]
  push_cast
  ring_nf

/-- The integral of the `n`-th summand: `√(πκ) γ_t(s) e^{−(κ/4) log²(n+1)} (n+1)^{−s}`. -/
lemma integral_term {κ : ℝ} (hκ : 0 < κ) (s : ℂ) (n : ℕ) :
    ∫ v : ℝ, γξ s * cexp (Lξ s * (2 + I * v - s)) * (1 / ((n : ℂ) + 1) ^ (2 + I * v)) *
      cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ) =
    (Real.sqrt (Real.pi * κ) : ℂ) * γt κ s *
      (((Real.exp (-(κ / 4) * Real.log ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) * ((n : ℂ) + 1) ^ (-s)) := by
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  simp_rw [term_eq hκ s n]
  rw [integral_const_mul, integral_cexp_quadratic (hb_neg hκ), sqrt_pi_kappa_eq hκ,
    cpow_neg_eq, Complex.ofReal_exp]
  unfold γt
  have hE : (2 - s) ^ 2 / κ + κ / 4 * Lξ s ^ 2 - 2 * (Real.log ((n : ℝ) + 1) : ℂ) -
      (I * (2 * (2 - s) / κ - (Real.log ((n : ℝ) + 1) : ℂ))) ^ 2 / (4 * -(κ : ℂ)⁻¹) =
      (s - Jξ κ s) ^ 2 / κ + ((((-(κ / 4) * Real.log ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) +
        -(Real.log ((n : ℝ) + 1) : ℂ) * s) := by
    unfold Jξ
    push_cast
    field_simp
    linear_combination 4 * (2 * (2 - s) - (κ : ℂ) * (Real.log ((n : ℝ) + 1) : ℂ)) ^ 2 * I_sq
  rw [hE, Complex.exp_add, Complex.exp_add]
  ring

lemma norm_one_div_cpow_two_add (n : ℕ) (v : ℝ) :
    ‖1 / ((n : ℂ) + 1) ^ (2 + I * (v : ℂ))‖ = 1 / ((n : ℝ) + 1) ^ 2 := by
  have h1 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_one, h1, norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have : (2 + I * (v : ℂ)).re = 2 := by simp
  rw [this]
  push_cast
  rw [Real.rpow_two]

/-- **The main term**: `∫ γ̂ ζ e^{(J−z)²/κ} = √(πκ) γ_t(s) F_κ(s)`. -/
theorem integral_main {κ : ℝ} (hκ : 0 < κ) (s : ℂ) :
    ∫ v : ℝ, γξ s * cexp (Lξ s * (2 + I * v - s)) * riemannZeta (2 + I * v) *
      cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ) =
    (Real.sqrt (Real.pi * κ) : ℂ) * γt κ s * Ft κ s := by
  let F : ℕ → ℝ → ℂ := fun n v ↦ γξ s * cexp (Lξ s * (2 + I * v - s)) *
    (1 / ((n : ℂ) + 1) ^ (2 + I * v)) * cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ)
  have hsum : ∀ v : ℝ, γξ s * cexp (Lξ s * (2 + I * v - s)) * riemannZeta (2 + I * v) *
      cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ) = ∑' n, F n v := by
    intro v
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp), ← tsum_mul_left, ← tsum_mul_right]
  simp_rw [hsum]
  have hint : ∀ n, Integrable (F n) := by
    intro n
    have := (integrable_cexp_quadratic' (hb_neg hκ)
      (I * (2 * (2 - s) / κ - Real.log ((n : ℝ) + 1)))
      ((2 - s) ^ 2 / κ + κ / 4 * Lξ s ^ 2 - 2 * Real.log ((n : ℝ) + 1))).const_mul (γξ s)
    exact this.congr (Eventually.of_forall fun v ↦ (term_eq hκ s n v).symm)
  have key : ∀ (m : ℕ) (v : ℝ), ‖F m v‖ = ‖γξ s * cexp (Lξ s * (2 + I * v - s))‖ *
      (1 / ((m : ℝ) + 1) ^ 2) * ‖cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ)‖ := by
    intro m v
    change ‖γξ s * cexp (Lξ s * (2 + I * v - s)) * (1 / ((m : ℂ) + 1) ^ (2 + I * v)) *
      cexp ((Jξ κ s - 2 - I * v) ^ 2 / κ)‖ = _
    rw [norm_mul, norm_mul _ (1 / ((m : ℂ) + 1) ^ (2 + I * v)), norm_one_div_cpow_two_add]
  have hnorm : ∀ n v, ‖F n v‖ = (1 / ((n : ℝ) + 1) ^ 2) * ‖F 0 v‖ := by
    intro n v
    rw [key n v, key 0 v]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, mul_one]
    ring
  have hsumm : Summable fun n ↦ ∫ v, ‖F n v‖ := by
    have e : (fun n ↦ ∫ v, ‖F n v‖) = fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * ∫ v, ‖F 0 v‖ := by
      funext n
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ hnorm n v)
    rw [e]
    exact summable_one_div_succ_sq.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hint hsumm]
  have hterm : ∀ n, ∫ v, F n v = (Real.sqrt (Real.pi * κ) : ℂ) * γt κ s *
      (((Real.exp (-(κ / 4) * Real.log ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) * ((n : ℂ) + 1) ^ (-s)) :=
    fun n ↦ integral_term hκ s n
  rw [tsum_congr hterm, tsum_mul_left]
  rfl

/-! ### The error: identities and bounds in each region -/

lemma convex_UHP : Convex ℝ UHP := convex_halfSpace_im_gt 0

lemma segment_mem_UHP {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (s + t * (z - s)).im := by
  have : (s + t * (z - s)).im = (1 - t) * s.im + t * z.im := by simp; ring
  rw [this]
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; simpa using hs
  · nlinarith [ht.2]

lemma continuousOn_Lξ_segment {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im) :
    ContinuousOn (fun t : ℝ ↦ Lξ (s + t * (z - s))) (Set.Icc 0 1) := by
  refine differentiableOn_Lξ.continuousOn.comp (by fun_prop) ?_
  intro t ht
  exact segment_mem_UHP hs hz ht

/-- Region I: if `Lξ` varies little on the segment `[s, z]`, the error is small. -/
lemma err_region_one {κ : ℝ} (hκ : 0 < κ) {s z : ℂ} (hs : 0 < s.im) (hz : 0 < z.im) {δ : ℝ}
    (hδ : 0 ≤ δ) (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Lξ (s + t * (z - s)) - Lξ s‖ ≤ ‖z - s‖ * δ) :
    ‖(γξ z - γξ s * cexp (Lξ s * (z - s))) * cexp ((Jξ κ s - z) ^ 2 / κ)‖ ≤
      ‖γt κ s‖ * ‖cexp ((z - s) ^ 2 / κ)‖ *
        (‖z - s‖ ^ 2 * δ * Real.exp (‖z - s‖ ^ 2 * δ)) := by
  have hODE := eq_mul_exp_segInt isOpen_UHP convex_UHP differentiableOn_γξ
    (fun ζ hζ ↦ γξ_ne_zero hζ) (s := s) (z := z) hs hz
  have hint : IntervalIntegrable (fun t : ℝ ↦ Lξ (s + t * (z - s))) volume 0 1 :=
    (continuousOn_Lξ_segment hs hz).intervalIntegrable_of_Icc zero_le_one
  set R := segInt (fun ζ ↦ Lξ ζ - Lξ s) s z with hR
  have hseg : segInt (logDeriv γξ) s z = Lξ s * (z - s) + R := by
    rw [hR, segInt_sub_const hint]
    change segInt Lξ s z = _
    ring
  have hRle : ‖R‖ ≤ ‖z - s‖ ^ 2 * δ := by
    have := norm_segInt_le (f := fun ζ ↦ Lξ ζ - Lξ s) (s := s) (z := z) hL
    rw [← hR] at this
    calc ‖R‖ ≤ ‖z - s‖ * (‖z - s‖ * δ) := this
      _ = ‖z - s‖ ^ 2 * δ := by ring
  have e : (γξ z - γξ s * cexp (Lξ s * (z - s))) * cexp ((Jξ κ s - z) ^ 2 / κ) =
      γt κ s * cexp ((z - s) ^ 2 / κ) * (cexp R - 1) := by
    rw [← gammaHat_mul_G hκ s z, hODE, hseg, Complex.exp_add]
    ring
  rw [e, norm_mul, norm_mul]
  gcongr
  refine (norm_exp_sub_one_le' R).trans ?_
  gcongr

/-- Region II: a crude bound. -/
lemma err_region_two {κ : ℝ} (hκ : 0 < κ) {s z : ℂ} (hs : γξ s ≠ 0) :
    ‖(γξ z - γξ s * cexp (Lξ s * (z - s))) * cexp ((Jξ κ s - z) ^ 2 / κ)‖ ≤
      ‖γξ z‖ * (‖γt κ s‖ * ‖cexp ((z - s) ^ 2 / κ)‖ * Real.exp (‖Lξ s‖ * ‖z - s‖) / ‖γξ s‖) +
        ‖γt κ s‖ * ‖cexp ((z - s) ^ 2 / κ)‖ := by
  have hG := gammaHat_mul_G hκ s z
  have hne : γξ s * cexp (Lξ s * (z - s)) ≠ 0 := mul_ne_zero hs (Complex.exp_ne_zero _)
  have hGe : cexp ((Jξ κ s - z) ^ 2 / κ) =
      γt κ s * cexp ((z - s) ^ 2 / κ) / (γξ s * cexp (Lξ s * (z - s))) := by
    rw [← hG]; field_simp
  have hexp : Real.exp (-(‖Lξ s‖ * ‖z - s‖)) ≤ ‖cexp (Lξ s * (z - s))‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have := Complex.abs_re_le_norm (Lξ s * (z - s))
    rw [norm_mul] at this
    linarith [neg_abs_le (Lξ s * (z - s)).re]
  have hnG : ‖cexp ((Jξ κ s - z) ^ 2 / κ)‖ ≤
      ‖γt κ s‖ * ‖cexp ((z - s) ^ 2 / κ)‖ * Real.exp (‖Lξ s‖ * ‖z - s‖) / ‖γξ s‖ := by
    rw [hGe, norm_div, norm_mul, norm_mul]
    have hpos : 0 < ‖γξ s‖ := norm_pos_iff.mpr hs
    have hpos2 : 0 < ‖cexp (Lξ s * (z - s))‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    rw [div_le_div_iff₀ (by positivity) hpos]
    have h1 : 1 ≤ ‖cexp (Lξ s * (z - s))‖ * Real.exp (‖Lξ s‖ * ‖z - s‖) := by
      have := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (‖Lξ s‖ * ‖z - s‖)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h0 : 0 ≤ ‖γt κ s‖ * ‖cexp ((z - s) ^ 2 / κ)‖ * ‖γξ s‖ := by positivity
    nlinarith
  calc ‖(γξ z - γξ s * cexp (Lξ s * (z - s))) * cexp ((Jξ κ s - z) ^ 2 / κ)‖
      ≤ ‖γξ z‖ * ‖cexp ((Jξ κ s - z) ^ 2 / κ)‖ +
        ‖γξ s * cexp (Lξ s * (z - s)) * cexp ((Jξ κ s - z) ^ 2 / κ)‖ := by
        rw [sub_mul, ← norm_mul]
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [hG, norm_mul]
        gcongr

/-! ### Constants attached to the strip, and a lower bound for `γξ` -/

/-- `D = max(|a−2|, |b−2|)`. -/
def cD (a b : ℝ) : ℝ := max |a - 2| |b - 2|
/-- `A = |a|/2`. -/
def cA (a : ℝ) : ℝ := |a| / 2
/-- `B₀ = |a| + |b| + 2`. -/
def cB (a b : ℝ) : ℝ := |a| + |b| + 2
/-- The constant in `norm_Lξ_le`. -/
def cC0 : ℝ := 2 + |Real.log Real.pi| / 2 + |Real.eulerMascheroniConstant| / 2
/-- `α = C₀ + (B₀/2 + 1) T₁(A, 1)/2`. -/
def cα (a b : ℝ) : ℝ := cC0 + (cB a b / 2 + 1) * T1 (cA a) 1 / 2
/-- `β = T₁(A, 1)/4`. -/
def cβ (a : ℝ) : ℝ := T1 (cA a) 1 / 4
/-- `K = 1 + Dβ`. -/
def cK (a b : ℝ) : ℝ := 1 + cD a b * cβ a

lemma cA_nonneg (a : ℝ) : 0 ≤ cA a := by unfold cA; positivity
lemma cD_nonneg (a b : ℝ) : 0 ≤ cD a b := le_max_of_le_left (abs_nonneg _)
lemma cβ_nonneg (a : ℝ) : 0 ≤ cβ a := by
  unfold cβ; have := T1_nonneg (Y := 1) (cA_nonneg a); positivity
lemma cα_nonneg (a b : ℝ) : 0 ≤ cα a b := by
  unfold cα cC0 cB; have := T1_nonneg (Y := 1) (cA_nonneg a); positivity
lemma cK_pos (a b : ℝ) : 0 < cK a b := by
  unfold cK; have := cD_nonneg a b; have := cβ_nonneg a; positivity

lemma abs_two_sub_le {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) : |2 - x| ≤ cD a b := by
  unfold cD
  rw [abs_sub_comm]
  rcases le_total x 2 with h | h
  · rw [abs_of_nonpos (by linarith)]
    exact le_max_of_le_left (le_abs.mpr (Or.inr (by linarith)))
  · rw [abs_of_nonneg (by linarith)]
    exact le_max_of_le_right (le_abs.mpr (Or.inl (by linarith)))

lemma half_re_ge {a b x : ℝ} (ha : a ≤ x) (_hb : x ≤ b) {r : ℝ} (hr : min x 2 ≤ r) :
    -cA a ≤ r / 2 := by
  unfold cA
  have : -|a| ≤ min x 2 := le_min (by linarith [neg_abs_le a]) (by linarith [abs_nonneg a])
  linarith

/-- `|γξ(s)| ≥ e^{−Dα} e^{−K Im s}` in the strip, for `Im s ≥ 3`. -/
lemma norm_γξ_ge {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) (hy : 3 ≤ s.im) :
    Real.exp (-(cD a b * cα a b)) * Real.exp (-(cK a b * s.im)) ≤ ‖γξ s‖ := by
  set y := s.im with hydef
  have hy0 : 0 < y := by linarith
  set s₀ : ℂ := 2 + I * y with hs₀
  have hs₀i : s₀.im = y := by simp [hs₀]
  have hs₀r : s₀.re = 2 := by simp [hs₀]
  have hODE := eq_mul_exp_segInt isOpen_UHP convex_UHP differentiableOn_γξ
    (fun ζ hζ ↦ γξ_ne_zero hζ) (s := s₀) (z := s) (by simp [UHP, hs₀i, hy0]) hy0
  have hdiff : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hs₀, hydef]
  have hnd : ‖s - s₀‖ ≤ cD a b := by
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact abs_two_sub_le ha hb
  have hLb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Lξ (s₀ + t * (s - s₀))‖ ≤ cα a b + cβ a * y := by
    intro t ht
    set ζ := s₀ + t * (s - s₀) with hζ
    have hζr : ζ.re = 2 + t * (s.re - 2) := by rw [hζ, hdiff]; simp [hs₀]
    have hζi : ζ.im = y := by rw [hζ, hdiff]; simp [hs₀]
    have hmin : min s.re 2 ≤ ζ.re := by
      rw [hζr]
      rcases le_total s.re 2 with h | h
      · rw [min_eq_left h]; nlinarith [ht.1, ht.2]
      · rw [min_eq_right h]; nlinarith [ht.1, ht.2]
    have hre : -cA a ≤ (ζ / 2).re := by
      rw [Complex.div_ofNat_re]; exact half_re_ge ha hb hmin
    have hL := norm_Lξ_le (cA_nonneg a) hre le_rfl (by rw [hζi]; linarith)
    have hnζ : ‖ζ‖ ≤ cB a b + y := by
      refine (Complex.norm_le_abs_re_add_abs_im ζ).trans ?_
      rw [hζi, abs_of_pos hy0]
      have : |ζ.re| ≤ |a| + |b| + 2 := by
        rw [hζr, abs_le]
        have hxa : -|a| ≤ s.re := by linarith [neg_abs_le a]
        have hxb : s.re ≤ |b| := hb.trans (le_abs_self b)
        constructor <;> nlinarith [ht.1, ht.2, abs_nonneg a, abs_nonneg b]
      unfold cB; linarith
    have hT := T1_nonneg (Y := 1) (cA_nonneg a)
    calc ‖Lξ ζ‖ ≤ cC0 + (‖ζ‖ / 2 + 1) * T1 (cA a) 1 / 2 := hL
      _ ≤ cC0 + ((cB a b + y) / 2 + 1) * T1 (cA a) 1 / 2 := by gcongr
      _ = cα a b + cβ a * y := by unfold cα cβ; ring
  have hseg := norm_segInt_le hLb
  have hexp : Real.exp (-(cD a b * (cα a b + cβ a * y))) ≤ ‖cexp (segInt Lξ s₀ s)‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 := Complex.abs_re_le_norm (segInt Lξ s₀ s)
    have h2 : ‖segInt Lξ s₀ s‖ ≤ cD a b * (cα a b + cβ a * y) :=
      hseg.trans (mul_le_mul_of_nonneg_right hnd (by
        have := cα_nonneg a b; have := cβ_nonneg a; positivity))
    linarith [neg_abs_le (segInt Lξ s₀ s).re]
  have hg0 : Real.exp (-y) ≤ ‖γξ s₀‖ := norm_γξ_two_add_ge hy
  have hODE' : γξ s = γξ s₀ * cexp (segInt Lξ s₀ s) := hODE
  rw [hODE', norm_mul]
  calc Real.exp (-(cD a b * cα a b)) * Real.exp (-(cK a b * y))
      = Real.exp (-y) * Real.exp (-(cD a b * (cα a b + cβ a * y))) := by
        rw [← Real.exp_add, ← Real.exp_add]; unfold cK; ring_nf
    _ ≤ ‖γξ s₀‖ * ‖cexp (segInt Lξ s₀ s)‖ :=
        mul_le_mul hg0 hexp (Real.exp_pos _).le (norm_nonneg _)

/-! ### Numerical inequalities -/

lemma one_add_abs_sq_le_exp (u : ℝ) : (1 + |u|) ^ 2 ≤ Real.exp (2 * |u|) := by
  have h := Real.add_one_le_exp |u|
  have h0 : 0 ≤ 1 + |u| := by positivity
  calc (1 + |u|) ^ 2 ≤ Real.exp |u| ^ 2 := by
        apply pow_le_pow_left₀ h0; linarith
    _ = Real.exp (2 * |u|) := by rw [← Real.exp_natCast_mul]; norm_num

lemma region_one_numeric {κ D d u δ η : ℝ} (hκ : 0 < κ) (hd : |d| ≤ D) (hδ0 : 0 ≤ δ)
    (hδη : δ ≤ η) (hδκ : δ ≤ 1 / (2 * κ)) :
    Real.exp ((d ^ 2 - u ^ 2) / κ) * ((d ^ 2 + u ^ 2) * δ * Real.exp ((d ^ 2 + u ^ 2) * δ)) ≤
      η * ((1 + D) ^ 2 * Real.exp (3 * D ^ 2 / (2 * κ))) *
        Real.exp (2 * |u| - u ^ 2 / (2 * κ)) := by
  have hD : 0 ≤ D := (abs_nonneg d).trans hd
  have hd2 : d ^ 2 ≤ D ^ 2 := by
    have := sq_abs d; nlinarith [abs_nonneg d]
  have hP0 : 0 ≤ d ^ 2 + u ^ 2 := by positivity
  have hPδ : (d ^ 2 + u ^ 2) * δ ≤ (d ^ 2 + u ^ 2) / (2 * κ) := by
    calc (d ^ 2 + u ^ 2) * δ ≤ (d ^ 2 + u ^ 2) * (1 / (2 * κ)) :=
          mul_le_mul_of_nonneg_left hδκ hP0
      _ = (d ^ 2 + u ^ 2) / (2 * κ) := by ring
  have hP : d ^ 2 + u ^ 2 ≤ (1 + D) ^ 2 * (1 + |u|) ^ 2 := by
    have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith [abs_nonneg u, mul_nonneg hD (abs_nonneg u)]
  have hexp1 : Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp ((d ^ 2 + u ^ 2) * δ) ≤
      Real.exp (3 * D ^ 2 / (2 * κ)) * Real.exp (-(u ^ 2 / (2 * κ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (d ^ 2 - u ^ 2) / κ + (d ^ 2 + u ^ 2) / (2 * κ) =
        3 * d ^ 2 / (2 * κ) - u ^ 2 / (2 * κ) := by field_simp; ring
    have h3 : 3 * d ^ 2 / (2 * κ) ≤ 3 * D ^ 2 / (2 * κ) := by gcongr
    linarith
  calc Real.exp ((d ^ 2 - u ^ 2) / κ) * ((d ^ 2 + u ^ 2) * δ * Real.exp ((d ^ 2 + u ^ 2) * δ))
      = (d ^ 2 + u ^ 2) * δ *
        (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp ((d ^ 2 + u ^ 2) * δ)) := by ring
    _ ≤ ((1 + D) ^ 2 * Real.exp (2 * |u|)) * η *
        (Real.exp (3 * D ^ 2 / (2 * κ)) * Real.exp (-(u ^ 2 / (2 * κ)))) := by
        have hP' : d ^ 2 + u ^ 2 ≤ (1 + D) ^ 2 * Real.exp (2 * |u|) :=
          hP.trans (mul_le_mul_of_nonneg_left (one_add_abs_sq_le_exp u) (by positivity))
        exact mul_le_mul (mul_le_mul hP' hδη hδ0 (by positivity)) hexp1 (by positivity)
          (mul_nonneg (by positivity) (hδ0.trans hδη))
    _ = η * ((1 + D) ^ 2 * Real.exp (3 * D ^ 2 / (2 * κ))) *
        Real.exp (2 * |u| - u ^ 2 / (2 * κ)) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

lemma region_two_numeric {κ D α K y u v d ℓ W η : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) (hK : 0 < K)
    (hy : 0 < y) (hu : u < -(y / 2)) (hv : |v| ≤ |u|) (hd : |d| ≤ D) (_hℓ : 0 ≤ ℓ)
    (hℓy : ℓ ≤ y / (16 * κ)) (hW0 : 0 ≤ W) (hW : W ≤ D + |u|)
    (hη : Real.exp (-(3 * y ^ 2 / (32 * κ))) ≤ η) :
    (2 + |v|) ^ 2 * (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
        (Real.exp (D * α) * Real.exp (K * y))) + Real.exp ((d ^ 2 - u ^ 2) / κ) ≤
      η * ((4 * Real.exp (D ^ 2 / κ + D * α) + Real.exp (D ^ 2 / κ)) *
        Real.exp ((D / (8 * κ) + 2 * K + 4) * |u| - u ^ 2 / (2 * κ))) := by
  have hua : |u| = -u := abs_of_neg (by linarith)
  have hyu : y ≤ 2 * |u| := by rw [hua]; linarith
  have hu2 : y ^ 2 / 4 ≤ u ^ 2 := by nlinarith
  have hd2 : d ^ 2 ≤ D ^ 2 := by have := sq_abs d; nlinarith [abs_nonneg d]
  have habs : 0 ≤ |u| := abs_nonneg u
  -- (2 + |v|)² ≤ 4 e^{2|u|}
  have hpoly : (2 + |v|) ^ 2 ≤ 4 * Real.exp (2 * |u|) := by
    have h1 : (2 + |v|) ^ 2 ≤ 4 * (1 + |u|) ^ 2 := by nlinarith [abs_nonneg v]
    linarith [one_add_abs_sq_le_exp u]
  have hℓW : ℓ * W ≤ (D * |u| + u ^ 2) / (8 * κ) := by
    have h1 : ℓ * W ≤ y / (16 * κ) * (D + |u|) :=
      mul_le_mul hℓy hW hW0 (by positivity)
    have h2 : y / (16 * κ) * (D + |u|) ≤ (2 * |u|) / (16 * κ) * (D + |u|) := by gcongr
    have h3 : (2 * |u|) / (16 * κ) * (D + |u|) = (D * |u| + u ^ 2) / (8 * κ) := by
      rw [show u ^ 2 = |u| ^ 2 from (sq_abs u).symm]; field_simp; ring
    linarith
  set c := D / (8 * κ) + 2 * K + 4 with hc
  -- the first term
  have hfirst : (2 + |v|) ^ 2 * (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
        (Real.exp (D * α) * Real.exp (K * y))) ≤
      4 * Real.exp (D ^ 2 / κ + D * α) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
        Real.exp (c * |u| - u ^ 2 / (2 * κ))) := by
    have hE : Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
        (Real.exp (D * α) * Real.exp (K * y)) * Real.exp (2 * |u|) ≤
        Real.exp (D ^ 2 / κ + D * α) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ))) := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hKy : K * y ≤ K * (2 * |u|) := mul_le_mul_of_nonneg_left hyu hK.le
      have hdu : (d ^ 2 - u ^ 2) / κ ≤ (D ^ 2 - u ^ 2) / κ := by gcongr
      have key : (D ^ 2 - u ^ 2) / κ + (D * |u| + u ^ 2) / (8 * κ) + (D * α + K * (2 * |u|)) +
          2 * |u| ≤
            D ^ 2 / κ + D * α + (-(3 * y ^ 2 / (32 * κ)) + (c * |u| - u ^ 2 / (2 * κ))) := by
        rw [hc]
        have : 3 * y ^ 2 / (32 * κ) ≤ 3 * u ^ 2 / (8 * κ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have e : (D ^ 2 - u ^ 2) / κ + (D * |u| + u ^ 2) / (8 * κ) + (D * α + K * (2 * |u|)) +
            2 * |u| = D ^ 2 / κ + D * α + (D / (8 * κ) + 2 * K + 2) * |u| -
              3 * u ^ 2 / (8 * κ) - u ^ 2 / (2 * κ) := by
          field_simp; ring
        rw [e]
        nlinarith
      linarith only [hdu, hℓW, hKy, key]
    calc (2 + |v|) ^ 2 * (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
          (Real.exp (D * α) * Real.exp (K * y)))
        ≤ 4 * Real.exp (2 * |u|) * (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
          (Real.exp (D * α) * Real.exp (K * y))) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 4 * (Real.exp ((d ^ 2 - u ^ 2) / κ) * Real.exp (ℓ * W) *
          (Real.exp (D * α) * Real.exp (K * y)) * Real.exp (2 * |u|)) := by ac_rfl
      _ ≤ 4 * (Real.exp (D ^ 2 / κ + D * α) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ)))) :=
        mul_le_mul_of_nonneg_left hE (by norm_num)
      _ = _ := by ac_rfl
  -- the second term
  have hsecond : Real.exp ((d ^ 2 - u ^ 2) / κ) ≤
      Real.exp (D ^ 2 / κ) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
        Real.exp (c * |u| - u ^ 2 / (2 * κ))) := by
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdu : (d ^ 2 - u ^ 2) / κ ≤ (D ^ 2 - u ^ 2) / κ := by gcongr
    have : 3 * y ^ 2 / (32 * κ) ≤ u ^ 2 / (2 * κ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcu : 0 ≤ c * |u| := by
      rw [hc]; have : 0 ≤ D / (8 * κ) := by positivity
      positivity
    have e : (D ^ 2 - u ^ 2) / κ = D ^ 2 / κ - u ^ 2 / (2 * κ) - u ^ 2 / (2 * κ) := by
      field_simp; ring
    linarith
  have hη0 : 0 ≤ Real.exp (c * |u| - u ^ 2 / (2 * κ)) := (Real.exp_pos _).le
  calc _ ≤ 4 * Real.exp (D ^ 2 / κ + D * α) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ))) +
        Real.exp (D ^ 2 / κ) * (Real.exp (-(3 * y ^ 2 / (32 * κ))) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ))) := add_le_add hfirst hsecond
    _ = (4 * Real.exp (D ^ 2 / κ + D * α) + Real.exp (D ^ 2 / κ)) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ)) * Real.exp (-(3 * y ^ 2 / (32 * κ))) := by ring
    _ ≤ (4 * Real.exp (D ^ 2 / κ + D * α) + Real.exp (D ^ 2 / κ)) *
          Real.exp (c * |u| - u ^ 2 / (2 * κ)) * η := by gcongr
    _ = _ := by ring

/-! ### Pointwise bound for the error -/

/-- The exponent `c` in the pointwise bound. -/
def cc (κ a b : ℝ) : ℝ := cD a b / (8 * κ) + 2 * cK a b + 4
/-- The constant `C` in the pointwise bound. -/
def cC (κ a b : ℝ) : ℝ := (1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ)) +
  (4 * Real.exp (cD a b ^ 2 / κ + cD a b * cα a b) + Real.exp (cD a b ^ 2 / κ))

lemma norm_sq_two_add_sub (s : ℂ) (v : ℝ) :
    ‖(2 + I * v) - s‖ ^ 2 = (2 - s.re) ^ 2 + (v - s.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

lemma norm_exp_two_add_sub (κ : ℝ) (s : ℂ) (v : ℝ) :
    ‖cexp (((2 + I * v) - s) ^ 2 / κ)‖ = Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ) := by
  rw [Complex.norm_exp, Complex.div_ofReal_re]
  congr! 1
  simp [sq]

lemma norm_two_add_sub_le (s : ℂ) (v : ℝ) : ‖(2 + I * v) - s‖ ≤ |2 - s.re| + |v - s.im| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp

/-- For large `y`, the error `8 / y² + T₂(y / 4) / 4` is below `min η (1 / (2κ))`. -/
lemma eventually_err_small {κ : ℝ} (hκ : 0 < κ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y : ℝ in atTop, 8 / y ^ 2 + T2 (cA a) (y / 4) / 4 < min η (1 / (2 * κ)) := by
  have hA := cA_nonneg a
  have ha : Tendsto (fun y : ℝ ↦ 8 / y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hb : Tendsto (fun y : ℝ ↦ T2 (cA a) (y / 4) / 4) atTop (𝓝 0) := by
    have := ((tendsto_T2 hA).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).div_const 4
    simpa [Function.comp_def] using this
  have := ha.add hb
  rw [add_zero] at this
  exact this.eventually (gt_mem_nhds (lt_min hη (by positivity)))

private theorem local_logDerivative_bound {a b : ℝ} {s : ℂ} {v : ℝ}
    (hsa : a ≤ s.re) (hsb : s.re ≤ b) (hy10 : 10 ≤ s.im) (hv : s.im / 2 ≤ v) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Lξ (s + t * ((2 + I * v) - s)) - Lξ s‖ ≤
      ‖(2 + I * v) - s‖ * (8 / s.im ^ 2 + T2 (cA a) (s.im / 4) / 4) := by
  have hA := cA_nonneg a
  have hδ₁0 : 0 ≤ 8 / s.im ^ 2 + T2 (cA a) (s.im / 4) / 4 := by
    have := T2_nonneg (Y := s.im / 4) hA
    positivity
  intro t ht
  set ζ := s + t * ((2 + I * (v : ℂ)) - s) with hζ
  have hζr : ζ.re = s.re + t * (2 - s.re) := by simp [hζ]
  have hζi : ζ.im = s.im + t * (v - s.im) := by simp [hζ]
  have hζi' : s.im / 2 ≤ ζ.im := by
    rw [hζi]
    rcases le_total s.im v with h | h
    · nlinarith [ht.1]
    · nlinarith [ht.1, ht.2]
  have hmin : min s.re 2 ≤ ζ.re := by
    rw [hζr]
    rcases le_total s.re 2 with h | h
    · rw [min_eq_left h]; nlinarith [ht.1]
    · rw [min_eq_right h]; nlinarith [ht.1, ht.2]
  have hsre : -cA a ≤ (s / 2).re := by
    rw [Complex.div_ofNat_re]; exact half_re_ge hsa hsb (min_le_left _ _)
  have hζre : -cA a ≤ (ζ / 2).re := by
    rw [Complex.div_ofNat_re]; exact half_re_ge hsa hsb hmin
  have hb := norm_Lξ_sub_le hA hsre hζre (Y := s.im / 8) (by linarith) (by linarith)
    (by linarith)
  have e1 : 1 / (8 * (s.im / 8) ^ 2) + T2 (cA a) (2 * (s.im / 8)) / 4 =
      8 / s.im ^ 2 + T2 (cA a) (s.im / 4) / 4 := by
    rw [show 2 * (s.im / 8) = s.im / 4 by ring]
    field_simp
  rw [e1] at hb
  have hζs : ‖ζ - s‖ ≤ ‖(2 + I * (v : ℂ)) - s‖ := by
    have : ζ - s = (t : ℂ) * ((2 + I * (v : ℂ)) - s) := by rw [hζ]; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact hb.trans (mul_le_mul_of_nonneg_right hζs hδ₁0)

theorem err_pointwise {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y₀ ≤ s.im → ∀ v : ℝ,
      ‖(γξ (2 + I * v) - γξ s * cexp (Lξ s * ((2 + I * v) - s))) *
          cexp ((Jξ κ s - (2 + I * v)) ^ 2 / κ)‖ ≤
        ‖γt κ s‖ * η *
          (cC κ a b * Real.exp (cc κ a b * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))) := by
  have hA := cA_nonneg a
  have hD := cD_nonneg a b
  have h1 := eventually_err_small hκ a hη
  have h2 : ∀ᶠ y : ℝ in atTop, T1 (cA a) (y / 2) < 1 / (16 * κ) := by
    have := (tendsto_T1 hA).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact this.eventually (gt_mem_nhds (by positivity))
  have h3 : ∀ᶠ y : ℝ in atTop, Real.exp (-(3 * y ^ 2 / (32 * κ))) < η := by
    have ht : Tendsto (fun y : ℝ ↦ 3 * y ^ 2 / (32 * κ)) atTop atTop := by
      have := (tendsto_pow_atTop (two_ne_zero)).const_mul_atTop
        (show (0 : ℝ) < 3 / (32 * κ) by positivity)
      refine this.congr (fun y ↦ ?_)
      ring
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
    exact this.eventually (gt_mem_nhds hη)
  have h4 : ∀ᶠ y : ℝ in atTop, 32 * κ * cC0 + cB a b + 10 ≤ y := eventually_ge_atTop _
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨Y₀, fun s hsa hsb hsy v ↦ ?_⟩
  obtain ⟨hδ, hT1, hexpy, hy⟩ := hY₀ s.im hsy
  have hC0 : 0 ≤ cC0 := by unfold cC0; positivity
  have hB0 : 0 ≤ cB a b := by unfold cB; positivity
  have hy10 : 10 ≤ s.im := by
    have : 0 ≤ 32 * κ * cC0 := by positivity
    linarith
  have hy0 : 0 < s.im := by linarith
  have hdD : |2 - s.re| ≤ cD a b := abs_two_sub_le hsa hsb
  set δ₁ := 8 / s.im ^ 2 + T2 (cA a) (s.im / 4) / 4 with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by
    have := T2_nonneg (Y := s.im / 4) hA
    positivity
  have hδη : δ₁ ≤ η := hδ.le.trans (min_le_left _ _)
  have hδκ : δ₁ ≤ 1 / (2 * κ) := hδ.le.trans (min_le_right _ _)
  have hcc : 4 ≤ cc κ a b := by
    unfold cc; have := cK_pos a b; have : 0 ≤ cD a b / (8 * κ) := by positivity
    linarith
  have hγt0 : 0 ≤ ‖γt κ s‖ := norm_nonneg _
  have hexp_mono : ∀ k : ℝ, k ≤ cc κ a b →
      Real.exp (k * |v - s.im| - (v - s.im) ^ 2 / (2 * κ)) ≤
        Real.exp (cc κ a b * |v - s.im| - (v - s.im) ^ 2 / (2 * κ)) := by
    intro k hk
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hk (abs_nonneg (v - s.im))
    linarith
  by_cases hv : s.im / 2 ≤ v
  · -- Region I
    have hz : 0 < (2 + I * (v : ℂ)).im := by simp; linarith
    have hL := local_logDerivative_bound hsa hsb hy10 hv
    have hreg := err_region_one hκ hy0 hz hδ₁0 hL
    rw [norm_sq_two_add_sub, norm_exp_two_add_sub] at hreg
    have hnum := region_one_numeric (d := 2 - s.re) (u := v - s.im) hκ hdD hδ₁0 hδη hδκ
    refine hreg.trans ?_
    calc ‖γt κ s‖ * Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ) *
          (((2 - s.re) ^ 2 + (v - s.im) ^ 2) * δ₁ *
            Real.exp (((2 - s.re) ^ 2 + (v - s.im) ^ 2) * δ₁))
        = ‖γt κ s‖ * (Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ) *
          (((2 - s.re) ^ 2 + (v - s.im) ^ 2) * δ₁ *
            Real.exp (((2 - s.re) ^ 2 + (v - s.im) ^ 2) * δ₁))) := mul_assoc _ _ _
      _ ≤ ‖γt κ s‖ * (η * ((1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ))) *
          Real.exp (2 * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))) :=
          mul_le_mul_of_nonneg_left hnum hγt0
      _ ≤ ‖γt κ s‖ * η * (cC κ a b *
          Real.exp (cc κ a b * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))) := by
          have hC1 : (1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ)) ≤ cC κ a b := by
            unfold cC; have := Real.exp_pos (cD a b ^ 2 / κ + cD a b * cα a b)
            have := Real.exp_pos (cD a b ^ 2 / κ); linarith
          have he := hexp_mono 2 (by linarith)
          have hη0 := hη.le
          have hCpos : 0 ≤ cC κ a b := by unfold cC; positivity
          calc ‖γt κ s‖ * (η * ((1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ))) *
                Real.exp (2 * |v - s.im| - (v - s.im) ^ 2 / (2 * κ)))
              = ‖γt κ s‖ * η * (((1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ))) *
                Real.exp (2 * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))) := by ac_rfl
            _ ≤ ‖γt κ s‖ * η * (cC κ a b *
                Real.exp (cc κ a b * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))) := by
                gcongr
  · -- Region II
    push Not at hv
    have hγs := norm_γξ_ge hsa hsb (by linarith)
    have hγs0 : γξ s ≠ 0 := γξ_ne_zero hy0
    have hγspos : 0 < ‖γξ s‖ := norm_pos_iff.mpr hγs0
    have hreg := err_region_two hκ (z := 2 + I * v) hγs0
    have hγz := norm_γξ_two_add_le v
    have hLs : ‖Lξ s‖ ≤ s.im / (16 * κ) := by
      have hsre : -cA a ≤ (s / 2).re := by
        rw [Complex.div_ofNat_re]; exact half_re_ge hsa hsb (min_le_left _ _)
      have hb := norm_Lξ_le hA hsre (Y := s.im / 2) (by linarith) (by linarith)
      have hns : ‖s‖ ≤ |a| + |b| + s.im := by
        refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
        rw [abs_of_pos hy0]
        have : |s.re| ≤ |a| + |b| := by
          rw [abs_le]; constructor
          · linarith [neg_abs_le a, abs_nonneg b]
          · linarith [le_abs_self b, abs_nonneg a]
        linarith
      have hT0 := T1_nonneg (Y := s.im / 2) hA
      have hk1 : ‖s‖ / 2 + 1 ≤ s.im := by
        have : 0 ≤ 32 * κ * cC0 := by positivity
        unfold cB at hy; linarith
      have hk2 : (‖s‖ / 2 + 1) * T1 (cA a) (s.im / 2) / 2 ≤ s.im * (1 / (16 * κ)) / 2 := by
        gcongr
      have hk3 : cC0 ≤ s.im / (32 * κ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have : s.im * (1 / (16 * κ)) / 2 = s.im / (32 * κ) := by field_simp; ring
      have : s.im / (32 * κ) + s.im / (32 * κ) = s.im / (16 * κ) := by field_simp; ring
      unfold cC0 at hk3
      linarith
    have huneg : v - s.im < -(s.im / 2) := by linarith
    have hvu : |v| ≤ |v - s.im| := by
      rw [abs_of_neg (by linarith : v - s.im < 0)]
      rw [abs_le]; constructor <;> linarith
    have hW := norm_two_add_sub_le s v
    have hnum := region_two_numeric (κ := κ) (D := cD a b) (α := cα a b) (K := cK a b)
      (y := s.im) (u := v - s.im) (v := v) (d := 2 - s.re) (ℓ := ‖Lξ s‖)
      (W := ‖(2 + I * (v : ℂ)) - s‖) (η := η) hκ hD (cK_pos a b) hy0 huneg hvu hdD
      (norm_nonneg _) hLs (norm_nonneg _) (hW.trans (by linarith)) hexpy.le
    rw [norm_exp_two_add_sub] at hreg
    -- `1/‖γξ s‖ ≤ e^{Dα} e^{Ky}`
    have hinv : 1 / ‖γξ s‖ ≤ Real.exp (cD a b * cα a b) * Real.exp (cK a b * s.im) := by
      rw [div_le_iff₀ hγspos]
      have := mul_le_mul_of_nonneg_left hγs
        (by positivity : (0 : ℝ) ≤ Real.exp (cD a b * cα a b) * Real.exp (cK a b * s.im))
      calc (1 : ℝ) = Real.exp (cD a b * cα a b) * Real.exp (cK a b * s.im) *
            (Real.exp (-(cD a b * cα a b)) * Real.exp (-(cK a b * s.im))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
        _ ≤ _ := this
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ) := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (‖Lξ s‖ * ‖(2 + I * (v : ℂ)) - s‖) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.exp (cD a b * cα a b) * Real.exp (cK a b * s.im) :=
      ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Real.exp (cc κ a b * |v - s.im| - (v - s.im) ^ 2 / (2 * κ)) :=
      ⟨_, rfl⟩
    rw [← hE, ← hX] at hreg
    rw [← hQ] at hinv
    have hcc' : cD a b / (8 * κ) + 2 * cK a b + 4 = cc κ a b := rfl
    rw [← hE, ← hX, ← hQ, hcc', ← hZ] at hnum
    rw [← hZ]
    have hE0 : 0 ≤ E := hE ▸ (Real.exp_pos _).le
    have hX0 : 0 ≤ X := hX ▸ (Real.exp_pos _).le
    have hQ0 : 0 ≤ Q := hQ ▸ (by positivity)
    have hZ0 : 0 ≤ Z := hZ ▸ (Real.exp_pos _).le
    have h1 : ‖γt κ s‖ * E * X / ‖γξ s‖ ≤ ‖γt κ s‖ * E * X * Q := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : ‖γξ (2 + I * v)‖ * (‖γt κ s‖ * E * X / ‖γξ s‖) ≤
        (2 + |v|) ^ 2 * (‖γt κ s‖ * E * X * Q) :=
      mul_le_mul hγz h1 (by positivity) (by positivity)
    have hC2 : 4 * Real.exp (cD a b ^ 2 / κ + cD a b * cα a b) + Real.exp (cD a b ^ 2 / κ) ≤
        cC κ a b := by
      unfold cC
      have : 0 ≤ (1 + cD a b) ^ 2 * Real.exp (3 * cD a b ^ 2 / (2 * κ)) := by positivity
      linarith
    have hη0 := hη.le
    calc _ ≤ ‖γξ (2 + I * v)‖ * (‖γt κ s‖ * E * X / ‖γξ s‖) + ‖γt κ s‖ * E := hreg
      _ ≤ (2 + |v|) ^ 2 * (‖γt κ s‖ * E * X * Q) + ‖γt κ s‖ * E := add_le_add h2 le_rfl
      _ = ‖γt κ s‖ * ((2 + |v|) ^ 2 * (E * X * Q) + E) := by ring
      _ ≤ ‖γt κ s‖ * (η * ((4 * Real.exp (cD a b ^ 2 / κ + cD a b * cα a b) +
            Real.exp (cD a b ^ 2 / κ)) * Z)) := mul_le_mul_of_nonneg_left hnum hγt0
      _ = ‖γt κ s‖ * η * ((4 * Real.exp (cD a b ^ 2 / κ + cD a b * cα a b) +
            Real.exp (cD a b ^ 2 / κ)) * Z) := (mul_assoc _ _ _).symm
      _ ≤ ‖γt κ s‖ * η * (cC κ a b * Z) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hγt0 hη0)
          exact mul_le_mul_of_nonneg_right hC2 hZ0

/-! ### Assembly: the main theorem -/

lemma riemannXi_eq_γξ_mul_zeta {z : ℂ} (hz : 1 < z.re) : riemannXi z = γξ z * riemannZeta z := by
  have h0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  have h1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
  have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0]
  unfold γξ
  field_simp

/-- `Σ 1/(n+1)²`, a bound for `|ζ(2+iv)|`. -/
def Z2 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

lemma Z2_nonneg : 0 ≤ Z2 := tsum_nonneg fun (n : ℕ) ↦ by positivity

lemma norm_zeta_two_add_le (v : ℝ) : ‖riemannZeta (2 + I * v)‖ ≤ Z2 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp)]
  have hs : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 1) ^ (2 + I * (v : ℂ))‖) := by
    simp_rw [norm_one_div_cpow_two_add]; exact summable_one_div_succ_sq
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  simp_rw [norm_one_div_cpow_two_add]; rfl

lemma integrable_exp_abs_gauss {κ c : ℝ} (hκ : 0 < κ) :
    Integrable (fun u : ℝ ↦ Real.exp (c * |u| - u ^ 2 / (2 * κ))) := by
  have hb : (-((2 * κ : ℝ) : ℂ)⁻¹).re < 0 := by
    have : (-((2 * κ : ℝ) : ℂ)⁻¹).re = -(2 * κ)⁻¹ := by simp
    rw [this]; exact neg_neg_of_pos (inv_pos.mpr (by positivity))
  have hpm : ∀ σ : ℝ, Integrable (fun u : ℝ ↦ Real.exp (σ * u - u ^ 2 / (2 * κ))) := by
    intro σ
    have := (integrable_cexp_quadratic' hb (σ : ℂ) 0).norm
    refine this.congr (Eventually.of_forall fun u ↦ ?_)
    simp only [Complex.norm_exp]
    congr! 1
    simp [pow_two]
    field_simp
    ring
  refine ((hpm c).add (hpm (-c))).mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  change _ ≤ Real.exp (c * u - u ^ 2 / (2 * κ)) + Real.exp (-c * u - u ^ 2 / (2 * κ))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.exp_pos (-c * u - u ^ 2 / (2 * κ))]
  · rw [abs_of_nonpos h]
    have : c * -u - u ^ 2 / (2 * κ) = -c * u - u ^ 2 / (2 * κ) := by ring
    rw [this]
    linarith [Real.exp_pos (c * u - u ^ 2 / (2 * κ))]

/-- **B5** (Dobner's main theorem, qualitative form). -/
theorem dobner_main' {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      γt κ s ≠ 0 ∧ ‖Ξ κ (Jξ κ s) / γt κ s - Ft κ s‖ ≤ ε := by
  set C := cC κ a b
  set c := cc κ a b
  have hC : 0 ≤ C := by unfold C cC; positivity
  set I₀ := ∫ u : ℝ, Real.exp (c * |u| - u ^ 2 / (2 * κ))
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun u ↦ (Real.exp_pos _).le
  have hsq : 0 < Real.sqrt (Real.pi * κ) := Real.sqrt_pos.mpr (by positivity)
  set η := ε * Real.sqrt (Real.pi * κ) / (Z2 * C * I₀ + 1)
  have hden : 0 < Z2 * C * I₀ + 1 := by have := Z2_nonneg; positivity
  have hη : 0 < η := by positivity
  obtain ⟨Y₀, hY₀⟩ := err_pointwise hκ a b hη
  refine ⟨max Y₀ 1, fun s hsa hsb hsy ↦ ?_⟩
  have hy0 : 0 < s.im := lt_of_lt_of_le one_pos (le_of_max_le_right hsy)
  have hγt := γt_ne_zero κ hy0
  refine ⟨hγt, ?_⟩
  set w := Jξ κ s
  set G : ℝ → ℂ := fun v ↦ cexp ((w - 2 - I * v) ^ 2 / κ)
  set Ah : ℝ → ℂ := fun v ↦ γξ s * cexp (Lξ s * (2 + I * v - s)) * riemannZeta (2 + I * v) * G v
  set Er : ℝ → ℂ := fun v ↦
    (γξ (2 + I * v) - γξ s * cexp (Lξ s * ((2 + I * v) - s))) * G v * riemannZeta (2 + I * v)
  have hsplit : ∀ v : ℝ, riemannXi (2 + I * v) * G v = Ah v + Er v := by
    intro v
    rw [riemannXi_eq_γξ_mul_zeta (by simp)]
    simp only [Ah, Er]
    ring
  -- pointwise bound for `Er`
  have hErle : ∀ v : ℝ, ‖Er v‖ ≤ Z2 * (‖γt κ s‖ * η *
      (C * Real.exp (c * |v - s.im| - (v - s.im) ^ 2 / (2 * κ)))) := by
    intro v
    have h1 := hY₀ s hsa hsb (le_of_max_le_left hsy) v
    have hG : G v = cexp ((Jξ κ s - (2 + I * v)) ^ 2 / κ) := by
      simp only [G, w]; congr! 2; ring
    simp only [Er]
    rw [norm_mul, hG]
    rw [mul_comm]
    exact mul_le_mul (norm_zeta_two_add_le v) h1 (norm_nonneg _) Z2_nonneg
  -- integrability
  have hcont_γ : Continuous fun v : ℝ ↦ γξ (2 + I * v) := by
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    exact ((differentiableAt_γξ_of_re_pos (by simp)).continuousAt).comp (by fun_prop)
  have hcont_ζ : Continuous fun v : ℝ ↦ riemannZeta (2 + I * v) := by
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    have hne : (2 + I * (v : ℂ)) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact ((differentiableAt_riemannZeta hne).continuousAt).comp
      (f := fun v : ℝ ↦ 2 + I * (v : ℂ)) (x := v) (by fun_prop)
  have hcontG : Continuous G := by simp only [G]; fun_prop
  have hdom : Integrable (fun v : ℝ ↦ Z2 * (‖γt κ s‖ * η *
      (C * Real.exp (c * |v - s.im| - (v - s.im) ^ 2 / (2 * κ))))) := by
    have := ((integrable_exp_abs_gauss (c := c) hκ).comp_sub_right s.im).const_mul
      (Z2 * (‖γt κ s‖ * η * C))
    refine this.congr (Eventually.of_forall fun v ↦ ?_)
    simp only
    ring
  have hErint : Integrable Er := by
    refine hdom.mono' ?_ (Eventually.of_forall hErle)
    have : Continuous Er := by
      simp only [Er]
      exact ((hcont_γ.sub (continuous_const.mul (by fun_prop))).mul hcontG).mul hcont_ζ
    exact this.aestronglyMeasurable
  have hAhint : Integrable Ah := by
    have hb : ∀ v : ℝ, ‖Ah v‖ ≤ Z2 * (‖γt κ s‖ *
        Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ)) := by
      intro v
      have e : Ah v = (γξ s * cexp (Lξ s * ((2 + I * v) - s)) *
          cexp ((Jξ κ s - (2 + I * v)) ^ 2 / κ)) * riemannZeta (2 + I * v) := by
        simp only [Ah, G, w]
        rw [show Jξ κ s - 2 - I * v = Jξ κ s - (2 + I * v) by ring]
        ring
      rw [e, gammaHat_mul_G hκ, norm_mul, norm_mul, norm_exp_two_add_sub, mul_comm]
      exact mul_le_mul (norm_zeta_two_add_le v) le_rfl (by positivity) Z2_nonneg
    have hint : Integrable (fun v : ℝ ↦ Z2 * (‖γt κ s‖ *
        Real.exp (((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ))) := by
      have h0 := (integrable_exp_neg_mul_sq (b := 1 / κ) (by positivity)).comp_sub_right s.im
      have := h0.const_mul (Z2 * (‖γt κ s‖ * Real.exp ((2 - s.re) ^ 2 / κ)))
      refine this.congr (Eventually.of_forall fun v ↦ ?_)
      simp only
      rw [show ((2 - s.re) ^ 2 - (v - s.im) ^ 2) / κ = (2 - s.re) ^ 2 / κ +
        -(1 / κ) * (v - s.im) ^ 2 by ring, Real.exp_add]
      ring
    refine hint.mono' ?_ (Eventually.of_forall hb)
    have : Continuous Ah := by
      simp only [Ah]
      exact ((continuous_const.mul (by fun_prop)).mul hcont_ζ).mul hcontG
    exact this.aestronglyMeasurable
  -- the identity
  have hrep := integral_xi_gauss hκ w
  have hmain := integral_main hκ s
  have hsum : ∫ v : ℝ, riemannXi (2 + I * v) * G v = (∫ v, Ah v) + ∫ v, Er v := by
    rw [← integral_add hAhint hErint]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  have hAh : ∫ v, Ah v = (Real.sqrt (Real.pi * κ) : ℂ) * γt κ s * Ft κ s := hmain
  rw [hAh] at hsum
  have hrep' : (Real.sqrt (Real.pi * κ) : ℂ) * Ξ κ w =
      (Real.sqrt (Real.pi * κ) : ℂ) * γt κ s * Ft κ s + ∫ v, Er v := by
    rw [← hsum, ← hrep]
  have hsq0 : (Real.sqrt (Real.pi * κ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hdiff : Ξ κ w / γt κ s - Ft κ s =
      (∫ v, Er v) / ((Real.sqrt (Real.pi * κ) : ℂ) * γt κ s) := by
    field_simp
    linear_combination hrep'
  rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq]
  have hγtpos : 0 < ‖γt κ s‖ := norm_pos_iff.mpr hγt
  have hint_le : ‖∫ v, Er v‖ ≤ Z2 * (‖γt κ s‖ * η * (C * I₀)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun v ↦ norm_nonneg _) hdom
      (Eventually.of_forall hErle)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    congr! 3
    exact integral_sub_right_eq_self (fun u ↦ Real.exp (c * |u| - u ^ 2 / (2 * κ))) s.im
  rw [div_le_iff₀ (by positivity)]
  calc ‖∫ v, Er v‖ ≤ Z2 * (‖γt κ s‖ * η * (C * I₀)) := hint_le
    _ = ‖γt κ s‖ * (Z2 * C * I₀) * η := by ac_rfl
    _ = ‖γt κ s‖ * (Z2 * C * I₀) * (ε * Real.sqrt (Real.pi * κ) / (Z2 * C * I₀ + 1)) := rfl
    _ ≤ ε * (Real.sqrt (Real.pi * κ) * ‖γt κ s‖) := by
        rw [mul_div_assoc']
        rw [div_le_iff₀ hden]
        have : 0 ≤ ε * Real.sqrt (Real.pi * κ) * ‖γt κ s‖ := by positivity
        nlinarith

end DBN
