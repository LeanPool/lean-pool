/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.PartialMatchCircuits.Defs
public import LeanPool.PartialMatchCircuits.Preliminaries
public import LeanPool.PartialMatchCircuits.BaseCircuits

/-!
# Rational Certificate (Lemma 6)

This module formalizes Section 4, Lemma 6 of Le’s research note, supporting the strict exponent
comparison in Ye’s Question 12.28 (`arXiv:2612.05835v1`).

All ten strict transcendental inequalities in Lemma 6 are certified completely inside Lean's
kernel via:
1. A calculus-verified degree-7 Padé/Taylor bound on `Real.log ((1 + u) / (1 - u))` for
   `0 ≤ u < 1`.
2. Gauss's unimodular 3-prime identities (`16/15`, `25/24`, `81/80`) bounding `log 2`, `log 3`,
   `log 5` to `10⁻⁹`.
3. One-line 5-smooth approximations bounding `log p` to `10⁻⁸` for the 16 remaining primes
   appearing in the rational certificate parameters.
4. Pure linear rational arithmetic (`linarith`) closing all ten strict inequalities, combined
   with unimodality of `λ_s(r₀)` and convexity/affinity of `H(s, τ)` over `[s_-, s_+] × [t₂, t₃]`.
-/

@[expose] public section

namespace Ye2612

/-! ## Explicit Rational Parameters -/

/-- Normalized number of prescribed symbols of either sign in a balanced block. -/
noncomputable abbrev certA : ℝ := 3 / 400
/-- Normalized size of the free block in the mirror-triangle certificate. -/
noncomputable abbrev certB : ℝ := 5 / 8
/-- Normalized size of the complementary block in the certificate. -/
noncomputable abbrev certC : ℝ := 3 / 8
/-- Lower endpoint of the query-density interval using the mirror-triangle circuit. -/
noncomputable abbrev certSMinus : ℝ := 69 / 200
/-- Upper endpoint of the query-density interval using the mirror-triangle circuit. -/
noncomputable abbrev certSPlus : ℝ := 181 / 500
/-- Lower tilt endpoint of the mirror-triangle rectangle. -/
noncomputable abbrev certT2 : ℝ := 57 / 125
/-- Upper tilt endpoint of the mirror-triangle rectangle. -/
noncomputable abbrev certT3 : ℝ := 239 / 500
/-- Certified global exponent bound for the signed partial-match circuits. -/
noncomputable abbrev certR0 : ℝ := 47 / 160
/-- Parameter for the Fredman–Volper circuit at small tilts. -/
noncomputable abbrev certR1 : ℝ := 7 / 25
/-- Parameter for the Fredman–Volper circuit at large tilts. -/
noncomputable abbrev certR2 : ℝ := 61 / 200
/-- Intermediate colored-volume exponent used before the block-balancing overhead. -/
noncomputable abbrev certGamma0 : ℝ := 29369 / 100000
/-- Strict lower bound for the Fredman–Volper exponent. -/
noncomputable abbrev certGammaLo : ℝ := 1469 / 5000

/-! ## Calculus-Verified Degree-7 Logarithm Bounds -/

private lemma hasDerivAt_log_ratio {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds u]
      fun x => Real.log (1 + x) - Real.log (1 - x) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds u := Ioo_mem_nhds hu0 hu1
    filter_upwards [hmem] with x hx
    exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
  have hd1 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + u)⁻¹) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log h1u.ne').comp u ((hasDerivAt_id
      u).const_add 1)
  have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log h1mu.ne').comp u ((hasDerivAt_id
      u).const_sub 1)
  refine ((hd1.sub hd2).congr_of_eventuallyEq heq).congr_deriv ?_
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp [h1u.ne', h1mu.ne', hne]
  ring

/-- Degree-7 two-sided bound for `log ((1 + u) / (1 - u))` on `[0, 1)`. -/
private lemma log_ratio_bounds7 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
  constructor
  · let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
    have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f (2 * x ^ 6 / (1 - x ^ 2)) x := by
      intro x hx
      have hd_log := hasDerivAt_log_ratio (by linarith [hx.1]) hx.2
      have hd_poly : HasDerivAt (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5))
          (2 * (1 + x ^ 2 + x ^ 4)) x := by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
          simpa using ((hasDerivAt_pow 3 x).div_const 3)
        have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (x ^ 4) x := by
          simpa using ((hasDerivAt_pow 5 x).div_const 5)
        exact ((h1.add h3).add h5).const_mul 2
      refine (hd_log.sub hd_poly).congr_deriv ?_
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [hne]; ring
    have hmono : MonotoneOn f (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro x hx; exact (hf_deriv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hf_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hf_deriv x ⟨hx.1.le, hx.2⟩).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        positivity
    have h0 : f 0 ≤ f u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at h0; dsimp [f] at h0; linarith
  · let g : ℝ → ℝ := fun x =>
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2))) - Real.log ((1 + x) / (1 - x))
    have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt g (4 * x ^ 8 / (7 * (1 - x ^ 2) ^ 2)) x := by
      intro x hx
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hd_log := hasDerivAt_log_ratio (by linarith [hx.1]) hx.2
      have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
        simpa using ((hasDerivAt_pow 3 x).div_const 3)
      have h5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (x ^ 4) x := by
        simpa using ((hasDerivAt_pow 5 x).div_const 5)
      have h7 : HasDerivAt (fun t : ℝ => t ^ 7 / (7 * (1 - t ^ 2)))
          ((7 * x ^ 6 * (7 * (1 - x ^ 2)) - x ^ 7 * (7 * (-2 * x))) / (7 * (1 - x ^ 2)) ^ 2) x := by
        have hnum : HasDerivAt (fun t : ℝ => t ^ 7) (7 * x ^ 6) x := by
          simpa using hasDerivAt_pow 7 x
        have hden : HasDerivAt (fun t : ℝ => 7 * (1 - t ^ 2)) (7 * (-2 * x)) x := by
          have hs : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
            simpa using ((hasDerivAt_pow 2 x).const_sub 1)
          exact hs.const_mul 7
        exact hnum.div hden (by positivity : 7 * (1 - x ^ 2) ≠ 0)
      have hcomb := ((((h1.add h3).add h5).add h7).const_mul 2).sub hd_log
      refine hcomb.congr_deriv ?_
      field_simp [hne]; ring
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro x hx; exact (hg_deriv x hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hg_deriv x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hg_deriv x ⟨hx.1.le, hx.2⟩).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        positivity
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h0; dsimp [g] at h0; linarith

/-- Convenient ratio form: for `0 < q ≤ p`, setting `u = (p - q) / (p + q)` yields two-sided
rational bounds on `log (p / q)`. -/
private lemma log_div_bounds7 {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    2 * (((p - q) / (p + q)) + ((p - q) / (p + q)) ^ 3 / 3 + ((p - q) / (p + q)) ^ 5 / 5) ≤
      Real.log (p / q) ∧
    Real.log (p / q) ≤
      2 * (((p - q) / (p + q)) + ((p - q) / (p + q)) ^ 3 / 3 + ((p - q) / (p + q)) ^ 5 / 5 +
        ((p - q) / (p + q)) ^ 7 / (7 * (1 - ((p - q) / (p + q)) ^ 2))) := by
  set u := (p - q) / (p + q)
  have hpq : 0 < p + q := by linarith
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hqp) hpq.le
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one hpq]; linarith
  have hrat : (1 + u) / (1 - u) = p / q := by
    dsimp [u]; field_simp [hpq.ne', hq.ne']; ring
  rw [← hrat]
  exact log_ratio_bounds7 hu0 hu1

/-! ## Prime Logarithm Bounds (`2, 3, 5` via Gauss Basis + 16 Certificate Primes) -/

private lemma log_16_15_bounds :
    (27715246 : ℝ) / 429437265 ≤ Real.log (16 / 15) ∧
      Real.log (16 / 15) ≤ 413881007 / 6412929824 := by
  have h := log_div_bounds7 (p := 16) (q := 15) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma log_25_24_bounds :
    (172968046 : ℝ) / 4237128735 ≤ Real.log (25 / 24) ∧
      Real.log (25 / 24) ≤ 32287368587 / 790930697200 := by
  have h := log_div_bounds7 (p := 25) (q := 24) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma log_81_80_bounds :
    (20157206446 : ℝ) / 1622634252015 ≤ Real.log (81 / 80) ∧
      Real.log (81 / 80) ≤ 121910784585409 / 9813691956186720 := by
  have h := log_div_bounds7 (p := 81) (q := 80) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma log_2_bounds : (693147180 : ℝ) / 10 ^ 9 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147181 / 10 ^
  9 := by
  have ha := log_16_15_bounds
  have hb := log_25_24_bounds
  have hc := log_81_80_bounds
  have h2 : Real.log 2 = 7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80)
    := by
    have hmul : (2 : ℝ) = (16 / 15) ^ 7 * (25 / 24) ^ 5 * (81 / 80) ^ 3 := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  rw [h2]; constructor <;> linarith

private lemma log_3_bounds : (1098612288 : ℝ) / 10 ^ 9 ≤ Real.log 3 ∧ Real.log 3 ≤ 1098612289 / 10
  ^ 9 := by
  have ha := log_16_15_bounds
  have hb := log_25_24_bounds
  have hc := log_81_80_bounds
  have h3 : Real.log 3 = 11 * Real.log (16 / 15) + 8 * Real.log (25 / 24) + 5 * Real.log (81 / 80)
    := by
    have hmul : (3 : ℝ) = (16 / 15) ^ 11 * (25 / 24) ^ 8 * (81 / 80) ^ 5 := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  rw [h3]; constructor <;> linarith

private lemma log_5_bounds : (1609437912 : ℝ) / 10 ^ 9 ≤ Real.log 5 ∧ Real.log 5 ≤ 1609437913 / 10
  ^ 9 := by
  have ha := log_16_15_bounds
  have hb := log_25_24_bounds
  have hc := log_81_80_bounds
  have h5 : Real.log 5 = 16 * Real.log (16 / 15) + 12 * Real.log (25 / 24) + 7 * Real.log
    (81 / 80) := by
    have hmul : (5 : ℝ) = (16 / 15) ^ 16 * (25 / 24) ^ 12 * (81 / 80) ^ 7 := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  rw [h5]; constructor <;> linarith

private lemma log_7_bounds : (1945910141 : ℝ) / 10 ^ 9 ≤ Real.log 7 ∧ Real.log 7 ≤ 1945910154 / 10
  ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 4375) (q := 4374) (by norm_num) (by norm_num)
  have hid : Real.log 7 = Real.log 2 + 7 * Real.log 3 - 4 * Real.log 5 + Real.log (4375 / 4374)
    := by
    have heq : (7 : ℝ) * 5 ^ 4 = 2 * 3 ^ 7 * (4375 / 4374) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_11_bounds : (2397895264 : ℝ) / 10 ^ 9 ≤ Real.log 11 ∧ Real.log 11 ≤ 2397895280 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 6912) (q := 6875) (by norm_num) (by norm_num)
  have hid : Real.log 11 = 8 * Real.log 2 + 3 * Real.log 3 - 4 * Real.log 5 - Real.log
    (6912 / 6875) := by
    have heq : (11 : ℝ) * 5 ^ 4 * (6912 / 6875) = 2 ^ 8 * 3 ^ 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_13_bounds : (2564949353 : ℝ) / 10 ^ 9 ≤ Real.log 13 ∧ Real.log 13 ≤ 2564949363 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 625) (q := 624) (by norm_num) (by norm_num)
  have hid : Real.log 13 = -4 * Real.log 2 - Real.log 3 + 4 * Real.log 5 - Real.log (625 / 624)
    := by
    have heq : (13 : ℝ) * 2 ^ 4 * 3 * (625 / 624) = 5 ^ 4 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_23_bounds : (3135494210 : ℝ) / 10 ^ 9 ≤ Real.log 23 ∧ Real.log 23 ≤ 3135494221 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 576) (q := 575) (by norm_num) (by norm_num)
  have hid : Real.log 23 = 6 * Real.log 2 + 2 * Real.log 3 - 2 * Real.log 5 - Real.log (576 / 575)
    := by
    have heq : (23 : ℝ) * 5 ^ 2 * (576 / 575) = 2 ^ 6 * 3 ^ 2 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_29_bounds : (3367295825 : ℝ) / 10 ^ 9 ≤ Real.log 29 ∧ Real.log 29 ≤ 3367295836 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 3132) (q := 3125) (by norm_num) (by norm_num)
  have hid : Real.log 29 = -2 * Real.log 2 - 3 * Real.log 3 + 5 * Real.log 5 + Real.log
    (3132 / 3125) := by
    have heq : (29 : ℝ) * 2 ^ 2 * 3 ^ 3 = 5 ^ 5 * (3132 / 3125) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_43_bounds : (3761200111 : ℝ) / 10 ^ 9 ≤ Real.log 43 ∧ Real.log 43 ≤ 3761200119 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 216) (q := 215) (by norm_num) (by norm_num)
  have hid : Real.log 43 = 3 * Real.log 2 + 3 * Real.log 3 - Real.log 5 - Real.log (216 / 215) := by
    have heq : (43 : ℝ) * 5 * (216 / 215) = 2 ^ 3 * 3 ^ 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_47_bounds : (3850147598 : ℝ) / 10 ^ 9 ≤ Real.log 47 ∧ Real.log 47 ≤ 3850147606 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 376) (q := 375) (by norm_num) (by norm_num)
  have hid : Real.log 47 = -3 * Real.log 2 + Real.log 3 + 3 * Real.log 5 + Real.log (376 / 375)
    := by
    have heq : (47 : ℝ) * 2 ^ 3 = 3 * 5 ^ 3 * (376 / 375) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_59_bounds : (4077537433 : ℝ) / 10 ^ 9 ≤ Real.log 59 ∧ Real.log 59 ≤ 4077537452 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 36875) (q := 36864) (by norm_num) (by norm_num)
  have hid : Real.log 59 = 12 * Real.log 2 + 2 * Real.log 3 - 4 * Real.log 5 + Real.log
    (36875 / 36864) := by
    have heq : (59 : ℝ) * 5 ^ 4 = 2 ^ 12 * 3 ^ 2 * (36875 / 36864) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_61_bounds : (4110873859 : ℝ) / 10 ^ 9 ≤ Real.log 61 ∧ Real.log 61 ≤ 4110873867 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds
  have hr := log_div_bounds7 (p := 244) (q := 243) (by norm_num) (by norm_num)
  have hid : Real.log 61 = -2 * Real.log 2 + 5 * Real.log 3 + Real.log (244 / 243) := by
    have heq : (61 : ℝ) * 2 ^ 2 = 3 ^ 5 * (244 / 243) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_73_bounds : (4290459436 : ℝ) / 10 ^ 9 ≤ Real.log 73 ∧ Real.log 73 ≤ 4290459445 /
  10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 730) (q := 729) (by norm_num) (by norm_num)
  have hid : Real.log 73 = -Real.log 2 + 6 * Real.log 3 - Real.log 5 + Real.log (730 / 729) := by
    have heq : (73 : ℝ) * 2 * 5 = 3 ^ 6 * (730 / 729) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_113_bounds : (4727387816 : ℝ) / 10 ^ 9 ≤ Real.log 113 ∧ Real.log 113 ≤
  4727387822 / 10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 226) (q := 225) (by norm_num) (by norm_num)
  have hid : Real.log 113 = -Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 + Real.log (226 / 225)
    := by
    have heq : (113 : ℝ) * 2 = 3 ^ 2 * 5 ^ 2 * (226 / 225) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_131_bounds : (4875197313 : ℝ) / 10 ^ 9 ≤ Real.log 131 ∧ Real.log 131 ≤
  4875197331 / 10 ^ 9 := by
  have h2 := log_2_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 16384) (q := 16375) (by norm_num) (by norm_num)
  have hid : Real.log 131 = 14 * Real.log 2 - 3 * Real.log 5 - Real.log (16384 / 16375) := by
    have heq : (131 : ℝ) * 5 ^ 3 * (16384 / 16375) = 2 ^ 14 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_139_bounds : (4934473930 : ℝ) / 10 ^ 9 ≤ Real.log 139 ∧ Real.log 139 ≤
  4934473938 / 10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 1251) (q := 1250) (by norm_num) (by norm_num)
  have hid : Real.log 139 = Real.log 2 - 2 * Real.log 3 + 4 * Real.log 5 + Real.log (1251 / 1250)
    := by
    have heq : (139 : ℝ) * 3 ^ 2 = 2 * 5 ^ 4 * (1251 / 1250) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_181_bounds : (5198497028 : ℝ) / 10 ^ 9 ≤ Real.log 181 ∧ Real.log 181 ≤
  5198497034 / 10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 181) (q := 180) (by norm_num) (by norm_num)
  have hid : Real.log 181 = 2 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log (181 / 180)
    := by
    have heq : (181 : ℝ) = 2 ^ 2 * 3 ^ 2 * 5 * (181 / 180) := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_347_bounds : (5849324777 : ℝ) / 10 ^ 9 ≤ Real.log 347 ∧ Real.log 347 ≤
  5849324785 / 10 ^ 9 := by
  have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 3125) (q := 3123) (by norm_num) (by norm_num)
  have hid : Real.log 347 = -2 * Real.log 3 + 5 * Real.log 5 - Real.log (3125 / 3123) := by
    have heq : (347 : ℝ) * 3 ^ 2 * (3125 / 3123) = 5 ^ 5 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

private lemma log_6469_bounds : (8774776810 : ℝ) / 10 ^ 9 ≤ Real.log 6469 ∧ Real.log 6469 ≤
  8774776820 / 10 ^ 9 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have hr := log_div_bounds7 (p := 6480) (q := 6469) (by norm_num) (by norm_num)
  have hid : Real.log 6469 = 4 * Real.log 2 + 4 * Real.log 3 + Real.log 5 - Real.log (6480 / 6469)
    := by
    have heq : (6469 : ℝ) * (6480 / 6469) = 2 ^ 4 * 3 ^ 4 * 5 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  norm_num at hr; rw [hid]; constructor <;> linarith

/-! ## Lemma 6(1): Lower Bound on `γ_FV` -/

/-- **Lemma 6(1a):** `ψ(1469/5000) < 1`. -/
theorem cert_psi_gammaLo_lt_one : fvPsi certGammaLo < 1 := by
  unfold fvPsi Real.logb
  have hL2 := log_2_bounds; have hL5 := log_5_bounds
  have hL13 := log_13_bounds; have hL113 := log_113_bounds; have hL6469 := log_6469_bounds
  have h1 : Real.log (1 + certGammaLo) = Real.log 6469 - 3 * Real.log 2 - 4 * Real.log 5 := by
    have heq : (1 + certGammaLo) * (2 ^ 3 * 5 ^ 4) = 6469 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h2 : Real.log certGammaLo = Real.log 13 + Real.log 113 - 3 * Real.log 2 - 4 * Real.log 5
    := by
    have heq : certGammaLo * (2 ^ 3 * 5 ^ 4) = 13 * 113 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlog2_pos := log2_pos
  have hnum : (1 + certGammaLo) * Real.log (1 + certGammaLo) - certGammaLo * Real.log certGammaLo
    < Real.log 2 := by
    rw [h1, h2]; dsimp only [certGammaLo]; linarith
  have hdiv : ((1 + certGammaLo) * Real.log (1 + certGammaLo) - certGammaLo * Real.log
    certGammaLo) / Real.log 2 < 1 :=
    (div_lt_one hlog2_pos).mpr hnum
  have hlhs : (1 + certGammaLo) * (Real.log (1 + certGammaLo) / Real.log 2) -
      certGammaLo * (Real.log certGammaLo / Real.log 2) =
      ((1 + certGammaLo) * Real.log (1 + certGammaLo) - certGammaLo * Real.log certGammaLo) /
        Real.log 2 := by ring
  linarith

/-- **Lemma 6(1b):** `1469/5000 < γ_FV`. -/
theorem cert_gammaLo_lt_gammaFV : certGammaLo < gammaFV :=
  lt_gammaFV_of_fvPsi_lt_one (by norm_num) cert_psi_gammaLo_lt_one

/-! ## Lemma 6(2): Outside the Danger Band `[s_-, s_+]` -/

private lemma cert_lamS_sMinus : lamS certSMinus certR0 < certR0 := by
  rw [lamS_eq]; unfold Real.logb
  have hL2 := log_2_bounds; have hL5 := log_5_bounds; have hL7 := log_7_bounds
  have hL47 := log_47_bounds; have hL73 := log_73_bounds; have hL131 := log_131_bounds
  have h1 : Real.log (1 - certSMinus) = Real.log 131 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : (1 - certSMinus) * (2 ^ 3 * 5 ^ 2) = 131 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h2 : Real.log (certSMinus + certR0) = Real.log 7 + Real.log 73 - 5 * Real.log 2 - 2 *
    Real.log 5 := by
    have heq : (certSMinus + certR0) * (2 ^ 5 * 5 ^ 2) = 7 * 73 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h3 : Real.log certR0 = Real.log 47 - 5 * Real.log 2 - Real.log 5 := by
    have heq : certR0 * (2 ^ 5 * 5) = 47 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow] at h
    push_cast at h; linarith
  have hnum : -(1 - certSMinus) * Real.log (1 - certSMinus) -
      (certSMinus + certR0) * Real.log (certSMinus + certR0) + certR0 * Real.log certR0 <
      certR0 * Real.log 2 := by
    rw [h1, h2, h3]; dsimp only [certSMinus, certR0]; linarith
  have hdiv := (div_lt_iff₀ log2_pos).mpr hnum
  have hlhs : -(1 - certSMinus) * (Real.log (1 - certSMinus) / Real.log 2) -
      (certSMinus + certR0) * (Real.log (certSMinus + certR0) / Real.log 2) +
      certR0 * (Real.log certR0 / Real.log 2) =
      (-(1 - certSMinus) * Real.log (1 - certSMinus) -
        (certSMinus + certR0) * Real.log (certSMinus + certR0) + certR0 * Real.log certR0) /
          Real.log 2 := by ring
  linarith

private lemma cert_lamS_sPlus : lamS certSPlus certR0 < certR0 := by
  rw [lamS_eq]; unfold Real.logb
  have hL2 := log_2_bounds; have hL5 := log_5_bounds; have hL11 := log_11_bounds
  have hL29 := log_29_bounds; have hL43 := log_43_bounds; have hL47 := log_47_bounds
  have hL61 := log_61_bounds
  have h1 : Real.log (1 - certSPlus) = Real.log 11 + Real.log 29 - 2 * Real.log 2 - 3 * Real.log 5
    := by
    have heq : (1 - certSPlus) * (2 ^ 2 * 5 ^ 3) = 11 * 29 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h2 : Real.log (certSPlus + certR0) = Real.log 43 + Real.log 61 - 5 * Real.log 2 - 3 *
    Real.log 5 := by
    have heq : (certSPlus + certR0) * (2 ^ 5 * 5 ^ 3) = 43 * 61 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h3 : Real.log certR0 = Real.log 47 - 5 * Real.log 2 - Real.log 5 := by
    have heq : certR0 * (2 ^ 5 * 5) = 47 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow] at h
    push_cast at h; linarith
  have hnum : -(1 - certSPlus) * Real.log (1 - certSPlus) -
      (certSPlus + certR0) * Real.log (certSPlus + certR0) + certR0 * Real.log certR0 <
      certR0 * Real.log 2 := by
    rw [h1, h2, h3]; dsimp only [certSPlus, certR0]; linarith
  have hdiv := (div_lt_iff₀ log2_pos).mpr hnum
  have hlhs : -(1 - certSPlus) * (Real.log (1 - certSPlus) / Real.log 2) -
      (certSPlus + certR0) * (Real.log (certSPlus + certR0) / Real.log 2) +
      certR0 * (Real.log certR0 / Real.log 2) =
      (-(1 - certSPlus) * Real.log (1 - certSPlus) -
        (certSPlus + certR0) * Real.log (certSPlus + certR0) + certR0 * Real.log certR0) /
          Real.log 2 := by ring
  linarith

/-- **Lemma 6(2):** For every `s ∈ (0, 1 - r₀) \ [s_-, s_+]`, `λ_s(r₀) < r₀ = 47/160`. -/
theorem cert_lamS_outside_band {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 - certR0)
    (hout : s < certSMinus ∨ certSPlus < s) : lamS s certR0 < certR0 := by
  rcases hout with hlt | hgt
  · have hle : lamS s certR0 ≤ lamS certSMinus certR0 :=
      lamS_mono_left (by norm_num) hs0 hlt.le (by norm_num)
    exact lt_of_le_of_lt hle cert_lamS_sMinus
  · have hle : lamS s certR0 ≤ lamS certSPlus certR0 :=
      lamS_anti_right (by norm_num) (by norm_num) hgt.le hs1
    exact lt_of_le_of_lt hle cert_lamS_sPlus

/-! ## Lemma 6(3–4): Fredman–Volper Tilt Regimes `[0, t₂]` and `[t₃, 1]` -/

/-- **Lemma 6(3):** For `τ ∈ [0, t₂]`, `τ (1 + r₁ - ψ(r₁)) + (1 - τ) r₁ < γ₀`. -/
theorem cert_fv_r1_lt_gamma0 {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) certT2) :
    τ * (1 + certR1 - fvPsi certR1) + (1 - τ) * certR1 < certGamma0 := by
  have hL2 := log_2_bounds; have hL5 := log_5_bounds; have hL7 := log_7_bounds
  have h1 : Real.log (1 + certR1) = 5 * Real.log 2 - 2 * Real.log 5 := by
    have heq : (1 + certR1) * 5 ^ 2 = 2 ^ 5 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h2 : Real.log certR1 = Real.log 7 - 2 * Real.log 5 := by
    have heq : certR1 * 5 ^ 2 = 7 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    push_cast at h; linarith
  have hend : certT2 * (1 + certR1 - fvPsi certR1) + (1 - certT2) * certR1 < certGamma0 := by
    unfold fvPsi Real.logb
    have hnum : (certT2 + certR1 - certGamma0) * Real.log 2 -
        certT2 * ((1 + certR1) * Real.log (1 + certR1) - certR1 * Real.log certR1) < 0 := by
      rw [h1, h2]; dsimp only [certT2, certR1, certGamma0]; linarith
    have hdiv : ((certT2 + certR1 - certGamma0) * Real.log 2 -
        certT2 * ((1 + certR1) * Real.log (1 + certR1) - certR1 * Real.log certR1)) / Real.log 2 <
          0 :=
      div_neg_of_neg_of_pos hnum log2_pos
    have hsimp : ((certT2 + certR1 - certGamma0) * Real.log 2 -
        certT2 * ((1 + certR1) * Real.log (1 + certR1) - certR1 * Real.log certR1)) / Real.log 2 =
        certT2 * (1 + certR1 - ((1 + certR1) * (Real.log (1 + certR1) / Real.log 2) -
          certR1 * (Real.log certR1 / Real.log 2))) + (1 - certT2) * certR1 - certGamma0 := by
      field_simp [log2_pos.ne']; ring
    linarith
  have h0 : certR1 < certGamma0 := by norm_num
  set θ : ℝ := τ / certT2
  have hθ0 : 0 ≤ θ := div_nonneg hτ.1 (by norm_num)
  have hθ1 : θ ≤ 1 := (div_le_one (by norm_num)).mpr hτ.2
  have haff : τ * (1 + certR1 - fvPsi certR1) + (1 - τ) * certR1 =
      (1 - θ) * certR1 + θ * (certT2 * (1 + certR1 - fvPsi certR1) + (1 - certT2) * certR1) := by
    dsimp [θ]; field_simp [show (certT2 : ℝ) ≠ 0 by norm_num]; ring
  rw [haff]
  by_cases hθ0' : θ = 0
  · rw [hθ0']; simpa using h0
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
    have h1' : (1 - θ) * certR1 ≤ (1 - θ) * certGamma0 :=
      mul_le_mul_of_nonneg_left h0.le (by linarith)
    have h2' : θ * (certT2 * (1 + certR1 - fvPsi certR1) + (1 - certT2) * certR1) < θ * certGamma0
      :=
      mul_lt_mul_of_pos_left hend hθ_pos
    linarith

/-- **Lemma 6(4):** For `τ ∈ [t₃, 1]`, `τ (1 + r₂ - ψ(r₂)) + (1 - τ) r₂ < γ₀`. -/
theorem cert_fv_r2_lt_gamma0 {τ : ℝ} (hτ : τ ∈ Set.Icc certT3 1) :
    τ * (1 + certR2 - fvPsi certR2) + (1 - τ) * certR2 < certGamma0 := by
  have hL2 := log_2_bounds; have hL3 := log_3_bounds; have hL5 := log_5_bounds
  have hL29 := log_29_bounds; have hL61 := log_61_bounds
  have h1 : Real.log (1 + certR2) = 2 * Real.log 3 + Real.log 29 - 3 * Real.log 2 - 2 * Real.log 5
    := by
    have heq : (1 + certR2) * (2 ^ 3 * 5 ^ 2) = 3 ^ 2 * 29 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have h2 : Real.log certR2 = Real.log 61 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : certR2 * (2 ^ 3 * 5 ^ 2) = 61 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hend1 : certT3 * (1 + certR2 - fvPsi certR2) + (1 - certT3) * certR2 < certGamma0 := by
    unfold fvPsi Real.logb
    have hnum : (certT3 + certR2 - certGamma0) * Real.log 2 -
        certT3 * ((1 + certR2) * Real.log (1 + certR2) - certR2 * Real.log certR2) < 0 := by
      rw [h1, h2]; dsimp only [certT3, certR2, certGamma0]; linarith
    have hdiv := div_neg_of_neg_of_pos hnum log2_pos
    have hsimp : ((certT3 + certR2 - certGamma0) * Real.log 2 -
        certT3 * ((1 + certR2) * Real.log (1 + certR2) - certR2 * Real.log certR2)) / Real.log 2 =
        certT3 * (1 + certR2 - ((1 + certR2) * (Real.log (1 + certR2) / Real.log 2) -
          certR2 * (Real.log certR2 / Real.log 2))) + (1 - certT3) * certR2 - certGamma0 := by
      field_simp [log2_pos.ne']; ring
    linarith
  have hend2 : 1 + certR2 - fvPsi certR2 < certGamma0 := by
    unfold fvPsi Real.logb
    have hnum : (1 + certR2 - certGamma0) * Real.log 2 -
        ((1 + certR2) * Real.log (1 + certR2) - certR2 * Real.log certR2) < 0 := by
      rw [h1, h2]; dsimp only [certR2, certGamma0]; linarith
    have hdiv := div_neg_of_neg_of_pos hnum log2_pos
    have hsimp : ((1 + certR2 - certGamma0) * Real.log 2 -
        ((1 + certR2) * Real.log (1 + certR2) - certR2 * Real.log certR2)) / Real.log 2 =
        1 + certR2 - ((1 + certR2) * (Real.log (1 + certR2) / Real.log 2) -
          certR2 * (Real.log certR2 / Real.log 2)) - certGamma0 := by
      field_simp [log2_pos.ne']; ring
    linarith
  set θ : ℝ := (τ - certT3) / (1 - certT3)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hτ.1) (by norm_num)
  have hθ1 : θ ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith [hτ.2])
  have haff : τ * (1 + certR2 - fvPsi certR2) + (1 - τ) * certR2 =
      (1 - θ) * (certT3 * (1 + certR2 - fvPsi certR2) + (1 - certT3) * certR2) +
      θ * (1 + certR2 - fvPsi certR2) := by
    dsimp [θ]; field_simp [show (1 - certT3 : ℝ) ≠ 0 by norm_num]; ring
  rw [haff]
  by_cases hθ0' : θ = 0
  · rw [hθ0']; simpa using hend1
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
    have h1' : (1 - θ) * (certT3 * (1 + certR2 - fvPsi certR2) + (1 - certT3) * certR2) ≤
        (1 - θ) * certGamma0 :=
      mul_le_mul_of_nonneg_left hend1.le (by linarith)
    have h2' : θ * (1 + certR2 - fvPsi certR2) < θ * certGamma0 :=
      mul_lt_mul_of_pos_left hend2 hθ_pos
    linarith

/-! ## Lemma 6(5): Four Corners of the Mirror-Triangle Rectangle `[s_-, s_+] × [t₂, t₃]` -/

/-- Exact natural-log expansion of `triExp certA certB s τ * Real.log 2` for `s = s_-`. -/
private lemma cert_triExp_sMinus_lt {τ : ℝ} (hτ_val : τ = certT2 ∨ τ = certT3) :
    triExp certA certB certSMinus τ < certGamma0 := by
  have hL2 := log_2_bounds; have hL3 := log_3_bounds; have hL5 := log_5_bounds
  have hL11 := log_11_bounds; have hL13 := log_13_bounds; have hL23 := log_23_bounds
  have hL59 := log_59_bounds; have hL131 := log_131_bounds
  have hl_c : Real.log (1 - certB) = Real.log 3 - 3 * Real.log 2 := by
    have heq : (1 - certB) * 2 ^ 3 = 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h; push_cast at h; linarith
  have hl_1c : Real.log (1 - (1 - certB)) = Real.log 5 - 3 * Real.log 2 := by
    have heq : (1 - (1 - certB)) * 2 ^ 3 = 5 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h; push_cast at h; linarith
  have hl_s : Real.log certSMinus = Real.log 3 + Real.log 23 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : certSMinus * (2 ^ 3 * 5 ^ 2) = 3 * 23 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h; push_cast at h;
        linarith
  have hl_2a : Real.log (2 * certA) = Real.log 3 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : (2 * certA) * (2 ^ 3 * 5 ^ 2) = 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num : (2 * certA : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity : (2 : ℝ) ^ 3 ≠ 0) (by positivity : (5 : ℝ) ^ 2 ≠ 0),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_s2a : Real.log (certSMinus - 2 * certA) = Real.log 3 + Real.log 11 - 2 * Real.log 2 - 2
    * Real.log 5 := by
    have heq : (certSMinus - 2 * certA) * (2 ^ 2 * 5 ^ 2) = 3 * 11 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h; push_cast at h;
        linarith
  have hl_1s : Real.log (1 - certSMinus) = Real.log 131 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : (1 - certSMinus) * (2 ^ 3 * 5 ^ 2) = 131 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_c2a : Real.log ((1 - certB) - 2 * certA) = 2 * Real.log 3 - 2 * Real.log 5 := by
    have heq : ((1 - certB) - 2 * certA) * 5 ^ 2 = 3 ^ 2 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h; push_cast
      at h; linarith
  have hl_rem : Real.log ((1 - certSMinus) - ((1 - certB) - 2 * certA)) = Real.log 59 - 3 *
    Real.log 2 - 2 * Real.log 5 := by
    have heq : ((1 - certSMinus) - ((1 - certB) - 2 * certA)) * (2 ^ 3 * 5 ^ 2) = 59 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_1312 : Real.log ((13 : ℝ) / 12) = Real.log 13 - 2 * Real.log 2 - Real.log 3 := by
    have heq : ((13 : ℝ) / 12) * (2 ^ 2 * 3) = 13 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow] at h; push_cast at h; linarith
  have hl_12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have heq : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h; push_cast at h; linarith
  have hl_98 : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    have heq : ((9 : ℝ) / 8) * 2 ^ 3 = 3 ^ 2 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h; push_cast
      at h; linarith
  unfold triExp kappa binEnt h2 Real.logb
  have hlog1 : Real.log 1 = 0 := Real.log_one
  rw [hlog1, hl_c, hl_1c, hl_s, hl_2a, hl_s2a, hl_1s, hl_c2a, hl_rem, hl_1312, hl_12, hl_98]
  have hlog2 : 0 < Real.log 2 := log2_pos
  rcases hτ_val with rfl | rfl
  · refine lt_of_mul_lt_mul_right ?_ hlog2.le
    dsimp only [certA, certB, certSMinus, certSPlus, certT2, certT3, certGamma0]
    field_simp [hlog2.ne']; linarith
  · refine lt_of_mul_lt_mul_right ?_ hlog2.le
    dsimp only [certA, certB, certSMinus, certSPlus, certT2, certT3, certGamma0]
    field_simp [hlog2.ne']; linarith

/-- Exact natural-log expansion of `triExp certA certB s τ * Real.log 2` for `s = s_+`. -/
private lemma cert_triExp_sPlus_lt {τ : ℝ} (hτ_val : τ = certT2 ∨ τ = certT3) :
    triExp certA certB certSPlus τ < certGamma0 := by
  have hL2 := log_2_bounds; have hL3 := log_3_bounds; have hL5 := log_5_bounds
  have hL11 := log_11_bounds; have hL13 := log_13_bounds; have hL29 := log_29_bounds
  have hL139 := log_139_bounds; have hL181 := log_181_bounds; have hL347 := log_347_bounds
  have hl_c : Real.log (1 - certB) = Real.log 3 - 3 * Real.log 2 := by
    have heq : (1 - certB) * 2 ^ 3 = 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h; push_cast at h; linarith
  have hl_1c : Real.log (1 - (1 - certB)) = Real.log 5 - 3 * Real.log 2 := by
    have heq : (1 - (1 - certB)) * 2 ^ 3 = 5 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h; push_cast at h; linarith
  have hl_s : Real.log certSPlus = Real.log 181 - 2 * Real.log 2 - 3 * Real.log 5 := by
    have heq : certSPlus * (2 ^ 2 * 5 ^ 3) = 181 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_2a : Real.log (2 * certA) = Real.log 3 - 3 * Real.log 2 - 2 * Real.log 5 := by
    have heq : (2 * certA) * (2 ^ 3 * 5 ^ 2) = 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num : (2 * certA : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity : (2 : ℝ) ^ 3 ≠ 0) (by positivity : (5 : ℝ) ^ 2 ≠ 0),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_s2a : Real.log (certSPlus - 2 * certA) = Real.log 347 - 3 * Real.log 2 - 3 * Real.log 5
    := by
    have heq : (certSPlus - 2 * certA) * (2 ^ 3 * 5 ^ 3) = 347 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_1s : Real.log (1 - certSPlus) = Real.log 11 + Real.log 29 - 2 * Real.log 2 - 3 *
    Real.log 5 := by
    have heq : (1 - certSPlus) * (2 ^ 2 * 5 ^ 3) = 11 * 29 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h; push_cast at h;
        linarith
  have hl_c2a : Real.log ((1 - certB) - 2 * certA) = 2 * Real.log 3 - 2 * Real.log 5 := by
    have heq : ((1 - certB) - 2 * certA) * 5 ^ 2 = 3 ^ 2 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h; push_cast
      at h; linarith
  have hl_rem : Real.log ((1 - certSPlus) - ((1 - certB) - 2 * certA)) = Real.log 139 - 2 *
    Real.log 2 - 3 * Real.log 5 := by
    have heq : ((1 - certSPlus) - ((1 - certB) - 2 * certA)) * (2 ^ 2 * 5 ^ 3) = 139 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have hl_1312 : Real.log ((13 : ℝ) / 12) = Real.log 13 - 2 * Real.log 2 - Real.log 3 := by
    have heq : ((13 : ℝ) / 12) * (2 ^ 2 * 3) = 13 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow] at h; push_cast at h; linarith
  have hl_12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    have heq : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h; push_cast at h; linarith
  have hl_98 : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    have heq : ((9 : ℝ) / 8) * 2 ^ 3 = 3 ^ 2 := by norm_num
    have h := congr_arg Real.log heq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h; push_cast
      at h; linarith
  unfold triExp kappa binEnt h2 Real.logb
  have hlog1 : Real.log 1 = 0 := Real.log_one
  rw [hlog1, hl_c, hl_1c, hl_s, hl_2a, hl_s2a, hl_1s, hl_c2a, hl_rem, hl_1312, hl_12, hl_98]
  have hlog2 : 0 < Real.log 2 := log2_pos
  rcases hτ_val with rfl | rfl
  · refine lt_of_mul_lt_mul_right ?_ hlog2.le
    dsimp only [certA, certB, certSMinus, certSPlus, certT2, certT3, certGamma0]
    field_simp [hlog2.ne']; linarith
  · refine lt_of_mul_lt_mul_right ?_ hlog2.le
    dsimp only [certA, certB, certSMinus, certSPlus, certT2, certT3, certGamma0]
    field_simp [hlog2.ne']; linarith

/-- **Lemma 6(5):** For all `(s, τ) ∈ [s_-, s_+] × [t₂, t₃]`, `H(s, τ) < γ₀`. -/
theorem cert_triExp_lt_gamma0 {s τ : ℝ} (hs : s ∈ Set.Icc certSMinus certSPlus)
    (hτ : τ ∈ Set.Icc certT2 certT3) :
    triExp certA certB s τ < certGamma0 := by
  -- First reduce in `τ` by affinity on `[t₂, t₃]`
  set θ : ℝ := (τ - certT2) / (certT3 - certT2)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hτ.1) (by norm_num)
  have hθ1 : θ ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith [hτ.2])
  have haff : triExp certA certB s τ =
      (1 - θ) * triExp certA certB s certT2 + θ * triExp certA certB s certT3 := by
    unfold triExp
    dsimp [θ]
    field_simp [show (certT3 - certT2 : ℝ) ≠ 0 by norm_num]
    ring
  -- For any fixed `t ∈ [0, 1]`, `s ↦ triExp certA certB s t` is convex on `[s_-, s_+]`
  have hconv_fixed : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ConvexOn ℝ (Set.Icc certSMinus certSPlus) (fun x => triExp certA certB x t) := by
    intro t ht0 ht1
    have hc1 : ConvexOn ℝ (Set.Icc certSMinus certSPlus) (fun x => -h2 x (2 * certA)) :=
      (convexOn_neg_h2_left (by norm_num : (0 : ℝ) < 2 * certA)).subset
        (fun x hx => by
          have hnum : (2 * certA : ℝ) < certSMinus := by norm_num
          change (2 * certA : ℝ) < x; linarith [hx.1]) (convex_Icc _ _)
    have hc2 : ConvexOn ℝ (Set.Icc certSMinus certSPlus) (fun x => -h2 (1 - x)
      ((1 - certB) - 2 * certA)) := by
      have hc := convexOn_neg_h2_left (by norm_num : (0 : ℝ) < (1 - certB) - 2 * certA)
      have hnum : (1 - certB) - 2 * certA < 1 - certSPlus := by norm_num
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : (1 - certB) - 2 * certA < 1 - x := by linarith [hx.2]
      have hy' : (1 - certB) - 2 * certA < 1 - y := by linarith [hy.2]
      have hcomb : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
        simp only [smul_eq_mul]; nlinarith
      dsimp only
      rw [hcomb]
      exact hc.2 hx' hy' ha hb hab
    have hκ : ConvexOn ℝ (Set.Icc certSMinus certSPlus) (fun x => kappa certA (1 - certB) x) := by
      have heq : (fun x => kappa certA (1 - certB) x) =
          (fun _ => binEnt (1 - certB)) + ((fun x => -h2 x (2 * certA)) +
            (fun x => -h2 (1 - x) ((1 - certB) - 2 * certA))) := by
        ext x; unfold kappa; simp; ring
      rw [heq]
      exact (convexOn_const _ (convex_Icc _ _)).add (hc1.add hc2)
    have hlin : ConvexOn ℝ (Set.Icc certSMinus certSPlus)
        (fun x => t * (((1 - certB) / 2) * Real.logb 2 (13 / 12) + 2 * certA * Real.logb 2 12) +
          (1 - t) * (certB - x + 2 * certA + certA * Real.logb 2 (9 / 8))) := by
      refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have hb : b = 1 - a := by linarith
      rw [hb]
      apply le_of_eq
      ring
    have heq : (fun x => triExp certA certB x t) =
        (fun x => t * kappa certA (1 - certB) x) +
        (fun x => t * (((1 - certB) / 2) * Real.logb 2 (13 / 12) + 2 * certA * Real.logb 2 12) +
          (1 - t) * (certB - x + 2 * certA + certA * Real.logb 2 (9 / 8))) := by
      ext x; unfold triExp; simp; ring
    rw [heq]
    exact (hκ.smul ht0).add hlin
  have ht2_bound : triExp certA certB s certT2 < certGamma0 := by
    have hmax := convexOn_le_max_endpoints (hconv_fixed certT2 (by norm_num) (by norm_num)) hs
    exact lt_of_le_of_lt hmax (max_lt (cert_triExp_sMinus_lt (Or.inl rfl)) (cert_triExp_sPlus_lt
      (Or.inl rfl)))
  have ht3_bound : triExp certA certB s certT3 < certGamma0 := by
    have hmax := convexOn_le_max_endpoints (hconv_fixed certT3 (by norm_num) (by norm_num)) hs
    exact lt_of_le_of_lt hmax (max_lt (cert_triExp_sMinus_lt (Or.inr rfl)) (cert_triExp_sPlus_lt
      (Or.inr rfl)))
  rw [haff]
  by_cases hθ0' : θ = 0
  · rw [hθ0']; simpa using ht2_bound
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ0')
    have h1 : (1 - θ) * triExp certA certB s certT2 ≤ (1 - θ) * certGamma0 :=
      mul_le_mul_of_nonneg_left ht2_bound.le (by linarith)
    have h2 : θ * triExp certA certB s certT3 < θ * certGamma0 :=
      mul_lt_mul_of_pos_left ht3_bound hθ_pos
    linarith

end Ye2612

end
