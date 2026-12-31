/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.LinearCombination
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # Loop length bounds from Sections 12 and 13.2 of [Jas26b]

[Jas26b] = M. Jaswal, "Local connectivity at unbounded denominators" (2026 preprint), pp. 57-64.

What is proved here are the deductions of Section 12 (and of the claim of Section 13.2) that do
not need the
geometry: every geometric input is an explicit hypothesis, stated as in the paper and marked NEW
(Jaswal) or
ACCEPTED (textbook). Lean checks:

* `mem_Pi`, `norm_one_sub_smul_sq`: the identity `|1-rζ|² = (1-r)² + r|1-ζ|²` and the inclusion of
  the radius,
  and of the step disks along it, in `𝔻 ∩ Π` (proof of Lemma 12.2, Section 12.2).
* `lemma_12_2`: the final deduction of Lemma 12.2 (choice of `C₂₀`), from (12.3), Lemma 5.1(a),
  the band
  crossing; `log_modulus_le` is the hyperbolic length of the internal radius.
* `eps_disk`, `radial_steps`, `last_step`: the parameter path of Section 12.2 (`D(ζ,εₛ) ⊂ Π ∩ Ω₀`,
  Lemma 4.1 with
  `j = 4N` on it, `O(1 + log N)` steps, the last half disk and its quarter disk).
* `capture_turns`, `round_disk_contraction`, `pow_le_exp_neg`: the capture steps of Lemma 12.4
  (large `k`: the
  number `⌈Cδ^{-2}a'⌉` of turns that takes `𝔻_a` into `𝔻_{a'}`; small `k`: Koebe on the round
  disks).
* `turn_count`, `log_eps_le`: the count of turns of Lemma 12.4 (`≤ T^{C₂₁}`) and the choice of `E₀`.
* `constants_12`: the choices after Lemma 12.4 (`C₂₂ = 2C₂₁ + 10`, `N = ⌈B_δ^{C₂₂}⌉`: `T^{C₂₁} ≤
  N`, `N ≥ l + 10`,
  `N ≥ 1/(c₈δ)`, `T ≤ 2B_δ`, `εₛ/16 ≥ B_δ^{-3C₂₂}`, `3^{C(1+log N)} ≤ B_δ^C`).
* `prop_12_1`: Proposition 12.1 from the transport bound of Sections 12.2-12.4 (hypothesis
  `htrans`).
* `claim_13_2` (with `case_one`, `case_two`): the exponent count of Section 13.2, both cases, with
  `b = 1/(10C⋆)`, `θ = 1/(30C⋆²)`, `r = p^{-1/4}`: `|μ - ζ| ≤ exp(A p^{1/10}/p) - 1`, the form
  used by
  `NewClaims.firstStep` (`MLC/Frontier.lean`) and `Record.first_step` (`MLC/Record.lean`).

Not formalized: the geometry of Sections 11 and 12.3-12.4 itself (holomorphic motions, lifts,
capture of the
rays, the containment of the small filled Julia set); it enters only through the hypotheses named
above. -/

@[expose] public section

open Real Set Filter Topology Metric

namespace MLC.LoopLength

/-- `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

lemma e_eq (t : ℝ) : e t = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by
  unfold e; congr 1; push_cast; ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma norm_e_sub_one (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (π * t)| := by
  rw [e_eq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num; ring_nf

/-- `|1 - e(x)| = 2|sin πx| ≥ 4|x|` for `|x| ≤ 1/2` (used in Section 13.2). -/
lemma four_abs_le (t : ℝ) (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖1 - e t‖ := by
  rw [norm_sub_rev, norm_e_sub_one]
  have h0 : 0 ≤ π * |t| := by positivity
  have h1 : π * |t| ≤ π / 2 := by nlinarith [pi_pos]
  have := mul_le_sin h0 h1
  have h2 : |Real.sin (π * t)| = Real.sin (π * |t|) := by
    have h3 : |Real.sin (π * t)| = |Real.sin (π * |t|)| := by
      rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h, mul_neg, Real.sin_neg, abs_neg]
    rw [h3, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]))]
  rw [h2]
  have : 2 / π * (π * |t|) = 2 * |t| := by field_simp
  linarith

/-- `|1 - e(t)| ≤ 2π|t|`. -/
lemma norm_one_sub_e_le (t : ℝ) : ‖1 - e t‖ ≤ 2 * π * |t| := by
  rw [norm_sub_rev, e_eq]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos pi_pos]; norm_num

/-! ## The scales of Section 7: `L = log(10p)`, `B = exp √L`, `B_δ = B + 1/δ` -/

/-- `L = log(10p)`. -/
noncomputable def Lp (p : ℝ) : ℝ := Real.log (10 * p)
/-- `B = exp √L`. -/
noncomputable def Bp (p : ℝ) : ℝ := Real.exp (Real.sqrt (Lp p))
/-- `B_δ = B + 1/δ`. -/
noncomputable def Bd (p δ : ℝ) : ℝ := Bp p + 1 / δ

lemma one_le_Bp (p : ℝ) : 1 ≤ Bp p := Real.one_le_exp (Real.sqrt_nonneg _)

/-- `B ≤ p^θ` for large `p` (Section 13.1: `log B / log p → 0`). -/
lemma Bp_le_rpow {θ : ℝ} (hθ : 0 < θ) {p : ℝ} (h10 : 10 ≤ p) (hpθ : Real.exp (2 / θ ^ 2) ≤ p) :
    Bp p ≤ p ^ θ := by
  have hp : 0 < p := by linarith
  set u := Real.log p
  have hu10 : Real.log 10 ≤ u := Real.log_le_log (by norm_num) h10
  have hu0 : 0 < u := lt_of_lt_of_le (Real.log_pos (by norm_num)) hu10
  have hL : Lp p ≤ 2 * u := by
    unfold Lp; rw [Real.log_mul (by norm_num) hp.ne']; linarith
  have hu2 : 2 / θ ^ 2 ≤ u := by
    rw [← Real.log_exp (2 / θ ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hpθ
  have hsq : Real.sqrt (Lp p) ≤ θ * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 2 ≤ θ ^ 2 * u := by
      have := mul_le_mul_of_nonneg_left hu2 (sq_nonneg θ)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  unfold Bp
  rw [Real.rpow_def_of_pos hp, mul_comm]
  exact Real.exp_le_exp.2 hsq

/-! ## Section 13.2: the claim, an exponent count

`C⋆ ≥ 1` is the constant of Proposition 12.1, `b = 1/(10 C⋆)`, `θ = b/(3 C⋆) = 1/(30 C⋆²)`, `r =
p^{-1/4}`.
-/

lemma rpow_neg_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (fun p : ℝ => p ^ (-a)) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop ha

/--
Case `|t_j| ≥ p^{-b}` of Section 13.2: with `δ = p^{-b}` the hypotheses of Proposition 12.1 hold at
`ζ = e(t_j)` for every `μ` with `|μ - ζ| ≤ r/2`, and `B_δ^{C⋆} ≤ 2^{C⋆} p^{1/10}`. -/
theorem case_one {Cs : ℝ} (hC : 1 ≤ Cs) :
    ∃ p₀ : ℝ,
      1 ≤ p₀ ∧
        ∀ p : ℝ,
          p₀ ≤ p →
            ∀ t : ℝ,
              |t| ≤ 1 / 2 →
                p ^ (-(1 / (10 * Cs))) ≤ |t| →
                  ∀ δ : ℝ,
                    δ = p ^ (-(1 / (10 * Cs))) →
                      1 / p ≤ δ ∧
                        δ ≤ 1 ∧
                          δ ≤ ‖1 - e t‖ ∧
                            Bd p δ ^ Cs ≤ 2 ^ Cs * p ^ (1 / 10 : ℝ) ∧
                              p ^ (-(1 / 4 : ℝ)) / 2 < (Bd p δ ^ Cs)⁻¹ :=
  by
  set b := 1 / (10 * Cs) with hb
  set θ := b / (3 * Cs) with hθ
  have hb0 : 0 < b := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθb : θ ≤ b := by rw [hθ, div_le_iff₀ (by positivity)]; nlinarith
  have hb1 : b ≤ 1 / 10 := by
    rw [hb, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbC : b * Cs = 1 / 10 := by rw [hb]; field_simp
  have ev : ∀ᶠ p : ℝ in atTop, 2 ^ Cs * p ^ (-(3 / 20 : ℝ)) < 2 :=
    by
    have := (rpow_neg_tendsto (by norm_num : (0 : ℝ) < 3 / 20)).const_mul (2 ^ Cs)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds two_pos)
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 ev
  refine
    ⟨max (max p₁ 10) (Real.exp (2 / θ ^ 2)),
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_left _ _)),
      fun p hp t ht htb δ hδ => ?_⟩
  have hp10 : 10 ≤ p := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hB := Bp_le_rpow hθ0 hp10 ((le_max_right _ _).trans hp)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hBd0 : 0 < Bd p δ :=
    add_pos_of_pos_of_nonneg (by linarith [one_le_Bp p]) (by positivity)
  have hmain : Bd p δ ^ Cs ≤ 2 ^ Cs * p ^ (1 / 10 : ℝ) :=
    by
    have h1 : Bd p δ ≤ 2 * p ^ b := by
      unfold Bd
      have : 1 / δ = p ^ b := by rw [hδ, Real.rpow_neg hp0.le, one_div, inv_inv]
      rw [this]
      have : p ^ θ ≤ p ^ b := Real.rpow_le_rpow_of_exponent_le hp1 hθb
      linarith
    calc
      Bd p δ ^ Cs ≤ (2 * p ^ b) ^ Cs := Real.rpow_le_rpow hBd0.le h1 (by linarith)
      _ = 2 ^ Cs * p ^ (1 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp0.le, hbC]
  refine ⟨?_, ?_, ?_, hmain, ?_⟩
  · rw [hδ, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  · rw [hδ]; exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  · rw [hδ]; linarith [four_abs_le t ht, abs_nonneg t]
  · have h2 := hp₁ p ((le_max_left _ _).trans ((le_max_left _ _).trans hp))
    have h3 : p ^ (-(1 / 4 : ℝ)) * p ^ (1 / 10 : ℝ) = p ^ (-(3 / 20 : ℝ)) := by
      rw [← Real.rpow_add hp0]; norm_num
    have h4 : 0 < 2 ^ Cs * p ^ (1 / 10 : ℝ) := by positivity
    calc
      p ^ (-(1 / 4 : ℝ)) / 2 < (2 ^ Cs * p ^ (1 / 10 : ℝ))⁻¹ :=
        by
        rw [div_lt_iff₀ two_pos, ← div_eq_inv_mul, lt_div_iff₀ h4]
        calc
          p ^ (-(1 / 4 : ℝ)) * (2 ^ Cs * p ^ (1 / 10 : ℝ)) =
              2 ^ Cs * (p ^ (-(1 / 4 : ℝ)) * p ^ (1 / 10 : ℝ)) :=
            by ring
          _ < 2 := by rw [h3]; exact h2
      _ ≤ (Bd p δ ^ Cs)⁻¹ := inv_anti₀ (by positivity) hmain

/--
Case `|t_j| < p^{-b}` of Section 13.2, for the parent `P` (if `P` is a satellite component). `k =
q_{j-1}`,
`s = t_{j-1}` with `|s| ≥ 1/k` (denominator `k`), `ξ = e(s)`. Inputs: `(2.2)` in the form `|Z(μ)|
≤ 2|1-μ|` on
`D(1, r₁)` and `(2.4)` in the form `μ' = ξ e^{Z/k²}` there. Conclusion: `|μ - 1| < r₁`, the
hypotheses of
Proposition 12.1 for `P` at `ξ` with `δ = 1/k` and the point `μ'`, and `B_{1/k}^{C⋆} ≤ 2^{C⋆}
p^{b/3}`.
-/
theorem case_two {Cs : ℝ} (hC : 1 ≤ Cs) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ p₀ : ℝ,
      1 ≤ p₀ ∧
        ∀ p : ℝ,
          p₀ ≤ p →
            ∀ k : ℝ,
              1 ≤ k →
                k < p ^ (1 / (30 * Cs ^ 2)) →
                  ∀ t s : ℝ,
                    |t| < p ^ (-(1 / (10 * Cs))) →
                      |s| ≤ 1 / 2 →
                        1 / k ≤ |s| →
                          ∀ μ Z μ' : ℂ,
                            ‖μ - e t‖ ≤ p ^ (-(1 / 4 : ℝ)) / 2 →
                              (‖μ - 1‖ < r₁ → ‖Z‖ ≤ 2 * ‖1 - μ‖) →
                                (‖μ - 1‖ < r₁ → μ' = e s * Complex.exp (Z / (k : ℂ) ^ 2)) →
                                  ‖μ - 1‖ < r₁ ∧
                                    1 / p ≤ 1 / k ∧
                                      1 / k ≤ 1 ∧
                                        1 / k ≤ ‖1 - e s‖ ∧
                                          ‖μ' - e s‖ < (Bd p (1 / k) ^ Cs)⁻¹ ∧
                                            Bd p (1 / k) ^ Cs ≤
                                              2 ^ Cs * p ^ (1 / (30 * Cs)) :=
  by
  set b := 1 / (10 * Cs) with hb
  set θ := 1 / (30 * Cs ^ 2) with hθ
  have hb0 : 0 < b := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; nlinarith
  have hb4 : b ≤ 1 / 4 := by
    rw [hb, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hθC : θ * Cs = 1 / (30 * Cs) := by rw [hθ]; field_simp
  have e1 : ∀ᶠ p : ℝ in atTop, 8 * p ^ (-b) < r₁ :=
    by
    have := (rpow_neg_tendsto hb0).const_mul 8
    rw [mul_zero] at this; exact this.eventually (gt_mem_nhds hr₁)
  have e2 : ∀ᶠ p : ℝ in atTop, 16 * p ^ (-b) ≤ 1 :=
    by
    have := (rpow_neg_tendsto hb0).const_mul 16
    rw [mul_zero] at this; exact this.eventually (ge_mem_nhds one_pos)
  have e3 : ∀ᶠ p : ℝ in atTop, 32 * 2 ^ Cs * p ^ (-(2 * b / 3)) < 1 :=
    by
    have := (rpow_neg_tendsto (by positivity : 0 < 2 * b / 3)).const_mul (32 * 2 ^ Cs)
    rw [mul_zero] at this; exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 ((e1.and e2).and e3)
  refine
    ⟨max (max p₁ 10) (Real.exp (2 / θ ^ 2)),
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_left _ _)),
      fun p hp k hk1 hkθ t s ht hs hsk μ Z μ' hμ hZ hμ' => ?_⟩
  obtain ⟨⟨f1, f2⟩, f3⟩ := hp₁ p ((le_max_left _ _).trans ((le_max_left _ _).trans hp))
  have hp10 : 10 ≤ p := (le_max_right _ _).trans ((le_max_left _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hB := Bp_le_rpow hθ0 hp10 ((le_max_right _ _).trans hp)
  have hk0 : 0 < k := by linarith
  have hkp : k ≤ p :=
    hkθ.le.trans
      (by
        calc
          p ^ θ ≤ p ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 hθ1
          _ = p := Real.rpow_one p)
  have hpb : 0 < p ^ (-b) := by positivity
  -- `|μ - 1| ≤ r/2 + 2π|t| ≤ 8 p^{-b}`
  have hr : p ^ (-(1 / 4 : ℝ)) ≤ p ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hμ1 : ‖μ - 1‖ ≤ 8 * p ^ (-b) :=
    by
    have h1 : ‖μ - 1‖ ≤ ‖μ - e t‖ + ‖e t - 1‖ := by
      have := norm_add_le (μ - e t) (e t - 1)
      rwa [sub_add_sub_cancel] at this
    have h2 : ‖e t - 1‖ ≤ 2 * π * |t| := by rw [norm_sub_rev]; exact norm_one_sub_e_le t
    have h3 : 2 * π * |t| ≤ 2 * π * p ^ (-b) := by gcongr
    nlinarith [Real.pi_lt_d2]
  have hμr : ‖μ - 1‖ < r₁ := hμ1.trans_lt f1
  have hBd : Bd p (1 / k) ≤ 2 * p ^ θ := by unfold Bd; rw [one_div_one_div]; linarith
  have hBd0 : 0 < Bd p (1 / k) := by unfold Bd; linarith [one_le_Bp p, one_div_pos.2 hk0]
  have hmain : Bd p (1 / k) ^ Cs ≤ 2 ^ Cs * p ^ (1 / (30 * Cs)) := by
    calc
      Bd p (1 / k) ^ Cs ≤ (2 * p ^ θ) ^ Cs := Real.rpow_le_rpow hBd0.le hBd (by linarith)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp0.le, hθC]
  refine
    ⟨hμr, one_div_le_one_div_of_le hk0 hkp, by rw [div_le_one hk0]; exact hk1, ?_, ?_,
      hmain⟩
  · have := four_abs_le s hs
    have : 1 / k ≤ 4 * |s| := by linarith [abs_nonneg s]
    linarith
  · -- `|μ' - ξ| ≤ 2|Z|/k² ≤ 32 p^{-b} < 2^{-C⋆} p^{-b/3}`
    have hZ' := hZ hμr
    rw [hμ' hμr]
    have hk2 : (1 : ℝ) ≤ ‖(k : ℂ) ^ 2‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]; nlinarith
    have hZk : ‖Z / (k : ℂ) ^ 2‖ ≤ ‖Z‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hk2
    have hZ1 : ‖Z‖ ≤ 16 * p ^ (-b) := by rw [norm_sub_rev] at hZ'; linarith
    have hexp := Complex.norm_exp_sub_one_le (x := Z / (k : ℂ) ^ 2) (by linarith)
    have h1 : ‖e s * Complex.exp (Z / (k : ℂ) ^ 2) - e s‖ ≤ 32 * p ^ (-b) := by
      rw [← mul_sub_one, norm_mul, norm_e, one_mul]; linarith
    refine h1.trans_lt ?_
    have h2 : 32 * p ^ (-b) < (2 ^ Cs * p ^ (1 / (30 * Cs)))⁻¹ :=
      by
      have h4 : 0 < 2 ^ Cs * p ^ (1 / (30 * Cs)) := by positivity
      rw [lt_inv_comm₀ (by positivity) h4, ← one_div, lt_div_iff₀ (by positivity)]
      have h5 : p ^ (-b) * p ^ (1 / (30 * Cs)) = p ^ (-(2 * b / 3)) := by
        rw [← Real.rpow_add hp0, hb]; congr 1; field_simp; ring
      calc
        2 ^ Cs * p ^ (1 / (30 * Cs)) * (32 * p ^ (-b)) =
            32 * 2 ^ Cs * (p ^ (-b) * p ^ (1 / (30 * Cs))) :=
          by ring
        _ < 1 := by rw [h5]; exact f3
    exact h2.trans_le (inv_anti₀ (by positivity) hmain)

/-- **The claim of Section 13.2, exponent form** (what `NewClaims.firstStep` of
`MLC/Frontier.lean` consumes).
`C⋆ ≥ 1` (Proposition 12.1), `C₃ ≥ 0` (Proposition 3.8), `r₁ > 0` (Section 2.3) are the paper's
absolute
constants. At a point `c` of the copy with multiplier `μ`, `|μ - e(t)| ≤ p^{-1/4}/2`, the inputs
are, as in the
paper: Proposition 12.1 for `H` at `c` (hypothesis `h12H`, NEW), the first bound of Proposition
3.8 (`h38a`, NEW),
and for the parent `P`: either `L⁻ = 0` (main cardioid) or (2.2), (2.4) and Proposition 12.1 for
`P` at the point
`μ'` (`hpar`, NEW), and the second bound of Proposition 3.8 (`h38b`, NEW). `k = q_{j-1}`, `s =
t_{j-1}`,
`|s| ≥ 1/k` since `s` has denominator `k`. The hypothesis of Theorem 1.2 is `hθ`. Conclusion: the
multiplier
bound with exponent `A p^{1/10}/p`, `A = C₃(1 + 2^{C⋆})`. -/
theorem claim_13_2 {Cs : ℝ} (hC : 1 ≤ Cs) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ p₀ : ℝ, 1 ≤ p₀ ∧ ∀ p : ℝ, p₀ ≤ p →
    ∀ (t k s : ℝ) (μ Z μ' : ℂ) (Lc Lm : ℝ), |t| ≤ 1 / 2 →
    (k < p ^ (1 / (30 * Cs ^ 2)) ∨ p ^ (-(1 / (30 * Cs ^ 2))) < |t|) →
    1 ≤ k → |s| ≤ 1 / 2 → 1 / k ≤ |s| → ‖μ - e t‖ ≤ p ^ (-(1 / 4 : ℝ)) / 2 →
    (h12H : ∀ δ : ℝ, 1 / p ≤ δ → δ ≤ 1 → δ ≤ ‖1 - e t‖ → ‖μ - e t‖ < (Bd p δ ^ Cs)⁻¹ →
      Lc ≤ Bd p δ ^ Cs) →
    (h38a : ‖μ - e t‖ ≤ Real.exp (C₃ * (1 + Lc) / p) - 1) →
    (hpar : Lm = 0 ∨ ((‖μ - 1‖ < r₁ → ‖Z‖ ≤ 2 * ‖1 - μ‖) ∧
      (‖μ - 1‖ < r₁ → μ' = e s * Complex.exp (Z / (k : ℂ) ^ 2)) ∧
      ∀ δ : ℝ, 1 / p ≤ δ → δ ≤ 1 → δ ≤ ‖1 - e s‖ → ‖μ' - e s‖ < (Bd p δ ^ Cs)⁻¹ →
        Lm ≤ Bd p δ ^ Cs)) →
    (h38b : ‖μ - e t‖ ≤ Real.exp (C₃ * k * (1 + Lm) / p) - 1) →
    ‖μ - e t‖ ≤ Real.exp (A * p ^ (1 / 10 : ℝ) / p) - 1 := by
  obtain ⟨p₁, hp₁, h1⟩ := case_one hC
  obtain ⟨p₂, hp₂, h2⟩ := case_two hC hr₁
  refine ⟨C₃ * (1 + 2 ^ Cs), by positivity, max p₁ p₂, hp₁.trans (le_max_left _ _),
    fun p hp t k s μ Z μ' Lc Lm ht hθ hk hs hsk hμ h12H h38a hpar h38b => ?_⟩
  have hp1 : 1 ≤ p := hp₁.trans ((le_max_left _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hp10 : 1 ≤ p ^ (1 / 10 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  set b := 1 / (10 * Cs) with hb
  set θ := 1 / (30 * Cs ^ 2) with hθdef
  have hθb : θ ≤ b := by
    rw [hθdef, hb, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rcases le_or_gt (p ^ (-b)) |t| with htb | htb
  · -- the case `|t_j| ≥ p^{-b}`
    obtain ⟨e1, e2, e3, e4, e5⟩ := h1 p ((le_max_left _ _).trans hp) t ht htb _ rfl
    have hL := (h12H _ e1 e2 e3 (hμ.trans_lt e5)).trans e4
    have key : C₃ * (1 + Lc) ≤ C₃ * (1 + 2 ^ Cs) * p ^ (1 / 10 : ℝ) := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC₃
      have : (0 : ℝ) < 2 ^ Cs := by positivity
      nlinarith
    exact h38a.trans (sub_le_sub_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right key hp0.le))
        1)
  · -- the case `|t_j| < p^{-b}`: then `k < p^θ`
    have hkθ : k < p ^ θ := by
      refine hθ.resolve_right fun h => ?_
      have : p ^ (-b) ≤ p ^ (-θ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      linarith
    have hLm : Lm ≤ 2 ^ Cs * p ^ (1 / (30 * Cs)) := by
      rcases hpar with h0 | ⟨hZ, hμ', h12P⟩
      · rw [h0]; positivity
      · obtain ⟨-, e1, e2, e3, e4, e5⟩ :=
          h2 p ((le_max_right _ _).trans hp) k hk hkθ t s htb hs hsk μ Z μ' hμ hZ hμ'
        exact (h12P _ e1 e2 e3 e4).trans e5
    have key : C₃ * k * (1 + Lm) ≤ C₃ * (1 + 2 ^ Cs) * p ^ (1 / 10 : ℝ) := by
      have hexp : p ^ θ * p ^ (1 / (30 * Cs)) ≤ p ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hp0]
        refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
        rw [hθdef, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by norm_num)]
        nlinarith
      have hpθ : 1 ≤ p ^ θ := Real.one_le_rpow hp1 (by positivity)
      have hp30 : 1 ≤ p ^ (1 / (30 * Cs)) := Real.one_le_rpow hp1 (by positivity)
      have hLm0 : 0 ≤ 1 + Lm ∨ 1 + Lm < 0 := le_or_gt 0 (1 + Lm)
      calc C₃ * k * (1 + Lm) ≤ C₃ * p ^ θ * (1 + 2 ^ Cs * p ^ (1 / (30 * Cs))) := by
            rcases hLm0 with h | h
            · gcongr
            · have : C₃ * k * (1 + Lm) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
              exact this.trans (by positivity)
        _ ≤ C₃ * (1 + 2 ^ Cs) * (p ^ θ * p ^ (1 / (30 * Cs))) := by
            have : 0 ≤ C₃ * p ^ θ := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hp30 this]
        _ ≤ C₃ * (1 + 2 ^ Cs) * p ^ (1 / 10 : ℝ) := by gcongr
    exact h38b.trans (sub_le_sub_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right key hp0.le))
        1)

/-! ## Section 12.1: the radius lies in `Π`, and Lemma 12.2 -/

/-- `|1 - rζ|² = (1 - r)² + r|1 - ζ|²` for `|ζ| = 1` (proof of Lemma 12.2). -/
lemma norm_one_sub_smul_sq {ζ : ℂ} (hζ : ‖ζ‖ = 1) (r : ℝ) :
    ‖1 - (r : ℂ) * ζ‖ ^ 2 = (1 - r) ^ 2 + r * ‖1 - ζ‖ ^ 2 := by
  have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.sq_norm ζ; rw [hζ, Complex.normSq_apply] at this; nlinarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im]
  linear_combination (r ^ 2 - r) * h1

/--
The points within `(1-r)/8` of `rζ` lie in `𝔻 ∩ Π`, `Π ⊇ {μ ∈ 𝔻 : |1 - μ| ≥ δ/4}` (Section 7.1).
This
covers `μ = rζ` in Lemma 12.2 (`w = 0`) and the steps `φᵢ(s) = μᵢ + ρ₃(1 - |μᵢ|)s/2`, `|s| < 1`, of
Section 12.2, since `ρ₃ ≤ r⋆/4 ≤ 1/8`. -/
theorem mem_Pi {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζδ : δ ≤ ‖1 - ζ‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ (1 - r) / 8) :
    ‖(r : ℂ) * ζ + w‖ < 1 ∧ δ / 4 ≤ ‖1 - ((r : ℂ) * ζ + w)‖ :=
  by
  have hrζ : ‖(r : ℂ) * ζ‖ = r := by
    rw [norm_mul, hζ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, mul_one]
  constructor
  · calc
      ‖(r : ℂ) * ζ + w‖ ≤ ‖(r : ℂ) * ζ‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hrζ]; linarith
  have key := norm_one_sub_smul_sq hζ r
  have hsub : ‖1 - (r : ℂ) * ζ‖ - ‖w‖ ≤ ‖1 - ((r : ℂ) * ζ + w)‖ :=
    by
    have := norm_sub_norm_le (1 - (r : ℂ) * ζ) w
    rwa [sub_sub] at this
  have hn : 0 ≤ ‖1 - (r : ℂ) * ζ‖ := norm_nonneg _
  rcases le_or_gt (δ / 2) (1 - r) with h | h
  · -- `|1 - rζ| ≥ 1 - r`
    have h2 : 1 - r ≤ ‖1 - (r : ℂ) * ζ‖ :=
      by
      have : (1 - r) ^ 2 ≤ ‖1 - (r : ℂ) * ζ‖ ^ 2 := by
        rw [key]
        nlinarith [norm_nonneg (1 - ζ)]
      exact (pow_le_pow_iff_left₀ (by linarith) hn two_ne_zero).1 this
    linarith
  · -- `r > 1/2`, so `|1 - rζ|² ≥ r δ² ≥ (δ/2)²`
    have h2 : δ / 2 ≤ ‖1 - (r : ℂ) * ζ‖ :=
      by
      have : (δ / 2) ^ 2 ≤ ‖1 - (r : ℂ) * ζ‖ ^ 2 :=
        by
        rw [key]
        have : δ ^ 2 ≤ ‖1 - ζ‖ ^ 2 := pow_le_pow_left₀ hδ.le hζδ 2
        nlinarith
      exact (pow_le_pow_iff_left₀ (by linarith) hn two_ne_zero).1 this
    linarith

/--
The `D_i`-length bound of Lemma 12.2: an internal modulus `m ≤ r/(1 + √(1-r²))` (Lemma 5.1(a)) has
hyperbolic distance `log((1+m)/(1-m)) ≤ 2 log(2/(1-r))` from the center of the disk. -/
lemma log_modulus_le {r m : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm0 : 0 ≤ m)
    (hm : m ≤ r / (1 + Real.sqrt (1 - r ^ 2))) :
    Real.log ((1 + m) / (1 - m)) ≤ 2 * Real.log (2 / (1 - r)) :=
  by
  set u := Real.sqrt (1 - r)
  set w := Real.sqrt (1 - r ^ 2)
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu1 : u ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have huw : u ≤ w := Real.sqrt_le_sqrt (by nlinarith)
  have hw1 : w ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hu2 : u ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have h1m : u / 2 ≤ 1 - m :=
    by
    have : r / (1 + w) ≤ 1 - u / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hm1 : m < 1 := by linarith
  have hfrac : (1 + m) / (1 - m) ≤ (2 / (1 - r)) ^ 2 :=
    by
    rw [div_le_iff₀ (by linarith), div_pow, ← hu2]
    have hu4 : u ^ 4 ≤ u :=
      by
      have : u ^ 4 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
      simpa using this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hm' : 1 + m ≤ 2 := by linarith
    nlinarith [mul_le_mul hm' h1m (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
  have hpos : 0 < (1 + m) / (1 - m) := div_pos (by linarith) (by linarith)
  calc
    Real.log ((1 + m) / (1 - m)) ≤ Real.log ((2 / (1 - r)) ^ 2) :=
      Real.log_le_log hpos hfrac
    _ = 2 * Real.log (2 / (1 - r)) := by rw [Real.log_pow]; norm_num

/-- **Lemma 12.2, the final deduction.** `C_ρ` is the constant of (12.3), `C_A` that of `a ≥ C_A
A₀`, `C_E` that
of Lemma 7.3 (scale `A₀ ≤ B^{C_E}`); all are absolute. Then there is `C₂₀` such that, for `B_δ ≥ B
≥ 2`, `μ = rζ`
and `a` as in (12.2), no point `z_j` lies in `π_α(𝔻_a)`. The geometric inputs, for one `z_j`, are:
* `hmod` (Lemma 5.1(a), NEW): its internal modulus `m` in its basin is at most `r/(1 + √(1-r²))`;
* `hD` (disk metric, ACCEPTED): the `D_i`-length `ℓD` of its internal radius up to modulus `1/2`
  is at most
  `log((1+m)/(1-m))`;
* `hcross` (embedded disk, NEW: Lemma 7.3(c) and the margin): if it lay in `π(𝔻_a)`, the part `γ`
  of this radius
  up to its first exit from `π(𝔻_{a/2})`, which exists since `π(𝔻_{a/2})` has no point of internal
  modulus
  `≤ 1/2`, has `X`-length `ℓX ≥ log 2`;
* `h123` ((12.3) integrated along `γ`, NEW): if `a ≥ C_A A₀` then `ℓX ≤ C_ρ a^{-1/2} ℓD`.
`inside` stands for `z_j ∈ π_α(𝔻_a)`. -/
theorem lemma_12_2 {Cρ CA : ℝ} (hCρ : 0 ≤ Cρ) (hCA : 0 ≤ CA) (CE : ℕ) :
    ∃ C₂₀ : ℕ, CE ≤ C₂₀ ∧ ∀ B Bδ : ℝ, 2 ≤ B → B ≤ Bδ →
    ∀ A₀ : ℝ, A₀ ≤ B ^ CE → ∀ r a k : ℝ, 0 ≤ r → r < 1 → Bδ ^ C₂₀ ≤ k →
    Bδ ^ C₂₀ * (1 + Real.log (2 / (1 - r))) ^ 2 ≤ a → a < k →
    ∀ (m ℓX ℓD : ℝ) (inside : Prop),
    (hmod : 0 ≤ m ∧ m ≤ r / (1 + Real.sqrt (1 - r ^ 2))) →
    (hD : 0 ≤ ℓD ∧ ℓD ≤ Real.log ((1 + m) / (1 - m))) →
    (hcross : inside → Real.log 2 ≤ ℓX) →
    (h123 : CA * A₀ ≤ a → ℓX ≤ Cρ / Real.sqrt a * ℓD) → ¬ inside := by
  set M : ℕ := ⌈3 * Cρ⌉₊ + ⌈CA⌉₊ + CE + 1
  refine ⟨2 * M, by omega, fun B Bδ hB hBδ A₀ hA₀ r a k hr0 hr1 hk ha hak m ℓX ℓD inside hmod hD
      hcross
    h123 hin => ?_⟩
  have hBδ2 : 2 ≤ Bδ := hB.trans hBδ
  set Λ := Real.log (2 / (1 - r))
  have hΛ : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hBM : (2 : ℝ) ^ M ≤ Bδ ^ M := pow_le_pow_left₀ (by norm_num) hBδ2 M
  have hM : (M : ℝ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
  have hBM0 : 0 < Bδ ^ M := by positivity
  have hsq : Bδ ^ (2 * M) = (Bδ ^ M) ^ 2 := by rw [pow_mul']
  have ha0 : (Bδ ^ M * (1 + Λ)) ^ 2 ≤ a := by rw [mul_pow, ← hsq]; exact ha
  have hsa : Bδ ^ M * (1 + Λ) ≤ Real.sqrt a := Real.le_sqrt_of_sq_le ha0
  have hsa0 : 0 < Real.sqrt a := lt_of_lt_of_le (by positivity) hsa
  -- `a ≥ C_A A₀`
  have hCAa : CA * A₀ ≤ a := by
    have h1 : CA * A₀ ≤ CA * B ^ CE := mul_le_mul_of_nonneg_left hA₀ hCA
    have e1 : CA ≤ (2 : ℝ) ^ ⌈CA⌉₊ :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self).le)
    have e2 : (2 : ℝ) ^ ⌈CA⌉₊ ≤ Bδ ^ ⌈CA⌉₊ := pow_le_pow_left₀ (by norm_num) hBδ2 _
    have e3 : B ^ CE ≤ Bδ ^ CE := pow_le_pow_left₀ (by linarith) hBδ _
    have e4 : Bδ ^ ⌈CA⌉₊ * Bδ ^ CE ≤ Bδ ^ (2 * M) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : CA * B ^ CE ≤ Bδ ^ (2 * M) :=
      (mul_le_mul (e1.trans e2) e3 (by positivity) (by positivity)).trans e4
    have h3 : Bδ ^ (2 * M) ≤ a := by
      refine le_trans ?_ ha
      have : 1 ≤ (1 + Λ) ^ 2 := one_le_pow₀ (by linarith)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < Bδ) (2 * M)]
    linarith
  have hX := (hcross hin).trans (h123 hCAa)
  have hDΛ : ℓD ≤ 2 * Λ := hD.2.trans (log_modulus_le hr0 hr1 hmod.1 hmod.2)
  -- `ℓX ≤ C_ρ ℓD / √a ≤ 2 C_ρ / B_δ^M < log 2`
  have h4 : Cρ / Real.sqrt a * ℓD ≤ 2 * Cρ / Bδ ^ M := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hsa0 hBM0]
    have : Cρ * ℓD * Bδ ^ M ≤ Cρ * (2 * Λ) * Bδ ^ M := by gcongr
    have : Cρ * (2 * Λ) * Bδ ^ M ≤ 2 * Cρ * (Bδ ^ M * (1 + Λ)) := by nlinarith
    have : 2 * Cρ * (Bδ ^ M * (1 + Λ)) ≤ 2 * Cρ * Real.sqrt a := by gcongr
    linarith
  have h9 : 2 * Cρ / Bδ ^ M < Real.log 2 := by
    rw [div_lt_iff₀ hBM0]
    have hl : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have : 3 * Cρ ≤ (M : ℝ) := by
      have := Nat.le_ceil (3 * Cρ)
      have : (⌈3 * Cρ⌉₊ : ℝ) ≤ M := by exact_mod_cast (by omega : ⌈3 * Cρ⌉₊ ≤ M)
      linarith
    nlinarith
  linarith

/-! ## Section 12.2: the parameter path -/

/--
The number of steps along the radius: from `|μ₀| = ρ₃`, each step multiplies `1 - |μ|` by `1 -
ρ₃/8`, so
after `m ≤ 1 + (8/ρ₃) log(16/εₛ)` steps `1 - |μ| ≤ εₛ/16`, the deficit of `μ⋆` (Section 12.2: `O(1
+ log N)`
steps, since `log(16/εₛ) = 2 log N + log(256/ε_F)`). -/
theorem radial_steps {ρ₃ εₛ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1) (hεₛ : 0 < εₛ) :
    ∃ m : ℕ,
      (1 - ρ₃ / 8) ^ m * (1 - ρ₃) ≤ εₛ / 16 ∧
        (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) :=
  by
  set m := ⌈8 / ρ₃ * max 0 (Real.log (16 / εₛ))⌉₊
  have hm : (m : ℝ) < 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨m, ?_, by linarith⟩
  have h1 : (1 - ρ₃ / 8) ^ m ≤ Real.exp (-(ρ₃ / 8) * m) :=
    by
    have h0 : 1 - ρ₃ / 8 ≤ Real.exp (-(ρ₃ / 8)) := by
      linarith [Real.add_one_le_exp (-(ρ₃ / 8))]
    calc
      (1 - ρ₃ / 8) ^ m ≤ Real.exp (-(ρ₃ / 8)) ^ m := pow_le_pow_left₀ (by linarith) h0 m
      _ = Real.exp (-(ρ₃ / 8) * m) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : Real.log (16 / εₛ) ≤ ρ₃ / 8 * m :=
    by
    have := Nat.le_ceil (8 / ρ₃ * max 0 (Real.log (16 / εₛ)))
    have h3 : Real.log (16 / εₛ) ≤ max 0 (Real.log (16 / εₛ)) := le_max_right _ _
    have h4 : ρ₃ / 8 * (8 / ρ₃ * max 0 (Real.log (16 / εₛ))) = max 0 (Real.log (16 / εₛ)) :=
      by field_simp
    nlinarith
  have h5 : Real.exp (-(ρ₃ / 8) * m) ≤ εₛ / 16 :=
    by
    have : -(ρ₃ / 8) * m ≤ Real.log (εₛ / 16) := by
      rw [show εₛ / 16 = (16 / εₛ)⁻¹ by field_simp, Real.log_inv]; linarith
    calc
      Real.exp (-(ρ₃ / 8) * m) ≤ Real.exp (Real.log (εₛ / 16)) := Real.exp_le_exp.2 this
      _ = εₛ / 16 := Real.exp_log (by positivity)
  have h6 : 0 ≤ (1 - ρ₃ / 8) ^ m := pow_nonneg (by linarith) m
  calc
    (1 - ρ₃ / 8) ^ m * (1 - ρ₃) ≤ (1 - ρ₃ / 8) ^ m * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) h6
    _ ≤ εₛ / 16 := by rw [mul_one]; exact h1.trans h5

/--
The last step `φ⋆(s) = μ⋆ + εₛs/2`, `μ⋆ = (1 - εₛ/16)ζ`: `|μ⋆ - ζ| = εₛ/16`, its whole disk lies
in `D(ζ, εₛ)`,
and its quarter disk `D(μ⋆, εₛ/8)` contains `D(ζ, εₛ/16)`. -/
theorem last_step {ζ : ℂ} (hζ : ‖ζ‖ = 1) {εₛ : ℝ} (hεₛ : 0 < εₛ) :
    ‖((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ‖ = εₛ / 16 ∧
      ball (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) (εₛ / 2) ⊆ ball ζ εₛ ∧
        ball ζ (εₛ / 16) ⊆ ball (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) (εₛ / 8) :=
  by
  have h : ‖((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ‖ = εₛ / 16 :=
    by
    have : ((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ = ((-(εₛ / 16) : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [this, norm_mul, hζ, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity), mul_one]
  refine ⟨h, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · rw [mem_ball, dist_eq_norm] at hμ ⊢
    have := norm_sub_le (μ - ((1 - εₛ / 16 : ℝ) : ℂ) * ζ) (ζ - ((1 - εₛ / 16 : ℝ) : ℂ) * ζ)
    rw [sub_sub_sub_cancel_right, norm_sub_rev ζ, h] at this; linarith
  · rw [mem_ball, dist_eq_norm] at hμ ⊢
    have := norm_sub_le (μ - ζ) (((1 - εₛ / 16 : ℝ) : ℂ) * ζ - ζ)
    rw [sub_sub_sub_cancel_right, h] at this; linarith

/-! ## The constants fixed after Lemma 12.4, and Proposition 12.1 -/

lemma log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at this; linarith

/-- **The choices after Lemma 12.4.** `C₂₂ = 2C₂₁ + 10`, `N = ⌈B_δ^{C₂₂}⌉`, `T = B_δ + 1 + log N`.
For `B_δ`
large (which holds for large `p`, as `B_δ ≥ B = e^{√L}`): `T ≤ 2B_δ`, `T^{C₂₁} ≤ N` (hypothesis of
Lemma 12.4),
`N ≥ l + 10` with `l = ⌈4L²⌉`, `N ≥ 1/(c₈δ)`, `εₛ/16 ≥ B_δ^{-3C₂₂}` with `εₛ = ε_F/(16N²)`, and
the dilatation
`3^{C(1 + log N)} ≤ B_δ^{2C(C₂₂ + 2)}`. -/
theorem constants_12 (C₂₁ : ℕ) {c₈ εF Cs : ℝ} (hc₈ : 0 < c₈) (hεF : 0 < εF) (hCs : 0 ≤ Cs) :
    ∃ B₀ : ℝ, 3 ≤ B₀ ∧ ∀ Bδ δ L : ℝ, B₀ ≤ Bδ → 0 < δ → 1 / δ ≤ Bδ → 0 ≤ L →
      Real.exp (Real.sqrt L) ≤ Bδ → ∀ N : ℕ, N = ⌈Bδ ^ (2 * C₂₁ + 10)⌉₊ →
      Bδ + 1 + Real.log N ≤ 2 * Bδ ∧ (Bδ + 1 + Real.log N) ^ C₂₁ ≤ N ∧
      ⌈4 * L ^ 2⌉₊ + 10 ≤ N ∧ 1 / (c₈ * δ) ≤ N ∧
      (Bδ ^ (3 * (2 * C₂₁ + 10)))⁻¹ ≤ εF / (16 * (N : ℝ) ^ 2) / 16 ∧
      (3 : ℝ) ^ (Cs * (1 + Real.log N)) ≤ Bδ ^ (2 * Cs * ((2 * C₂₁ + 10 : ℕ) + 2 : ℝ)) := by
  set C₂₂ : ℕ := 2 * C₂₁ + 10
  refine ⟨max (max ((2 * C₂₂ + 2) ^ 2) 15) (max (1 / c₈) (1024 / εF)), le_trans (by norm_num)
    ((le_max_right _ _).trans (le_max_left _ _)), fun Bδ δ L hB hδ hδB hL hBL N hN => ?_⟩
  have hB1 : (2 * C₂₂ + 2 : ℝ) ^ 2 ≤ Bδ := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
  have hB15 : 15 ≤ Bδ := (le_max_right _ _).trans ((le_max_left _ _).trans hB)
  have hBc : 1 / c₈ ≤ Bδ := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hBε : 1024 / εF ≤ Bδ := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hB0 : 0 < Bδ := by linarith
  set X := Bδ ^ C₂₂ with hX
  have hX1 : Bδ ≤ X := by
    calc Bδ = Bδ ^ 1 := (pow_one _).symm
      _ ≤ X := pow_le_pow_right₀ (by linarith) (by omega)
  have hNX : X ≤ N := by rw [hN]; exact Nat.le_ceil _
  have hNX2 : (N : ℝ) ≤ 2 * X := by
    rw [hN]; have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ X); linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : Real.log N ≤ Real.log 2 + C₂₂ * Real.log Bδ := by
    calc Real.log N ≤ Real.log (2 * X) := Real.log_le_log hN0 hNX2
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity : (0 : ℝ) < X).ne', hX, Real.log_pow]
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlogB : 1 ≤ Real.log Bδ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9])
  -- `T ≤ 2 B_δ`
  have hT : Bδ + 1 + Real.log N ≤ 2 * Bδ := by
    set u := Real.sqrt Bδ
    have hu : u ^ 2 = Bδ := Real.sq_sqrt hB0.le
    have hu2 : 2 * C₂₂ + 2 ≤ u := Real.le_sqrt_of_sq_le hB1
    have h1 := log_le_two_sqrt hB0.le
    have hC0 : (0 : ℝ) ≤ C₂₂ := by positivity
    have : 1 + Real.log 2 + C₂₂ * (2 * u) ≤ Bδ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hC0]
  have hT0 : 0 ≤ Bδ + 1 + Real.log N := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by linarith); linarith
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
  · -- `T^{C₂₁} ≤ (2B_δ)^{C₂₁} ≤ B_δ^{2C₂₁} ≤ N`
    calc (Bδ + 1 + Real.log N) ^ C₂₁ ≤ (2 * Bδ) ^ C₂₁ := pow_le_pow_left₀ hT0 hT _
      _ = 2 ^ C₂₁ * Bδ ^ C₂₁ := mul_pow _ _ _
      _ ≤ Bδ ^ C₂₁ * Bδ ^ C₂₁ := by
          gcongr; linarith
      _ = Bδ ^ (2 * C₂₁) := by rw [← pow_add]; ring_nf
      _ ≤ X := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ N := hNX
  · -- `⌈4L²⌉ + 10 < 4L² + 11 ≤ e^{10√L} ≤ B_δ^{C₂₂} ≤ N`
    have h1 : Real.exp (10 * Real.sqrt L) ≤ X := by
      calc Real.exp (10 * Real.sqrt L) = Real.exp (Real.sqrt L) ^ 10 := by
            rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Bδ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hBL 10
        _ ≤ X := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : (10 * Real.sqrt L) ^ 4 / (Nat.factorial 4) ≤ Real.exp (10 * Real.sqrt L) :=
      Real.pow_div_factorial_le_exp (x := 10 * Real.sqrt L) (n := 4) (by positivity)
    have h3 : (10 * Real.sqrt L) ^ 4 = 10000 * L ^ 2 := by
      rw [mul_pow, show Real.sqrt L ^ 4 = (Real.sqrt L ^ 2) ^ 2 by ring, Real.sq_sqrt hL]; norm_num
    rw [h3] at h2
    have h4 : 4 * L ^ 2 + 11 ≤ X := by
      norm_num [Nat.factorial] at h2
      rcases le_or_gt 1 (L ^ 2) with h | h
      · nlinarith
      · linarith
    have h5 : (⌈4 * L ^ 2⌉₊ : ℝ) < 4 * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have : ((⌈4 * L ^ 2⌉₊ + 10 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  · -- `1/(c₈δ) ≤ B_δ/c₈ ≤ B_δ² ≤ N`
    have h1 : 1 / (c₈ * δ) = (1 / δ) * (1 / c₈) := by field_simp
    rw [h1]
    calc 1 / δ * (1 / c₈) ≤ Bδ * Bδ := mul_le_mul hδB hBc (by positivity) hB0.le
      _ = Bδ ^ 2 := (sq Bδ).symm
      _ ≤ X := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ N := hNX
  · -- `256 N² ≤ 1024 X² ≤ ε_F X³`
    have hX3 : Bδ ^ (3 * C₂₂) = X ^ 3 := by rw [hX, ← pow_mul]; ring_nf
    rw [hX3, div_div, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀
      (by positivity), one_mul]
    have h1 : 1024 ≤ εF * X := by
      rw [div_le_iff₀ hεF] at hBε; nlinarith
    have hX0 : 0 ≤ X := by positivity
    nlinarith [mul_le_mul hNX2 hNX2 hN0.le (by positivity), mul_le_mul_of_nonneg_left h1
      (sq_nonneg X)]
  · -- `3^{C(1 + log N)} ≤ B_δ^{2C(C₂₂+2)}`
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hB0]
    refine Real.exp_le_exp.2 ?_
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1 : 1 + Real.log N ≤ ((C₂₂ : ℝ) + 2) * Real.log Bδ := by nlinarith
    have h2 : 0 ≤ 1 + Real.log N := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ N by linarith); linarith
    have hcast : ((2 * C₂₁ + 10 : ℕ) : ℝ) = C₂₂ := rfl
    rw [hcast]
    calc Real.log 3 * (Cs * (1 + Real.log N)) ≤ 2 * (Cs * (((C₂₂ : ℝ) + 2) * Real.log Bδ)) := by
          gcongr
      _ = Real.log Bδ * (2 * Cs * ((C₂₂ : ℝ) + 2)) := by ring

lemma tendsto_Bp : Tendsto Bp atTop atTop := by
  unfold Bp Lp
  exact Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop' (by norm_num))))

/-- **Proposition 12.1, the final count.** `C₂₁` is the constant of Lemma 12.4, `C` that of the
number of
quasiconformal maps (`O(1 + log N)` quarter steps, each of dilatation `≤ 3`, see `radial_steps`),
`C₁₁` the
exponent of Proposition 11.6, `c₈`, `ε_F` from Sections 7.1 and 4. The geometric content enters as
the single
hypothesis `htrans`, for the component `H` and the point `ζ`: for every integer `N` that satisfies
the hypotheses
of Lemma 12.4 (`T^{C₂₁} ≤ N`) and of Section 12.2 (`N ≥ l + 10`, `N ≥ 1/(c₈δ)`), every `μ ∈ D(ζ,
εₛ/16)` with
`ψ_H(μ) ∈ N_H` not the root (`good μ`) has `L(ψ_H(μ)) ≤ 3^{C(1+log N)} B^{C₁₁}`. This is Sections
12.2-12.4:
Lemma 12.4 and Section 12.3 (NEW) give the marked motion `h` of dilatation `≤ 3^{C(1+log N)}`,
Proposition 11.6
(NEW) the loop of length `≤ B^{C₁₁}`, the containment of Section 12.4 (NEW) and Lemma 3.3 (NEW)
the transport.
Conclusion: (12.1), with `C⋆` absolute. -/
theorem prop_12_1 (C₂₁ : ℕ) {c₈ εF Cs C₁₁ : ℝ} (hc₈ : 0 < c₈) (hεF : 0 < εF) (hCs : 0 ≤ Cs)
    (hC₁₁ : 0 ≤ C₁₁) : ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∃ p₀ : ℝ, 1 ≤ p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∀ δ : ℝ,
        0 < δ →
      ∀ (ζ : ℂ) (good : ℂ → Prop) (ℒ : ℂ → ℝ),
      (htrans : ∀ N : ℕ, (Bd p δ + 1 + Real.log N) ^ C₂₁ ≤ N → ⌈4 * Lp p ^ 2⌉₊ + 10 ≤ N →
        1 / (c₈ * δ) ≤ N → ∀ μ, ‖μ - ζ‖ < εF / (16 * (N : ℝ) ^ 2) / 16 → good μ →
        ℒ μ ≤ (3 : ℝ) ^ (Cs * (1 + Real.log N)) * Bp p ^ C₁₁) →
      ∀ μ, ‖μ - ζ‖ < (Bd p δ ^ Cstar)⁻¹ → good μ → ℒ μ ≤ Bd p δ ^ Cstar := by
  obtain ⟨B₀, hB₀, hc⟩ := constants_12 C₂₁ hc₈ hεF hCs
  set C₂₂ : ℕ := 2 * C₂₁ + 10
  set D : ℝ := 2 * Cs * ((C₂₂ : ℝ) + 2)
  refine ⟨max (max (3 * C₂₂) (D + C₁₁)) 1, le_max_right _ _, ?_⟩
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (tendsto_Bp.eventually_ge_atTop B₀)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp δ hδ ζ good ℒ htrans μ hμ hgood => ?_⟩
  have hp1 : 1 ≤ p := (le_max_right _ _).trans hp
  have hBp : B₀ ≤ Bp p := hp₁ p ((le_max_left _ _).trans hp)
  have hBd : Bp p ≤ Bd p δ := by unfold Bd; linarith [one_div_pos.2 hδ]
  have hBd1 : 1 ≤ Bd p δ := by linarith
  have hL : 0 ≤ Lp p := Real.log_nonneg (by linarith)
  have hδB : 1 / δ ≤ Bd p δ := by unfold Bd; linarith [one_le_Bp p]
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := hc (Bd p δ) δ (Lp p) (hBp.trans hBd) hδ hδB hL hBd _ rfl
  set N := ⌈Bd p δ ^ C₂₂⌉₊
  set Cstar := max (max (3 * (C₂₂ : ℝ)) (D + C₁₁)) 1
  have hD0 : 0 ≤ D := by positivity
  -- `|μ - ζ| < B_δ^{-C⋆} ≤ B_δ^{-3C₂₂} ≤ εₛ/16`
  have hμ' : ‖μ - ζ‖ < εF / (16 * (N : ℝ) ^ 2) / 16 := by
    refine hμ.trans_le (le_trans ?_ h4)
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hBd1 ?_
    push_cast; exact (le_max_left _ _).trans (le_max_left _ _)
  have hℒ := htrans N h1 h2 h3 μ hμ' hgood
  -- `3^{C(1+log N)} B^{C₁₁} ≤ B_δ^{D} B_δ^{C₁₁} ≤ B_δ^{C⋆}`, using `B^{C₁₁} ≤ B_δ^{C₁₁}`
  have hB11 : Bp p ^ C₁₁ ≤ Bd p δ ^ C₁₁ :=
    Real.rpow_le_rpow (by linarith [one_le_Bp p]) hBd hC₁₁
  calc ℒ μ ≤ (3 : ℝ) ^ (Cs * (1 + Real.log N)) * Bp p ^ C₁₁ := hℒ
    _ ≤ Bd p δ ^ D * Bd p δ ^ C₁₁ := mul_le_mul h5 hB11
        (Real.rpow_nonneg (by linarith [one_le_Bp p]) _) (Real.rpow_nonneg (by linarith) _)
    _ = Bd p δ ^ (D + C₁₁) := (Real.rpow_add (by linarith) _ _).symm
    _ ≤ Bd p δ ^ Cstar := Real.rpow_le_rpow_of_exponent_le hBd1
        ((le_max_right _ _).trans (le_max_left _ _))

/-! ## Lemma 12.4: capture steps and the number of turns -/

/-- Iterating a contraction `|I(u)| ≤ q|u|` of the disk of radius `R`. -/
lemma norm_iterate_le {g : ℂ → ℂ} {q R : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hI : ∀ u, ‖u‖ < R → ‖g u‖ ≤ q * ‖u‖) (m : ℕ) :
    ∀ u, ‖u‖ < R → ‖g^[m] u‖ ≤ q ^ m * ‖u‖ := by
  induction m with
  | zero => intro u _; simp
  | succ m ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    have h1 := ih u hu
    have h2 : ‖g^[m] u‖ < R := lt_of_le_of_lt (h1.trans (by
      calc q ^ m * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact pow_le_one₀ hq hq1
        _ = ‖u‖ := one_mul _)) hu
    calc ‖g (g^[m] u)‖ ≤ q * ‖g^[m] u‖ := hI _ h2
      _ ≤ q * (q ^ m * ‖u‖) := by gcongr
      _ = q ^ (m + 1) * ‖u‖ := by ring

/-- `e^{-2x} ≤ 1 - x` on `[0, 1/2]`. -/
lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [Real.exp_pos (2 * x)]

/-- **The capture step of Lemma 12.4, large `k`**: "multiplication by `1 - c₈δ²/(2k)` that many
times takes
`𝔻_a` into `𝔻_{a'}`", `𝔻_a = D(0, 1 - a/k)`, for `m ≥ 4a'/(c₈δ²)` (that is, `⌈Cδ^{-2}a'⌉` turns with
`C = 4/c₈`) and `a' ≤ k/2`. `g` is the inverse lift `I`, contracting by (7.3) (Lemma 7.3(a), NEW).
-/
theorem capture_turns {c₈ δ k a a' : ℝ} (hc₈ : 0 < c₈) (hδ : 0 < δ) (hy : c₈ * δ ^ 2 / (2 * k) ≤ 1)
    (hk : 0 < k) (ha : 0 ≤ a) (ha' : 0 ≤ a') (ha'k : a' ≤ k / 2) {g : ℂ → ℂ}
    (hI : ∀ u, ‖u‖ < 1 - a / k → ‖g u‖ ≤ (1 - c₈ * δ ^ 2 / (2 * k)) * ‖u‖) {m : ℕ}
    (hm : 4 * a' / (c₈ * δ ^ 2) ≤ m) : ∀ u, ‖u‖ < 1 - a / k → ‖g^[m] u‖ < 1 - a' / k := by
  set y := c₈ * δ ^ 2 / (2 * k)
  have hy0 : 0 < y := by positivity
  intro u hu
  have h2 := norm_iterate_le (g := g) (q := 1 - y) (R := 1 - a / k) (by linarith) (by linarith)
      hI m u hu
  -- `(1 - y)^m ≤ e^{-ym} ≤ e^{-2a'/k} ≤ 1 - a'/k`
  have h3 : (1 - y) ^ m ≤ Real.exp (-(y * m)) := by
    have h0 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    calc (1 - y) ^ m ≤ Real.exp (-y) ^ m := pow_le_pow_left₀ (by linarith) h0 m
      _ = Real.exp (-(y * m)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h4 : 2 * (a' / k) ≤ y * m := by
    have : y * (4 * a' / (c₈ * δ ^ 2)) = 2 * (a' / k) := by simp only [y]; field_simp; ring
    rw [← this]; exact mul_le_mul_of_nonneg_left hm hy0.le
  have h5 : Real.exp (-(y * m)) ≤ 1 - a' / k := by
    refine (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_two_mul_le (by positivity) ?_)
    rw [div_le_iff₀ hk]; linarith
  have h6 : ‖u‖ < 1 := by have : 0 ≤ a / k := by positivity
                          linarith
  have hpow0 : 0 ≤ (1 - y) ^ m := pow_nonneg (by linarith) m
  have hk2 : a' / k ≤ 1 / 2 := by rw [div_le_iff₀ hk]; linarith
  rcases hpow0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul] at h2; linarith
  · calc ‖g^[m] u‖ ≤ (1 - y) ^ m * ‖u‖ := h2
      _ < (1 - y) ^ m * 1 := mul_lt_mul_of_pos_left h6 h0
      _ = (1 - y) ^ m := mul_one _
      _ ≤ 1 - a' / k := h3.trans h5

/--
**The round disks of Lemma 12.4, small `k`.** If the branch `g` of `F^{-1}` that fixes `α`
satisfies Koebe's
growth bound on `D(α, s)` (`hkoebe`, ACCEPTED: `g` is univalent there, since `s = min |zᵢ - α|`) and
`|g'(α)| ≤ 1 - 2y` (`hg'`: (7.1) with `y = c₈δ²/(2k)`, NEW, Section 7.1), then `g` decreases
distances to `α`
by the factor `1 - y` on `D(α, xs)` with `x = y/4 = c₈δ²/(8k)`. -/
theorem round_disk_contraction {g : ℂ → ℂ} {α : ℂ} {s y : ℝ} (hs : 0 < s) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) (hg' : ‖deriv g α‖ ≤ 1 - 2 * y)
    (hkoebe :
      ∀ z, ‖z - α‖ < s → ‖g z - α‖ ≤ ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / s) ^ 2) :
    ∀ z, ‖z - α‖ ≤ y / 4 * s → ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ :=
  by
  intro z hz
  set ρ := ‖z - α‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρs : ρ / s ≤ y / 4 := by rw [div_le_iff₀ hs]; linarith
  have hρs' : ρ < s := by
    have : ρ / s < 1 := by linarith
    rwa [div_lt_one hs] at this
  have h1 : (1 - y / 4) ^ 2 ≤ (1 - ρ / s) ^ 2 :=
    by
    have : 0 ≤ 1 - y / 4 := by linarith
    exact pow_le_pow_left₀ this (by linarith) 2
  have h2 : 0 < (1 - y / 4) ^ 2 :=
    by
    have : 0 < 1 - y / 4 := by linarith
    positivity
  calc
    ‖g z - α‖ ≤ ‖deriv g α‖ * ρ / (1 - ρ / s) ^ 2 := hkoebe z hρs'
    _ ≤ (1 - 2 * y) * ρ / (1 - y / 4) ^ 2 :=
      by
      gcongr
      · nlinarith [norm_nonneg (deriv g α)]
    _ ≤ (1 - y) * ρ := by
      rw [div_le_iff₀ h2]
      have : (1 - 2 * y) ≤ (1 - y) * (1 - y / 4) ^ 2 :=
        by
        have h3 : 0 ≤ y * (8 + 9 * y - y ^ 2) := mul_nonneg hy0 (by nlinarith)
        nlinarith
      nlinarith

/-- Decreasing the radius by `e^{-β}` takes `m ≥ β/y` turns of the factor `1 - y`. -/
lemma pow_le_exp_neg {y β : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {m : ℕ} (hm : β / y ≤ m) :
    (1 - y) ^ m ≤ Real.exp (-β) := by
  have h0 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  calc (1 - y) ^ m ≤ Real.exp (-y) ^ m := pow_le_pow_left₀ (by linarith) h0 m
    _ = Real.exp (-(y * m)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-β) := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hm hy0.le
        rw [mul_div_cancel₀ _ hy0.ne'] at this; linarith)

private theorem capture_log_le {c₈ c₁₀ T δ k x x' : ℝ} {E₀ F : ℕ}
    (hc₈ : 0 < c₈) (hc₁₀ : 0 < c₁₀) (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 1 / δ ≤ T) (hk : 0 < k) (hkP : k ≤ T ^ E₀)
    (hx : x = c₈ * δ ^ 2 / (8 * k)) (hx' : x' = c₁₀ * x ^ 3)
    (hK : 1024 / (c₁₀ * c₈ ^ 3) ≤ T) (hF : F = 3 * E₀ + 7) :
    Real.log (2 / x') ≤ T ^ F := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx'0 : 0 < x' := by rw [hx']; positivity
  have inverseRadius : 1 / x ≤ 8 * T ^ E₀ * T ^ 2 / c₈ := by
    rw [hx, one_div_div, div_le_div_iff₀ (by positivity) hc₈]
    have hδmul : 1 ≤ δ * T := by rwa [div_le_iff₀ hδ, mul_comm] at hδT
    have hδsq : 1 ≤ δ ^ 2 * T ^ 2 := by
      rw [← mul_pow]
      exact one_le_pow₀ hδmul
    have hmul := mul_le_mul hkP hδsq (by norm_num) (pow_nonneg hT.le E₀)
    linear_combination (8 * c₈) * hmul
  calc
    Real.log (2 / x') ≤ 2 / x' := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2 / x' by positivity)]
    _ = 2 / c₁₀ * (1 / x) ^ 3 := by rw [hx']; field_simp
    _ ≤ 2 / c₁₀ * (8 * T ^ E₀ * T ^ 2 / c₈) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) inverseRadius 3)
        (by positivity)
    _ = (1024 / (c₁₀ * c₈ ^ 3)) * T ^ (3 * E₀ + 6) := by
      field_simp
      ring
    _ ≤ T * T ^ (3 * E₀ + 6) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = T ^ F := by rw [hF]; ring

private theorem turn_count_part1 (_CE _C₂₀ : ℕ) (C₁₇ Cc : ℝ) {Cn Ck Cm c₈ c₁₀ : ℝ} (_hCn : 0 ≤ Cn)
    (hCk : 0 ≤ Ck) (hCm : 0 ≤ Cm) (_hc₈ : 0 < c₈) (_hc₈1 : c₈ ≤ 1) (_hc₁₀ : 0 < c₁₀)
    (_hc₁₀1 : c₁₀ ≤ 1) (_e₁ _e₂ _e₃ _E E₀ F : ℕ) (_hF : F = 3 * E₀ + 7) :
    let K : ℝ := 5 + 2 * C₁₇ + 2 * Cn + 2 * Cn * Cc + Cc
    let K₂ : ℝ := 1024 / (c₁₀ * c₈ ^ 3)
    let K₃ : ℝ := 4 + 3 * Ck + 2 * Cn + 2 * Cn * Ck + 3 * Ck * Cm
    ∀ (T : ℝ),
    ∀ (Bδ : ℝ),
    ∀ (δ : ℝ),
    ∀ (L : ℝ),
    ∀ (Λ : ℝ),
    ∀ (Λ₂ : ℝ),
    ∀ (S : ℝ),
    ∀ (k : ℝ),
    ∀ (_hT : max (max 16 K) (max K₂ K₃) ≤ T),
    ∀ (_hB1 : 1 ≤ Bδ),
    ∀ (_hBT : Bδ ≤ T),
    ∀ (_hδ : 0 < δ),
    ∀ (_hδ1 : δ ≤ 1),
    ∀ (_hδT : 1 / δ ≤ T),
    ∀ (_hL : 0 ≤ L),
    ∀ (_hLT : L ^ 2 ≤ T),
    ∀ (_hΛ₂ : 0 ≤ Λ₂),
    ∀ (_hΛ₂Λ : Λ₂ ≤ Λ),
    ∀ (_hΛ : Λ ≤ 3 * T),
    ∀ (_hS : S ≤ Cn * (1 + T)),
    ∀ (_hk : 1 ≤ k),
    ∀ (_hT16 : 16 ≤ T),
    ∀ (_hTK₂ : K₂ ≤ T),
    ∀ (_hTK₃ : K₃ ≤ T),
    ∀ (_hT1 : 1 ≤ T),
    ∀ (_hT0 : 0 < T),
    ∀ (_hmono : ∀ (a b : ℕ), a ≤ b → T ^ a ≤ T ^ b),
    ∀ (_hpos : ∀ (a : ℕ), 0 < T ^ a),
    ∀ (_hone : ∀ (a : ℕ), 1 ≤ T ^ a),
    ∀ (_self_le_power : ∀ (n : ℕ), 1 ≤ n → T ≤ T ^ n),
    ∀ (_hsqL : √L ≤ T),
    ∀ (_hδ2 : (1 / δ) ^ 2 ≤ T ^ 2),
    ∀ (_hSle : S ≤ 2 * Cn * T),
    ∀ (x : ℝ),
    ∀ (x' : ℝ),
    ∀ (_hx : x = c₈ * δ ^ 2 / (8 * k)),
    ∀ (_hx' : x' = c₁₀ * x ^ 3),
    ∀ (_hk0 : 0 < k),
    ∀ (_hx0 : 0 < x),
    ∀ (_hx1 : x ≤ 1 / 8),
    ∀ (_hx'0 : 0 < x'),
    ∀ (_hx'1 : x' ≤ 1),
    let ℓ : ℝ := log (2 / x')
    ∀ (_hℓ0 : 0 ≤ ℓ),
    let P : ℝ := T ^ E₀
    ∀ (_hkE : k < P),
    let R : ℝ := T ^ F
    let Q : ℝ := T ^ (E₀ + F + 3)
    ∀ (_hkP : k ≤ P),
    ∀ (_hℓR : ℓ ≤ R),
    ∀ (_hP0 : 0 ≤ P),
    let Q' : ℝ := T ^ (E₀ + F + 2)
    ∀ (_hQQ : T * Q' = Q),
    ∀ (_hQ'0 : 0 ≤ Q'),
    ∀ (_hQ1 : 1 ≤ Q),
    ∀ (_hQ'Q : Q' ≤ Q),
    ∀ (_hPRQ : P * T ^ 2 * R = Q'),
    ∀ (_hPR : P * R ≤ Q),
    ∀ (_hTQ : T ≤ Q),
    ∀ (_hPT3 : P * T ^ 2 * T ≤ Q),
    ∀ (_hkδ : k * (1 / δ) ^ 2 ≤ P * T ^ 2),
    ∀ (_i1 : Ck * √L ≤ Ck * Q),
    ∀ (_i2 : Ck * k * ℓ ≤ Ck * Q),
    ∀ (_i3 : Ck * k * (1 / δ) ^ 2 * ℓ ≤ Ck * Q'),
    ∀ (_i4 : S * (1 + Ck * k * (1 / δ) ^ 2 * ℓ) ≤ 2 * Cn * Q + 2 * Cn * Ck * Q),
    2 * L ^ 2 + Ck * √L + Ck * k * ℓ + S * (1 + Ck * k * (1 / δ) ^ 2 * ℓ) +
        (1 + Ck * k * (1 / δ) ^ 2 * (ℓ + Cm * Λ₂)) ≤
      T ^ (E₀ + F + 4) := by
  intro K K₂ K₃ T Bδ δ L Λ Λ₂ S k hT hB1 hBT hδ hδ1 hδT hL hLT hΛ₂ hΛ₂Λ hΛ hS hk hT16 hTK₂ hTK₃
    hT1 hT0 hmono hpos hone self_le_power hsqL hδ2 hSle x x' hx hx' hk0 hx0 hx1 hx'0 hx'1 ℓ hℓ0 P
      hkE R Q hkP hℓR hP0 Q' hQQ hQ'0 hQ1 hQ'Q hPRQ hPR hTQ hPT3 hkδ i1 i2 i3 i4
  have i5 : Ck * k * (1 / δ) ^ 2 * Λ₂ ≤ 3 * Ck * Q := by
    have h1 : k * (1 / δ) ^ 2 * Λ₂ ≤ P * T ^ 2 * (3 * T) :=
      mul_le_mul hkδ (hΛ₂Λ.trans hΛ) hΛ₂ (by positivity)
    have h3 : P * T ^ 2 * (3 * T) = 3 * (P * T ^ 2 * T) := by ring
    have h2 : P * T ^ 2 * (3 * T) ≤ 3 * Q := by linarith only [hPT3, h3]
    calc Ck * k * (1 / δ) ^ 2 * Λ₂ = Ck * (k * (1 / δ) ^ 2 * Λ₂) := by ring
      _ ≤ Ck * (3 * Q) := mul_le_mul_of_nonneg_left (h1.trans h2) hCk
      _ = 3 * Ck * Q := by ring
  have i6 : 1 + Ck * k * (1 / δ) ^ 2 * (ℓ + Cm * Λ₂) ≤ Q + Ck * Q + 3 * Ck * Cm * Q := by
    have e1 : Ck * k * (1 / δ) ^ 2 * (ℓ + Cm * Λ₂) =
        Ck * k * (1 / δ) ^ 2 * ℓ + Cm * (Ck * k * (1 / δ) ^ 2 * Λ₂) := by ring
    have e2 : Cm * (Ck * k * (1 / δ) ^ 2 * Λ₂) ≤ Cm * (3 * Ck * Q) := mul_le_mul_of_nonneg_left i5
        hCm
    have e3 : Ck * Q' ≤ Ck * Q := mul_le_mul_of_nonneg_left hQ'Q hCk
    have e4 : Cm * (3 * Ck * Q) = 3 * Ck * Cm * Q := by ring
    linarith only [e1, e2, e3, e4, i3, hQ1]
  have i7 : 2 * L ^ 2 ≤ 2 * Q := by linarith only [hLT, hTQ]
  have hfin : K₃ * Q ≤ T ^ (E₀ + F + 4) := by
    calc K₃ * Q ≤ T * Q := mul_le_mul_of_nonneg_right hTK₃ (by linarith)
      _ = T ^ (E₀ + F + 4) := by simp only [Q]; ring
  have hK : K₃ * Q = 2 * Q + Ck * Q + Ck * Q + (2 * Cn * Q + 2 * Cn * Ck * Q) +
      (Q + Ck * Q + 3 * Ck * Cm * Q) + Q := by simp only [K₃]; ring
  linarith only [hK, hfin, i1, i2, i4, i6, i7, hQ1]

/-- **The number of turns in Lemma 12.4.** The absolute inputs: `C_E`, `C₂₀` (Lemmas 7.3, 12.2;
natural numbers,
which loses nothing, since they may be enlarged), `C₁₇` (Proposition 11.3), `C_c` (the turns `⌈C_c
δ^{-2}a'⌉` of
`capture_turns`, `C_c = 4/c₈`), `C_n` (the number `S ≤ C_n(1 + log N)` of steps, `radial_steps`),
and for small `k`
the constants `C_k` (Proposition 11.3(c), (2.8)), `C_m` (marks at distance `εₛ^{C_m} s`), `c₈`,
`c₁₀`. The
paper's turn counts are `J_large` (first capture `2L² + C₁₇√L + C₁₇a'` at the center, each step `1
+ C_c δ^{-2}a'`,
the last `1 + C_c δ^{-2}a''`) and `J_small` (first capture `2L² + C_k√L + C_k k log(2/x')`, each
step
`1 + C_k kδ^{-2} log(2/x')`, the last `1 + C_k kδ^{-2}(log(2/x') + C_m log(2/εₛ))`), with `x =
c₈δ²/(8k)`,
`x' = c₁₀x³`, `Λ = log(32/εₛ)`, `Λ₂ = log(2/εₛ)`. Conclusion: there are `E₀`, `C₂₁` such that for
`T` large, if
`k ≥ T^{E₀}` then all the conditions on `k` used for large `k` hold and `J_large ≤ T^{C₂₁}`, and
if `k < T^{E₀}`
then `J_small ≤ T^{C₂₁}`. -/
theorem turn_count (CE C₂₀ : ℕ) {C₁₇ Cc Cn Ck Cm c₈ c₁₀ : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hCc : 0 ≤ Cc) (hCn
    : 0 ≤ Cn) (hCk : 0 ≤ Ck) (hCm : 0 ≤ Cm) (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hc₁₀ : 0 < c₁₀) (hc₁₀1
    : c₁₀ ≤ 1) : ∃ E₀ C₂₁ : ℕ, ∃ T₀ : ℝ, 16 ≤ T₀ ∧ ∀ T Bδ δ L Λ Λ₂ S k : ℝ, T₀ ≤ T → 1 ≤ Bδ → Bδ ≤
    T → 0 < δ → δ ≤ 1 → 1 / δ ≤ T → 0 ≤ L → L ^ 2 ≤ T → 0 ≤ Λ₂ → Λ₂ ≤ Λ → Λ ≤ 3 * T → 0 ≤ S → S ≤
    Cn * (1 + T) → 1 ≤ k → (T ^ E₀ ≤ k → ∀ a₁ a₁' aL aL' aL'' : ℝ, a₁ = Bδ ^ CE → a₁' = (Bδ * a₁)
    ^ CE → aL = max (Bδ ^ CE) (Bδ ^ C₂₀ * (1 + Λ) ^ 2) → aL' = (Bδ * aL) ^ CE → aL'' = (Bδ * aL')
    ^ CE → Bδ ^ CE ≤ k ∧ Bδ ^ C₂₀ ≤ k ∧ 2 * a₁' < k ∧ 2 * aL'' < k ∧ aL < k ∧ (2 * L ^ 2 + C₁₇ *
    Real.sqrt L + C₁₇ * a₁' + 1) + S * (1 + Cc * (1 / δ) ^ 2 * a₁') + (1 + Cc * (1 / δ) ^ 2 *
    aL'') ≤ T ^ C₂₁) ∧ (k < T ^ E₀ → ∀ x x' : ℝ, x = c₈ * δ ^ 2 / (8 * k) → x' = c₁₀ * x ^ 3 → (2
    * L ^ 2 + Ck * Real.sqrt L + Ck * k * Real.log (2 / x')) + S * (1 + Ck * k * (1 / δ) ^ 2 *
    Real.log (2 / x')) + (1 + Ck * k * (1 / δ) ^ 2 * (Real.log (2 / x') + Cm * Λ₂)) ≤ T ^ C₂₁) :=
    by
  obtain ⟨e₁, he₁⟩ : ∃ n : ℕ, n = CE + C₂₀ + 3 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ n : ℕ, n = (e₁ + 1) * CE := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ n : ℕ, n = (e₂ + 1) * CE := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = e₁ + e₂ + e₃ := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ n : ℕ, n = E + 1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ n : ℕ, n = 3 * E₀ + 7 := ⟨_, rfl⟩
  set K : ℝ := 5 + 2 * C₁₇ + 2 * Cn + 2 * Cn * Cc + Cc
  set K₂ : ℝ := 1024 / (c₁₀ * c₈ ^ 3)
  set K₃ : ℝ := 4 + 3 * Ck + 2 * Cn + 2 * Cn * Ck + 3 * Ck * Cm
  refine ⟨E₀, E₀ + F + 4, max (max 16 K) (max K₂ K₃), (le_max_left _ _).trans (le_max_left _ _),
    fun T Bδ δ L Λ Λ₂ S k hT hB1 hBT hδ hδ1 hδT hL hLT hΛ₂ hΛ₂Λ hΛ hS0 hS hk => ?_⟩
  have hT16 : 16 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTK : K ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTK₂ : K₂ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hTK₃ : K₃ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hT1 h
  have hpos : ∀ a : ℕ, 0 < T ^ a := fun a => pow_pos hT0 a
  have hone : ∀ a : ℕ, 1 ≤ T ^ a := fun a => one_le_pow₀ hT1
  have self_le_power (n : ℕ) (hn : 1 ≤ n) : T ≤ T ^ n := by
    simpa only [pow_one] using hmono 1 n hn
  have hsqL : Real.sqrt L ≤ T := by
    rcases le_or_gt L 1 with h | h
    · exact (Real.sqrt_le_one.2 h).trans hT1
    · have : Real.sqrt L ≤ L := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
  have hδ2 : (1 / δ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hδT 2
  have hSle : S ≤ 2 * Cn * T := by nlinarith
  constructor
  · -- large `k`
    intro hkE a₁ a₁' aL aL' aL'' ha₁ ha₁' haL haL' haL''
    have hBpow : ∀ n : ℕ, Bδ ^ n ≤ T ^ n := fun n => pow_le_pow_left₀ (by linarith) hBT n
    have hBn0 : ∀ n : ℕ, 0 ≤ Bδ ^ n := fun n => by positivity
    have haL1 : aL ≤ T ^ e₁ := by
      rw [haL]
      refine max_le ((hBpow CE).trans (hmono _ _ (by omega))) ?_
      have h1 : (1 + Λ) ^ 2 ≤ 16 * T ^ 2 := by
        have : 1 + Λ ≤ 4 * T := by linarith
        have h0 : 0 ≤ 1 + Λ := by linarith
        nlinarith
      calc Bδ ^ C₂₀ * (1 + Λ) ^ 2 ≤ T ^ C₂₀ * (16 * T ^ 2) :=
            mul_le_mul (hBpow C₂₀) h1 (by positivity) (by positivity)
        _ ≤ T ^ C₂₀ * (T * T ^ 2) := by gcongr
        _ = T ^ (C₂₀ + 3) := by ring
        _ ≤ T ^ e₁ := hmono _ _ (by omega)
    have haL0 : 0 ≤ aL := by rw [haL]; exact (hBn0 CE).trans (le_max_left _ _)
    have haL'1 : aL' ≤ T ^ e₂ := by
      rw [haL']
      calc (Bδ * aL) ^ CE ≤ (T * T ^ e₁) ^ CE :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul hBT haL1 haL0 hT0.le) CE
        _ = T ^ e₂ := by rw [he₂, ← pow_succ', ← pow_mul]
    have haL'0 : 0 ≤ aL' := by rw [haL']; positivity
    have haL''1 : aL'' ≤ T ^ e₃ := by
      rw [haL'']
      calc (Bδ * aL') ^ CE ≤ (T * T ^ e₂) ^ CE :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul hBT haL'1 haL'0 hT0.le) CE
        _ = T ^ e₃ := by rw [he₃, ← pow_succ', ← pow_mul]
    have ha₁'1 : a₁' ≤ T ^ e₂ := by
      rw [ha₁', ha₁]
      calc (Bδ * Bδ ^ CE) ^ CE ≤ (T * T ^ e₁) ^ CE := pow_le_pow_left₀ (by positivity)
            (mul_le_mul hBT ((hBpow CE).trans (hmono _ _ (by omega))) (hBn0 _) hT0.le) CE
        _ = T ^ e₂ := by rw [he₂, ← pow_succ', ← pow_mul]
    have ha₁'0 : 0 ≤ a₁' := by rw [ha₁']; rw [ha₁]; positivity
    have haL''0 : 0 ≤ aL'' := by rw [haL'']; positivity
    -- everything is at most `T^E`, and `k ≥ T^{E+1} ≥ 16 T^E`
    have hE1 : T ^ e₁ ≤ T ^ E := hmono _ _ (by omega)
    have hE2 : T ^ e₂ ≤ T ^ E := hmono _ _ (by omega)
    have hE3 : T ^ e₃ ≤ T ^ E := hmono _ _ (by omega)
    have hkE' : 16 * T ^ E ≤ k := by
      have h1 : T ^ E₀ = T * T ^ E := by rw [hE₀, ← pow_succ']
      have h2 : 16 * T ^ E ≤ T * T ^ E := mul_le_mul_of_nonneg_right hT16 (hpos E).le
      linarith
    have hPE := hpos E
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [hBpow CE, hmono CE E (by omega)]
    · linarith [hBpow C₂₀, hmono C₂₀ E (by omega)]
    · linarith
    · linarith
    · linarith
    · -- `J_large ≤ K T^{E+3} ≤ T^{E+4}`
      set Q := T ^ (E + 3)
      have hQ : T ^ 2 * T ^ E * T = Q := by simp only [Q]; ring
      have hTQ : T ≤ Q := self_le_power _ (by omega)
      have hEQ : T ^ E ≤ Q := hmono _ _ (by omega)
      have h2EQ : T ^ 2 * T ^ E ≤ Q := by
        rw [← hQ]; exact le_mul_of_one_le_right (by positivity) hT1
      have t1 : 2 * L ^ 2 + C₁₇ * Real.sqrt L + C₁₇ * a₁' + 1 ≤ (3 + 2 * C₁₇) * Q := by
        have i1 : C₁₇ * Real.sqrt L ≤ C₁₇ * Q := mul_le_mul_of_nonneg_left (hsqL.trans hTQ) hC₁₇
        have i2 : C₁₇ * a₁' ≤ C₁₇ * Q := mul_le_mul_of_nonneg_left (ha₁'1.trans (hE2.trans hEQ))
            hC₁₇
        have i3 : (1 : ℝ) ≤ Q := hone _
        have i4 : (3 + 2 * C₁₇) * Q = 2 * Q + C₁₇ * Q + C₁₇ * Q + Q := by ring
        linarith only [i1, i2, i3, i4, hLT, hTQ]
      have hc1 : Cc * (1 / δ) ^ 2 * a₁' ≤ Cc * (T ^ 2 * T ^ E) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hδ2 (ha₁'1.trans hE2) ha₁'0 (by positivity)) hCc
      have hc2 : Cc * (1 / δ) ^ 2 * aL'' ≤ Cc * (T ^ 2 * T ^ E) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hδ2 (haL''1.trans hE3) haL''0 (by positivity))
            hCc
      have t2 : S * (1 + Cc * (1 / δ) ^ 2 * a₁') ≤ (2 * Cn + 2 * Cn * Cc) * Q := by
        have h0 : 0 ≤ 1 + Cc * (1 / δ) ^ 2 * a₁' := by positivity
        calc S * (1 + Cc * (1 / δ) ^ 2 * a₁') ≤ (2 * Cn * T) * (1 + Cc * (T ^ 2 * T ^ E)) :=
              mul_le_mul hSle (by linarith) h0 (by positivity)
          _ = 2 * Cn * T + 2 * Cn * Cc * (T ^ 2 * T ^ E * T) := by ring
          _ ≤ 2 * Cn * Q + 2 * Cn * Cc * Q := by rw [hQ]; gcongr
          _ = _ := by ring
      have t3 : 1 + Cc * (1 / δ) ^ 2 * aL'' ≤ (1 + Cc) * Q := by
        have i1 : (1 : ℝ) ≤ Q := hone _
        have i2 : Cc * (T ^ 2 * T ^ E) ≤ Cc * Q := mul_le_mul_of_nonneg_left h2EQ hCc
        have i3 : (1 + Cc) * Q = Q + Cc * Q := by ring
        linarith only [i1, i2, i3, hc2]
      have hfin : K * Q ≤ T ^ (E₀ + F + 4) := by
        calc K * Q ≤ T * Q := mul_le_mul_of_nonneg_right hTK (hpos _).le
          _ = T ^ (E + 4) := by simp only [Q]; ring
          _ ≤ _ := hmono _ _ (by omega)
      have hK : K * Q = (3 + 2 * C₁₇) * Q + (2 * Cn + 2 * Cn * Cc) * Q + (1 + Cc) * Q + Q := by
        simp only [K]; ring
      have hQ0 : 0 ≤ Q := (hpos _).le
      linarith only [hK, hQ0, hfin, t1, t2, t3]
  · -- small `k`
    intro hkE x x' hx hx'
    have hk0 : 0 < k := by linarith
    have hx0 : 0 < x := by rw [hx]; positivity
    have hx1 : x ≤ 1 / 8 := by
      rw [hx, div_le_iff₀ (by positivity)]
      have : c₈ * δ ^ 2 ≤ 1 := by
        have h1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
        simpa using mul_le_mul hc₈1 h1 (by positivity) (by norm_num)
      linarith only [this, hk]
    have hx'0 : 0 < x' := by rw [hx']; positivity
    have hx'1 : x' ≤ 1 := by
      rw [hx']
      have h1 : x ^ 3 ≤ 1 := pow_le_one₀ hx0.le (by linarith only [hx1])
      simpa using mul_le_mul hc₁₀1 h1 (by positivity) (by norm_num)
    set ℓ := Real.log (2 / x')
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ hx'0]; linarith only [hx'1])
    set P := T ^ E₀
    set R := T ^ F
    set Q := T ^ (E₀ + F + 3)
    have hkP : k ≤ P := hkE.le
    have hℓR : ℓ ≤ R := capture_log_le hc₈ hc₁₀ hT0 hδ hδT hk0 hkP hx hx' hTK₂ hF
    have hP0 : 0 ≤ P := (hpos _).le
    have hR0 : 0 ≤ R := (hpos _).le
    set Q' := T ^ (E₀ + F + 2)
    have hQQ : T * Q' = Q := by simp only [Q, Q']; ring
    have hQ'0 : 0 ≤ Q' := (hpos _).le
    have hQ1 : (1 : ℝ) ≤ Q := hone _
    have hQ'Q : Q' ≤ Q := by rw [← hQQ]; exact le_mul_of_one_le_left hQ'0 hT1
    have hPRQ : P * T ^ 2 * R = Q' := by simp only [P, R, Q']; ring
    have hPR : P * R ≤ Q := by
      refine le_trans ?_ hQ'Q
      rw [← hPRQ, mul_right_comm]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)
    have hTQ : T ≤ Q := self_le_power _ (by omega)
    have hPT3 : P * T ^ 2 * T ≤ Q := by
      rw [← hQQ, ← hPRQ, mul_comm T]; exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT1)) hT0.le
    have hkδ : k * (1 / δ) ^ 2 ≤ P * T ^ 2 := mul_le_mul hkP hδ2 (by positivity) hP0
    have i1 : Ck * Real.sqrt L ≤ Ck * Q := mul_le_mul_of_nonneg_left (hsqL.trans hTQ) hCk
    have i2 : Ck * k * ℓ ≤ Ck * Q := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul hkP hℓR hℓ0 hP0).trans hPR) hCk
    have i3 : Ck * k * (1 / δ) ^ 2 * ℓ ≤ Ck * Q' := by
      rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hCk
      rw [← mul_assoc, ← hPRQ]; exact mul_le_mul hkδ hℓR hℓ0 (by positivity)
    have i4 : S * (1 + Ck * k * (1 / δ) ^ 2 * ℓ) ≤ 2 * Cn * Q + 2 * Cn * Ck * Q := by
      have h0 : 0 ≤ 1 + Ck * k * (1 / δ) ^ 2 * ℓ := by positivity
      calc S * (1 + Ck * k * (1 / δ) ^ 2 * ℓ) ≤ (2 * Cn * T) * (1 + Ck * Q') :=
            mul_le_mul hSle (add_le_add_right i3 1) h0 (by positivity)
        _ = 2 * Cn * T + 2 * Cn * Ck * (T * Q') := by ring
        _ ≤ 2 * Cn * Q + 2 * Cn * Ck * Q := by
            rw [hQQ]
            linarith only [mul_le_mul_of_nonneg_left hTQ (by positivity : (0 : ℝ) ≤ 2 * Cn)]
    exact turn_count_part1 CE C₂₀ C₁₇ Cc hCn hCk hCm hc₈ hc₈1 hc₁₀ hc₁₀1 e₁ e₂ e₃ E E₀ F hF T Bδ δ
      L Λ Λ₂ S k hT hB1 hBT hδ hδ1 hδT hL hLT hΛ₂ hΛ₂Λ hΛ hS hk hT16 hTK₂ hTK₃ hT1 hT0 hmono hpos
      hone self_le_power hsqL hδ2 hSle x x' hx hx' hk0 hx0 hx1 hx'0 hx'1 hℓ0 hkE hkP hℓR hP0 hQQ
      hQ'0 hQ1 hQ'Q hPRQ hPR hTQ hPT3 hkδ i1 i2 i3 i4

/-! ## The hypotheses are satisfiable -/

end MLC.LoopLength
