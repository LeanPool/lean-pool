/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Attainment

/-! # Regimes, limits, identifiability

Sign and range of the sharp coefficients and the
attenuation factors; quantitative recovery of the sharp
law as `q = k * w` tends to zero; quantitative vanishing
of reflection as `q` grows; and identifiability: `q` is
recovered exactly from the attained peak ratio, while `k`
and `w` separately are not, since only their product
enters the dynamics. Candidate only.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

theorem div_le_iff_mul_le {a b c : Rat}
    (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    by_cases hc : a ≤ c * b
    · exact hc
    · exfalso
      have h1 : c / 1 < a / b :=
        div_lt_div_of_cross_lt (by grind) hb (by grind)
      grind
  · intro h
    by_cases hc : a / b ≤ c
    · exact hc
    · exfalso
      have h1 : c / 1 < a / b := by grind
      have h2 := (div_lt_div_iff_cross
        (by grind : (0 : Rat) < 1) hb).mp h1
      grind

theorem trans_gt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    1 < transCoeff zL zR ↔ zL < zR := by
  simp only [transCoeff]
  constructor
  · intro h
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < zL + zR)]
      at h
    grind
  · intro h
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < zL + zR)]
    grind

theorem trans_lt_one_iff {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) :
    transCoeff zL zR < 1 ↔ zR < zL := by
  constructor
  · intro h
    by_cases hc : zR < zL
    · exact hc
    · exfalso
      by_cases h1 : zL < zR
      · have h2 := (trans_gt_one_iff hL hR).mpr h1
        grind
      · have h2 : zL = zR := by grind
        have h3 := (trans_eq_one_iff hL hR).mpr h2
        grind
  · intro h
    by_cases hc : transCoeff zL zR < 1
    · exact hc
    · exfalso
      by_cases h1 : 1 < transCoeff zL zR
      · have h2 := (trans_gt_one_iff hL hR).mp h1
        grind
      · have h2 : transCoeff zL zR = 1 := by grind
        have h3 := (trans_eq_one_iff hL hR).mp h2
        grind

theorem no_reflection_iff_matched {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    (reflCoeff zL zR = 0 ↔ zL = zR)
      ∧ (zL = zR
        → reflected zL zR q (spike A) 0 t = 0
          ∧ transmitted zL zR q (spike A) 0 t
            = atten q * powR (retention q) t * A) := by
  constructor
  · exact refl_eq_zero_iff hL hR
  · intro h
    have hR0 : reflCoeff zL zR = 0 :=
      (refl_eq_zero_iff hL hR).mpr h
    have hT1 : transCoeff zL zR = 1 :=
      (trans_eq_one_iff hL hR).mpr h
    rw [reflected_spike hq, transmitted_spike hq,
      hR0, hT1]
    constructor <;> grind

/-- Quantitative sharp recovery: the peak error at width
parameter `q` is at most `q` times the sharp peak.
-/
theorem peak_error_le {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) :
    absR (reflected zL zR q (spike A) 0 0
        - reflCoeff zL zR * A)
      ≤ q * absR (reflCoeff zL zR * A) := by
  rw [reflected_spike_peak hq]
  have e1 : atten q * (reflCoeff zL zR * A)
        - reflCoeff zL zR * A
      = -(q / (1 + q)) * (reflCoeff zL zR * A) := by
    simp only [atten]
    have h : (1 + q) ≠ 0 := one_add_q_ne hq
    grind
  rw [e1, absR_mul]
  have h1 : absR (-(q / (1 + q))) = q / (1 + q) := by
    rw [absR_of_nonpos (by
      have h2 : 0 ≤ q / (1 + q) :=
        div_nonneg_of_nonneg_of_pos hq
          (one_add_q_pos hq)
      grind)]
    grind
  rw [h1]
  have h2 : q / (1 + q) ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0]; grind
    · have h3 : q / (1 + q) < q / 1 :=
        div_lt_div_of_cross_lt (one_add_q_pos hq)
          (by grind) (by
            have h4 : 0 < q * q :=
              Rat.mul_pos (by grind) (by grind)
            grind)
      grind
  have h3 := absR_nonneg (reflCoeff zL zR * A)
  have h4 : 0 ≤ (q - q / (1 + q))
      * absR (reflCoeff zL zR * A) :=
    Rat.mul_nonneg (by grind) h3
  grind

theorem energyAtten_error_le {q : Rat} (hq : 0 ≤ q) :
    1 - energyAtten q ≤ 2 * q := by
  simp only [energyAtten]
  have h1 : 1 - 1 / (1 + 2 * q)
      = (2 * q) / (1 + 2 * q) := by
    have h : (1 + 2 * q) ≠ 0 := by grind
    grind
  rw [h1]
  by_cases hq0 : q = 0
  · rw [hq0]; grind
  · have h2 : (2 * q) / (1 + 2 * q) < (2 * q) / 1 :=
      div_lt_div_of_cross_lt (by grind) (by grind)
        (by
          have h3 : 0 < q := by grind
          have h4 : 0 < 2 * q * (2 * q) :=
            Rat.mul_pos (by grind) (by grind)
          grind)
    grind

theorem retention_le_q {q : Rat} (hq : 0 ≤ q) :
    retention q ≤ q := by
  simp only [retention]
  by_cases hq0 : q = 0
  · rw [hq0]; grind
  · have h1 : q / (1 + q) < q / 1 :=
      div_lt_div_of_cross_lt (one_add_q_pos hq)
        (by grind) (by
          have h2 : 0 < q * q :=
            Rat.mul_pos (by grind) (by grind)
          grind)
    grind

/-- Epsilon form of sharp recovery, with an explicit
threshold.
-/
theorem sharp_recovery_eps {zL zR : Rat}
    (A eps : Rat) (heps : 0 < eps) :
    ∃ delta : Rat, 0 < delta ∧ ∀ q : Rat,
      0 ≤ q → q < delta
      → absR (reflected zL zR q (spike A) 0 0
            - reflCoeff zL zR * A) < eps := by
  refine ⟨eps / (absR (reflCoeff zL zR * A) + 1),
    div_pos_of_pos_of_pos heps (by
      have h := absR_nonneg (reflCoeff zL zR * A)
      grind), ?_⟩
  intro q hq hqdelta
  have h1 := peak_error_le (zL := zL) (zR := zR) hq A
  have h2 : q * absR (reflCoeff zL zR * A) < eps := by
    by_cases hA : absR (reflCoeff zL zR * A) = 0
    · rw [hA]; grind
    · have hpos : 0 < absR (reflCoeff zL zR * A) := by
        have h := absR_nonneg (reflCoeff zL zR * A)
        grind
      have h3 : q * absR (reflCoeff zL zR * A)
          < (eps / (absR (reflCoeff zL zR * A) + 1))
            * absR (reflCoeff zL zR * A) := by
        have h4 : 0 < (eps
              / (absR (reflCoeff zL zR * A) + 1) - q)
            * absR (reflCoeff zL zR * A) :=
          Rat.mul_pos (by grind) hpos
        grind
      have h4 : (eps
            / (absR (reflCoeff zL zR * A) + 1))
          * absR (reflCoeff zL zR * A) < eps := by
        have h5 : (eps
              / (absR (reflCoeff zL zR * A) + 1))
            * absR (reflCoeff zL zR * A)
            = eps * (absR (reflCoeff zL zR * A)
              / (absR (reflCoeff zL zR * A) + 1)) := by
          have h6 : (absR (reflCoeff zL zR * A) + 1)
              ≠ 0 := by grind
          grind
        rw [h5]
        have h6 : absR (reflCoeff zL zR * A)
            / (absR (reflCoeff zL zR * A) + 1) < 1 :=
          div_lt_one_of_lt_of_pos (by grind) (by grind)
        have h7 : 0 < eps
            * (1 - absR (reflCoeff zL zR * A)
              / (absR (reflCoeff zL zR * A) + 1)) :=
          Rat.mul_pos heps (by grind)
        grind
      grind
  grind

/-- Quantitative wide-interface vanishing: past an
explicit threshold the attained peak is below any given
tolerance.
-/
theorem wide_peak_eps {zL zR : Rat}
    (A eps : Rat) (heps : 0 < eps) :
    ∃ Q : Rat, ∀ q : Rat, Q ≤ q
      → absR (reflected zL zR q (spike A) 0 0) < eps := by
  refine ⟨absR (reflCoeff zL zR * A) / eps, ?_⟩
  intro q hq
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ absR (reflCoeff zL zR * A) / eps :=
      div_nonneg_of_nonneg_of_pos
        (absR_nonneg _) heps
    grind
  rw [reflected_spike_peak hq0, absR_mul,
    absR_of_nonneg
      (by have h := atten_pos hq0; grind)]
  by_cases hA : absR (reflCoeff zL zR * A) = 0
  · rw [hA]; grind
  · have hpos : 0 < absR (reflCoeff zL zR * A) := by
      have h := absR_nonneg (reflCoeff zL zR * A)
      grind
    have hqpos : 0 < q := by
      have h1 : 0 < absR (reflCoeff zL zR * A) / eps :=
        div_pos_of_pos_of_pos hpos heps
      grind
    have h1 : atten q * absR (reflCoeff zL zR * A)
        < absR (reflCoeff zL zR * A) / q := by
      simp only [atten]
      have e1 : 1 / (1 + q)
            * absR (reflCoeff zL zR * A)
          = absR (reflCoeff zL zR * A) / (1 + q) := by
        have h : (1 + q) ≠ 0 := one_add_q_ne hq0
        grind
      rw [e1]
      exact div_lt_div_of_cross_lt
        (one_add_q_pos hq0) hqpos (by
          have h2 : 0 < absR (reflCoeff zL zR * A) :=
            hpos
          grind)
    have h2 : absR (reflCoeff zL zR * A) / q ≤ eps := by
      rw [div_le_iff_mul_le hqpos]
      have h3 : absR (reflCoeff zL zR * A) / eps ≤ q :=
        hq
      have h4 := (div_le_iff_mul_le heps).mp h3
      grind
    grind

theorem wide_atten_eps (eps : Rat) (heps : 0 < eps) :
    ∃ Q : Rat, ∀ q : Rat, Q ≤ q → atten q < eps
      ∧ energyAtten q < eps
      ∧ 1 - retention q < eps := by
  refine ⟨1 / eps, ?_⟩
  intro q hq
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ 1 / eps :=
      div_nonneg_of_nonneg_of_pos (by grind) heps
    grind
  have hqpos : 0 < q := by
    have h1 : 0 < 1 / eps :=
      div_pos_of_pos_of_pos (by grind) heps
    grind
  have h1 : atten q < eps := by
    simp only [atten]
    have h2 : 1 / (1 + q) < 1 / q :=
      div_lt_div_of_cross_lt (one_add_q_pos hq0) hqpos
        (by grind)
    have h3 : 1 / q ≤ eps := by
      rw [div_le_iff_mul_le hqpos]
      have h4 : 1 / eps ≤ q := hq
      have h5 := (div_le_iff_mul_le heps).mp h4
      grind
    grind
  refine ⟨h1, ?_, ?_⟩
  · have h2 := energyAtten_le_atten hq0
    grind
  · rw [one_sub_retention hq0]
    exact h1

/-! ## Identifiability -/

theorem peak_ratio_eq_atten {zL zR q : Rat}
    (hq : 0 ≤ q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) :
    reflected zL zR q (spike A) 0 0
        / (reflCoeff zL zR * A)
      = atten q := by
  rw [reflected_spike_peak hq]
  grind

theorem q_of_peak_ratio {zL zR q : Rat}
    (hq : 0 ≤ q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) :
    1 / (reflected zL zR q (spike A) 0 0
        / (reflCoeff zL zR * A)) - 1 = q := by
  rw [peak_ratio_eq_atten hq hA]
  exact q_of_atten hq

theorem evolution_depends_only_on_product
    {k1 w1 k2 w2 : Rat}
    (h : widthParam k1 w1 = widthParam k2 w2)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    evolve (widthParam k1 w1) a x0 t
      = evolve (widthParam k2 w2) a x0 t := by
  rw [h]

theorem outputs_depend_only_on_product
    {zL zR k1 w1 k2 w2 : Rat}
    (h : widthParam k1 w1 = widthParam k2 w2)
    (a : Nat → Rat) (x0 : Rat) (t : Nat) :
    reflected zL zR (widthParam k1 w1) a x0 t
        = reflected zL zR (widthParam k2 w2) a x0 t
      ∧ transmitted zL zR (widthParam k1 w1) a x0 t
        = transmitted zL zR (widthParam k2 w2) a x0 t := by
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ## Main declarations -/

theorem sign_and_range_regimes :
    ∀ {zL zR q1 q2 : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq1 : 0 ≤ q1) (_hq2 : q1 < q2) (A : Rat)
      (t : Nat),
      (0 < reflCoeff zL zR ↔ zL < zR)
        ∧ (reflCoeff zL zR < 0 ↔ zR < zL)
        ∧ absR (reflCoeff zL zR) < 1
        ∧ 0 < transCoeff zL zR ∧ transCoeff zL zR < 2
        ∧ (1 < transCoeff zL zR ↔ zL < zR)
        ∧ 0 < atten q1 ∧ atten q1 ≤ 1
        ∧ atten q2 < atten q1
        ∧ energyAtten q2 ≤ energyAtten q1
        ∧ retention q1 < retention q2
        ∧ (0 < q1 → 0 < A
          → (0 < reflected zL zR q1 (spike A) 0 t
              ↔ 0 < reflCoeff zL zR)
            ∧ (reflected zL zR q1 (spike A) 0 t < 0
              ↔ reflCoeff zL zR < 0)) := by
  intro zL zR q1 q2 hL hR hq1 hq2 A t
  exact ⟨refl_pos_iff hL hR, refl_neg_iff hL hR,
    refl_abs_lt_one hL hR, trans_pos hL hR,
    trans_lt_two hL hR, trans_gt_one_iff hL hR,
    atten_pos hq1, atten_le_one hq1,
    atten_strict_anti_mono hq1 hq2,
    energyAtten_anti_mono hq1 (by grind),
    retention_strict_mono hq1 hq2,
    fun hq1' hA => reflected_spike_sign hq1' hA t⟩

theorem sharp_limit_recovery :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A eps : Rat)
      (_heps : 0 < eps),
      reflected zL zR 0 (spike A) 0 0
          = reflCoeff zL zR * A
        ∧ absR (reflected zL zR q (spike A) 0 0
            - reflCoeff zL zR * A)
          ≤ q * absR (reflCoeff zL zR * A)
        ∧ 1 - energyAtten q ≤ 2 * q
        ∧ retention q ≤ q
        ∧ ∃ delta : Rat, 0 < delta ∧ ∀ q' : Rat,
            0 ≤ q' → q' < delta
            → absR (reflected zL zR q' (spike A) 0 0
                  - reflCoeff zL zR * A) < eps := by
  intro zL zR q hq A eps heps
  have h0 : reflected zL zR 0 (spike A) 0 0
      = reflCoeff zL zR * A := by
    rw [reflected_spike_peak (by grind)]
    simp only [atten]
    grind
  exact ⟨h0, peak_error_le hq A,
    energyAtten_error_le hq, retention_le_q hq,
    sharp_recovery_eps A eps heps⟩

theorem wide_interface_limit :
    ∀ {zL zR : Rat} (A eps : Rat) (_heps : 0 < eps),
      (∃ Q : Rat, ∀ q : Rat, Q ≤ q
        → absR (reflected zL zR q (spike A) 0 0) < eps)
        ∧ ∃ Q : Rat, ∀ q : Rat, Q ≤ q
          → atten q < eps ∧ energyAtten q < eps
            ∧ 1 - retention q < eps := by
  intro zL zR A eps heps
  exact ⟨wide_peak_eps A eps heps,
    wide_atten_eps eps heps⟩

theorem identifiability_kw :
    ∀ {zL zR q q' k1 w1 k2 w2 : Rat}
      (_hq : 0 ≤ q) (_hq' : 0 ≤ q') (A : Rat)
      (_hA : reflCoeff zL zR * A ≠ 0)
      (a : Nat → Rat) (x0 : Rat) (t : Nat),
      reflected zL zR q (spike A) 0 0
            / (reflCoeff zL zR * A)
          = atten q
        ∧ 1 / (reflected zL zR q (spike A) 0 0
            / (reflCoeff zL zR * A)) - 1 = q
        ∧ (atten q = atten q' → q = q')
        ∧ (retention q = retention q' → q = q')
        ∧ (widthParam k1 w1 = widthParam k2 w2
          → evolve (widthParam k1 w1) a x0 t
            = evolve (widthParam k2 w2) a x0 t
            ∧ reflected zL zR (widthParam k1 w1) a x0 t
              = reflected zL zR (widthParam k2 w2)
                  a x0 t)
        ∧ widthParam 2 3 = widthParam 3 2
        ∧ (2 : Rat) ≠ 3 := by
  intro zL zR q q' k1 w1 k2 w2 hq hq' A hA a x0 t
  refine ⟨peak_ratio_eq_atten hq hA,
    q_of_peak_ratio hq hA,
    fun h => atten_injective hq hq' h,
    fun h => retention_injective hq hq' h,
    fun h => ⟨evolution_depends_only_on_product h a x0 t,
      (outputs_depend_only_on_product h a x0 t).1⟩,
    ?_, by grind⟩
  simp only [widthParam]
  grind

end

end LeanPool.InterfaceWidthEvolution
