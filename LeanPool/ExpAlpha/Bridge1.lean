/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Analysis2
public import LeanPool.ExpAlpha.Package3

/-!
# Asymptotic bounds for the explicit expressions BhB, HtB, SmB.
-/

@[expose] public section

namespace ExpAlpha

/-- `T(H) = ⌈(d/e - ε) H⌉` -/
noncomputable def Tf (d e : ℕ) (ε : ℚ) (H : ℕ) : ℕ := ⌈((d : ℚ) / (e : ℚ) - ε) * (H : ℚ)⌉₊

/-- `M0(H) = ⌈ε |Γ| H⌉ + cM` -/
noncomputable def Mf (Γc cM : ℕ) (ε : ℚ) (H : ℕ) : ℕ := ⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ + cM

theorem Tf_ge (d e : ℕ) (ε : ℚ) (H : ℕ) :
    ((d : ℝ) / (e : ℝ) - (ε : ℝ)) * (H : ℝ) ≤ (Tf d e ε H : ℝ) := by
  have h : ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) ≤ ((Tf d e ε H : ℕ) : ℚ) := Nat.le_ceil _
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem Tf_le (d e : ℕ) (ε : ℚ) (H : ℕ) (h0 : 0 ≤ (d : ℚ) / (e : ℚ) - ε) :
    (Tf d e ε H : ℝ) ≤ ((d : ℝ) / (e : ℝ) - (ε : ℝ)) * (H : ℝ) + 1 := by
  have h : ((Tf d e ε H : ℕ) : ℚ) < ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg h0 (Nat.cast_nonneg H))
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  exact h'.le

theorem Mf_ge (Γc cM : ℕ) (ε : ℚ) (H : ℕ) :
    (ε : ℝ) * (Γc : ℝ) * (H : ℝ) + (cM : ℝ) ≤ (Mf Γc cM ε H : ℝ) := by
  have h : ε * (Γc : ℚ) * (H : ℚ) ≤ ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  unfold Mf
  push_cast
  linarith

theorem Mf_le (Γc cM : ℕ) (ε : ℚ) (H : ℕ) (hε : 0 ≤ ε) :
    (Mf Γc cM ε H : ℝ) ≤ (ε : ℝ) * (Γc : ℝ) * (H : ℝ) + 1 + (cM : ℝ) := by
  have h : ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) < ε * (Γc : ℚ) * (H : ℚ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hε (Nat.cast_nonneg _)) (Nat.cast_nonneg H))
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  unfold Mf
  push_cast
  linarith

/-- `BhB` with the Siegel exponent capped by `κ` -/
noncomputable def BhBk (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) (κ : ℝ) : ℝ :=
  (d : ℝ) * (Cs * (c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) *
    (2 ^ T * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ T))))
      ^ (min (((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ))) κ)))

theorem BhBk_eq (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) (κ : ℝ)
    (h : ((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ)) ≤ κ) :
    BhB d e c0 Cs R Cc D ιc H T = BhBk d e c0 Cs R Cc D ιc H T κ := by
  unfold BhB BhBk
  rw [min_eq_left h]

theorem EB_BhBk (d e : ℕ) (hd : 1 ≤ d) (c0 Cs R Cc : ℝ) (hc0 : 1 ≤ c0) (hCs : 1 ≤ Cs)
    (hR : 1 ≤ R) (hCc : 1 ≤ Cc) (D : ℕ) (hD : 1 ≤ D) (ιc : ℕ) (hι : 1 ≤ ιc) (T : ℕ → ℕ) (t : ℝ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) (κ : ℝ) (hκ : 0 ≤ κ) :
    EB (fun H => BhBk d e c0 Cs R Cc D ιc H (T H) κ) := by
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hA : EB (fun H => 2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H)))) :=
    EB.mul (EB.mul (EB.pow_T 2 (by norm_num) t T hT) (EB.pow_self _ hD'))
      (EB.mul (EB.const _ (Nat.cast_nonneg _))
        (EB.mul (EB.const _ (mul_nonneg (by linarith) (by linarith))) (EB.pow_T R hR t T hT)))
  have hF0 : EB (fun H => c0 * ((d * (H + 1) : ℕ) : ℝ)
      * (2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H))))) :=
    EB.mul (EB.mul (EB.const c0 (by linarith)) (EB.natCast_mul_succ d)) hA
  have hF01 : ∀ H, 1 ≤ H → 1 ≤ c0 * ((d * (H + 1) : ℕ) : ℝ)
      * (2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H)))) := by
    intro H _
    have h1 : (1 : ℝ) ≤ ((d * (H + 1) : ℕ) : ℝ) := by
      have h : 1 ≤ d * (H + 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast h
    have h2 : (1 : ℝ) ≤ 2 ^ (T H) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (D : ℝ) ^ H := one_le_pow₀ hD'
    have h4 : (1 : ℝ) ≤ R ^ (T H) := one_le_pow₀ hR
    have h5 : (1 : ℝ) ≤ (ιc : ℝ) := by exact_mod_cast hι
    have h6 : (1 : ℝ) ≤ Cc * Cs := one_le_mul_of_one_le_of_one_le hCc hCs
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc0 h1)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h3)
        (one_le_mul_of_one_le_of_one_le h5 (one_le_mul_of_one_le_of_one_le h6 h4)))
  have hpow := EB.rpow hF0 hF01 κ hκ
    (fun H => min (((e * T H : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T H : ℕ) : ℝ))) κ)
    (fun H _ => min_le_right _ _)
  unfold BhBk
  exact EB.mul (EB.const (d : ℝ) (Nat.cast_nonneg d))
    (EB.mul (EB.const Cs (by linarith)) (EB.mul (EB.const c0 (by linarith)) hpow))

/-- heights: `HtB ≤ (H^H)^(1+δ)` for `H` large -/
theorem HtB_le (Ωc D : ℕ) (R : ℝ) (hR : 1 ≤ R) (Bh : ℕ → ℝ) (hBh : EB Bh) (M : ℕ → ℕ) (mb : ℝ)
    (hM : ∀ H, 1 ≤ H → (M H : ℝ) ≤ mb * H) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Ha : ℕ, ∀ H, Ha ≤ H → HtB Ωc D R (Bh H) H (M H) ≤ ((H : ℝ) ^ H) ^ (1 + δ) := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) + R := by
    have h : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  have hG : EB (fun H => (Ωc : ℝ) * (((H : ℝ) + 1) * (((D : ℝ) + R) ^ (M H) * Bh H))) :=
    EB.mul (EB.const _ (Nat.cast_nonneg _))
      (EB.mul EB.succ (EB.mul (EB.pow_T ((D : ℝ) + R) hDR mb M hM) hBh))
  obtain ⟨C, hC, hb⟩ := hG.2
  obtain ⟨Ha, hHa⟩ := const_pow_le C δ hC hδ
  refine ⟨max Ha 1, ?_⟩
  intro H hH
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hH1' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := pow_pos hH1' H
  have e : HtB Ωc D R (Bh H) H (M H)
      = (H.factorial : ℝ) * ((Ωc : ℝ) * (((H : ℝ) + 1) * (((D : ℝ) + R) ^ (M H) * Bh H))) := by
    unfold HtB
    ring
  rw [e, Real.rpow_add hℓpos, Real.rpow_one]
  exact mul_le_mul (factorial_le_self_pow H)
    ((hb H hH1).trans (hHa H (le_trans (le_max_left _ _) hH))) (hG.1 H) hℓpos.le

/-- forms: `SmB ≤ (H^H)^(-p)` for `H` large, when `T - M0 ≥ ν H` and `1 - ν + δ ≤ -p` -/
theorem SmB_le (Γc ιc D : ℕ) (hD : 1 ≤ D) (R Cc : ℝ) (hR : 1 ≤ R) (hCc : 1 ≤ Cc)
    (Bh : ℕ → ℝ) (hBh : EB Bh) (T M : ℕ → ℕ) (t mb : ℝ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) (hM : ∀ H, 1 ≤ H → (M H : ℝ) ≤ mb * H)
    (ν δ p : ℝ) (hν1 : 1 ≤ ν) (hδ : 0 < δ) (hp : 1 + -ν + δ ≤ -p) :
    ∃ Hb : ℕ, ∀ H, Hb ≤ H → ν * (H : ℝ) ≤ ((T H - M H : ℕ) : ℝ) →
      SmB Γc ιc D R Cc (Bh H) H (T H) (M H) ≤ ((H : ℝ) ^ H) ^ (-p) := by
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1R : (1 : ℝ) ≤ 1 + R := by linarith
  have hG2 : EB (fun H => (D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R * ((ιc : ℝ) * (Cc *
      ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H))))))))) :=
    EB.mul (EB.pow_T (D : ℝ) hD' mb M hM) (EB.mul (EB.const _ (Nat.cast_nonneg _))
      (EB.mul (EB.const _ (Real.exp_pos R).le) (EB.mul (EB.const _ (Nat.cast_nonneg _))
        (EB.mul (EB.const Cc (by linarith)) (EB.mul (EB.pow_T (1 + R) h1R mb M hM)
          (EB.mul hBh (EB.mul (EB.const _ (Real.exp_pos R).le) (EB.pow_T (1 + R) h1R t T hT))))))))
  have hG : EB (fun H => Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R *
      ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H)))))))))) :=
    EB.mul (EB.exp_T T t hT) hG2
  obtain ⟨C, hC, hb⟩ := hG.2
  obtain ⟨Hb, hHb⟩ := const_pow_le C δ hC hδ
  refine ⟨max Hb 1, ?_⟩
  intro H hH hJ
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hH1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hℓ1 : (1 : ℝ) ≤ (H : ℝ) ^ H := one_le_pow₀ hH1'
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := by linarith
  have hLν : 0 < ((H : ℝ) ^ H) ^ ν := Real.rpow_pos_of_pos hℓpos _
  have e : SmB Γc ιc D R Cc (Bh H) H (T H) (M H)
      = (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ)) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H))))))))) := by
    unfold SmB
    ring
  have hinv := inv_factorial_le (T H - M H) ν H hν1 hH1 hJ
  have hexpJ : Real.exp ((T H - M H : ℕ) : ℝ) ≤ Real.exp (T H) :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le (T H) (M H))
  have hinv2 : 1 / ((T H - M H).factorial : ℝ) ≤ Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹ :=
    hinv.trans (mul_le_mul_of_nonneg_right hexpJ (inv_nonneg.mpr hLν.le))
  have hf0 : (0 : ℝ) ≤ 1 / ((T H - M H).factorial : ℝ) := by positivity
  have h1 : (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ))
      ≤ (H : ℝ) ^ H * (Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹) :=
    mul_le_mul (factorial_le_self_pow H) hinv2 hf0 hℓpos.le
  have hCδ : Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R *
      ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H)))))))))
      ≤ ((H : ℝ) ^ H) ^ δ := (hb H hH1).trans (hHb H (le_trans (le_max_left _ _) hH))
  have e3 : (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * ((H : ℝ) ^ H) ^ δ
      = ((H : ℝ) ^ H) ^ (1 + -ν + δ) := by
    rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos, Real.rpow_one, Real.rpow_neg hℓpos.le]
  rw [e]
  calc (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ)) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H)))))))))
      ≤ (H : ℝ) ^ H * (Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H))))))))) := mul_le_mul_of_nonneg_right h1 (hG2.1 H)
    _ = (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * (Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H)))))))))) := by ring
    _ ≤ (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * ((H : ℝ) ^ H) ^ δ :=
        mul_le_mul_of_nonneg_left hCδ (mul_nonneg hℓpos.le (inv_nonneg.mpr hLν.le))
    _ = ((H : ℝ) ^ H) ^ (1 + -ν + δ) := e3
    _ ≤ ((H : ℝ) ^ H) ^ (-p) := Real.rpow_le_rpow_of_exponent_le hℓ1 hp

end ExpAlpha
