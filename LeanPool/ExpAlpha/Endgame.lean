/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.DetArg
public import LeanPool.ExpAlpha.Analysis1

/-!
# The final choice of H: from the approximation package to the measure of linear independence.
-/

@[expose] public section

open NumberField

namespace ExpAlpha

variable {K : Type*} [Field K] [NumberField K]

local notation "φ" => algebraMap (𝓞 K) K

theorem measure_endgame {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℂ) (i0 : Fin n) (hθ0 : θ i0 ≠ 0)
    (δ ε : ℝ) (hδ : 0 < δ) (hδn : (n : ℝ) * δ < 1)
    (hE : (1 + δ) * (1 + δ) * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ))
    (H1 : ℕ)
    (hpk : ∀ H : ℕ, H1 ≤ H → ∃ (M : ℕ) (q : Fin M → Fin n → 𝓞 K),
      (∀ u : Fin n → K, (∀ m, ∑ i, u i * φ (q m i) = 0) → u = 0) ∧
      (∀ m i, house (φ (q m i)) ≤ ((H : ℝ) ^ H) ^ (1 + δ)) ∧
      (∀ (τ : K →+* ℂ) m, ‖∑ i, τ (φ (q m i)) * θ i‖
        ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  classical
  obtain ⟨H2, hH2⟩ := self_pow_growth δ hδ
  let H1' := max (max H1 (H2 + 1)) 2
  have hH1a : H1 ≤ H1' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hH1b : H2 + 1 ≤ H1' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hH1c : 2 ≤ H1' := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < ‖θ i0‖ := norm_pos_iff.mpr hθ0
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1nδ : 0 < 1 - (n : ℝ) * δ := by linarith
  have hs0 : 1 - (n : ℝ) * δ ≠ 0 := h1nδ.ne'
  have hE1 : 0 ≤ (1 + δ) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = 1 + 2 * (n.factorial : ℝ) / ‖θ i0‖ := ⟨_, rfl⟩
  have hc1 : 1 ≤ c1 := by
    rw [hc1def]
    have h : 0 ≤ 2 * (n.factorial : ℝ) / ‖θ i0‖ :=
      div_nonneg (mul_nonneg (by norm_num) hnf.le) ht.le
    linarith
  have hc1pos : 0 < c1 := by linarith
  have hH1'1 : (1 : ℝ) ≤ (H1' : ℝ) := by
    have h : 1 ≤ H1' := by omega
    exact_mod_cast h
  have hℓ0 : (1 : ℝ) ≤ (H1' : ℝ) ^ H1' := one_le_pow₀ hH1'1
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = (n.factorial : ℝ)
      * ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1)) * c1 ^ ((n : ℝ) - 1 + ε) := ⟨_, rfl⟩
  have hK1 : 0 < K1 := by
    rw [hK1def]
    exact mul_pos (mul_pos hnf (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos hc1pos _)
  refine ⟨‖θ i0‖ / (2 * K1), div_pos ht (mul_pos two_pos hK1), ?_⟩
  intro x hx X hX1 hxX
  have hXpos : 0 < X := by linarith
  have hX0 : X ≠ 0 := hXpos.ne'
  have hc10 : c1 ≠ 0 := hc1pos.ne'
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = c1 * X := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hWdef]
    exact one_le_mul_of_one_le_of_one_le hc1 hX1
  have hWpos : 0 < W := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = W ^ (1 / (1 - (n : ℝ) * δ)) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hW1 (one_div_nonneg.mpr h1nδ.le)
  have hex : ∃ H : ℕ, H1' ≤ H ∧ Y ≤ (H : ℝ) ^ H := by
    refine ⟨max H1' ⌈Y⌉₊, le_max_left _ _, ?_⟩
    have h1 : Y ≤ ((max H1' ⌈Y⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right H1' ⌈Y⌉₊)
    have h2 : (1 : ℝ) ≤ ((max H1' ⌈Y⌉₊ : ℕ) : ℝ) := by linarith
    have h3 : 1 ≤ max H1' ⌈Y⌉₊ := le_trans (by omega) (le_max_left H1' ⌈Y⌉₊)
    have h4 := pow_le_pow_right₀ h2 h3
    rw [pow_one] at h4
    exact h1.trans h4
  obtain ⟨H, hHdef⟩ : ∃ H, H = Nat.find hex := ⟨_, rfl⟩
  have hP := Nat.find_spec hex
  rw [← hHdef] at hP
  obtain ⟨hHge, hYle⟩ := hP
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have h : 1 ≤ H := by omega
    exact_mod_cast h
  have hℓ1 : (1 : ℝ) ≤ (H : ℝ) ^ H := one_le_pow₀ hH1
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := by linarith
  have hY1δ : 1 ≤ Y ^ (1 + δ) := Real.one_le_rpow hY1 (by linarith)
  have hℓup : (H : ℝ) ^ H ≤ (H1' : ℝ) ^ H1' * Y ^ (1 + δ) := by
    by_cases hc : H = H1'
    · rw [hc]
      exact le_mul_of_one_le_right (by linarith) hY1δ
    · have hk : H1' ≤ H - 1 := by omega
      have hnot := Nat.find_min hex (show H - 1 < Nat.find hex by rw [← hHdef]; omega)
      have hlt : ((H - 1 : ℕ) : ℝ) ^ (H - 1) < Y := by
        by_contra h
        exact hnot ⟨hk, not_lt.mp h⟩
      have hg := hH2 (H - 1) (by omega)
      have e : H - 1 + 1 = H := by omega
      rw [e] at hg
      have h5 : (((H - 1 : ℕ) : ℝ) ^ (H - 1)) ^ (1 + δ) ≤ Y ^ (1 + δ) :=
        Real.rpow_le_rpow (by positivity) hlt.le (by linarith)
      exact (hg.trans h5).trans (le_mul_of_one_le_left (by linarith) hℓ0)
  obtain ⟨M, q, hspan, hht, hsm⟩ := hpk H (hH1a.trans hHge)
  have hHt1 : 1 ≤ ((H : ℝ) ^ H) ^ (1 + δ) := Real.one_le_rpow hℓ1 (by linarith)
  have hSm0 : 0 ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) := Real.rpow_nonneg hℓpos.le _
  have hdet := det_argument (by omega : 1 ≤ n) θ i0 x hx X hX1 hxX q hspan _ _ hHt1 hSm0 hht hsm
  have e1 : (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 1) = ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast (((H : ℝ) ^ H) ^ (1 + δ)) (n - 1), ← Real.rpow_mul hℓpos.le,
      Nat.cast_sub (by omega), Nat.cast_one]
  have e2 : ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) * (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 2)
      = ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ)) := by
    rw [← Real.rpow_natCast (((H : ℝ) ^ H) ^ (1 + δ)) (n - 2), ← Real.rpow_mul hℓpos.le,
      ← Real.rpow_add hℓpos, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  have hstar : ‖θ i0‖ ≤ ‖∑ i, (x i : ℂ) * θ i‖
        * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1)))
      + X * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ))) := by
    rw [e1] at hdet
    have e3 : X * ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) * (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 2)
        = X * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ)) := by
      rw [mul_assoc, e2]
    rw [e3] at hdet
    refine hdet.trans (le_of_eq ?_)
    ring
  have hℓW : W ≤ ((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ) := by
    have h := Real.rpow_le_rpow (by linarith) hYle h1nδ.le
    have e : Y ^ (1 - (n : ℝ) * δ) = W := by
      rw [hYdef, ← Real.rpow_mul hWpos.le, one_div_mul_cancel hs0, Real.rpow_one]
    rw [e] at h
    exact h
  have hsmall : X * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ))) ≤ ‖θ i0‖ / 2 := by
    rw [Real.rpow_neg hℓpos.le]
    have h1 : (((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ))⁻¹ ≤ W⁻¹ :=
      inv_anti₀ hWpos hℓW
    have h2 : X * ((n.factorial : ℝ) * (((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ))⁻¹)
        ≤ X * ((n.factorial : ℝ) * W⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hnf.le) hXpos.le
    refine h2.trans ?_
    have e : X * ((n.factorial : ℝ) * W⁻¹) = (n.factorial : ℝ) * c1⁻¹ := by
      rw [hWdef, mul_inv]
      field_simp
    rw [e]
    have h3 : (n.factorial : ℝ) ≤ ‖θ i0‖ / 2 * c1 := by
      have ht0 : ‖θ i0‖ ≠ 0 := ht.ne'
      have e' : ‖θ i0‖ / 2 * c1 = ‖θ i0‖ / 2 + (n.factorial : ℝ) := by
        rw [hc1def]
        field_simp
      rw [e']
      linarith
    calc (n.factorial : ℝ) * c1⁻¹ ≤ ‖θ i0‖ / 2 * c1 * c1⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hc1pos.le)
      _ = ‖θ i0‖ / 2 := mul_inv_cancel_right₀ hc10 _
  have ha0 := norm_nonneg (∑ i, (x i : ℂ) * θ i)
  have hhalf : ‖θ i0‖ / 2 ≤ ‖∑ i, (x i : ℂ) * θ i‖
      * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))) := by linarith
  have hhh : (n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
      ≤ K1 * X ^ ((n : ℝ) - 1 + ε) := by
    have h1 : ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
        ≤ ((H1' : ℝ) ^ H1' * Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1)) :=
      Real.rpow_le_rpow hℓpos.le hℓup hE1
    have h2 : ((H1' : ℝ) ^ H1' * Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))
        = ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
          * (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1)) :=
      Real.mul_rpow (by linarith) (by linarith)
    have h3 : (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))
        = W ^ (((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ))) := by
      rw [hYdef, ← Real.rpow_mul hWpos.le, ← Real.rpow_mul hWpos.le]
      congr 1
      ring
    have hexp : ((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ))
        ≤ (n : ℝ) - 1 + ε := by
      have hx' : (1 + δ) * ((1 + δ) * ((n : ℝ) - 1))
          ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ) := by
        rw [← mul_assoc]
        exact hE
      have h4 := mul_le_mul_of_nonneg_right hx' (one_div_nonneg.mpr h1nδ.le)
      have e5 : ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ) * (1 / (1 - (n : ℝ) * δ))
          = (n : ℝ) - 1 + ε := by
        rw [mul_assoc, mul_one_div_cancel hs0, mul_one]
      rw [e5] at h4
      exact h4
    have h6 : W ^ (((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ)))
        ≤ W ^ ((n : ℝ) - 1 + ε) := Real.rpow_le_rpow_of_exponent_le hW1 hexp
    have h7 : W ^ ((n : ℝ) - 1 + ε) = c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε) := by
      rw [hWdef]
      exact Real.mul_rpow hc1pos.le hXpos.le
    rw [hK1def]
    calc (n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
        ≤ (n.factorial : ℝ) * (((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 hnf.le
      _ ≤ (n.factorial : ℝ) * (((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * (c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε))) := by
          rw [h3, ← h7]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg (by linarith) _)) hnf.le
      _ = (n.factorial : ℝ) * ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε) := by ring
  have hZ : 0 < K1 * X ^ ((n : ℝ) - 1 + ε) := mul_pos hK1 (Real.rpow_pos_of_pos hXpos _)
  have h1 : ‖θ i0‖ / 2 ≤ ‖∑ i, (x i : ℂ) * θ i‖ * (K1 * X ^ ((n : ℝ) - 1 + ε)) :=
    hhalf.trans (mul_le_mul_of_nonneg_left hhh ha0)
  rw [Real.rpow_neg hXpos.le]
  calc ‖θ i0‖ / (2 * K1) * (X ^ ((n : ℝ) - 1 + ε))⁻¹
      = (‖θ i0‖ / 2) * (K1 * X ^ ((n : ℝ) - 1 + ε))⁻¹ := by
        rw [mul_inv]
        ring
    _ ≤ ‖∑ i, (x i : ℂ) * θ i‖ * (K1 * X ^ ((n : ℝ) - 1 + ε))
          * (K1 * X ^ ((n : ℝ) - 1 + ε))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hZ.le)
    _ = ‖∑ i, (x i : ℂ) * θ i‖ := mul_inv_cancel_right₀ hZ.ne' _

end ExpAlpha
