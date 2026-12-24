/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.GadgetGraph

/-! # Gadget Examples -/

@[expose] public section

noncomputable section
namespace Twist.Gadget

private theorem reflect {b t : ℕ} (hb : 0 < b) (ht : t ≤ b) (a : ℕ) :
    wave b (a * (b - t)) = wave b (a * t) := by
  let : NeZero b := ⟨hb.ne'⟩
  have he : (↑(a * (b - t) : ℕ) : ZMod b) = -(↑(a * t : ℕ)) := by
    rw [Nat.cast_mul, Nat.cast_sub ht, ZMod.natCast_self, zero_sub, mul_neg, Nat.cast_mul]
  rw [← wave_cast, ← wave_cast, he]
  simpa only [twist, one_mul] using cos_neg_jump (1 : ZMod b) (↑(a * t : ℕ))

private theorem diagonal {b r : ℕ} {B : ℝ} {J : Finset ℕ} (hb : 1 < b)
    (L : ℕ → ℕ)
    (hs : ∀ t, 1 ≤ t → t ≤ b / 2 →
      r * t ≡ L t [MOD b] ∨ r * (b - t) ≡ L t [MOD b])
    (h : ∀ t, 1 ≤ t → t ≤ b / 2 → score b J t t + B * ((L t : ℝ) / b) ^ 2 < 0)
    (p : ℕ) (hp : ¬ b ∣ p) :
    ∃ k s : ℕ, r * k ≡ s [MOD b] ∧ score b J p k + B * ((s : ℝ) / b) ^ 2 < 0 := by
  have hb' : 0 < b := by omega
  have hr : 0 < p % b := Nat.pos_of_ne_zero (fun e => hp (Nat.dvd_of_mod_eq_zero e))
  have hlt := Nat.mod_lt p hb'
  let t := min (p % b) (b - p % b)
  have h₁ : 1 ≤ t := by unfold t; omega
  have h₂ : t ≤ b / 2 := by unfold t; omega
  have he : score b J p t = score b J t t := by
    rw [score_congr hb' (Nat.mod_modEq p b).symm (Nat.ModEq.refl t)]
    rcases (show p % b = t ∨ p % b = b - t by unfold t; omega) with e|e
    · rw [e]
    · rw [e]
      unfold score
      simp only [reflect hb' (show t ≤ b by omega)]
  rcases hs t h₁ h₂ with hq|hq
  · exact ⟨t, L t, hq, by rw [he]; exact h t h₁ h₂⟩
  · refine ⟨b - t, L t, hq, ?_⟩
    have hh : score b J p (b - t) = score b J p t := by
      unfold score
      simp only [reflect hb' (show t ≤ b by omega)]
    rw [hh, he]
    exact h t h₁ h₂

theorem certificate101 : Robust 101 3 2 digits101 := by
  refine ⟨by decide, by norm_num, by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp only [digits101, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · norm_num [moment, digits101, Finset.sum_insert]
  · apply diagonal (by decide) digit101
    · intro t ht ht'
      unfold Nat.ModEq digit101
      omega
    · intro t ht ht'
      have hm := leading101_bound ht ht'
      unfold leading101 at hm
      norm_num [score, digits101, wave, Finset.sum_insert] at hm ⊢
      linarith only [hm]

theorem certificate3 : Robust 3 1 (5 / 2) {1} := by
  refine ⟨by decide, by norm_num, by decide, by decide, ?_, ?_, ?_⟩
  · simp
  · norm_num [moment]
  · apply diagonal (by decide) id
    · intro t _ _
      exact Or.inl (by rw [one_mul]; rfl)
    · intro t ht ht'
      have ht1 : t = 1 := by omega
      subst t
      have h : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      norm_num [score, wave, h]

/- The decimal leading inequality is local in Twist.Decimal. Repeat its proof here. -/
private theorem leading_decimal {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 5)
    (x : ℝ) (hx : x = Real.pi * t / 5) :
    Real.cos x * (1 - Real.cos x) + Real.cos (3 * x) * (1 - Real.cos (3 * x)) <
      -(t : ℝ) ^ 2 / 45 := by
  have ha := Real.cos_pi_div_five
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hb : Real.cos (2 * (Real.pi / 5)) = (Real.sqrt 5 - 1) / 4 := by
    rw [Real.cos_two_mul, ha]
    nlinarith
  have h3 : Real.cos (3 * (Real.pi / 5)) = -((Real.sqrt 5 - 1) / 4) := by
    rw [show 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) by ring, Real.cos_pi_sub, hb]
  have h4 : Real.cos (4 * (Real.pi / 5)) = -((1 + Real.sqrt 5) / 4) := by
    rw [show 4 * (Real.pi / 5) = Real.pi - (Real.pi / 5) by ring, Real.cos_pi_sub, ha]
  interval_cases t <;> norm_num at hx ⊢
  · rw [show x = Real.pi / 5 by linarith, ha, h3]
    nlinarith only [hs]
  · rw [show 3 * x = Real.pi / 5 + Real.pi by linarith, Real.cos_add_pi, ha,
      show x = 2 * (Real.pi / 5) by linarith, hb]
    nlinarith only [hs]
  · rw [show 3 * x = 2 * Real.pi - Real.pi / 5 by linarith, Real.cos_two_pi_sub, ha,
      show x = 3 * (Real.pi / 5) by linarith, h3]
    nlinarith only [hs]
  · rw [show 3 * x = 2 * (Real.pi / 5) + 2 * Real.pi by linarith, Real.cos_add_two_pi, hb,
      show x = 4 * (Real.pi / 5) by linarith, h4]
    nlinarith only [hs]
  · rw [show 3 * x = Real.pi + 2 * Real.pi by linarith, Real.cos_add_two_pi,
      show x = Real.pi by linarith, Real.cos_pi]
    norm_num


theorem certificate10 : Robust 10 1 (200 / 99) {1, 3} := by
  refine ⟨by decide, by norm_num, by decide, by decide, ?_, ?_, ?_⟩
  · simp
  · norm_num [moment]
  · apply diagonal (by decide) id
    · intro t _ _
      exact Or.inl (by rw [one_mul]; rfl)
    · intro t ht ht'
      have hm := leading_decimal ht ht' _ rfl
      norm_num [score, wave]
      rw [show 2 * Real.pi * t / 10 = Real.pi * t / 5 by ring,
          show 2 * Real.pi * (3 * t) / 10 = 3 * (Real.pi * t / 5) by ring]
      nlinarith only [hm, sq_nonneg (t : ℝ)]

end Twist.Gadget
