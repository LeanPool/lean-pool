/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.QuarticRank

/-!
# Rank conditions for quintics with a common quadratic factor
-/

@[expose] public section

noncomputable section
namespace Conic
namespace Five

/-- Cubic polynomial testing singularity of the first quintic coefficient block. -/
def D (a b c : ℝ) :=
  15 * a ^ 3 + 35 * a ^ 2 * b + 35 * a ^ 2 * c + 13 * a * b ^ 2 + 62 * a * b * c + 13 * a * c ^ 2+
    b ^ 3 + 7 * b ^ 2 * c + 7 * b * c ^ 2 + c ^ 3
theorem swap (a b c : ℝ) : D a b c = D a c b := by unfold D; ring

/-- Sum and product equations for the two normalized cone coefficients. -/
def Roots (a b : ℝ) := (a + b) ^ 2 = 2 * (a + b) + 7 ∧ a * b= -7 * (a + b) - 13

theorem simultaneous {a b : ℝ} (hab : a ≠ b) :
    D a b 1 = 0 ∧ D b a 1 = 0 ↔ Roots a b := by
  let Q := 14 * (a + b) ^ 2 + 28 * (a + b) + 8 * a * b + 6
  have diff : D a b 1 - D b a 1 = (a - b) * Q := by unfold Q D; ring
  have plus : D a b 1 + D b a 1 - 5 * Q =
    4 * (4 * (a + b) + 1) * ((a + b) ^ 2 - 2 * (a + b) - 7) := by
    unfold Q D; ring
  constructor
  · rintro ⟨h, h'⟩
    have hq : Q = 0 :=
      (mul_eq_zero.mp (show (a - b) * Q = 0 by linarith)).resolve_left (sub_ne_zero.mpr hab)
    have h₀ : 4 * (4 * (a + b) + 1) ≠ 0 := by
      intro he
      unfold Q at hq
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab),
        show (4 * (a + b) + 1) ^ 2 = 0 by rw [show 4 * (a + b) + 1 = 0 by linarith]; norm_num]
    have hs :=
      (mul_eq_zero.mp (show 4 * (4 * (a + b) + 1) *
        ((a + b) ^ 2 - 2 * (a + b) - 7) = 0 by linarith)).resolve_left h₀
    unfold Q at hq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, hp⟩
    have hq : Q = 0 := by unfold Q; linarith
    rw [hq, mul_zero] at diff
    rw [show (a + b) ^ 2 - 2 * (a + b) - 7 = 0 by linarith, mul_zero] at plus
    constructor <;> linarith

theorem Roots.lower {a b : ℝ} (h : Roots a b) : -183 / 100 < a + b := by
  by_contra! h'
  nlinarith [h.1, sq_nonneg (a + b + 183 / 100)]

theorem Roots.neg {a b : ℝ} (h : Roots a b) : a * b < 0 := by linarith [h.lower, h.2]

theorem Roots.factors {a b : ℝ} (h : Roots a b) :
    3 * a + b + 5 ≠ 0 ∧ 3 * b + a + 5 ≠ 0 := by
  have e : (3 * a + b + 5) * (3 * b + a + 5) < 0 := by nlinarith [h.1, h.2, h.lower]
  exact ⟨left_ne_zero_of_mul e.ne, right_ne_zero_of_mul e.ne⟩

theorem normalized {a b c : ℝ} (s : Simple a b c) (h : D a b c = 0) (h' : D b a c = 0) :
    Roots (a / c) (b / c) := by
  have hn := s.nc
  apply (simultaneous (show a / c ≠ b / c from fun e => s.ab ((div_left_inj₀ hn).mp e))).mp
  unfold D at h h' ⊢
  constructor <;> field_simp <;> linarith

theorem opposite {a b c : ℝ} (s : Simple a b c) (h : D a b c = 0) (h' : D b a c = 0) :
    a * b < 0 := by
  have hn := (normalized s h h').neg
  rw [div_mul_div_comm] at hn
  exact (div_lt_iff₀ (mul_self_pos.mpr s.nc)).mp hn |>.trans_le (by simp)

theorem no_three {a b c : ℝ} (s : Simple a b c) (h : D a b c = 0) (h' : D b a c = 0)
    (h'' : D c a b = 0) : False := by
  have ab := opposite s h h'
  have ac := opposite (show Simple a c b from ⟨s.na, s.nc, s.nb, s.ac, s.ab, s.bc.symm⟩)
    ((swap a c b).trans h) h''
  have bc := opposite (show Simple b c a from ⟨s.nb, s.nc, s.na, s.bc, s.ab.symm, s.ac.symm⟩)
    ((swap b c a).trans h') ((swap c b a).trans h'')
  nlinarith only [mul_pos_of_neg_of_neg ab ac, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero s.na) bc]

theorem nonzero_trace {a b c : ℝ} (s : Simple a b c) (h : D a b c = 0) : a + b + c ≠ 0 := by
  intro eq
  have h₁ : a + 2 * b ≠ 0 := by intro e; exact s.bc (by linarith)
  have he : -8 * a * (a + 2 * b) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) s.na) (pow_ne_zero _ h₁)
  unfold D at h
  rw [show c = -a - b by linarith] at h
  exact he (by linarith)
end Five
end Conic
end
