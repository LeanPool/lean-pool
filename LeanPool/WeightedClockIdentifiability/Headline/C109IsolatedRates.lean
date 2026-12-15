/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The literal isolated positive family in C109 Appendix B.4. Index the
cycle length by `n + 3` and the number of edges along the complementary path
by `n + 2`. The path runs from the first controlled port to the second. -/

@[expose] public section

namespace C109IsolatedRates

/-- Half the unnormalized stationary mass of the second port. -/
noncomputable def d (n : ℕ) : ℝ := (2 ^ (n + 5))⁻¹
/-- Small forward rate on the first edge of the complementary path. -/
noncomputable def eps (n : ℕ) : ℝ := (2 ^ (2 * n + 6))⁻¹
/-- Common unnormalized stationary current on the path, oriented toward the second port. -/
noncomputable def pathCurrent (n : ℕ) : ℝ := -d n / (2 ^ (n + 2) - 1)
/-- Unnormalized stationary current along the chord from the first port to the second. -/
noncomputable def chordCurrent (n : ℕ) : ℝ := -d n / 2
/-- Rate along the chord from the first port to the second. -/
noncomputable def chordForward (n : ℕ) : ℝ := 3 * d n / 2
/-- Rate from the first port back to the sensor, chosen for the backward equation. -/
noncomputable def returnA (n : ℕ) : ℝ := (1 - chordForward n * (n + 2) - eps n) / (n + 3)
/-- Rate from the second port back to the sensor. -/
noncomputable def returnB (n : ℕ) : ℝ := n + 4
/-- Rate from the sensor to the first port, chosen for stationary balance there. -/
noncomputable def injectA (n : ℕ) : ℝ := returnA n + chordCurrent n + pathCurrent n
/-- Rate from the sensor to the second port, chosen for stationary balance there. -/
noncomputable def injectB (n : ℕ) : ℝ := 2 * d n * returnB n - chordCurrent n - pathCurrent n
/-- Forward rate on a path edge, with the first edge slowed to `eps n`. -/
noncomputable def forward (n i : ℕ) : ℝ := if i = 0 then eps n else 2

/-- Unnormalized vertex masses along the complementary path. The sensor mass
and the mass of the first port are both one. -/
noncomputable def mass (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => 2 ^ i * eps n - (2 ^ (i + 1) - 1) * pathCurrent n

/-- The backward potential decreases by one at each step of the path. -/
noncomputable def potential (n i : ℕ) : ℝ := (n : ℝ) + 3 - i

/-- The common column factor from the left-kernel recursion (B14). -/
noncomputable def tau (i : ℕ) : ℝ := (1 / 2) ^ i

theorem d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem pathCurrent_neg (n : ℕ) : pathCurrent n < 0 := by
  unfold pathCurrent
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (d_pos n))
    (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))

theorem chordCurrent_neg (n : ℕ) : chordCurrent n < 0 := by
  unfold chordCurrent
  linarith only [d_pos n]

private theorem length_mul_d_bound (n : ℕ) : ((n : ℝ) + 3) * d n ≤ 3 / 32 := by
  have h : ∀ k : ℕ, (k : ℝ) + 3 ≤ 3 * 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, show 0 ≤ (k : ℝ) by positivity]
  unfold d
  rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num, ← div_eq_mul_inv]
  have hden : 0 < (2 : ℝ) ^ n * 32 := by positivity
  apply (div_le_iff₀ hden).mpr
  linarith only [h n]

private theorem eps_bound (n : ℕ) : eps n ≤ 1 / 64 := by
  unfold eps
  have hm : (2 : ℝ)^6 ≤ 2 ^ (2 * n + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₀ : 0 < (2 : ℝ)^6 := by positivity
  have hr := inv_anti₀ h₀ hm
  norm_num at hr ⊢
  exact hr

theorem returnA_lower (n : ℕ) : 27 / 32 ≤ ((n : ℝ) + 3) * returnA n := by
  have hn : 0 < (n : ℝ) + 3 := by positivity
  have hA : chordForward n * ((n : ℝ) + 2) ≤ 9 / 64 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (n : ℝ) + 2 ≤ (n : ℝ) + 3 by linarith) (d_pos n).le
    unfold chordForward
    linarith only [hh, length_mul_d_bound n]
  have hscale : ((n : ℝ) + 3) * returnA n =
      1 - chordForward n * ((n : ℝ) + 2) - eps n := by
    unfold returnA
    field_simp
  rw [hscale]
  linarith only [hA, eps_bound n]

private theorem current_bound (n : ℕ) :
    ((n : ℝ) + 3) * (-chordCurrent n - pathCurrent n) ≤ 5 / 64 := by
  have hp : (2 : ℝ) ^ 2 ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp' : (3 : ℝ) ≤ 2 ^ (n + 2) - 1 := by linarith
  have hP : -pathCurrent n ≤ d n / 3 := by
    unfold pathCurrent
    rw [neg_div, neg_neg]
    exact div_le_div_of_nonneg_left (d_pos n).le (by norm_num) hp'
  have hm := mul_le_mul_of_nonneg_left hP (show 0 ≤ (n : ℝ) + 3 by positivity)
  unfold chordCurrent
  linarith only [hm, length_mul_d_bound n]

theorem returnA_pos (n : ℕ) : 0 < returnA n := by
  have hp : 0 < ((n : ℝ) + 3) * returnA n := lt_of_lt_of_le (by norm_num) (returnA_lower n)
  exact pos_of_mul_pos_right hp (by positivity)

theorem returnB_pos (n : ℕ) : 0 < returnB n := by unfold returnB; positivity

theorem injectA_pos (n : ℕ) : 0 < injectA n := by
  have hp : 0 < ((n : ℝ) + 3) * injectA n := by
    unfold injectA
    linarith only [returnA_lower n, current_bound n]
  exact pos_of_mul_pos_right hp (by positivity)

theorem injectB_pos (n : ℕ) : 0 < injectB n := by
  unfold injectB
  have hb := mul_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) (d_pos n)) (returnB_pos n)
  linarith only [hb, chordCurrent_neg n, pathCurrent_neg n]

theorem chordForward_pos (n : ℕ) : 0 < chordForward n := by
  unfold chordForward
  linarith only [d_pos n]

theorem forward_pos (n i : ℕ) : 0 < forward n i := by
  unfold forward
  split
  · exact eps_pos n
  · norm_num

theorem mass_pos (n i : ℕ) : 0 < mass n i := by
  cases i with
  | zero => norm_num [mass]
  | succ i =>
    simp only [mass]
    have hpos := mul_pos (pow_pos (by norm_num : 0 < (2 : ℝ)) i) (eps_pos n)
    have hk : 0 < (2 : ℝ) ^ (i + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    linarith only [hpos, mul_neg_of_pos_of_neg hk (pathCurrent_neg n)]

theorem path_flux (n i : ℕ) :
    mass n i * forward n i - mass n (i + 1) = pathCurrent n := by
  cases i with
  | zero => norm_num [mass, forward]
  | succ i =>
    simp only [mass, forward, Nat.succ_ne_zero, ite_false]
    rw [pow_succ (2 : ℝ) (i + 1), pow_succ (2 : ℝ) i]
    ring

private theorem eps_endpoint (n : ℕ) : (2 : ℝ) ^ (n + 1) * eps n = d n := by
  unfold eps d
  have h : 2 * n + 6 = (n + 1) + (n + 5) := by omega
  rw [h, pow_add (2 : ℝ) (n + 1) (n + 5)]
  field_simp

theorem endpoint_mass (n : ℕ) : mass n (n + 2) = 2 * d n := by
  have hn : 0 < (2 : ℝ) ^ (n + 2) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  change (2 : ℝ) ^ (n + 1) * eps n - (2 ^ (n + 2) - 1) * pathCurrent n = _
  rw [eps_endpoint]
  unfold pathCurrent
  field_simp
  ring

theorem chord_flux (n : ℕ) :
    mass n 0 * chordForward n - mass n (n + 2) = chordCurrent n := by
  rw [endpoint_mass]
  simp only [mass, one_mul, chordForward, chordCurrent]
  ring

theorem spoke_fluxes (n : ℕ) :
    injectA n - mass n 0 * returnA n = chordCurrent n + pathCurrent n ∧
    injectB n - mass n (n + 2) * returnB n = -chordCurrent n - pathCurrent n := by
  rw [endpoint_mass]
  simp only [mass, one_mul, injectA, injectB]
  constructor <;> ring

theorem potential_step (n i : ℕ) : potential n (i + 1) - potential n i = -1 := by
  simp only [potential, Nat.cast_add, Nat.cast_one]
  ring

theorem left_backward (n : ℕ) :
    returnA n * potential n 0 +
      chordForward n * (potential n 0 - potential n (n + 2)) +
      forward n 0 * (potential n 0 - potential n 1) = 1 := by
  simp only [potential, Nat.cast_zero, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat,
    forward, ite_true, returnA]
  have hn : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem right_backward (n : ℕ) :
    returnB n * potential n (n + 2) + (potential n (n + 2) - potential n 0) +
      (potential n (n + 2) - potential n (n + 1)) = 1 := by
  simp only [potential, returnB, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem interior_backward (n i : ℕ) :
    forward n (i + 1) * (potential n (i + 1) - potential n (i + 2)) +
      (potential n (i + 1) - potential n i) = 1 := by
  simp only [potential, forward, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  ring

theorem tau_pos (i : ℕ) : 0 < tau i := by unfold tau; positivity

theorem tau_injective : Function.Injective tau :=
  (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).injective

theorem tau_step (n i : ℕ) : tau (i + 1) * forward n (i + 1) = tau i := by
  simp only [tau, forward, Nat.succ_ne_zero, ite_false, pow_succ]
  ring

theorem seed_affinity (n : ℕ) :
    chordForward n / (eps n * (2 : ℝ) ^ (n + 1)) = 3 / 2 := by
  rw [mul_comm (eps n), eps_endpoint]
  unfold chordForward
  field_simp [ne_of_gt (d_pos n)]

end C109IsolatedRates

end
