/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153ConditionalFastDefect

public import LeanPool.ThreeFourStateParity.FourState.C153SlowBernoulliPower
/-! # The second term of (D.8) and the full physical uniform upper bound -/

@[expose] public section

noncomputable section
open scoped lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

/-- The exact stationary Bernoulli parameter in (22). -/
def familyP (s : ℝ≥0) : ℝ := (s : ℝ) / ((s : ℝ) + ((s ^ 3 : ℝ≥0) : ℝ))

theorem familyP_eq {s : ℝ≥0} (hs : 0 < s) :
    familyP s = 1 / (1 + (s : ℝ) ^ 2) := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  unfold familyP
  push_cast
  field_simp

private theorem familyP_nonneg (s : ℝ≥0) : 0 ≤ familyP s := by
  unfold familyP
  positivity

private theorem familyP_le_one {s : ℝ≥0} (hs : 0 < s) : familyP s ≤ 1 := by
  rw [familyP_eq hs]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem familyU_le {s : ℝ≥0} (hs : 0 < s) :
    familyP s * (1 - familyP s) ≤ 1 / (s : ℝ) ^ 2 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  calc
    _ ≤ familyP s * 1 := mul_le_mul_of_nonneg_left
      (sub_le_self _ (familyP_nonneg s)) (familyP_nonneg s)
    _ = familyP s := mul_one _
    _ ≤ _ := by
      rw [familyP_eq hs]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (le_add_of_nonneg_left (by norm_num))

/-- The second contribution of (D.8) on the true fast and slow factor laws.
The shared-bit proof yields an ℓ¹ constant 8u/b, hence the sharper
TV constant 4u/b for every positive integral time. -/
theorem second_D8_sharp {s : ℝ≥0} (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    ‖conv (oneStepPower n)
      (fastLaw s (s ^ 3) (n : ℝ≥0) - convPower (fastLaw s (s ^ 3) 1) n)‖ / 2 ≤
      4 * (familyP s * (1 - familyP s)) / b₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  let a := s + s ^ 3
  let p := familyP s
  let u := p * (1 - p)
  let g := oneStepPower (k + 1)
  have hu : 0 ≤ u := mul_nonneg (familyP_nonneg s) (sub_nonneg.mpr (familyP_le_one hs))
  have hd := smooth_fast_defect a (familyP_nonneg s) (familyP_le_one hs) k g
  have hdf := slowPower_second_bound (k + 1)
  have hden : 0 < (k : ℝ) + 2 := by positivity
  have hfrac : (k : ℝ) / ((k : ℝ) + 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
  change ‖conv g (poissonReset (a * ((k + 1 : ℕ) : ℝ≥0)) p -
      convPower (poissonReset (a * 1) p) (k + 1))‖ / 2 ≤ _
  rw [mul_one]
  calc
    _ ≤ (u * ((k : ℝ) * ‖diff (diff g)‖)) / 2 := div_le_div_of_nonneg_right hd (by norm_num)
    _ ≤ (u * ((k : ℝ) * (8 / (b₀ * ((k : ℝ) + 2))))) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hu
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa [g, Nat.cast_succ, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hdf
    _ = (4 * u / b₀) * ((k : ℝ) / ((k : ℝ) + 2)) := by
      have hb : b₀ ≠ 0 := ne_of_gt b₀_pos
      field_simp
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hfrac
      (div_nonneg (mul_nonneg (by norm_num) hu) b₀_pos.le)).trans_eq (mul_one _)

/-- The manuscript's second contribution bound, with its printed constant.
It follows from the stronger bound without invoking the Wiener square-root
expansion. -/
theorem second_D8_term {s : ℝ≥0} (hs : 6 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    ‖conv (oneStepPower n)
      (fastLaw s (s ^ 3) (n : ℝ≥0) - convPower (fastLaw s (s ^ 3) 1) n)‖ / 2 ≤
      24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2) := by
  have hs₀ : 0 < s := (by norm_num : 0 < (6 : ℝ≥0)).trans_le hs
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs₀
  have hπ := Real.pi_pos
  refine (second_D8_sharp hs₀ n ((by decide : 0 < (2 : ℕ)).trans_le hn)).trans ?_
  calc
    _ ≤ 4 * (1 / (s : ℝ) ^ 2) / b₀ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (familyU_le hs₀) (by norm_num)) b₀_pos.le
    _ = 2 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2) := by
      unfold b₀ a₀
      rw [Real.exp_neg]
      have he := Real.exp_pos Real.pi
      field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith [Real.exp_nonneg Real.pi]) (by positivity)

/-- The actual displacement of the independent slow and fast components of
(22). Both component semigroups are verified against their marked generators. -/
def jointLaw (s t : ℝ≥0) : Mass :=
  conv (slowLaw t) (fastLaw s (s ^ 3) t)

theorem convPower_conv (f g : Mass) (n : ℕ) :
    convPower (conv f g) n = conv (convPower f n) (convPower g n) := by
  simp only [convPower_ring]
  change fromRing ((asRing f * asRing g) ^ n) =
    fromRing (asRing f ^ n * asRing g ^ n)
  exact congrArg fromRing (mul_pow (asRing f) (asRing g) n)

/-- The exact signed split (D.8) for the physical independent-product law. -/
theorem D8_endpoint_split (s : ℝ≥0) (n : ℕ) :
    jointLaw s (n : ℝ≥0) - convPower (jointLaw s 1) n =
      conv (fastLaw s (s ^ 3) (n : ℝ≥0)) (slowLaw (n : ℝ≥0) - oneStepPower n) +
      conv (oneStepPower n)
        (fastLaw s (s ^ 3) (n : ℝ≥0) - convPower (fastLaw s (s ^ 3) 1) n) := by
  rw [jointLaw, jointLaw, convPower_conv, ← slow_power_eq, conv_sub_right, conv_sub_right,
    conv_comm (fastLaw s (s ^ 3) (n : ℝ≥0)) (slowLaw (n : ℝ≥0)),
    conv_comm (fastLaw s (s ^ 3) (n : ℝ≥0)) (oneStepPower n)]
  abel

/-- The complete uniform upper estimate (20) at every positive integer
observation n≥2. Theorem 6's sharp lower bound, winding, gap, and parity
limit are separate claims and are not asserted here. -/
theorem D8_total_variation_upper {s : ℝ≥0} (hs : 6 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    tv (jointLaw s (n : ℝ≥0)) (convPower (jointLaw s 1) n) ≤
      (5 * Real.pi / 16 + 15 / 32) / (s : ℝ) +
        24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2) := by
  rw [tv, D8_endpoint_split]
  calc
    _ ≤ (_ + _) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ = _ / 2 + _ / 2 := by ring
    _ ≤ _ := add_le_add (first_D8_term hs n hn) (second_D8_term hs n hn)

end C153.FastDefect
