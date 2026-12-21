/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.RandomWalk.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.KPZDirectedLandscape.RandomWalk.Counting
import LeanPool.KPZDirectedLandscape.RandomWalk.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Simple random walk: Gaussian bounds

Gaussian upper bounds for `p_m(z)` with one pair of constants for both parities, and the lower
bound for the even return probability.

Origin: Run 009 (binomial estimates), Run 063 (L1), Run 084 (pos_L1), Run 087 (restated for
`RandomWalk` and audited; split by the intake assembly from the two-export `pos_L1`, this item
being its first export, `walkProbability_gaussian_bounds`, byte for byte).
-/

public section

namespace RandomWalk

open scoped BigOperators in
private lemma position_self (m : ℕ) (e : Fin m → Bool) :
    walkPosition e m = ∑ j, (if e j then (1 : ℤ) else -1) := by
  unfold walkPosition
  congr 1
  ext j
  simp

private lemma position_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    walkPosition (Fin.append x y) (a + b) = walkPosition x a + walkPosition y b := by
  rw [position_self, position_self, position_self, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

open scoped BigOperators in
private lemma indicator_sum (m : ℕ) (z : ℤ) :
    (∑ e : Fin m → Bool, if walkPosition e m = z then (1 : ℝ) else 0) =
      walkProbability m z * (2 : ℝ) ^ m := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold walkProbability
  rw [div_mul_cancel₀ _ (by positivity)]

open scoped BigOperators in
private lemma append_sum (a b : ℕ) (z : ℤ) :
    walkProbability (a + b) z * (2 : ℝ) ^ (a + b) =
      ∑ x : Fin a → Bool, ∑ y : Fin b → Bool,
        if walkPosition x a + walkPosition y b = z then (1 : ℝ) else 0 := by
  rw [← indicator_sum]
  have h := (Fin.appendEquiv (α := Bool) a b).sum_comp
    (fun e => if walkPosition e (a + b) = z then (1 : ℝ) else 0)
  change (∑ p : (Fin a → Bool) × (Fin b → Bool),
    if walkPosition (Fin.append p.1 p.2) (a + b) = z then (1 : ℝ) else 0) = _ at h
  rw [Fintype.sum_prod_type] at h
  simpa only [position_append] using h.symm

open scoped BigOperators in
private lemma endpoint_event_sum_le {a b : ℕ} (hb : 1 ≤ b) (z : ℤ)
    (P : (Fin a → Bool) → Prop) [DecidablePred P] :
    (∑ x : Fin a → Bool, ∑ y : Fin b → Bool,
      if walkPosition x a + walkPosition y b = z ∧ P x then (1 : ℝ) else 0) ≤
      ((Finset.univ.filter P).card : ℝ) * (Real.sqrt b)⁻¹ * (2 : ℝ) ^ b := by
  classical
  have hrow (x : Fin a → Bool) :
      (∑ y : Fin b → Bool,
        if walkPosition x a + walkPosition y b = z ∧ P x then (1 : ℝ) else 0) ≤
        if P x then (Real.sqrt b)⁻¹ * (2 : ℝ) ^ b else 0 := by
    by_cases hx : P x
    · simp only [hx, and_true, ite_true]
      have heq (y : Fin b → Bool) :
          (if walkPosition x a + walkPosition y b = z then (1 : ℝ) else 0) =
            if walkPosition y b = z - walkPosition x a then 1 else 0 := by
        have hc : walkPosition x a + walkPosition y b = z ↔
            walkPosition y b = z - walkPosition x a := by omega
        simp only [hc]
      simp_rw [heq]
      rw [indicator_sum]
      exact mul_le_mul_of_nonneg_right (walkProbability_le_inv_sqrt hb _) (by positivity)
    · simp [hx]
  calc _ ≤ ∑ x : Fin a → Bool, if P x then (Real.sqrt b)⁻¹ * (2 : ℝ) ^ b else 0 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

open scoped BigOperators in
private lemma split_bound {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℤ) :
    walkProbability (a + b) z ≤
      (Real.sqrt b)⁻¹ * (2 * Real.exp (-((|(z : ℝ)| / 2) ^ 2) / (2 * a))) +
      (Real.sqrt a)⁻¹ * (2 * Real.exp (-((|(z : ℝ)| / 2) ^ 2) / (2 * b))) := by
  classical
  let P : (Fin a → Bool) → Prop := fun x => |(z : ℝ)| / 2 ≤ |(walkPosition x a : ℝ)|
  let Q : (Fin b → Bool) → Prop := fun y => |(z : ℝ)| / 2 ≤ |(walkPosition y b : ℝ)|
  have hind (x : Fin a → Bool) (y : Fin b → Bool) :
      (if walkPosition x a + walkPosition y b = z then (1 : ℝ) else 0) ≤
        (if walkPosition x a + walkPosition y b = z ∧ P x then 1 else 0) +
        (if walkPosition y b + walkPosition x a = z ∧ Q y then 1 else 0) := by
    by_cases h : walkPosition x a + walkPosition y b = z
    · have hr : (walkPosition x a : ℝ) + (walkPosition y b : ℝ) = z := by exact_mod_cast h
      have hpq : P x ∨ Q y := by
        dsimp [P, Q]
        have ht := abs_add_le (walkPosition x a : ℝ) (walkPosition y b : ℝ)
        rw [hr] at ht
        by_contra hn
        push Not at hn
        linarith [hn.1, hn.2]
      have h' : walkPosition y b + walkPosition x a = z := by omega
      rcases hpq with hp | hq
      · by_cases hq : Q y <;> simp [h, h', hp, hq]
      · by_cases hp : P x <;> simp [h, h', hp, hq]
    · have h' : ¬ walkPosition y b + walkPosition x a = z := by omega
      simp [h, h']
  have hsum : walkProbability (a + b) z * (2 : ℝ) ^ (a + b) ≤
      ((Finset.univ.filter P).card : ℝ) * (Real.sqrt b)⁻¹ * (2 : ℝ) ^ b +
      ((Finset.univ.filter Q).card : ℝ) * (Real.sqrt a)⁻¹ * (2 : ℝ) ^ a := by
    rw [append_sum]
    calc _ ≤ ∑ x : Fin a → Bool, ∑ y : Fin b → Bool,
          ((if walkPosition x a + walkPosition y b = z ∧ P x then (1 : ℝ) else 0) +
          (if walkPosition y b + walkPosition x a = z ∧ Q y then 1 else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hind x y
      _ = (∑ x : Fin a → Bool, ∑ y : Fin b → Bool,
            if walkPosition x a + walkPosition y b = z ∧ P x then (1 : ℝ) else 0) +
          (∑ y : Fin b → Bool, ∑ x : Fin a → Bool,
            if walkPosition y b + walkPosition x a = z ∧ Q y then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      _ ≤ _ := add_le_add (endpoint_event_sum_le hb z P) (endpoint_event_sum_le ha z Q)
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hnorm : walkProbability (a + b) z ≤
      (Real.sqrt b)⁻¹ * (((Finset.univ.filter P).card : ℝ) / 2 ^ a) +
      (Real.sqrt a)⁻¹ * (((Finset.univ.filter Q).card : ℝ) / 2 ^ b) := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2 ^ (a + b) by positivity)).mp
    calc walkProbability (a + b) z * (2 : ℝ) ^ (a + b) ≤ _ := hsum
      _ = _ := by rw [pow_add]; field_simp [h2a.ne', h2b.ne']
  have htaila := card_le_abs_walkPosition_div_le ha (show (0 : ℝ) ≤ |(z : ℝ)| / 2 by positivity)
  have htailb := card_le_abs_walkPosition_div_le hb (show (0 : ℝ) ≤ |(z : ℝ)| / 2 by positivity)
  exact hnorm.trans (add_le_add
    (mul_le_mul_of_nonneg_left htaila (by positivity))
    (mul_le_mul_of_nonneg_left htailb (by positivity)))

private lemma inv_sqrt_compare {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (hma : m ≤ 4 * a) :
    (Real.sqrt a)⁻¹ ≤ 2 * (Real.sqrt m)⁻¹ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hsa := Real.sqrt_pos.mpr har
  have hsm := Real.sqrt_pos.mpr hmr
  have hs : Real.sqrt m ≤ 2 * Real.sqrt a := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    have hma' : (m : ℝ) ≤ 4 * a := by exact_mod_cast hma
    nlinarith [Real.sq_sqrt har.le]
  apply (mul_le_mul_iff_left₀ (mul_pos hsa hsm)).mp
  field_simp [hsa.ne', hsm.ne']
  nlinarith

private lemma exp_compare {m a : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (z : ℤ) :
    Real.exp (-((|(z : ℝ)| / 2) ^ 2) / (2 * a)) ≤
      Real.exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2 / m) := by
  apply Real.exp_le_exp.mpr
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le har (by exact_mod_cast ham)
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a) hmr).mpr
  rw [div_pow, sq_abs]
  have hamr : (a : ℝ) ≤ m := by exact_mod_cast ham
  nlinarith [sq_nonneg (z : ℝ), mul_nonneg (sq_nonneg (z : ℝ)) (sub_nonneg.mpr hamr)]

private lemma large_time_bound {m : ℕ} (hm : 2 ≤ m) (z : ℤ) :
    walkProbability m z ≤ 16 * (Real.sqrt m)⁻¹ *
      Real.exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2 / m) := by
  let a := m / 2
  let b := m - a
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b, a]; omega
  have hab : a + b = m := by dsimp [b, a]; omega
  have ham : a ≤ m := by omega
  have hbm : b ≤ m := by omega
  have hma : m ≤ 4 * a := by dsimp [a]; omega
  have hmb : m ≤ 4 * b := by dsimp [b, a]; omega
  have hsplit := split_bound ha hb z
  rw [hab] at hsplit
  have hsma := inv_sqrt_compare (by omega) ha hma
  have hsmb := inv_sqrt_compare (by omega) hb hmb
  have hea := exp_compare ha ham z
  have heb := exp_compare hb hbm z
  calc walkProbability m z ≤ _ := hsplit
    _ ≤ (2 * (Real.sqrt m)⁻¹) * (2 * Real.exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2 / m)) +
        (2 * (Real.sqrt m)⁻¹) * (2 * Real.exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2 / m)) := by
      exact add_le_add
        (mul_le_mul hsmb (mul_le_mul_of_nonneg_left hea (by norm_num)) (by positivity) (by
          positivity))
        (mul_le_mul hsma (mul_le_mul_of_nonneg_left heb (by norm_num)) (by positivity) (by
          positivity))
    _ ≤ _ := by
      have hp : 0 ≤ (Real.sqrt m)⁻¹ * Real.exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2 / m) := by positivity
      nlinarith

/-- There are `c, C > 0` such that `p_m(z) ≤ C m^{-1/2} e^{-c z²/m}` for every `m ≥ 1` and every
`z`, and `c m^{-1/2} ≤ p_m(0)` for every even `m ≥ 2`. -/
theorem walkProbability_gaussian_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (m : ℕ) (z : ℤ), 1 ≤ m →
        walkProbability m z ≤ C * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ))) ∧
      (∀ m : ℕ, 2 ≤ m → Even m → c * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ walkProbability m 0) := by
  refine ⟨1 / 8, 16, by norm_num, by norm_num, ?_, ?_⟩
  · intro m z hm
    rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow]
    by_cases hm2 : 2 ≤ m
    · exact large_time_bound hm2 z
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hz : |z| ≤ (1 : ℤ)
      · have hz' : |(z : ℝ)| ≤ 1 := by exact_mod_cast hz
        have hzsq : (z : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hz'
        have hexp := Real.add_one_le_exp (-(1 / 8 : ℝ) * (z : ℝ) ^ 2)
        have hp := walkProbability_le_inv_sqrt (by omega : 1 ≤ (1 : ℕ)) z
        norm_num only [Nat.cast_one, Real.sqrt_one, inv_one, mul_one, div_one] at hp ⊢
        nlinarith
      · rw [walkProbability_eq_choose]
        simp only [Nat.cast_one, hz, false_and, ite_false]
        positivity
  · intro m hm he
    rw [Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow]
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
    have hs : Real.sqrt Real.pi ≤ 8 := by
      apply (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 8)).mpr
      linarith [Real.pi_lt_four]
    have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    calc
      (1 / 8 : ℝ) * (Real.sqrt m)⁻¹ ≤ (Real.sqrt Real.pi)⁻¹ * (Real.sqrt m)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hsm.le)
        simpa only [one_div] using (inv_le_inv₀ (by norm_num : (0 : ℝ) < 8) hsp).mpr hs
      _ = (Real.sqrt (Real.pi * m))⁻¹ := by rw [Real.sqrt_mul Real.pi_pos.le, mul_inv_rev]; ring
      _ ≤ walkProbability m 0 := inv_sqrt_pi_mul_le_walkProbability_zero hm he

end RandomWalk

end
