/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A graded triangular change of variable

A row of degree j has diagonal pʲ. Its coefficient in any column of
higher degree i is bounded by K pⁱ and has denominator dividing L.
Only the number J of degrees enters the exponent of the inverse bound. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

variable {ι : Type*} [Fintype ι]

/-- Each coordinate is bounded after rescaling by the appropriate power of the length. -/
def Smooth (d : ι → ℕ) (H E : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, |x i| * H ^ (d i) ≤ E

/-- Allowance for repeated substitution in the triangular system. -/
def expanded (J D : ℕ) (K E : ℝ) : ℝ := E * (1 + D * K) ^ (J + 1)

/-- Triangular map with specified diagonal powers and controlled higher-degree coefficients. -/
structure Triangle (d : ι → ℕ) (p L : ℕ) (K : ℝ)
    (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  row : ∀ i, ∃ c : ι → ℝ,
    (∀ k, d k ≤ d i → c k = 0) ∧
    (∀ k, Whole (L * c k)) ∧
    (∀ k, |c k| ≤ K * (p : ℝ) ^ (d k)) ∧
    (∀ x, f x i = (p : ℝ) ^ (d i) * x i + ∑ k, c k * x k)

variable {d : ι → ℕ} {p L J : ℕ} {K E H : ℝ}
  {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x : ι → ℝ}

omit [Fintype ι] in
lemma Smooth.mono {M : ℝ} (h : Smooth d H E x) (hm : 0 ≤ M) (hm' : M ≤ H) :
    Smooth d M E x := fun i => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm hm' _) (abs_nonneg _)).trans (h i)

omit [Fintype ι] in
lemma Smooth.abs (h : Smooth d H E x) (hh : 1 ≤ H) (i : ι) : |x i| ≤ E :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hh)).trans (h i)

lemma expanded_nonneg (J D : ℕ) (hk : 0 ≤ K) (he : 0 ≤ E) : 0 ≤ expanded J D K E := by
  unfold expanded
  positivity

theorem Triangle.smooth (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hh : 1 ≤ H) (hf : Smooth d H E (f x)) :
    Smooth d (p * H) (expanded J (Fintype.card ι) K E) x := by
  let B := 1 + (Fintype.card ι : ℝ) * K
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb' := zero_le_one.trans hb
  have hh' := zero_le_one.trans hh
  have descent (t : ℕ) : ∀ i, J + 1 ≤ d i + t → |x i| * (p * H) ^ (d i) ≤ E * B ^ t := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      obtain ⟨c, hz, _, hc, hout⟩ := h.row i
      have hterm (k : ι) : |c k * x k| * H ^ (d i) ≤ K * (E * B ^ t) := by
        rcases le_or_gt (d k) (d i) with hk' | hk'
        · rw [hz k hk', zero_mul, abs_zero, zero_mul]
          positivity
        · rw [abs_mul]
          calc
            _ ≤ K * (p : ℝ) ^ (d k) * |x k| * H ^ (d k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _))
                (pow_le_pow_right₀ hh hk'.le) (by positivity) (by positivity)
            _ = K * (|x k| * (p * H) ^ (d k)) := by rw [mul_pow]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih k (by omega)) hk
      have hsum : |∑ k, c k * x k| * H ^ (d i) ≤
          (Fintype.card ι : ℝ) * (K * (E * B ^ t)) := by
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
          (show 0 ≤ H ^ (d i) by positivity)).trans ?_
        rw [sum_mul]
        exact (sum_le_sum fun k _ => hterm k).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      have hdiag : |x i| * (p * H) ^ (d i) =
          |f x i - ∑ k, c k * x k| * H ^ (d i) := by
        rw [hout, add_sub_cancel_right, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        ring
      rw [hdiag]
      calc
        _ ≤ (|f x i| + |∑ k, c k * x k|) * H ^ (d i) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ E * B ^ t + (Fintype.card ι : ℝ) * (K * (E * B ^ t)) := by
          rw [add_mul]
          exact add_le_add ((hf i).trans (le_mul_of_one_le_right he (one_le_pow₀ hb))) hsum
        _ = E * B ^ (t + 1) := by rw [pow_succ]; unfold B; ring
  exact fun i => descent (J + 1) i (by omega)

theorem Triangle.injective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Injective f := by
  intro u v he
  have hz : Smooth d 1 0 (f (u - v)) := by
    rw [map_sub, he, sub_self]
    intro i
    simp
  have hx := h.smooth hd hk le_rfl le_rfl hz
  have hp' : (1 : ℝ) ≤ p * 1 := by simpa using (show (1 : ℝ) ≤ p by exact_mod_cast hp)
  apply sub_eq_zero.mp
  ext i
  have hi := hx.abs hp' i
  simpa [expanded] using hi

theorem Triangle.surjective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Surjective f :=
  LinearMap.injective_iff_surjective.mp (h.injective hd hp hk)

end Chowla.Transport
