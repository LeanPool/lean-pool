/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Quantitative
public import LeanPool.OrdinaryChowla.LinearForms.Phase
public import LeanPool.OrdinaryChowla.Progressions.Fourier.RectangularGridCharacter
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Testing the sieve discrepancy against a real polynomial phase

Every pair in a half-period window with a prescribed cyclic difference
has the same lifted difference. Taking a multiplicative derivative
therefore lowers the polynomial degree on the actual support. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

/-- The standard period-one character of a real argument. -/
def ePhase (x : ℝ) : ℂ := CircleFourier.character x

@[simp] lemma ePhase_zero : ePhase 0 = 1 := by simp [ePhase]
@[simp] lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := CircleFourier.norm_character _

lemma ePhase_sub (x y : ℝ) : ePhase (x - y) = ePhase x * star (ePhase y) := by
  rw [ePhase, AddCircle.coe_sub, sub_eq_add_neg, CircleFourier.character_add,
    CircleFourier.character_neg]
  rfl

private lemma lower_degree {j : ℕ} {F : Polynomial ℝ} (hf : F.natDegree ≤ j + 1)
    (h : ℝ) : (F - taylor h F).natDegree ≤ j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  rcases (show F.natDegree ≤ k by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt he,
      coeff_eq_zero_of_natDegree_lt ((natDegree_taylor F h).trans_lt he), sub_self]

variable {N M j P R : ℕ} [NeZero N]

private lemma supported_delta (hM : 2 * M ≤ N) (h : ZMod N) :
    ∃ d : ℝ, ∀ x : ZMod N, x.val < M → (x + h).val < M →
      ((x + h).val : ℝ) = (x.val : ℝ) + d := by
  by_cases he : ∃ y : ZMod N, y.val < M ∧ (y + h).val < M
  · obtain ⟨y, hy, hyh⟩ := he
    refine ⟨((y + h).val : ℝ) - y.val, ?_⟩
    intro x hx hxh
    have heq := LinearForms.window_pair_sums (a := 0) (Q := univ.filter
      (fun z : ZMod N => z.val < M)) hM
      (fun z hz => ⟨Nat.zero_le _, by simpa only [zero_add] using (mem_filter.mp hz).2⟩)
      (x + h) (mem_filter.mpr ⟨mem_univ _, hxh⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩)
      x (mem_filter.mpr ⟨mem_univ _, hx⟩) (y + h) (mem_filter.mpr ⟨mem_univ _, hyh⟩)
      (by abel)
    have hreal : ((x + h).val : ℝ) + y.val = x.val + ((y + h).val : ℝ) := by exact_mod_cast heq
    linarith only [hreal]
  · exact ⟨0, fun x hx hxh => False.elim (he ⟨x, hx, hxh⟩)⟩

theorem gowersNorm_polynomial (hM : 2 * M ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) (f : ZMod N → ℂ) (hs : ∀ x, M ≤ x.val → f x = 0) :
    gowersNorm (j + 1) (fun x => ePhase (F.eval x.val) * f x) =
      gowersNorm (j + 1) f := by
  induction j generalizing F f with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)]
    simp only [eval_C, gowersNorm_const_mul, norm_ePhase, one_mul]
  | succ j ih =>
    apply (pow_left_inj₀ (gowersNorm_nonneg (j + 1) _) (gowersNorm_nonneg (j + 1) _)
      (pow_ne_zero (j + 2) (by decide : (2 : ℕ) ≠ 0))).mp
    rw [gowersNorm_derivative, gowersNorm_derivative]
    refine expect_congr rfl fun h _ => ?_
    obtain ⟨d, hd⟩ := supported_delta hM h
    have he : multiplicativeDerivative (fun x => ePhase (F.eval x.val) * f x) h =
        fun x => ePhase ((F - taylor d F).eval x.val) * multiplicativeDerivative f h x := by
      funext x
      simp only [multiplicativeDerivative, star_mul]
      rcases lt_or_ge x.val M with hx | hx
      · rcases lt_or_ge (x + h).val M with hxh | hxh
        · rw [eval_sub, taylor_eval, ← hd x hx hxh, ePhase_sub]
          ring
        · simp [hs _ hxh]
      · simp [hs _ hx]
    rw [he, ih _ (lower_degree hf d) _ (by
      intro x hx
      simp only [multiplicativeDerivative, hs x hx, zero_mul])]

/-- Exact density factor for any prefix-supported summand. -/
theorem prefix_sum {a b : ℕ} (hb : b ≤ N) (f : ℕ → ℂ) :
    (∑ x : ZMod N, if x.val ∈ Ico a b then f x.val else 0) = ∑ n ∈ Ico a b, f n := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ he => ZMod.val_injective N he) ?_ (fun _ _ => rfl)
  intro n hn
  have he : (n : ZMod N).val = n := ZMod.val_natCast_of_lt ((mem_Ico.mp hn).2.trans_le hb)
  exact ⟨(n : ZMod N), mem_filter.mpr ⟨mem_univ _, he.symm ▸ hn⟩, he⟩

theorem polynomial_discrepancy {a b : ℕ} (hb : 2 * b ≤ N) (F : Polynomial ℝ)
    (hf : F.natDegree ≤ j) :
    ‖∑ n ∈ Ico a b, ePhase (F.eval n) * ((weight (j + 1) R P n : ℂ) - 1)‖ ≤
      (N : ℝ) * gowersNorm (j + 1) (fluctuation (j + 1) R P a b (N := N)) := by
  let f := fluctuation (j + 1) R P a b (N := N)
  have hs (x : ZMod N) (hx : b ≤ x.val) : f x = 0 := by
    simp [f, fluctuation, Nat.not_lt.mpr hx]
  have ht := norm_expect_le_gowersNorm j (fun x => ePhase (F.eval x.val) * f x)
  rw [gowersNorm_polynomial hb F hf f hs, Fintype.expect_eq_sum_div_card,
    ZMod.card, norm_div, Complex.norm_natCast, div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos N))] at ht
  rw [← prefix_sum (N := N) (by omega : b ≤ N)]
  refine le_of_eq_of_le (congrArg norm (sum_congr rfl fun x _ => ?_)) ht
  simp [f, fluctuation, mul_ite]

end Chowla.Sieve
