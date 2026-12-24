/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LinearForms.Field
public import LeanPool.OrdinaryChowla.LinearForms.Integer
public import LeanPool.OrdinaryChowla.Sieve.Limit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A prime-weighted sample on an integer window

Starting positions are normalized on range P and the comparison word
uses the intrinsic integer cube norm on [0,P). The other arguments are
nonnegative and only need to be smaller than the field characteristic.
-/

@[expose] public section
noncomputable section

/-! ## Squaring before prime majorization

In the square, the two starting points differ by a new parameter d.
At fixed d both occurrences of a slope combine into a single bounded
function. Thus a k-term sample needs only the k-th Gowers norm of
the unbounded sieve discrepancy.
-/

section

open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

section Ring
variable {K : Type*} [CommRing K] [Fintype K] {k : ℕ}

/-- Mean over the base point of the product at dilates of the fixed shifts. -/
def progression (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v, ∏ i, F i (v + h i * p)

lemma progression_bound_one (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : K) :
    ‖progression h F p‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro v _
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i _

private lemma sq_complex (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
  change _ = a * starRingEnd ℂ a
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem progression_square (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) :
    ((‖progression h F p‖^2 : ℝ) : ℂ) =
    𝔼 d, progression h (fun i => multiplicativeDerivative (F i) d) p := by
  let v (x : K) := ∏ i, F i (x + h i * p)
  rw [sq_complex]
  change (𝔼 x, v x) * star (𝔼 x, v x) = _
  rw [← gowersMoment_one]
  change (𝔼 d, 𝔼 x, v x * star (v (x + d))) = _
  refine expect_congr rfl fun d _ => expect_congr rfl fun x _ => ?_
  change v x * (starRingEnd ℂ) (v (x + d)) = _
  unfold v
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [multiplicativeDerivative, starRingEnd_apply, add_right_comm x d]

theorem progression_square_test (hk : 0 < k) (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (b : K → ℂ) :
    ‖𝔼 p, b p * ((‖progression h F p‖^2 : ℝ) : ℂ)‖ ≤ gowersNorm k b := by
  simp only [progression_square, mul_expect]
  rw [expect_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro d _
  simp only [progression, mul_expect]
  apply progression_bound hk
  intro i x
  rw [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF i x)).trans (hF i _)

end Ring

section Field
variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem unweighted_square (h : Fin (k + 1) → K) (F : Fin (k + 1) → K → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 p, ‖progression h F p‖^2) ≤ gowersNorm (k + 1) (F 0) := by
  have hb := progression_weighted_bound (h 0) (fun i : Fin k => h i.succ)
    hne (F 0) (fun p => star (progression h F p)) (fun i => F i.succ)
    (fun x => by rw [norm_star]; exact progression_bound_one h F hF x)
    (fun i => hF i.succ)
  have he (p : K) : (𝔼 v, star (progression h F p) *
      (F 0 (v + h 0 * p) * ∏ i : Fin k, F i.succ (v + h i.succ * p))) =
      ((‖progression h F p‖^2 : ℝ) : ℂ) := by
    rw [← mul_expect, sq_complex, mul_comm]
    congr 1
    unfold progression
    exact expect_congr rfl fun v _ => (Fin.prod_univ_succ (fun i => F i (v + h i * p))).symm
  simp only [he, ← complex_ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Field

variable {s R P N : ℕ} [Fact N.Prime]

lemma weight_square (hs : 0 < s) (h : Fin s → ZMod N) (F : Fin s → ZMod N → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (s₀ P R : ℕ) :
    (𝔼 p, weight s₀ R P p.val * ‖progression h F p‖^2) ≤
      (𝔼 p, ‖progression h F p‖^2) + gowersNorm s (fluctuation s₀ R P 0 N (N := N)) := by
  have hb := progression_square_test hs h F hF (fluctuation s₀ R P 0 N)
  have he (p : ZMod N) :
      fluctuation s₀ R P 0 N p * ((‖progression h F p‖^2 : ℝ) : ℂ) =
      ((weight s₀ R P p.val * ‖progression h F p‖^2 - ‖progression h F p‖^2 : ℝ) : ℂ) := by
    have hp : p.val ∈ Ico 0 N := mem_Ico.mpr ⟨Nat.zero_le _, p.val_lt⟩
    rw [fluctuation, ite_eq_left hp]
    push_cast
    ring
  simp only [he, ← complex_ofReal_expect, expect_sub_distrib, Complex.norm_real,
    Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb]

end Chowla.Sieve

end

/-! ## Arbitrary bounded prime weights in samples of linear forms -/

section

open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

private lemma square_mean {ι : Type*} (T : Finset ι) (a b : ι → ℂ)
    (ha : ∀ n ∈ T, ‖a n‖ ≤ 1) :
    ‖𝔼 n ∈ T, a n * b n‖ ^ 2 ≤ 𝔼 n ∈ T, ‖b n‖^2 := by
  by_cases hT : T.Nonempty
  · have h : ‖𝔼 n ∈ T, a n * b n‖ ≤ 𝔼 n ∈ T, ‖b n‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
      intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [mul_one, one_pow, expect_const hT] using
      expect_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun _ => (1 : ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hT]

variable {N s R P k : ℕ}

/-- Remove the external prime weight once, before the two Cauchy--Schwarz
estimates for the progression. Arbitrary subsets of primes are allowed. -/
theorem sample_majorized [NeZero N] (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (b : ZMod N → ℂ) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * b n‖^2 ≤
      loss s R * 𝔼 x : ZMod N, weight s R P x.val * ‖b x‖^2 := by
  let φ (n : ℕ) : ZMod N := n
  let W (z : ZMod N) := weight s R P z.val * ‖b z‖^2
  have hφ (n : ℕ) (hn : n ∈ S) : (φ n).val = n := ZMod.val_natCast_of_lt (hS n hn).2.2
  have hin : Set.InjOn φ S := by
    intro i hi j hj he
    exact (hφ i hi).symm.trans ((congrArg ZMod.val he).trans (hφ j hj))
  have hw (x : ZMod N) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _)
  have hl := (loss_pos s hR).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
    exact_mod_cast ((threshold_gt s hR).le.trans hP))
  have hsum : Real.log P * (∑ n ∈ S, ‖b (φ n)‖^2) ≤ loss s R * ∑ x, W x := by
    calc
      _ ≤ loss s R * ∑ x ∈ S.image φ, W x := by
        rw [sum_image hin, mul_sum, mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁, h₂, _⟩ := hS n hn
        change _ ≤ loss s R * (weight s R P (φ n).val * ‖b (φ n)‖^2)
        rw [hφ n hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prime_le_weight hR hP h₁ h₂) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x) hl
  calc
    _ ≤ Real.log P * (S.card / (N : ℝ)) * (𝔼 n ∈ S, ‖b (φ n)‖^2) :=
      mul_le_mul_of_nonneg_left (square_mean S a (fun n => b (φ n)) ha) (by positivity)
    _ = (Real.log P * ∑ n ∈ S, ‖b (φ n)‖^2) / N := by
      rw [← card_mul_expect]
      ring
    _ ≤ (loss s R * ∑ x, W x) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_assoc]

variable [Fact N.Prime]

/-- The field endpoint. The characteristic N may be any prime large
enough for the tested integers. The other slopes need only differ
from the first. -/
theorem prime_progression (hks : k + 1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (h : Fin (k + 1) → ZMod N) (F : Fin (k + 1) → ZMod N → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * progression h F n‖^2 ≤
      loss s R * (gowersNorm s (F 0) +
        gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  refine (sample_majorized hR hP S hS a ha (progression h F)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_square (Nat.succ_pos k) h F hF s P R).trans
      (add_le_add ((unweighted_square h F hne hF).trans
        (gowersNorm_mono (Nat.succ_pos k) hks _))
        (gowersNorm_mono (Nat.succ_pos k) hks _))) (loss_pos _ hR).le

end Chowla.Sieve

end

open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve
variable {N P s R k : ℕ}

/-- Integer starting positions from zero to `P - 1`. -/
def starts (P : ℕ) : Finset ℤ := Ico 0 (P : ℤ)

/-- Cyclic word obtained by pushing the starting interval forward under reduction modulo `N`. -/
def startWord (N P : ℕ) (f : ℕ → ℂ) : ZMod N → ℂ :=
  imageExtension (Int.castAddHom (ZMod N)) (starts P) (fun x => f x.toNat)

lemma fits_starts (hN : 4 * P < N) : Fits N (starts P) := by
  refine fits_of_small fun x hx => ?_
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg hl]
  omega

lemma startWord_bound [NeZero N] (hT : Fits N (starts P))
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod N) :
    ‖startWord N P f z‖ ≤ 1 := by
  unfold startWord
  rw [← hT.restrict_lift, restrictTo]
  split
  · exact hf _
  · simp

lemma startWord_mean [NeZero N] (f : ℕ → ℂ) (g : ZMod N → ℂ) :
    (𝔼 z, startWord N P f z * g z) = ((P : ℂ) / N) *
      (𝔼 v ∈ range P, f v * g v) := by
  have he : (∑ z, startWord N P f z * g z) =
      ∑ x ∈ starts P, f x.toNat * g (x : ZMod N) := by
    simp only [startWord, imageExtension, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x : ZMod N) (mem_univ _)]
    · simp [Int.coe_castAddHom]
    · intro y _ hy
      simp [Int.coe_castAddHom, Ne.symm hy]
  have he' : (∑ x ∈ starts P, f x.toNat * g (x : ZMod N)) =
      ∑ v ∈ range P, f v * g v := by
    refine sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Ico.mp hx
      rw [mem_range]
      omega
    · intro x hx y hy heq
      have := (mem_Ico.mp hx).1
      have := (mem_Ico.mp hy).1
      omega
    · intro v hv
      rw [mem_range] at hv
      exact ⟨(v : ℤ), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx
      have hl := (mem_Ico.mp hx).1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hl]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, he', ← card_mul_expect, card_range]
  ring

variable [Fact N.Prime]

/-- The raw comparison retains the exact two normalizing densities. -/
theorem integer_sample_window {M : ℕ} (hks : k + 1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((M / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))‖) ^ 2 ≤
    loss s R * (finiteSupportGowersNorm s (starts M) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  let H : Fin (k + 1) → ZMod N := Fin.cons 0 fun i => (h i : ZMod N)
  let F : Fin (k + 1) → ZMod N → ℂ := Fin.cons (startWord N M f)
    (fun i z => g i z.val)
  have hH (i : Fin k) : H 0 ≠ H i.succ := by
    simpa only [H, Fin.cons_zero, Fin.cons_succ] using (hn i).symm
  have hF (i : Fin (k + 1)) (x : ZMod N) : ‖F i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact startWord_bound hT f hf x
    | succ i => exact hg i x.val
  have he (p : ℕ) (hp : p ∈ S) :
      progression H F p = (M / (N : ℂ)) * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i)) := by
    unfold progression
    simp only [Fin.prod_univ_succ, H, F, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
    rw [startWord_mean f (fun z : ZMod N => ∏ i, g i (z + h i * (p : ZMod N)).val)]
    congr 1
    refine expect_congr rfl fun v hv => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm (h i : ZMod N), ← Nat.cast_mul, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hsup p hp v hv i)]
  have hx : (𝔼 p ∈ S, a p * progression H F p) =
      (M / (N : ℂ)) * (𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))) := by
    rw [mul_expect]
    exact expect_congr rfl fun p hp => by rw [he p hp, mul_left_comm]
  have hb := prime_progression hks hR hP S hS a ha H F hH hF
  rw [hx, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hT.gowersNorm_le (Nat.succ_pos k |>.trans_le hks) (fun x => f x.toNat)) _)
    (loss_pos _ hR).le)

/-- Specialization when the window length coincides with the lower prime scale. -/
theorem integer_sample (hks : k + 1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts P))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range P, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((P / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range P,
        f v * ∏ i, g i (v + p * h i))‖) ^ 2 ≤
    loss s R * (finiteSupportGowersNorm s (starts P) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) :=
  integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg

end Chowla.Sieve
