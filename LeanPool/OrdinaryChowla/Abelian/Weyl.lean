/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Abelian.Parts
public import LeanPool.OrdinaryChowla.Abelian.Phase
public import LeanPool.OrdinaryChowla.Abelian.Test
public import LeanPool.OrdinaryChowla.Lift.Basic
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.SchmidtShortDualVector
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing a leading monomial

The rational part goes into the periodic multiplier. The remaining
small coefficient gives bounded variation, so a prefix retains the
correlation. All lower coefficients stay in the same coordinates.
-/

@[expose] public section
noncomputable section

/-! ## Choosing a large residue sum

Reducing a weighted sum to one progression costs at most its period.
Keeping the initial point of the progression explicit lets the inverse
Weyl estimate control the leading coefficient without interpolation.
-/

section

open Finset

namespace Chowla.Abelian

/-- Number of integers below `N` in the progression starting at `a` with step `d`. -/
def runs (N d a : ℕ) := if a < N then (N - 1 - a) / d + 1 else 0

variable {N d a j : ℕ} {B : ℝ} {ψ f : ℕ → ℂ}

lemma mem_runs (hd : 0 < d) :
    j < runs N d a ↔ a + d * j < N := by
  rw [runs]
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, Nat.mul_comm j]
    omega
  · omega

lemma runs_le (hd : 0 < d) : runs N d a ≤ N := by
  by_contra! h
  have hm := (mem_runs hd).mp h
  have ht := Nat.le_mul_of_pos_left N hd
  omega

lemma class_eq (hd : 0 < d) (ha : a < d) (hp : Function.Periodic ψ d) (f : ℕ → ℂ) :
    (∑ n ∈ range N with n % d = a, ψ n * f n) =
      ψ a * ∑ j ∈ range (runs N d a), f (a + d * j) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a + d * j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_runs hd).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
    have he : a + d * (n / d) = n := by rw [← h₂, Nat.mod_add_div]
    exact ⟨n / d, mem_range.mpr ((mem_runs hd).mpr (by rw [he];exact mem_range.mp h₁)), he⟩
  · intro j _
    have hp' : ψ (a + d * j) = ψ a := by
      simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm j] using hp.nsmul j a
    rw [hp']

theorem norm_unit_sum (hf : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by simp

theorem large_class (hd : 0 < d) (hdB : (d : ℝ) ≤ B)
    (hp : Function.Periodic ψ d) (hu : ∀ n, ‖ψ n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (N : ℝ) ≤ B * ‖∑ n ∈ range N, ψ n * f n‖) :
    ∃ a < d, ∃ L ≤ N, (N : ℝ) ≤ B ^ 2 * L ∧
      (L : ℝ) ≤ B ^ 2 * ‖∑ j ∈ range L, f (a + d * j)‖ := by
  have hb := (Nat.cast_nonneg d : (0 : ℝ) ≤ d).trans hdB
  let G (a : ℕ) := ‖∑ j ∈ range (runs N d a), f (a + d * j)‖
  obtain ⟨a, ha, hmax⟩ := exists_max_image (range d) G (nonempty_range_iff.mpr hd.ne')
  have hs' : (N : ℝ) ≤ B ^ 2 * G a := by
    have he := sum_fiberwise_of_maps_to (s := range N) (t := range d)
      (g := fun n => n % d) (fun n _ => mem_range.mpr (Nat.mod_lt n hd))
      (fun n => ψ n * f n)
    refine hs.trans ?_
    rw [← he, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∑ t ∈ range d, ‖∑ n ∈ range N with n % d = t, ψ n * f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ range d, G a := by
        refine sum_le_sum fun t ht => ?_
        rw [class_eq hd (mem_range.mp ht) hp, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hmax t ht)
      _ = (d : ℝ) * G a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdB (norm_nonneg _)
  exact ⟨a, mem_range.mp ha, _, runs_le hd, hs'.trans (mul_le_mul_of_nonneg_left
    (norm_unit_sum (fun n => hf (a + d * n)) _) (sq_nonneg B)), (Nat.cast_le.mpr
      (runs_le hd)).trans hs'⟩

end Chowla.Abelian

end

/-! ## Inverse Weyl for the leading term against a periodic weight

Choosing one residue leaves an unweighted progression. Its step raises
the denominator by at most a fixed power of the original period.
-/

section

open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k d : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

/-- Exponential sum of the polynomial phase with amplitude `ψ` over `0 ≤ n < N`. -/
def phaseSum (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, ψ n * ePhase (P.eval n)

/-- Only the inverse bias and the period enter the power saving. -/
structure Bias (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  unit : ∀ n, ‖ψ n‖ ≤ 1
  period : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ B ∧ Function.Periodic ψ d
  large : (N : ℝ) ≤ B * ‖phaseSum P ψ N‖

lemma phaseSum_le (h : ∀ n, ‖ψ n‖ ≤ 1) (P : ℝ[X]) (N : ℕ) : ‖phaseSum P ψ N‖ ≤ N :=
  norm_unit_sum (f := fun n => ψ n * ePhase (P.eval n))
    (fun i => by rw [norm_mul, norm_ePhase, mul_one]; exact h i) N

lemma progression_sum (P : ℝ[X]) (a d L : ℕ) :
    polynomialExponentialSum (P.comp (C (d : ℝ) * X + C (a : ℝ))) L =
      ∑ j ∈ range L, ePhase (P.eval (↑(a + d * j : ℕ))) := by
  unfold polynomialExponentialSum
  symm
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ he
    omega
  · intro n hn
    obtain ⟨hl, hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, Int.cast_natCast, Nat.cast_add,
      Nat.cast_mul, add_comm (a : ℝ), ePhase]

lemma constant_le_pow (hB : 2 ≤ B) (C : ℕ) : (C : ℝ) ≤ B ^ C :=
  (show (C : ℝ) ≤ 2 ^ C by exact_mod_cast (@Nat.lt_two_pow_self C).le).trans
    (pow_le_pow_left₀ (by norm_num) hB C)

private lemma lead_plain (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (B : ℝ) (L : ℕ) (P : ℝ[X]), 2 ≤ B → B ^ A ≤ L →
      P.natDegree ≤ k + 1 → (L : ℝ) ≤ B ^ 2 * ‖polynomialExponentialSum P L‖ →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ A ∧ Near ((q : ℝ) * P.coeff (k + 1)) (B ^ A / (L : ℝ) ^
        (k + 1)) := by
  obtain ⟨C, r, hC, hr, hw⟩ := polynomial_weyl_inverse_power_bound k
  refine ⟨C + 2 * r, by omega, ?_⟩
  intro B L P hB hL hp hs
  have hb : 0 < B := by linarith
  have hδ : 0 < (B ^ 2)⁻¹ := by positivity
  have hδ₁ : (B ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hl : 0 < L := Nat.cast_pos.mp ((by positivity : 0 < B ^ (C + 2 * r)).trans_le hL)
  have hm : (C : ℝ) / ((B ^ 2)⁻¹) ^ r ≤ B ^ (C + 2 * r) := by
    rw [inv_pow, div_inv_eq_mul, pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_right (constant_le_pow hB C) (by positivity)
  have h₁ : (C : ℝ) ≤ ((B ^ 2)⁻¹) ^ r * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans hL)
  have h₂ : (B ^ 2)⁻¹ * L ≤ ‖polynomialExponentialSum P L‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀' (by positivity)).mpr hs
  obtain ⟨q, hq, hq', a, ha⟩ := hw P L _ hp hl hδ hδ₁ h₁ h₂
  refine ⟨q, hq, hq'.trans hm, a, ha.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma leading (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B ^ A ≤ N → P.natDegree ≤ k + 1 → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ A ∧ Near ((q : ℝ) * P.coeff (k + 1)) (B ^ A / (N : ℝ) ^
        (k + 1)) := by
  obtain ⟨A, hA, hw⟩ := lead_plain k
  refine ⟨A + 2 * (k + 1), by omega, ?_⟩
  intro B N P ψ hB hN hp hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨d, hd, hdB, hper⟩ := hs.period
  obtain ⟨a, _, L, _, hL, hg⟩ := large_class hd hdB hper hs.unit
    (fun n => (norm_ePhase (P.eval n)).le) hs.large
  have hm : B ^ A ≤ L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B ^ 2)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb' (by omega : 2 + A ≤ A + 2 * (k + 1))).trans (hN.trans hL)
  rw [← progression_sum] at hg
  obtain ⟨q, hq, hqB, v, hv⟩ := hw B L _ hB hm (degree_affine hp _ _) hg
  rw [affine_comp_top_coeff P hp _ _ (by positivity)] at hv
  refine ⟨q * d ^ (k + 1), by positivity, ?_, v, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, pow_add B A (2 * (k + 1))]
    exact mul_le_mul hqB ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdB _).trans
      (pow_le_pow_right₀ hb' (by omega))) (by positivity) (by positivity)
  · rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm, mul_assoc]
    have hn : 0 < (N : ℝ) := (by positivity : 0 < B ^ (A + 2 * (k + 1))).trans_le hN
    have hl : 0 < (L : ℝ) := (by positivity : 0 < B ^ A).trans_le hm
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B ^ A * (B ^ 2 * L) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hL _) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]

end Chowla.Abelian

end

open Finset Polynomial

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k A q : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

lemma erase_degree (hp : P.natDegree ≤ k + 1) : natDegree (P.erase (k + 1)) ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = k + 1
  · simp [he]
  rw [coeff_erase, ite_eq_right he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma descent_cost (hB : 2 ≤ B) (A : ℕ) :
    B * (1 + 8 * B ^ A) ≤ B ^ (A + 5) := by
  have hb : 1 ≤ B := by linarith
  have hc : 16 ≤ B ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 4
    norm_num at hh
    exact hh
  calc
    _ ≤ B * (16 * B ^ A) := mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hb (n := A)])
      (zero_le_one.trans hb)
    _ ≤ B * (B ^ 4 * B ^ A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (zero_le_one.trans hb)
    _ = _ := by rw [pow_add]; ring

lemma descent (hB : 2 ≤ B) (hN : 0 < (N : ℝ)) (hs : Bias P ψ N B)
    (hq : 0 < q) (hqB : (q : ℝ) ≤ B ^ A)
    (htop : Near ((q : ℝ) * P.coeff k) (B ^ A / (N : ℝ) ^ k)) :
    ∃ m ≤ N, ∃ φ : ℕ → ℂ, (N : ℝ) ≤ B ^ (A + 5) * m ∧
      Bias (P.erase k) φ m (B ^ (A + 5)) := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨a, ha⟩ := htop
  let γ := P.coeff k - (a : ℝ) / q
  have hγ : |γ| * (N : ℝ) ^ k ≤ B ^ A := by
    have he : (q : ℝ) * γ = (q : ℝ) * P.coeff k - a := by
      unfold γ
      field_simp
    have h₁ := (le_div_iff₀ (by positivity : 0 < (N : ℝ) ^ k)).mp ha
    rw [← he, abs_mul, abs_of_pos hqp, mul_assoc] at h₁
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : (1 : ℝ) ≤ q)).trans h₁
  let φ (n : ℕ) := ψ n * ePhase ((a : ℝ) / q * (n : ℝ) ^ k)
  have hu (n : ℕ) : ‖φ n‖ ≤ 1 := by
    unfold φ
    rw [norm_mul, norm_ePhase, mul_one]
    exact hs.unit n
  have hper : ∃ e : ℕ, 0 < e ∧ (e : ℝ) ≤ B ^ (A + 5) ∧ Function.Periodic φ e := by
    obtain ⟨d, hd, hdB, hper⟩ := hs.period
    refine ⟨q * d, Nat.mul_pos hq hd, ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ B A).symm.trans_le (pow_le_pow_right₀ hb' (by omega)))
    · exact (periodic_multiple hper (dvd_mul_left d q)).mul
        (periodic_multiple (periodic_monomial a k hq) (dvd_mul_right q d))
  let v (n : ℕ) := ePhase (γ * (n : ℝ) ^ k)
  let u (n : ℕ) := φ n * ePhase (Polynomial.eval (n : ℝ) (P.erase k))
  have heq : phaseSum P ψ N = ∑ n ∈ range N, v n * u n := by
    refine sum_congr rfl fun n _ => ?_
    have hpoly := congrArg (fun R : ℝ[X] => R.eval (n : ℝ)) (monomial_add_erase P k)
    simp only [eval_add, eval_monomial] at hpoly
    have he : P.eval (n : ℝ) = γ * (n : ℝ) ^ k + (a : ℝ) / q * (n : ℝ) ^ k +
        Polynomial.eval (n : ℝ) (P.erase k) := by
      unfold γ
      linarith
    simp only [he, v, u, φ, phase_add]
    ring
  have hV : ∑ i ∈ range N, ‖v (i + 1) - v i‖ ≤ 8 * B ^ A := by
    refine (variation_monomial γ k N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hγ (by norm_num)
  obtain ⟨m, hm, hcomp⟩ := prefix_of_variation u v N (fun _ => (norm_ePhase _).le) hV
  rw [← heq] at hcomp
  have hl : (N : ℝ) ≤ B ^ (A + 5) * ‖phaseSum (P.erase k) φ m‖ := by
    refine hs.large.trans ((mul_le_mul_of_nonneg_left hcomp hb.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (descent_cost hB A) (norm_nonneg _)
  exact ⟨m, hm, φ, hl.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ m) (by positivity)),
    hu, hper, (Nat.cast_le.mpr hm).trans hl⟩

lemma rescale {B M N x : ℝ} {a b i K q r d : ℕ}
    (hB : 1 ≤ B) (hM : 0 < M) (hN : 0 < N) (hMN : N ≤ B ^ r * M)
    (hd : (d : ℝ) ≤ B ^ b) (hK : b + a + r * i ≤ K)
    (he : Near ((q : ℝ) * x) (B ^ a / M ^ i)) :
    Near (((d * q : ℕ) : ℝ) * x) (B ^ K / N ^ i) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  rw [Nat.cast_mul, mul_assoc]
  refine (he.nat_mul d).mono ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B ^ b * B ^ a * (B ^ r * M) ^ i := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (by positivity))
      (pow_le_pow_left₀ hN.le hMN _) (by positivity) (by positivity)
    _ = B ^ (b + a + r * i) * M ^ i := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, ← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hK) (by positivity)

/-- A power bound depending on the degree alone. -/
theorem inverse_weyl (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B ^ A ≤ N → P.natDegree ≤ k → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ B ^ A ∧ ∀ i : ℕ, 0 < i → i ≤ k →
        Near ((q : ℝ) * P.coeff i) (B ^ A / (N : ℝ) ^ i) := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro B N P ψ hB _ _ _
    exact ⟨1, by decide, by simp; linarith, fun _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨S, hS, hw⟩ := ih
    obtain ⟨A, hA, h₁⟩ := leading k
    let r := A + 5
    let K := A + r * S + r * (k + 1)
    have h₁K : A + r * S ≤ K := Nat.le_add_right _ _
    have h₂K : r + r * S ≤ K := by
      have h := Nat.le_mul_of_pos_right r (by omega : 0 < k + 1)
      unfold K
      omega
    refine ⟨K, by omega, ?_⟩
    intro B N P ψ hB hN hp hs
    have hB' : 1 ≤ B := by linarith
    have hb : 0 < B := by linarith
    have hn : 0 < (N : ℝ) := (by positivity : 0 < B ^ K).trans_le hN
    obtain ⟨q, hq, hqB, hqtop⟩ := h₁ hB
      ((pow_le_pow_right₀ hB' (by omega : A ≤ K)).trans hN) hp hs
    obtain ⟨m, _, φ, hm, hs'⟩ := descent hB hn hs hq hqB hqtop
    have hB₂ : 2 ≤ B ^ r := hB.trans (le_self_pow₀ hB' (by unfold r;omega))
    have hms : (B ^ r) ^ S ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < B ^ r)
      rw [← pow_mul, ← pow_add]
      exact (pow_le_pow_right₀ hB' h₂K).trans (hN.trans hm)
    have hm' : 0 < (m : ℝ) := (by positivity : 0 < (B ^ r) ^ S).trans_le hms
    obtain ⟨d, hd, hdB, hdall⟩ := hw hB₂ hms (erase_degree hp) hs'
    rw [← pow_mul] at hdB
    refine ⟨q * d, Nat.mul_pos hq hd, ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_add B A (r * S)).symm.trans_le (pow_le_pow_right₀ hB' h₁K))
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl | hlt
      · rw [Nat.mul_comm q d]
        exact rescale (r := 0) hB' hn hn (by simp) hdB (by omega) hqtop
      · have he := hdall i hi (by omega)
        rw [coeff_erase, ite_eq_right hlt.ne, ← pow_mul] at he
        exact rescale (r := r) hB' hm' hn hm hqB
          (Nat.add_le_add_left (Nat.mul_le_mul_left r hi') _) he

end Chowla.Abelian
