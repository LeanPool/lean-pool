/-
Copyright (c) 2026 danil179. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: danil179
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import LeanPool.GraphCounting.RoughPart

/-!
# Rankin's method: smooth numbers in the polylogarithmic range

`Ψ(x, y)` counts the integers `1 ≤ m ≤ x` all of whose prime factors are `≤ y`.  We prove,
with no assumption beyond Mathlib:

* `psi_le_rankin` (**Rankin's trick**): for `σ > 0`,
  `Ψ(x, y) ≤ x^σ · ∏_{p ≤ y} (1 - p^{-σ})⁻¹`.  Each counted `m ≤ x` contributes
  `1 ≤ (x/m)^σ`, and the sum of `m^{-σ}` over `y`-smooth `m` is the Euler product
  (Mathlib's `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric`).
* `prod_inv_one_sub_le_exp`, `sum_rpow_neg_le`: for `0 < σ < 1` the product is at most
  `exp(c_σ · y^{1-σ}/(1-σ))` with `c_σ = (1 - 2^{-σ})⁻¹`.  We use `(1-t)⁻¹ ≤ e^{t/(1-t)}`,
  extend the sum over primes to all `n ≤ y`, and telescope with Bernoulli's inequality
  `(1 - 1/n)^{1-σ} ≤ 1 - (1-σ)/n`.
* `psi_polylog_upper`: for fixed `a > 1`, `ε > 0`, all large `x` and all `y ≤ (log x)^a`,
  `Ψ(x, y) ≤ x^{1 - 1/a + ε}`.  Take `σ = 1 - 1/a + ε/2`: then
  `y^{1-σ} ≤ (log x)^{1 - aε/2} = o(log x)`, so the product is `≤ x^{ε/2}`.

This replaces the axiom of the same name used in stage R2.  No information on the distribution
of primes is needed in this range: the sum over primes `≤ y` is simply bounded by the sum over
all integers `≤ y`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace GraphProof

/-- `Ψ(x, y)`: the number of integers `1 ≤ m ≤ x` all of whose prime factors are `≤ y`. -/
def Psi (x y : ℕ) : ℕ := ((Icc 1 x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)).card

/-- The completely multiplicative function `m ↦ m^{-σ}`. -/
noncomputable def powNeg (σ : ℝ) : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    change ((m * n : ℕ) : ℝ) ^ (-σ) = (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)
    rw [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

theorem powNeg_apply (σ : ℝ) (m : ℕ) : powNeg σ m = (m : ℝ) ^ (-σ) := rfl

/-- **Rankin's trick**: `Ψ(x, y) ≤ x^σ · ∏_{p ≤ y} (1 - p^{-σ})⁻¹` for `σ > 0`. -/
theorem psi_le_rankin (x y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (Psi x y : ℝ) ≤ (x : ℝ) ^ σ * ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  set F := (Icc 1 x).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y) with hF
  have hsmooth : ∀ m ∈ F, m ∈ (y + 1).smoothNumbers := by
    intro m hm
    rw [hF, mem_filter, mem_Icc] at hm
    rw [Nat.mem_smoothNumbers]
    refine ⟨by omega, fun p hp => ?_⟩
    have := hm.2 p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
    omega
  have hprime : ∀ {p : ℕ}, p.Prime → ‖powNeg σ p‖ < 1 := by
    intro p hp
    rw [powNeg_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  obtain ⟨-, hsum⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hprime (y + 1)
  have hsumF : ∑ m ∈ F, (m : ℝ) ^ (-σ) ≤ ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    have h1 : ∑ m ∈ F, (m : ℝ) ^ (-σ) =
        ∑ m ∈ F.subtype (· ∈ (y + 1).smoothNumbers), powNeg σ m := by
      rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hsmooth]
      rfl
    rw [h1]
    have h2 := sum_le_hasSum (F.subtype (· ∈ (y + 1).smoothNumbers))
      (fun m _ => by rw [powNeg_apply]; positivity) hsum
    simpa only [powNeg_apply] using h2
  calc (Psi x y : ℝ) = ∑ m ∈ F, (1 : ℝ) := by simp [Psi, hF]
    _ ≤ ∑ m ∈ F, (x : ℝ) ^ σ * (m : ℝ) ^ (-σ) := by
        apply sum_le_sum
        intro m hm
        rw [hF, mem_filter, mem_Icc] at hm
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.1.1
        rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv,
          ← Real.div_rpow (Nat.cast_nonneg _) hm0.le]
        apply Real.one_le_rpow _ hσ.le
        rw [le_div_iff₀ hm0, one_mul]
        exact_mod_cast hm.1.2
    _ = (x : ℝ) ^ σ * ∑ m ∈ F, (m : ℝ) ^ (-σ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumF (by positivity)

/-- `(1 - t)⁻¹ ≤ exp(t / (1 - t₀))` for `0 ≤ t ≤ t₀ < 1`. -/
theorem inv_one_sub_le_exp {t t₀ : ℝ} (ht : 0 ≤ t) (htt : t ≤ t₀) (ht₀ : t₀ < 1) :
    (1 - t)⁻¹ ≤ Real.exp (t / (1 - t₀)) := by
  have h1 : 0 < 1 - t := by linarith
  have h1' : 1 - t ≠ 0 := h1.ne'
  have h2 : 0 < 1 - t₀ := by linarith
  calc (1 - t)⁻¹ = t / (1 - t) + 1 := by field_simp; ring
    _ ≤ Real.exp (t / (1 - t)) := Real.add_one_le_exp _
    _ ≤ Real.exp (t / (1 - t₀)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ht h2 (by linarith))

/-- `∏_{p ≤ y} (1 - p^{-σ})⁻¹ ≤ exp(c_σ · ∑_{n ≤ y} n^{-σ})`, `c_σ = (1 - 2^{-σ})⁻¹`. -/
theorem prod_inv_one_sub_le_exp (y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ n ∈ range (y + 1), (n : ℝ) ^ (-σ)) := by
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hsub : (y + 1).primesBelow ⊆ range (y + 1) := filter_subset _ _
  calc ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ ∏ p ∈ (y + 1).primesBelow, Real.exp ((p : ℝ) ^ (-σ) / (1 - (2 : ℝ) ^ (-σ))) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          have : (p : ℝ) ^ (-σ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
          exact inv_nonneg.mpr (by linarith)
        · intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          refine inv_one_sub_le_exp (by positivity) ?_ h2
          exact Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    _ = Real.exp (∑ p ∈ (y + 1).primesBelow, (p : ℝ) ^ (-σ) / (1 - (2 : ℝ) ^ (-σ))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑ n ∈ range (y + 1), (n : ℝ) ^ (-σ)) := by
        apply Real.exp_le_exp.mpr
        rw [mul_sum]
        calc ∑ p ∈ (y + 1).primesBelow, (p : ℝ) ^ (-σ) / (1 - (2 : ℝ) ^ (-σ))
            = ∑ p ∈ (y + 1).primesBelow, (1 - (2 : ℝ) ^ (-σ))⁻¹ * (p : ℝ) ^ (-σ) :=
              sum_congr rfl fun p _ => by rw [div_eq_inv_mul]
          _ ≤ ∑ n ∈ range (y + 1), (1 - (2 : ℝ) ^ (-σ))⁻¹ * (n : ℝ) ^ (-σ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg hc (by positivity)

/-- **Telescoping**: `∑_{n ≤ y} n^{-σ} ≤ y^{1-σ}/(1-σ)` for `0 < σ < 1` (the term `n = 0`
is `0^{-σ} = 0`). -/
theorem sum_rpow_neg_le (y : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∑ n ∈ range (y + 1), (n : ℝ) ^ (-σ) ≤ (y : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hβ : 0 < 1 - σ := by linarith
  have key : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-σ) * (1 - σ) ≤
      ((i + 1 : ℕ) : ℝ) ^ (1 - σ) - (i : ℝ) ^ (1 - σ) := by
    intro i
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((i + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hm]
    have hm1 : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast Nat.le_add_left 1 i
    have hm0 : 0 < m := by linarith
    have hmne : m ≠ 0 := hm0.ne'
    have hs : (-1 : ℝ) ≤ -1 / m := by
      rw [le_div_iff₀ hm0]
      linarith
    have hb := rpow_one_add_le_one_add_mul_self hs hβ.le (by linarith : 1 - σ ≤ 1)
    have hi : (i : ℝ) = m * (1 + -1 / m) := by
      have : (i : ℝ) = m - 1 := by rw [hm]; push_cast; ring
      rw [this]
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ 1 + -1 / m := by linarith
    have hneg : m ^ (-σ) = m ^ (1 - σ) / m := by
      rw [show -σ = (1 - σ) - 1 by ring, Real.rpow_sub_one hmne]
    rw [hi, Real.mul_rpow hm0.le hnn, hneg]
    have hpos : 0 ≤ m ^ (1 - σ) := by positivity
    have e : m ^ (1 - σ) / m * (1 - σ) =
        m ^ (1 - σ) - m ^ (1 - σ) * (1 + (1 - σ) * (-1 / m)) := by
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hb hpos
    linarith
  have htel : ∑ i ∈ range y, (((i + 1 : ℕ) : ℝ) ^ (1 - σ) - (i : ℝ) ^ (1 - σ)) =
      (y : ℝ) ^ (1 - σ) - ((0 : ℕ) : ℝ) ^ (1 - σ) :=
    sum_range_sub (fun i : ℕ => (i : ℝ) ^ (1 - σ)) y
  rw [le_div_iff₀ hβ, sum_range_succ', Nat.cast_zero, Real.zero_rpow (by linarith), add_zero,
    sum_mul]
  calc ∑ i ∈ range y, ((i + 1 : ℕ) : ℝ) ^ (-σ) * (1 - σ)
      ≤ ∑ i ∈ range y, (((i + 1 : ℕ) : ℝ) ^ (1 - σ) - (i : ℝ) ^ (1 - σ)) :=
        sum_le_sum fun i _ => key i
    _ = (y : ℝ) ^ (1 - σ) := by
        rw [htel, Nat.cast_zero, Real.zero_rpow hβ.ne', sub_zero]

/-- **Rankin's bound in closed form**: for `0 < σ < 1`,
`Ψ(x, y) ≤ x^σ · exp((1 - 2^{-σ})⁻¹ · y^{1-σ}/(1-σ))`. -/
theorem psi_le_rankin_exp (x y : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (Psi x y : ℝ) ≤ (x : ℝ) ^ σ *
      Real.exp ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ((y : ℝ) ^ (1 - σ) / (1 - σ))) := by
  refine (psi_le_rankin x y hσ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (prod_inv_one_sub_le_exp y hσ0).trans (Real.exp_le_exp.mpr ?_)
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (sum_rpow_neg_le y hσ0 hσ1) (inv_nonneg.mpr (by linarith))

/-- **Smooth numbers in the polylogarithmic range** (formerly an axiom of stage R2).  For fixed
`a > 1` and `ε > 0`, for all large `x` and all `y ≤ (log x)^a`: `Ψ(x, y) ≤ x^{1 - 1/a + ε}`. -/
theorem psi_polylog_upper (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, (y : ℝ) ≤ Real.log x ^ a →
      (Psi x y : ℝ) ≤ (x : ℝ) ^ (1 - 1 / a + ε) := by
  have ha0 : 0 < a := by linarith
  have hane : a ≠ 0 := ha0.ne'
  have hinv1 : 1 / a < 1 := by rw [div_lt_one ha0]; exact ha
  have hPsi_le : ∀ x y : ℕ, Psi x y ≤ x := fun x y => by
    unfold Psi
    exact (card_filter_le _ _).trans (by simp)
  by_cases hbig : 1 / a ≤ ε
  · -- the exponent is at least `1`: trivial
    filter_upwards [eventually_ge_atTop 1] with x hx y _
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    calc (Psi x y : ℝ) ≤ x := by exact_mod_cast hPsi_le x y
      _ = (x : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x : ℝ) ^ (1 - 1 / a + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  · push Not at hbig
    have hinv0 : 0 < 1 / a := by positivity
    set σ := 1 - 1 / a + ε / 2 with hσ
    have hσ0 : 0 < σ := by linarith
    have hσ1 : σ < 1 := by linarith
    set β := 1 - σ with hβ
    have hβ0 : 0 < β := by linarith
    have hβne : β ≠ 0 := hβ0.ne'
    have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    set c := (1 - (2 : ℝ) ^ (-σ))⁻¹ with hc
    have hc0 : 0 < c := inv_pos.mpr (by linarith)
    have hcne : c ≠ 0 := hc0.ne'
    set δ := a * ε / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have haβ : a * β = 1 - δ := by
      rw [hβ, hσ, hδ]
      field_simp
      ring
    have hlim : Tendsto (fun x : ℕ => Real.log x ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ0).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hK : 0 < ε * β / (2 * c) := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds hK), eventually_ge_atTop 3] with x hx hx3 y hy
    have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hxpos : (0 : ℝ) < x := by linarith
    have hyβ : (y : ℝ) ^ β ≤ Real.log x ^ (1 - δ) := by
      calc (y : ℝ) ^ β ≤ (Real.log x ^ a) ^ β := Real.rpow_le_rpow (Nat.cast_nonneg _) hy hβ0.le
        _ = Real.log x ^ (1 - δ) := by rw [← Real.rpow_mul hlog.le, haβ]
    have hsplit : Real.log x ^ (1 - δ) = Real.log x * Real.log x ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hlog, Real.rpow_one]
    have hexp : c * ((y : ℝ) ^ β / β) ≤ ε / 2 * Real.log x := by
      calc c * ((y : ℝ) ^ β / β) ≤ c * (Real.log x * Real.log x ^ (-δ) / β) := by
            rw [← hsplit]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyβ hβ0.le) hc0.le
        _ ≤ c * (Real.log x * (ε * β / (2 * c)) / β) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx.le hlog.le) hβ0.le) hc0.le
        _ = ε / 2 * Real.log x := by
            field_simp
    calc (Psi x y : ℝ) ≤ (x : ℝ) ^ σ * Real.exp (c * ((y : ℝ) ^ β / β)) :=
          psi_le_rankin_exp x y hσ0 hσ1
      _ ≤ (x : ℝ) ^ σ * Real.exp (ε / 2 * Real.log x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
      _ = (x : ℝ) ^ σ * (x : ℝ) ^ (ε / 2) := by
          rw [Real.rpow_def_of_pos hxpos (ε / 2), mul_comm (Real.log x)]
      _ = (x : ℝ) ^ (1 - 1 / a + ε) := by
          rw [← Real.rpow_add hxpos, hσ]
          congr 1
          ring

end GraphProof
