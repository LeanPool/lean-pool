/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementBound
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.NaruseProof
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.PowerSeries.Basic

import all LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse

/-!
# Sharp explicit subdiagram derangement bounds

This file proves the sharp explicit derangement theorems behind the explicit finite-order
dominance thresholds `N₀ = 10^132` (`c_eff = 0.201`, `c_der = 75`, as in `paper/paper.tex`)
and `N₀ = 10^240` (`c_eff = 0.045`, `c_der = 96`).

## Main results

* `Lieb.skewSYTCount_div_le_frobeniusHook`: for `μ ⊆ β ⊢ N` with
  `1 ≤ k = |μ| ≤ α N`,
  `f^{β/μ} / f^β ≤ (e^{3/2} F(α) exp(2 H_max √k / (3N)) / √k)^k`, where
  `H_max = β₁ + β'₁ - 1` and `F = Lieb.fEnv`.
* `Lieb.spechtChar_div_dim_le_refined`: the Féray–Śniady bound with the constant
  `16/e`: `|χ^λ(π)/f^λ| ≤ (16/e)^l A^{|π|} n^{l-|π|} / n^{\underline l}`.
* `Lieb.derangement_bound_0431`: for `n ≥ 10^20`, `0.999 n ≤ N ≤ n`, a box
  diagram `β ⊢ N` with `β₁ ≤ 4.076 √n`, `β'₁ ≤ √n`, and `F` with zero diagonal and
  `‖F‖_F ≤ 0.201 N^{1/3}`, `Re I_β(1 + F) ≤ exp(75 ‖F‖_F² / √N)`.
* `Lieb.derangement_bound_0423`: the same with `c_eff = 0.045`, `c_der = 96`.

None of these needs `F` to be Hermitian.

## Method

*Lemma 1.* Naruse's formula writes `f^{β/μ}/f^β` as `(N^{\underline k})⁻¹` times a sum over
excited diagrams. Along each shifted row or column of `μ` (the stairs slicing of
`Lieb.Naruse`), every excited cell has hook length at most a diagonal (Frobenius) hook
`h_j = H(β, (j, j))`, at weakly increasing diagonal positions, so the sum is at most
`∏_pieces h_ℓ(h_0, …, h_{δ-1})` (`Lieb.sum_excited_le_prod_hsum`). Since `∑ h_j = N`
(`Lieb.sum_hookLength_diag`) and `h_j ≤ H_max`, the binomial-type identity of the rising terms
`∏_{t<ℓ}(x + t M)/ℓ!` gives `h_ℓ(h) ≤ ∏_{t<ℓ}(N + t H_max)/ℓ!`
(`Lieb.sum_finsuppAntidiag_prod_pow_le`). The pieces have strictly decreasing lengths; with
Stirling's bound, a right-endpoint Riemann sum against the concave primitive
`G(K) = ∫_0^{√(2K)} u log(1/u + λ) du` and `G(a) + G(b) ≤ 2 G((a+b)/2)` replace the
Karamata and midpoint steps in `paper/paper.tex` (`Lieb.prod_piece_le`). Finally
`N^k / N^{\underline k} ≤ F(α)^k` (`Lieb.pow_div_descFactorial_le_fEnv`).

*Lemma 2.* In the proof of `Lieb.sum_compatCount_le`, the Stirling sum is kept exact:
`∑_{σ ∈ S_l} A^{-|σ|} = ∏_{j<l}(1 + j/A) ≤ ∏_{j<l}(1 + j/l) ≤ (4/e)^l`.

*Theorem 1.* The supports `k ≤ 4.0781 √N` (Range I) are summed through the fixed-point-free
exponential formula `1 + ∑_k t^k S_k(y) ≤ exp((-log(1 - t y) - t y)/y)`
(`Lieb.one_add_sum_fpfWeight_le_exp`, from the recurrence
`(k+2) S_{k+2} = y ((k+1) S_{k+1} + S_k)`), which gives the exponent `≤ 72 ‖F‖_F²/√N`. Every
larger support is bounded separately by `‖F‖_F² / N^{3/2}` (`Lieb.tail_term_le`): by the
refined Féray–Śniady bound evaluated at `t = u N / k` (`u = 19/20` for `k ≤ 100 √N`,
`u = 1023/1024` above) while `4.4971 ‖F‖_F > 0.995 √k`, and otherwise by Lemma 1 at
`α = 10⁻⁶`, `1/100` or `1`. All constants are checked by `norm_num` from
`2.7182818283 < e < 2.7182818286` and `log 2 < 0.6931471808`.
-/

public section

namespace Lieb

open Finset

/-- The rising term `∏_{t<ℓ} (x + t M) / ℓ!`, the `ℓ`-th coefficient of `(1 - M z)^{-x/M}`. -/
@[expose] noncomputable def risingTerm (ℓ : ℕ) (x M : ℝ) : ℝ :=
  (∏ t ∈ Finset.range ℓ, (x + (t : ℝ) * M)) / (ℓ.factorial : ℝ)

/-- `F(α) = exp(1 + (1 - α)/α · log(1 - α))` for `α < 1`, and `F(1) = e`, so that
`N^k / N^{\underline k} ≤ F(α)^k` whenever `k ≤ α N`. -/
@[expose] noncomputable def fEnv (α : ℝ) : ℝ :=
  if α < 1 then Real.exp (1 + (1 - α) / α * Real.log (1 - α)) else Real.exp 1

/-! ### Complete homogeneous sums and falling factorials -/

section RisingTerms

open Finset

/-! ### D3 -/

theorem fEnv_one : fEnv 1 = Real.exp 1 := by
  simp [fEnv]

theorem one_le_fEnv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) : 1 ≤ fEnv α := by
  unfold fEnv
  split_ifs with h
  · apply Real.one_le_exp
    have h1 : 0 ≤ 1 - α := sub_nonneg.2 hα1
    have key : (1 - α) - 1 ≤ (1 - α) * Real.log (1 - α) := Real.self_sub_one_le_mul_log h1
    have : (1 - α) / α * Real.log (1 - α) = ((1 - α) * Real.log (1 - α)) / α := by ring
    rw [this]
    have : -1 ≤ ((1 - α) * Real.log (1 - α)) / α := by
      rw [le_div_iff₀ hα0]; linarith
    linarith
  · exact Real.one_le_exp (by norm_num)

theorem fEnv_le_exp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    fEnv α ≤ Real.exp (α / 2 + α ^ 2 / 2) := by
  simp only [fEnv, hα1, ↓reduceIte]
  apply Real.exp_le_exp.2
  have habs : |α| < 1 := by rw [abs_of_pos hα0]; exact hα1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have h2 : ∑ n ∈ range 2, α ^ (n + 1) / ((n : ℝ) + 1) ≤ -Real.log (1 - α) :=
    sum_le_hasSum (range 2) (fun n _ => by positivity) hs
  have hlog : Real.log (1 - α) ≤ -α - α ^ 2 / 2 := by
    have hsum : α + α ^ 2 / 2 ≤ -Real.log (1 - α) := by
      simpa [Finset.sum_range_succ, one_add_one_eq_two] using h2
    linarith
  have h1 : 0 ≤ (1 - α) / α := div_nonneg (by linarith) hα0.le
  have := mul_le_mul_of_nonneg_left hlog h1
  have e : (1 - α) / α * (-α - α ^ 2 / 2) = -(1 - α) * (1 + α / 2) := by
    field_simp; ring
  rw [e] at this
  nlinarith


/-! ### D1 -/

theorem risingTerm_zero_left (x M : ℝ) : risingTerm 0 x M = 1 := by
  simp [risingTerm]

theorem risingTerm_succ_mul (n : ℕ) (x M : ℝ) :
    ((n : ℝ) + 1) * risingTerm (n + 1) x M = (x + n * M) * risingTerm n x M := by
  unfold risingTerm
  rw [prod_range_succ, Nat.factorial_succ]
  generalize (∏ t ∈ range n, (x + (t : ℝ) * M)) = P
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem risingTerm_succ_zero (n : ℕ) (M : ℝ) : risingTerm (n + 1) 0 M = 0 := by
  unfold risingTerm
  rw [prod_range_succ']
  simp

theorem risingTerm_nonneg (n : ℕ) {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) :
    0 ≤ risingTerm n x M := by
  unfold risingTerm
  apply div_nonneg _ (by positivity)
  exact prod_nonneg fun t _ => by positivity

theorem pow_le_risingTerm (n : ℕ) {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    x ^ n ≤ risingTerm n x M := by
  induction n with
  | zero => simp [risingTerm_zero_left]
  | succ n ih =>
    have hM : 0 ≤ M := hx.trans hxM
    have hR := risingTerm_nonneg n hx hM
    have hs := risingTerm_succ_mul n x M
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx' : x * ((n : ℝ) + 1) ≤ x + n * M := by
      have : x * (n : ℝ) ≤ M * n := mul_le_mul_of_nonneg_right hxM (Nat.cast_nonneg n)
      nlinarith
    have key : ((n : ℝ) + 1) * (x ^ (n + 1)) ≤ ((n : ℝ) + 1) * risingTerm (n + 1) x M := by
      rw [hs, pow_succ]
      calc ((n : ℝ) + 1) * (x ^ n * x) = (x * ((n : ℝ) + 1)) * x ^ n := by ring
        _ ≤ (x + n * M) * risingTerm n x M :=
          mul_le_mul hx' ih (pow_nonneg hx n) (by nlinarith)
    exact le_of_mul_le_mul_left key hn

theorem sum_range_risingTerm_mul (x y M : ℝ) (ℓ : ℕ) :
    ∑ k ∈ range (ℓ + 1), risingTerm k x M * risingTerm (ℓ - k) y M =
      risingTerm ℓ (x + y) M := by
  induction ℓ with
  | zero => simp [risingTerm_zero_left]
  | succ ℓ ih =>
    have hn : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [risingTerm_succ_mul, ← ih, mul_sum, mul_sum]
    -- split (ℓ+1) = k + (ℓ+1-k)
    have hsplit : ∑ k ∈ range (ℓ + 1 + 1),
        ((ℓ : ℝ) + 1) * (risingTerm k x M * risingTerm (ℓ + 1 - k) y M) =
        ∑ k ∈ range (ℓ + 1 + 1), (k : ℝ) * risingTerm k x M * risingTerm (ℓ + 1 - k) y M +
        ∑ k ∈ range (ℓ + 1 + 1),
          ((ℓ + 1 - k : ℕ) : ℝ) * risingTerm k x M * risingTerm (ℓ + 1 - k) y M := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ ℓ + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have : ((ℓ + 1 - k : ℕ) : ℝ) = (ℓ : ℝ) + 1 - k := by
        rw [Nat.cast_sub hk']; push_cast; ring
      rw [this]; ring
    have hA : ∑ k ∈ range (ℓ + 1 + 1), (k : ℝ) * risingTerm k x M * risingTerm (ℓ + 1 - k) y M =
        ∑ k ∈ range (ℓ + 1), (x + k * M) * (risingTerm k x M * risingTerm (ℓ - k) y M) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_add_right]
      have := risingTerm_succ_mul k x M
      push_cast
      rw [mul_assoc, ← mul_assoc ((k : ℝ) + 1), this]; ring
    have hB : ∑ k ∈ range (ℓ + 1 + 1),
          ((ℓ + 1 - k : ℕ) : ℝ) * risingTerm k x M * risingTerm (ℓ + 1 - k) y M =
        ∑ k ∈ range (ℓ + 1), (y + ((ℓ - k : ℕ) : ℝ) * M) *
          (risingTerm k x M * risingTerm (ℓ - k) y M) := by
      rw [sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have he : ℓ + 1 - k = (ℓ - k) + 1 := by omega
      rw [he]
      have := risingTerm_succ_mul (ℓ - k) y M
      push_cast [Nat.cast_sub hk'] at this ⊢
      rw [mul_comm _ (risingTerm k x M), mul_assoc, this]; ring
    rw [hsplit, hA, hB, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hk)
    push_cast [Nat.cast_sub hk']
    ring

/-- The exponential-type generating series of `risingTerm · x M`. -/
noncomputable def risingSeries (x M : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => risingTerm n x M

theorem risingSeries_mul (x y M : ℝ) :
    risingSeries x M * risingSeries y M = risingSeries (x + y) M := by
  ext n
  rw [PowerSeries.coeff_mul, risingSeries, risingSeries, risingSeries, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => risingTerm i x M * risingTerm j y M)]
  exact sum_range_risingTerm_mul x y M n

theorem risingSeries_zero (M : ℝ) : risingSeries 0 M = 1 := by
  ext n
  rw [risingSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases n with
  | zero => simp [risingTerm_zero_left]
  | succ n => simp [risingTerm_succ_zero]

theorem prod_risingSeries (s : Finset ℕ) (x : ℕ → ℝ) (M : ℝ) :
    ∏ i ∈ s, risingSeries (x i) M = risingSeries (∑ i ∈ s, x i) M := by
  induction s using Finset.induction_on with
  | empty => simp [risingSeries_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, risingSeries_mul]

theorem sum_finsuppAntidiag_prod_pow_le {s : Finset ℕ} {x : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hxM : ∀ i ∈ s, x i ≤ M) (ℓ : ℕ) :
    ∑ l ∈ s.finsuppAntidiag ℓ, ∏ i ∈ s, x i ^ l i ≤ risingTerm ℓ (∑ i ∈ s, x i) M := by
  have _ : 0 ≤ M := hM
  calc ∑ l ∈ s.finsuppAntidiag ℓ, ∏ i ∈ s, x i ^ l i
      ≤ ∑ l ∈ s.finsuppAntidiag ℓ, ∏ i ∈ s, risingTerm (l i) (x i) M :=
        sum_le_sum fun l _ => Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hx0 i hi) _)
          (fun i hi => pow_le_risingTerm _ (hx0 i hi) (hxM i hi))
    _ = PowerSeries.coeff ℓ (∏ i ∈ s, risingSeries (x i) M) := by
        rw [PowerSeries.coeff_prod]
        simp [risingSeries, PowerSeries.coeff_mk]
    _ = risingTerm ℓ (∑ i ∈ s, x i) M := by
        rw [prod_risingSeries, risingSeries, PowerSeries.coeff_mk]


/-! ### D2 -/

/-- `y (log (y+1) - log y) ≤ 1` for `y ≥ 0`. -/
theorem mul_log_succ_sub_log_le_one {y : ℝ} (hy : 0 ≤ y) :
    y * (Real.log (y + 1) - Real.log y) ≤ 1 := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp
  · have h1 := Real.log_le_sub_one_of_pos (x := (y + 1) / y) (by positivity)
    rw [Real.log_div (by positivity) h.ne'] at h1
    have h2 : y * ((y + 1) / y - 1) = 1 := by field_simp; ring
    calc y * (Real.log (y + 1) - Real.log y) ≤ y * ((y + 1) / y - 1) :=
          mul_le_mul_of_nonneg_left h1 h.le
      _ = 1 := h2

/-- `exp (G(m+k) - G(m)) ≤ (m+k)^{\underline k}` with `G(y) = y log y - y`. -/
theorem exp_le_descFactorial (m k : ℕ) :
    Real.exp (((m : ℝ) + k) * Real.log ((m : ℝ) + k) - ((m : ℝ) + k) -
      ((m : ℝ) * Real.log m - m)) ≤ ((m + k).descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by ring, Nat.succ_descFactorial_succ]
    push_cast
    set y : ℝ := (m : ℝ) + k with hy
    have hy0 : 0 ≤ y := by positivity
    have hstep := mul_log_succ_sub_log_le_one hy0
    have e : ((m : ℝ) + (k + 1)) = y + 1 := by rw [hy]; ring
    rw [e]
    have hsplit : (y + 1) * Real.log (y + 1) - (y + 1) - ((m : ℝ) * Real.log m - m) =
        ((y + 1) * Real.log (y + 1) - (y + 1) - (y * Real.log y - y)) +
        (y * Real.log y - y - ((m : ℝ) * Real.log m - m)) := by ring
    rw [hsplit, Real.exp_add]
    have hA : Real.exp ((y + 1) * Real.log (y + 1) - (y + 1) - (y * Real.log y - y)) ≤ y + 1 := by
      calc Real.exp ((y + 1) * Real.log (y + 1) - (y + 1) - (y * Real.log y - y))
          ≤ Real.exp (Real.log (y + 1)) := Real.exp_le_exp.2 (by linear_combination hstep)
        _ = y + 1 := Real.exp_log (by positivity)
    have hB : Real.exp (y * Real.log y - y - ((m : ℝ) * Real.log m - m)) ≤
        ((m + k).descFactorial k : ℝ) := ih
    calc Real.exp ((y + 1) * Real.log (y + 1) - (y + 1) - (y * Real.log y - y)) *
          Real.exp (y * Real.log y - y - ((m : ℝ) * Real.log m - m))
        ≤ (y + 1) * ((m + k).descFactorial k : ℝ) :=
          mul_le_mul hA hB (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hy]

theorem pow_div_descFactorial_le_fEnv {N k : ℕ} (hkN : k ≤ N) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hkα : (k : ℝ) ≤ α * N) :
    (N : ℝ) ^ k / (N.descFactorial k : ℝ) ≤ fEnv α ^ k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkN
  have hdpos : (0 : ℝ) < ((m + k).descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.2 (by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at hkα
  set Nr : ℝ := (m : ℝ) + k with hNr
  have hNpos : 0 < Nr := by positivity
  have hcast : ((m + k : ℕ) : ℝ) = Nr := by push_cast; rfl
  rw [div_le_iff₀ hdpos, hcast]
  have hD := exp_le_descFactorial m k
  rw [← hNr] at hD
  set D : ℝ := Nr * Real.log Nr - Nr - ((m : ℝ) * Real.log m - m) with hDdef
  -- the key exponent bound
  have hclaim : Real.exp (k * Real.log Nr - D) ≤ fEnv α ^ k := by
    unfold fEnv
    split_ifs with h
    · rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.2
      have hm : (0 : ℝ) < m := by
        rcases hmr.eq_or_lt with h0 | h0
        · exfalso
          rw [hNr, ← h0, zero_add] at hkα
          have := mul_lt_mul_of_pos_right h hkr
          linarith
        · exact h0
      set L := Real.log (1 - α) with hL
      set lam : ℝ := k / (Nr * α) with hlam
      have hlam0 : 0 ≤ lam := by positivity
      have hlam1 : lam ≤ 1 := by
        rw [hlam, div_le_one (by positivity)]; linarith
      have hconv := Real.convexOn_mul_log.2 (x := 1 - α) (Set.mem_Ici.2 (by linarith))
        (y := 1) (Set.mem_Ici.2 zero_le_one) hlam0 (sub_nonneg.2 hlam1) (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hconv
      have harg : lam * (1 - α) + (1 - lam) = (m : ℝ) / Nr := by
        rw [hlam]; field_simp; rw [hNr]; ring
      rw [harg, Real.log_div hm.ne' hNpos.ne'] at hconv
      -- hconv : m/Nr * (log m - log Nr) ≤ lam * ((1-α) * L)
      have h1 : (m : ℝ) * (Real.log m - Real.log Nr) ≤ Nr * (lam * ((1 - α) * L)) := by
        have := mul_le_mul_of_nonneg_left hconv hNpos.le
        calc (m : ℝ) * (Real.log m - Real.log Nr)
            = Nr * ((m : ℝ) / Nr * (Real.log m - Real.log Nr)) := by field_simp
          _ ≤ _ := this
      have h2 : Nr * (lam * ((1 - α) * L)) = (k : ℝ) * ((1 - α) / α * L) := by
        rw [hlam]; field_simp
      rw [hDdef]
      have e : (k : ℝ) * Real.log Nr -
          (Nr * Real.log Nr - Nr - ((m : ℝ) * Real.log m - m)) =
          (k : ℝ) + (m : ℝ) * (Real.log m - Real.log Nr) := by rw [hNr]; ring
      rw [e]
      linear_combination h1 + h2
    · rw [← Real.exp_natCast_mul]
      apply Real.exp_le_exp.2
      have hlog : (m : ℝ) * Real.log m ≤ (m : ℝ) * Real.log Nr := by
        rcases hmr.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hmr
      rw [hDdef]
      have e : (k : ℝ) * Real.log Nr -
          (Nr * Real.log Nr - Nr - ((m : ℝ) * Real.log m - m)) =
          (k : ℝ) + ((m : ℝ) * Real.log m - (m : ℝ) * Real.log Nr) := by rw [hNr]; ring
      rw [e]
      linarith
  have hpow : Nr ^ k = Real.exp (k * Real.log Nr - D) * Real.exp D := by
    rw [← Real.exp_add, sub_add_cancel, Real.exp_natCast_mul, Real.exp_log hNpos]
  rw [hpow]
  exact mul_le_mul hclaim hD (Real.exp_pos _).le
    (pow_nonneg (zero_le_one.trans (one_le_fEnv hα0 hα1)) k)

end RisingTerms

/-! ### Excited diagrams along the stairs slicing -/

section ExcitedPieces

open Finset

/-- The Frobenius diagonal hooks of `β` partition its cells. -/
theorem sum_hookLength_diag (β : YoungDiagram) :
    ∑ j ∈ Finset.range (durfeeRank β), hookLength β (j, j) = β.card := by
  rw [← sum_pieceLen β, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun j => hookLength β (j, j))]
  refine sum_congr rfl fun j _ => ?_
  have hj := mem_of_lt_durfeeRank j.isLt
  have h1 := β.mem_iff_lt_rowLen.1 hj
  have h2 := β.mem_iff_lt_colLen.1 hj
  simp only [Fintype.sum_bool, pieceLen, hookLength, Bool.false_eq_true, ↓reduceIte]
  omega

/-- A product over the cells of `μ` is the product over the pieces of its stairs slicing. -/
theorem prod_cells_eq_prod_pieceCell {M : Type*} [CommMonoid M] (μ : YoungDiagram)
    (F : ℕ × ℕ → M) :
    ∏ u ∈ μ.cells, F u = ∏ p : Fin (durfeeRank μ) × Bool,
      ∏ s ∈ range (pieceLen μ (p.1, p.2)), F (pieceCell (p.1, p.2) s) := by
  set r := durfeeRank μ
  have hcells : μ.cells = (univ : Finset (Fin r × Bool)).biUnion
      (fun p => (range (pieceLen μ (p.1, p.2))).image (pieceCell (p.1, p.2))) := by
    ext u
    rw [mem_biUnion, YoungDiagram.mem_cells]
    constructor
    · intro hu
      obtain ⟨p, hp, s, hs, rfl⟩ := exists_pieceCell hu
      exact ⟨(⟨p.1, hp⟩, p.2), mem_univ _, mem_image.2 ⟨s, mem_range.2 hs, rfl⟩⟩
    · rintro ⟨p, -, hu⟩
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
      exact pieceCell_mem (mem_range.1 hs)
  rw [hcells, prod_biUnion]
  · exact prod_congr rfl fun p _ => prod_image fun a _ b _ h => pieceCell_injective _ h
  · intro p _ q _ hpq
    rw [Function.onFun, disjoint_left]
    intro u hup huq
    obtain ⟨a, -, rfl⟩ := mem_image.1 hup
    obtain ⟨b, -, hb⟩ := mem_image.1 huq
    apply hpq
    obtain ⟨⟨t, ht⟩, e⟩ := p
    obtain ⟨⟨t', ht'⟩, e'⟩ := q
    unfold pieceCell at hb
    cases e <;> cases e' <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hb <;>
      first
      | (exfalso; omega)
      | (simp only [Prod.mk.injEq, Fin.mk.injEq, and_true]; omega)

/-- Each cell of an excited diagram has hook at most the diagonal hook of its piece. -/
theorem IsExcitation.hookLength_le_diag {β μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    {d : ℕ × ℕ → ℕ} (hE : IsExcitation μ E d) (hEβ : E ⊆ β.cells) (p : ℕ × Bool) {s : ℕ}
    (hs : s < pieceLen μ p) :
    hookLength β (shiftDiag d (pieceCell p s)) ≤
      hookLength β (p.1 + d (pieceCell p s), p.1 + d (pieceCell p s)) := by
  have h : shiftDiag d (pieceCell p s) ∈ β :=
    (YoungDiagram.mem_cells _).1 (hEβ (hE.image_eq ▸ mem_image.2 ⟨_, pieceCell_mem hs, rfl⟩))
  obtain ⟨t, e⟩ := p
  cases e <;> simp only [shiftDiag, pieceCell, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have h1 := β.mem_iff_lt_rowLen.1 h
    have h2 := β.mem_iff_lt_colLen.1 h
    have h3 := β.rowLen_anti (t + d (t + 1 + s, t)) (t + 1 + s + d (t + 1 + s, t)) (by omega)
    simp only [hookLength]
    omega
  · have h1 := β.mem_iff_lt_rowLen.1 h
    have h2 := β.mem_iff_lt_colLen.1 h
    have h3 := β.colLen_anti (t + d (t, t + s)) (t + s + d (t, t + s)) (by omega)
    simp only [hookLength]
    omega

/-- A product along a sequence with values in `range δ`, in terms of the counts of its values. -/
theorem prod_range_comp_eq_prod_pow_count {M : Type*} [CommMonoid M] (g : ℕ → M) (f : ℕ → ℕ)
    {ℓ δ : ℕ} (hf : ∀ s < ℓ, f s < δ) :
    ∏ s ∈ range ℓ, g (f s) =
      ∏ j ∈ range δ, g j ^ Multiset.toFinsupp (((List.range ℓ).map f : List ℕ) : Multiset ℕ) j := by
  set m : Multiset ℕ := (((List.range ℓ).map f : List ℕ) : Multiset ℕ) with hm
  have hsub : m.toFinset ⊆ range δ := by
    intro j hj
    rw [Multiset.mem_toFinset, hm, Multiset.mem_coe, List.mem_map] at hj
    obtain ⟨s, hs, rfl⟩ := hj
    exact mem_range.2 (hf s (List.mem_range.1 hs))
  simp only [Multiset.toFinsupp_apply]
  rw [← prod_subset hsub fun j _ hj => by
    rw [Multiset.count_eq_zero.2 fun h => hj (Multiset.mem_toFinset.2 h), pow_zero],
    ← Finset.prod_multiset_map_count, hm, Multiset.map_coe, Multiset.prod_coe, List.map_map,
    prod_eq_multiset_prod, range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.prod_coe]
  rfl

/-- The code of the excitation `d` on the piece `p`: the multiset of the diagonal indices
`p.1 + d(u_s)` visited along the piece. -/
noncomputable def pieceDiagMultiset (μ : YoungDiagram) (d : ℕ × ℕ → ℕ) (p : ℕ × Bool) :
    Multiset ℕ :=
  (((List.range (pieceLen μ p)).map fun s => p.1 + d (pieceCell p s) : List ℕ) : Multiset ℕ)

theorem IsExcitation.toFinsupp_pieceDiagMultiset_mem {β μ : YoungDiagram}
    {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ} (hE : IsExcitation μ E d) (hEβ : E ⊆ β.cells)
    (p : ℕ × Bool) :
    Multiset.toFinsupp (pieceDiagMultiset μ d p) ∈
      (range (durfeeRank β)).finsuppAntidiag (pieceLen μ p) := by
  have hmem : ∀ a ∈ pieceDiagMultiset μ d p, a ∈ range (durfeeRank β) := by
    intro a ha
    rw [pieceDiagMultiset, Multiset.mem_coe, List.mem_map] at ha
    obtain ⟨s, hs, rfl⟩ := ha
    exact mem_range.2 (hE.add_lt_durfeeRank hEβ p (List.mem_range.1 hs))
  rw [mem_finsuppAntidiag]
  constructor
  · change ∑ a ∈ range (durfeeRank β), (pieceDiagMultiset μ d p).count a = pieceLen μ p
    rw [Multiset.sum_count_eq_card hmem, pieceDiagMultiset, Multiset.coe_card, List.length_map,
      List.length_range]
  · rw [Multiset.toFinsupp_support]
    intro a ha
    exact hmem a (Multiset.mem_toFinset.1 ha)

/-- Two excitations with the same codes agree along each piece. -/
theorem IsExcitation.eq_of_pieceDiagMultiset_eq {μ : YoungDiagram} {E₁ E₂ : Finset (ℕ × ℕ)}
    {d₁ d₂ : ℕ × ℕ → ℕ} (h₁ : IsExcitation μ E₁ d₁) (h₂ : IsExcitation μ E₂ d₂) (p : ℕ × Bool)
    (h : pieceDiagMultiset μ d₁ p = pieceDiagMultiset μ d₂ p) {s : ℕ} (hs : s < pieceLen μ p) :
    d₁ (pieceCell p s) = d₂ (pieceCell p s) := by
  have hsorted : ∀ {E : Finset (ℕ × ℕ)} {d : ℕ × ℕ → ℕ}, IsExcitation μ E d →
      ((List.range (pieceLen μ p)).map fun s => p.1 + d (pieceCell p s)).Pairwise (· ≤ ·) := by
    intro E d hE
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} _ hb hab => ?_
    have := hE.pieceCell_mono p hab.le (List.mem_range.1 hb)
    omega
  rw [pieceDiagMultiset, pieceDiagMultiset, Multiset.coe_eq_coe] at h
  have hl := h.eq_of_pairwise' (hsorted h₁) (hsorted h₂)
  have := List.map_inj_left.1 hl s (List.mem_range.2 hs)
  simpa only [Nat.add_left_cancel_iff] using this

/-- The hook product of an excited diagram is at most the product of the diagonal hooks
indexed by its codes. -/
theorem IsExcitation.prod_hookLength_le {β μ : YoungDiagram} {E : Finset (ℕ × ℕ)}
    {d : ℕ × ℕ → ℕ} (hE : IsExcitation μ E d) (hEβ : E ⊆ β.cells) :
    ∏ u ∈ E, (hookLength β u : ℝ) ≤
      ∏ p : Fin (durfeeRank μ) × Bool, ∏ j ∈ range (durfeeRank β),
        (hookLength β (j, j) : ℝ) ^ Multiset.toFinsupp (pieceDiagMultiset μ d (p.1, p.2)) j := by
  have heq : ∏ u ∈ E, (hookLength β u : ℝ) =
      ∏ u ∈ μ.cells, (hookLength β (shiftDiag d u) : ℝ) := by
    rw [← hE.image_eq, prod_image hE.injOn]
  rw [heq, prod_cells_eq_prod_pieceCell]
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun p _ => ?_
  rw [pieceDiagMultiset, ← prod_range_comp_eq_prod_pow_count (fun j => (hookLength β (j, j) : ℝ))
    (fun s => p.1 + d (pieceCell (p.1, p.2) s)) fun s hs => hE.add_lt_durfeeRank hEβ (p.1, p.2) hs]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun s hs => ?_
  exact Nat.cast_le.2 (hE.hookLength_le_diag hEβ (p.1, p.2) (mem_range.1 hs))

/-- **Diagonal-hook bound**: the Naruse sum of `μ` inside `β` is at most the product over the
pieces of the stairs slicing of `μ` of the complete homogeneous sums of the diagonal hooks. -/
theorem sum_excited_le_prod_hsum {β μ : YoungDiagram} (hμ : μ ≤ β) :
    ∑ E ∈ excitedDiagrams β μ, ∏ u ∈ E, (hookLength β u : ℝ) ≤
      ∏ p : Fin (durfeeRank μ) × Bool,
        ∑ l ∈ (Finset.range (durfeeRank β)).finsuppAntidiag (pieceLen μ (p.1, p.2)),
          ∏ j ∈ Finset.range (durfeeRank β), (hookLength β (j, j) : ℝ) ^ l j := by
  let code : Finset (ℕ × ℕ) → Fin (durfeeRank μ) × Bool → ℕ →₀ ℕ := fun E p =>
    Multiset.toFinsupp (pieceDiagMultiset μ (excitationOf μ E) (p.1, p.2))
  let T := Fintype.piFinset fun p : Fin (durfeeRank μ) × Bool =>
    (range (durfeeRank β)).finsuppAntidiag (pieceLen μ (p.1, p.2))
  let G : (Fin (durfeeRank μ) × Bool → ℕ →₀ ℕ) → ℝ := fun c =>
    ∏ p, ∏ j ∈ range (durfeeRank β), (hookLength β (j, j) : ℝ) ^ c p j
  have hmaps : ∀ E ∈ excitedDiagrams β μ, code E ∈ T := fun E hE =>
    Fintype.mem_piFinset.2 fun p =>
      (isExcitation_excitationOf hμ hE).toFinsupp_pieceDiagMultiset_mem
        (subset_of_mem_excitedDiagrams hE) (p.1, p.2)
  have hinj : Set.InjOn code (excitedDiagrams β μ) := by
    intro E₁ h₁ E₂ h₂ h
    have e₁ := isExcitation_excitationOf hμ h₁
    have e₂ := isExcitation_excitationOf hμ h₂
    have hd : ∀ u ∈ μ.cells, excitationOf μ E₁ u = excitationOf μ E₂ u := by
      intro u hu
      obtain ⟨p, hp, s, hs, rfl⟩ := exists_pieceCell ((YoungDiagram.mem_cells _).1 hu)
      have hc : pieceDiagMultiset μ (excitationOf μ E₁) p =
          pieceDiagMultiset μ (excitationOf μ E₂) p :=
        Multiset.toFinsupp.injective (congrFun h (⟨p.1, hp⟩, p.2))
      exact e₁.eq_of_pieceDiagMultiset_eq e₂ p hc hs
    rw [← e₁.image_eq, ← e₂.image_eq]
    exact image_congr fun u hu => by simp only [shiftDiag, hd u hu]
  have hbound : ∀ E ∈ excitedDiagrams β μ, ∏ u ∈ E, (hookLength β u : ℝ) ≤ G (code E) :=
    fun E hE => (isExcitation_excitationOf hμ hE).prod_hookLength_le
      (subset_of_mem_excitedDiagrams hE)
  calc ∑ E ∈ excitedDiagrams β μ, ∏ u ∈ E, (hookLength β u : ℝ)
      ≤ ∑ E ∈ excitedDiagrams β μ, G (code E) := sum_le_sum hbound
    _ = ∑ c ∈ (excitedDiagrams β μ).image code, G c := (sum_image hinj).symm
    _ ≤ ∑ c ∈ T, G c :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmaps) fun _ _ _ =>
          prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
    _ = _ := (prod_univ_sum (fun p : Fin (durfeeRank μ) × Bool =>
          (range (durfeeRank β)).finsuppAntidiag (pieceLen μ (p.1, p.2)))
          (fun _ l => ∏ j ∈ range (durfeeRank β), (hookLength β (j, j) : ℝ) ^ l j)).symm

end ExcitedPieces

/-! ### The analytic bound on the piece product -/

section PieceProduct

open Finset

namespace ProdPiece

/-- Integrand `u log(1/u + λ)`, written so as to be continuous on all of `ℝ`. -/
noncomputable def phi (lam u : ℝ) : ℝ :=
  u * Real.log (1 + lam * |u|) - u * Real.log u

/-- `Ψ(s) = ∫_0^s u log(1/u + λ) du`. -/
noncomputable def Psi (lam s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, phi lam u

/-- `g(K) = log(1/√(2K) + λ)`. -/
noncomputable def gfun (lam K : ℝ) : ℝ := Real.log (1 / Real.sqrt (2 * K) + lam)

/-- `G(K) = Ψ(√(2K))`, a primitive of `g`. -/
noncomputable def Gfun (lam K : ℝ) : ℝ := Psi lam (Real.sqrt (2 * K))

lemma phi_continuous {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (phi lam) := by
  unfold phi
  refine (continuous_id.mul ?_).sub Real.continuous_mul_log
  refine Continuous.log (by fun_prop) (fun u => ?_)
  have : 0 ≤ lam * |u| := mul_nonneg hlam (abs_nonneg u)
  linarith

lemma Psi_hasDerivAt {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    HasDerivAt (Psi lam) (phi lam s) s :=
  ((phi_continuous hlam).integral_hasStrictDerivAt 0 s).hasDerivAt

lemma Psi_continuous {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (Psi lam) :=
  continuous_iff_continuousAt.2 fun s => (Psi_hasDerivAt hlam s).continuousAt

lemma Psi_zero (lam : ℝ) : Psi lam 0 = 0 := by
  simp [Psi]

lemma Gfun_continuous {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (Gfun lam) := by
  unfold Gfun
  exact (Psi_continuous hlam).comp (by fun_prop)

lemma Gfun_zero (lam : ℝ) : Gfun lam 0 = 0 := by
  simp [Gfun, Psi_zero]

lemma Gfun_hasDerivAt {lam : ℝ} (hlam : 0 ≤ lam) {K : ℝ} (hK : 0 < K) :
    HasDerivAt (Gfun lam) (gfun lam K) K := by
  have h2K : (2 * K) ≠ 0 := by positivity
  have hs : 0 < Real.sqrt (2 * K) := Real.sqrt_pos.2 (by positivity)
  have hsq : HasDerivAt (fun y => Real.sqrt (2 * y)) (2 / (2 * Real.sqrt (2 * K))) K := by
    have := ((hasDerivAt_id K).const_mul 2).sqrt (by simpa using h2K)
    simpa using this
  have h := (Psi_hasDerivAt hlam (Real.sqrt (2 * K))).comp K hsq
  refine h.congr_deriv ?_
  set s := Real.sqrt (2 * K)
  have h1 : 0 < 1 + lam * s := by nlinarith
  unfold phi gfun
  rw [abs_of_pos hs, show 1 / s + lam = (1 + lam * s) / s by field_simp,
    Real.log_div h1.ne' hs.ne']
  field_simp

lemma gfun_anti {lam : ℝ} (hlam : 0 ≤ lam) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    gfun lam b ≤ gfun lam a := by
  unfold gfun
  have hsa : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hsb : 0 < Real.sqrt (2 * b) := Real.sqrt_pos.2 (by linarith)
  have hle : Real.sqrt (2 * a) ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt (by linarith)
  apply Real.log_le_log (by positivity)
  have : 1 / Real.sqrt (2 * b) ≤ 1 / Real.sqrt (2 * a) := one_div_le_one_div_of_le hsa hle
  linarith

/-- Lower bound for an increment of `G` via the right endpoint. -/
lemma Gfun_incr_ge {lam : ℝ} (hlam : 0 ≤ lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * gfun lam b ≤ Gfun lam b - Gfun lam a := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Gfun lam) (gfun lam) hab
    (Gfun_continuous hlam).continuousOn
    (fun x hx => Gfun_hasDerivAt hlam (lt_of_le_of_lt ha hx.1))
  have hba : 0 < b - a := by linarith
  have hgc : gfun lam b ≤ gfun lam c :=
    gfun_anti hlam (lt_of_le_of_lt ha hc.1) hc.2.le
  rw [hcd, le_div_iff₀ hba] at hgc
  linarith

/-- Upper bound for an increment of `G` via the left endpoint. -/
lemma Gfun_incr_le {lam : ℝ} (hlam : 0 ≤ lam) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Gfun lam b - Gfun lam a ≤ (b - a) * gfun lam a := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (Gfun lam) (gfun lam) hab
    (Gfun_continuous hlam).continuousOn
    (fun x hx => Gfun_hasDerivAt hlam (lt_trans ha hx.1))
  have hba : 0 < b - a := by linarith
  have hgc : gfun lam c ≤ gfun lam a := gfun_anti hlam ha hc.1.le
  rw [hcd, div_le_iff₀ hba] at hgc
  linarith

/-- Midpoint concavity of `G`. -/
lemma Gfun_add_le {lam : ℝ} (hlam : 0 ≤ lam) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) :
    Gfun lam a + Gfun lam b ≤ 2 * Gfun lam ((a + b) / 2) := by
  wlog h : a ≤ b generalizing a b
  · have := this hb ha (by linarith) (by linarith)
    rw [add_comm b a] at this
    linarith
  set m := (a + b) / 2
  have hm : 0 < m := by positivity
  rcases eq_or_lt_of_le h with h | h
  · subst h
    have : m = a := by simp only [m]; ring
    rw [this]; linarith
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  have h1 := Gfun_incr_ge hlam ha ham
  have h2 := Gfun_incr_le hlam hm hmb
  have : b - m = m - a := by simp only [m]; ring
  rw [this] at h2
  linarith

/-- `Ψ(s) ≤ s²/4 - (s²/2) log s + λ s³/3`. -/
lemma Psi_le {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hs : 0 ≤ s) :
    Psi lam s ≤ s ^ 2 / 4 - s / 2 * (s * Real.log s) + lam * s ^ 3 / 3 := by
  rcases eq_or_lt_of_le hs with hs | hs
  · subst hs; simp [Psi_zero]
  set Q : ℝ → ℝ := fun t => t ^ 2 / 4 - t / 2 * (t * Real.log t) + lam * t ^ 3 / 3 - Psi lam t
  set Q' : ℝ → ℝ := fun t => lam * t ^ 2 - t * Real.log (1 + lam * t)
  have hQc : Continuous Q := by
    have := Psi_continuous hlam
    have := Real.continuous_mul_log
    fun_prop
  have hQd : ∀ t ∈ Set.Ioo 0 s, HasDerivAt Q (Q' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h := ((((hasDerivAt_pow 2 t).div_const 4).sub
      (((hasDerivAt_id t).div_const 2).mul ((hasDerivAt_id t).mul
        (Real.hasDerivAt_log ht0.ne')))).add
      (((hasDerivAt_pow 3 t).const_mul lam).div_const 3)).sub (Psi_hasDerivAt hlam t)
    refine h.congr_deriv ?_
    simp only [Q', phi, abs_of_pos ht0, Pi.mul_apply, id]
    field_simp
    ring
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope Q Q' hs hQc.continuousOn hQd
  have hQ0 : Q 0 = 0 := by simp [Q, Psi_zero]
  have hQ'c : 0 ≤ Q' c := by
    have hc0 : 0 < c := hc.1
    have h1 : 0 < 1 + lam * c := by nlinarith
    have := Real.log_le_sub_one_of_pos h1
    simp only [Q']
    nlinarith
  rw [hQ0, sub_zero, sub_zero, eq_div_iff hs.ne'] at hcd
  have : 0 ≤ Q s := by rw [← hcd]; positivity
  simp only [Q] at this
  linarith

/-- `2 G(k/2) ≤ k/2 - (k/2) log k + (2/3) λ k √k`. -/
lemma two_Gfun_half_le {lam : ℝ} (hlam : 0 ≤ lam) {k : ℝ} (hk : 0 ≤ k) :
    2 * Gfun lam (k / 2) ≤ k / 2 - k / 2 * Real.log k + 2 / 3 * lam * k * Real.sqrt k := by
  have h := Psi_le hlam (Real.sqrt_nonneg k)
  have e1 : Real.sqrt (2 * (k / 2)) = Real.sqrt k := by ring_nf
  have e2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk
  have e3 : Real.sqrt k ^ 3 = k * Real.sqrt k := by rw [pow_succ, e2]
  rw [e2, e3, Real.log_sqrt hk] at h
  unfold Gfun
  rw [e1]
  have : Real.sqrt k / 2 * (Real.sqrt k * (Real.log k / 2)) = k / 4 * Real.log k := by
    rw [show Real.sqrt k / 2 * (Real.sqrt k * (Real.log k / 2))
      = Real.sqrt k ^ 2 / 4 * Real.log k by ring, e2]
  linarith

/-- Per-piece Stirling bound: `(1 + xλ)^x / x! ≤ exp(x + x g(T))` when `x ≤ T`, `2T ≤ x(x+1)`. -/
lemma piece_le {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ} (hx : 1 ≤ x) {T : ℝ}
    (hT1 : (x : ℝ) ≤ T) (hT2 : 2 * T ≤ (x : ℝ) * (x + 1)) :
    (1 + (x : ℝ) * lam) ^ x / (x.factorial : ℝ) ≤ Real.exp (x + x * gfun lam T) := by
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hT : 0 < T := by linarith
  set β := 1 / Real.sqrt (2 * T) with hβ
  set B := β + lam with hB
  set A := 1 / (x : ℝ) + lam with hA
  have hs : 0 < Real.sqrt (2 * T) := Real.sqrt_pos.2 (by positivity)
  have hβpos : 0 < β := by positivity
  have hβsq : β ^ 2 * (2 * T) = 1 := by
    rw [hβ, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hβx : 1 ≤ β ^ 2 * ((x : ℝ) * (x + 1)) := by
    have : β ^ 2 * (2 * T) ≤ β ^ 2 * ((x : ℝ) * (x + 1)) :=
      mul_le_mul_of_nonneg_left hT2 (by positivity)
    linarith
  have hβx1 : 1 ≤ β * (x + 1) := by
    by_contra hcon
    replace hcon := not_le.1 hcon
    have h0 : 0 ≤ β * (x + 1) := by positivity
    have : (β * (x + 1)) ^ 2 < 1 := by nlinarith
    nlinarith
  have hBpos : 0 < B := by positivity
  have hApos : 0 < A := by positivity
  -- `A² ≤ (1 + 1/x) B²`
  have hAB : A ^ 2 ≤ (1 + 1 / (x : ℝ)) * B ^ 2 := by
    have hx0 : (0 : ℝ) < x := by linarith
    have e1 : A ^ 2 = (1 + lam * x) ^ 2 / (x : ℝ) ^ 2 := by
      rw [hA]; field_simp
    have e2 : (1 + 1 / (x : ℝ)) * B ^ 2 = ((x : ℝ) * (x + 1)) * B ^ 2 / (x : ℝ) ^ 2 := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hB]
    have h3 : 2 * lam * x ≤ 2 * lam * x * (β * (x + 1)) := by
      have : 0 ≤ 2 * lam * x := by positivity
      nlinarith
    have h4 : lam ^ 2 * x ^ 2 ≤ lam ^ 2 * (x * (x + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    nlinarith
  have hpow : (A ^ x) ^ 2 ≤ (Real.sqrt (2 * Real.pi * x) * B ^ x) ^ 2 := by
    have h1 : (1 + 1 / (x : ℝ)) ^ x ≤ Real.exp 1 := by
      calc (1 + 1 / (x : ℝ)) ^ x ≤ Real.exp (1 / (x : ℝ)) ^ x := by
            apply pow_le_pow_left₀ (by positivity)
            have := Real.add_one_le_exp (1 / (x : ℝ)); linarith
        _ = Real.exp 1 := by
            rw [← Real.exp_natCast_mul]; congr 1; field_simp
    have h2 : Real.exp 1 ≤ 2 * Real.pi * x := by
      have := Real.exp_one_lt_three
      have := Real.two_le_pi
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm x 2, pow_mul, pow_mul]
    calc (A ^ 2) ^ x ≤ ((1 + 1 / (x : ℝ)) * B ^ 2) ^ x :=
          pow_le_pow_left₀ (by positivity) hAB x
      _ = (1 + 1 / (x : ℝ)) ^ x * (B ^ 2) ^ x := mul_pow _ _ _
      _ ≤ (2 * Real.pi * x) * (B ^ 2) ^ x := by
          apply mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have hAx : A ^ x ≤ Real.sqrt (2 * Real.pi * x) * B ^ x :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hpow
  -- assemble
  have hst := Stirling.le_factorial_stirling x
  have hfac : (0 : ℝ) < x.factorial := by exact_mod_cast Nat.factorial_pos x
  have hrhs : Real.exp (x + x * gfun lam T) = (Real.exp 1 * B) ^ x := by
    rw [show (x : ℝ) + x * gfun lam T = x * (1 + gfun lam T) by ring, Real.exp_natCast_mul,
      Real.exp_add, gfun, ← hβ, ← hB, Real.exp_log hBpos]
  rw [hrhs, div_le_iff₀ hfac]
  have e1 : (1 + (x : ℝ) * lam) = x * A := by
    rw [hA]; field_simp
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc (1 + (x : ℝ) * lam) ^ x = (x : ℝ) ^ x * A ^ x := by rw [e1, mul_pow]
    _ ≤ (x : ℝ) ^ x * (Real.sqrt (2 * Real.pi * x) * B ^ x) :=
        mul_le_mul_of_nonneg_left hAx (by positivity)
    _ = (Real.exp 1 * B) ^ x * (Real.sqrt (2 * Real.pi * x) * ((x : ℝ) / Real.exp 1) ^ x) := by
        rw [mul_pow, div_pow]
        field_simp
    _ ≤ (Real.exp 1 * B) ^ x * (x.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left hst (by positivity)

/-- The piece factor `(1 + nλ)^n / n!`. -/
noncomputable def piece (lam : ℝ) (n : ℕ) : ℝ := (1 + (n : ℝ) * lam) ^ n / (n.factorial : ℝ)

lemma piece_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) : 0 ≤ piece lam n := by
  unfold piece; positivity

/-- One family: a strictly decreasing (by at least one per step) sequence `y 0 > y 1 > ⋯`. -/
lemma family_le {lam : ℝ} (hlam : 0 ≤ lam) (r : ℕ) :
    ∀ y : ℕ → ℕ, (∀ n, n + 1 < r → y (n + 1) + 1 ≤ y n) →
      (∏ m ∈ range r, piece lam (y m) ≤
        Real.exp (((∑ m ∈ range r, y m : ℕ) : ℝ) + Gfun lam ((∑ m ∈ range r, y m : ℕ) : ℝ))) ∧
      2 * (∑ m ∈ range r, y m) ≤ y 0 * (y 0 + 1) := by
  induction r with
  | zero => intro y _; simp [Gfun_zero]
  | succ r ih =>
    intro y hy
    obtain ⟨ih1, ih2⟩ := ih (fun n => y (n + 1)) (fun n hn => hy (n + 1) (by omega))
    set S' := ∑ m ∈ range r, y (m + 1) with hS'
    have hsum : ∑ m ∈ range (r + 1), y m = S' + y 0 := sum_range_succ' _ _
    have h2 : 2 * (S' + y 0) ≤ y 0 * (y 0 + 1) := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · have : S' = 0 := by simp [hS', hr]
        rw [this]; nlinarith [Nat.le_mul_self (y 0)]
      · have h01 := hy 0 (by omega)
        simp only [zero_add] at h01
        nlinarith
    refine ⟨?_, by rw [hsum]; exact h2⟩
    rw [prod_range_succ', hsum]
    have hpiece : piece lam (y 0) ≤
        Real.exp ((y 0 : ℝ) + (Gfun lam ((S' + y 0 : ℕ) : ℝ) - Gfun lam (S' : ℝ))) := by
      rcases Nat.eq_zero_or_pos (y 0) with h0 | h0
      · rw [h0]; simp [piece]
      · have hpl := piece_le hlam (x := y 0) h0 (T := ((S' + y 0 : ℕ) : ℝ))
          (by push_cast; have : (0 : ℝ) ≤ S' := by positivity
              linarith)
          (by exact_mod_cast h2)
        have hG := Gfun_incr_ge hlam (a := (S' : ℝ)) (b := ((S' + y 0 : ℕ) : ℝ))
          (by positivity) (by push_cast; have : (0 : ℝ) < y 0 := by exact_mod_cast h0
                              linarith)
        have : ((S' + y 0 : ℕ) : ℝ) - S' = y 0 := by push_cast; ring
        rw [this] at hG
        refine hpl.trans (Real.exp_le_exp.2 ?_)
        linarith
    calc (∏ m ∈ range r, piece lam (y (m + 1))) * piece lam (y 0)
        ≤ Real.exp ((S' : ℝ) + Gfun lam (S' : ℝ)) *
          Real.exp ((y 0 : ℝ) + (Gfun lam ((S' + y 0 : ℕ) : ℝ) - Gfun lam (S' : ℝ))) :=
          mul_le_mul ih1 hpiece (piece_nonneg hlam _) (Real.exp_pos _).le
      _ = Real.exp (((S' + y 0 : ℕ) : ℝ) + Gfun lam ((S' + y 0 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

end ProdPiece

open ProdPiece in
theorem prod_piece_le {r : ℕ} (ℓ : Fin r × Bool → ℕ)
    (hdec : ∀ b : Bool, ∀ i j : Fin r, i < j → ℓ (j, b) + ((j : ℕ) - (i : ℕ)) ≤ ℓ (i, b))
    (hk : 1 ≤ ∑ p, ℓ p) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∏ p, (1 + (ℓ p : ℝ) * lam) ^ ℓ p / ((ℓ p).factorial : ℝ) ≤
      (Real.exp (3 / 2) * Real.exp (2 / 3 * lam * Real.sqrt (∑ p, ℓ p : ℕ)) /
        Real.sqrt (∑ p, ℓ p : ℕ)) ^ (∑ p, ℓ p) := by
  -- the two families as sequences indexed by `ℕ`
  let y : Bool → ℕ → ℕ := fun b m => if h : m < r then ℓ (⟨m, h⟩, b) else 0
  have hy : ∀ b (i : Fin r), y b i = ℓ (i, b) := by
    intro b i; simp [y, i.isLt]
  have hyd : ∀ b n, n + 1 < r → y b (n + 1) + 1 ≤ y b n := by
    intro b n hn
    have h := hdec b ⟨n, by omega⟩ ⟨n + 1, hn⟩ (by simp [Fin.lt_def])
    simpa [y, hn, show n < r by omega] using h
  have hprod : ∀ b, ∏ i : Fin r, piece lam (ℓ (i, b)) = ∏ m ∈ range r, piece lam (y b m) := by
    intro b
    rw [← Fin.prod_univ_eq_prod_range (fun m => piece lam (y b m)) r]
    simp only [hy]
  have hsumb : ∀ b, ∑ i : Fin r, ℓ (i, b) = ∑ m ∈ range r, y b m := by
    intro b
    rw [← Fin.sum_univ_eq_sum_range (fun m => y b m) r]
    simp only [hy]
  set St := ∑ m ∈ range r, y true m with hSt
  set Sf := ∑ m ∈ range r, y false m with hSf
  have hk' : ∑ p, ℓ p = St + Sf := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool, hsumb, hsumb]
  have hP : ∏ p, (1 + (ℓ p : ℝ) * lam) ^ ℓ p / ((ℓ p).factorial : ℝ)
      = (∏ m ∈ range r, piece lam (y true m)) * ∏ m ∈ range r, piece lam (y false m) := by
    rw [← hprod, ← hprod, Fintype.prod_prod_type_right, Fintype.prod_bool]
    rfl
  obtain ⟨ht, -⟩ := family_le hlam r (y true) (hyd true)
  obtain ⟨hf, -⟩ := family_le hlam r (y false) (hyd false)
  rw [hP, hk']
  set k : ℕ := St + Sf with hkdef
  have hkpos : (0 : ℝ) < k := by rw [← hk'] at *; exact_mod_cast hk
  have hconc := Gfun_add_le hlam (a := (St : ℝ)) (b := (Sf : ℝ)) (by positivity) (by positivity)
    (by have : ((St : ℝ) + Sf) = k := by rw [hkdef]; push_cast; ring
        linarith)
  have hcast : ((St : ℝ) + Sf) = k := by rw [hkdef]; push_cast; ring
  rw [hcast] at hconc
  have hhalf := two_Gfun_half_le hlam hkpos.le
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkpos
  have hrhs : (Real.exp (3 / 2) * Real.exp (2 / 3 * lam * Real.sqrt (k : ℝ)) /
        Real.sqrt (k : ℝ)) ^ k =
      Real.exp ((k : ℝ) + (k / 2 - k / 2 * Real.log k + 2 / 3 * lam * k * Real.sqrt k)) := by
    rw [← Real.exp_log hsk, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_natCast_mul,
      Real.log_sqrt hkpos.le]
    congr 1; ring
  rw [hrhs]
  calc (∏ m ∈ range r, piece lam (y true m)) * ∏ m ∈ range r, piece lam (y false m)
      ≤ Real.exp ((St : ℝ) + Gfun lam St) * Real.exp ((Sf : ℝ) + Gfun lam Sf) :=
        mul_le_mul ht hf (prod_nonneg fun _ _ => piece_nonneg hlam _) (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) + (Gfun lam St + Gfun lam Sf)) := by
        rw [← Real.exp_add, ← hcast]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end PieceProduct

/-! ### Frobenius-hook strict-decrease Naruse bound -/

section FrobeniusHook

theorem pieceLen_add_le (μ : YoungDiagram) (b : Bool) (i j : Fin (durfeeRank μ)) (hij : i < j) :
    pieceLen μ ((j : ℕ), b) + ((j : ℕ) - (i : ℕ)) ≤ pieceLen μ ((i : ℕ), b) := by
  have hi := mem_of_lt_durfeeRank i.isLt
  have hj := mem_of_lt_durfeeRank j.isLt
  have hij' : (i : ℕ) < j := hij
  have hri := μ.mem_iff_lt_rowLen.1 hi
  have hrj := μ.mem_iff_lt_rowLen.1 hj
  have hci := μ.mem_iff_lt_colLen.1 hi
  have hcj := μ.mem_iff_lt_colLen.1 hj
  have hr := μ.rowLen_anti (i : ℕ) (j : ℕ) hij'.le
  have hc := μ.colLen_anti (i : ℕ) (j : ℕ) hij'.le
  cases b <;> simp only [pieceLen, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem risingTerm_le (ℓ : ℕ) {x M : ℝ} (hx : 0 < x) (hM : 0 ≤ M) :
    risingTerm ℓ x M ≤ x ^ ℓ * ((1 + (ℓ : ℝ) * (M / x)) ^ ℓ / (ℓ.factorial : ℝ)) := by
  unfold risingTerm
  rw [← mul_div_assoc]
  gcongr
  rw [← mul_pow]
  calc ∏ t ∈ Finset.range ℓ, (x + (t : ℝ) * M) ≤ ∏ _t ∈ Finset.range ℓ, (x + (ℓ : ℝ) * M) := by
        refine Finset.prod_le_prod₀ (fun t _ => by positivity) fun t ht => ?_
        have : (t : ℝ) ≤ ℓ := by exact_mod_cast (Finset.mem_range.1 ht).le
        nlinarith
    _ = (x * (1 + (ℓ : ℝ) * (M / x))) ^ ℓ := by
        rw [Finset.prod_const, Finset.card_range]
        congr 1
        field_simp

/-- **Frobenius-hook strict-decrease Naruse bound**. -/
theorem skewSYTCount_div_le_frobeniusHook {N : ℕ} (hN : 1 ≤ N) {β μ : YoungDiagram}
    (hβ : β.card = N) (hμ : μ ≤ β) (hk : 1 ≤ μ.card) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hkα : (μ.card : ℝ) ≤ α * N) :
    (skewSYTCount β μ : ℝ) / (sytCount β : ℝ) ≤
      (Real.exp (3 / 2 : ℝ) * fEnv α *
        Real.exp (2 * ((β.rowLen 0 + β.colLen 0 - 1 : ℕ) : ℝ) * Real.sqrt μ.card / (3 * (N : ℝ))) /
          Real.sqrt μ.card) ^ μ.card := by
  set k := μ.card with hkdef
  set H := β.rowLen 0 + β.colLen 0 - 1 with hHdef
  set δ := durfeeRank β with hδ
  set r := durfeeRank μ with hr
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hkN : k ≤ N := by
    rw [← hβ]
    exact Finset.card_le_card (YoungDiagram.cells_subset_iff.2 hμ)
  have hD : (0 : ℝ) < N.descFactorial k := Nat.cast_pos.2 (Nat.descFactorial_pos.2 hkN)
  -- Naruse's formula
  have hNar := naruseFormula_of_le hμ
  unfold NaruseFormula at hNar
  rw [hNar, hβ]
  -- the diagonal hooks
  have hdiag_le : ∀ j ∈ Finset.range δ, (hookLength β (j, j) : ℝ) ≤ H := by
    intro j _
    exact_mod_cast hookLength_le β (j, j)
  have hdiag_sum : ∑ j ∈ Finset.range δ, (hookLength β (j, j) : ℝ) = N := by
    rw [← hβ, ← sum_hookLength_diag β]
    push_cast
    rfl
  set ℓ : Fin r × Bool → ℕ := fun p => pieceLen μ (p.1, p.2) with hℓ
  have hℓsum : ∑ p, ℓ p = k := sum_pieceLen μ
  set lam : ℝ := (H : ℝ) / N with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hS : ∑ E ∈ excitedDiagrams β μ, ∏ u ∈ E, (hookLength β u : ℝ) ≤
      (N : ℝ) ^ k * ∏ p, (1 + (ℓ p : ℝ) * lam) ^ ℓ p / ((ℓ p).factorial : ℝ) := by
    refine (sum_excited_le_prod_hsum hμ).trans ?_
    calc ∏ p : Fin r × Bool, ∑ l ∈ (Finset.range δ).finsuppAntidiag (pieceLen μ (p.1, p.2)),
          ∏ j ∈ Finset.range δ, (hookLength β (j, j) : ℝ) ^ l j
        ≤ ∏ p : Fin r × Bool, risingTerm (ℓ p) (N : ℝ) (H : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun l _ =>
            Finset.prod_nonneg fun j _ => by positivity) fun p _ => ?_
          have h := sum_finsuppAntidiag_prod_pow_le (s := Finset.range δ)
            (x := fun j => (hookLength β (j, j) : ℝ)) (M := (H : ℝ)) (Nat.cast_nonneg _)
            (fun j _ => Nat.cast_nonneg _) hdiag_le (ℓ p)
          rw [hdiag_sum] at h
          exact h
      _ ≤ ∏ p : Fin r × Bool, ((N : ℝ) ^ ℓ p *
            ((1 + (ℓ p : ℝ) * lam) ^ ℓ p / ((ℓ p).factorial : ℝ))) := by
          refine Finset.prod_le_prod₀ (fun p _ => ?_) fun p _ => risingTerm_le (ℓ p) hN0
            (Nat.cast_nonneg _)
          unfold risingTerm
          positivity
      _ = (N : ℝ) ^ k * ∏ p, (1 + (ℓ p : ℝ) * lam) ^ ℓ p / ((ℓ p).factorial : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hℓsum]
  have hC := prod_piece_le ℓ (fun b i j hij => pieceLen_add_le μ b i j hij)
    (by rw [hℓsum]; exact hk) hlam0
  rw [hℓsum] at hC
  have hF := pow_div_descFactorial_le_fEnv hkN hα.1 hα.2 hkα
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hexp : Real.exp (2 / 3 * lam * Real.sqrt k) =
      Real.exp (2 * (H : ℝ) * Real.sqrt k / (3 * (N : ℝ))) := by
    congr 1; rw [hlam]; field_simp
  rw [hexp] at hC
  have hfe : 0 ≤ fEnv α := by
    unfold fEnv; split_ifs <;> positivity
  calc ((N.descFactorial k : ℝ))⁻¹ * ∑ E ∈ excitedDiagrams β μ, ∏ u ∈ E, (hookLength β u : ℝ)
      ≤ ((N.descFactorial k : ℝ))⁻¹ * ((N : ℝ) ^ k *
          (Real.exp (3 / 2) * Real.exp (2 * (H : ℝ) * Real.sqrt k / (3 * (N : ℝ))) /
            Real.sqrt k) ^ k) := by
        gcongr
        exact hS.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    _ = ((N : ℝ) ^ k / (N.descFactorial k : ℝ)) *
          (Real.exp (3 / 2) * Real.exp (2 * (H : ℝ) * Real.sqrt k / (3 * (N : ℝ))) /
            Real.sqrt k) ^ k := by ring
    _ ≤ fEnv α ^ k * (Real.exp (3 / 2) * Real.exp (2 * (H : ℝ) * Real.sqrt k / (3 * (N : ℝ))) /
            Real.sqrt k) ^ k := by gcongr
    _ = _ := by rw [← mul_pow]; congr 1; ring

end FrobeniusHook

/-! ### The fixed-point-free exponential formula -/

section FpfExponential

open Finset Equiv

section FpfRecurrence

/-- Extend a permutation of `Fin m` to `Fin (m + 1)` by fixing `Fin.last m`. -/
def fpfExtLast {m : ℕ} (σ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  Perm.viaFintypeEmbedding σ Fin.castSuccEmb

theorem fpfExtLast_castSucc {m : ℕ} (σ : Perm (Fin m)) (i : Fin m) :
    fpfExtLast σ i.castSucc = (σ i).castSucc :=
  Perm.viaFintypeEmbedding_apply_image σ Fin.castSuccEmb i

theorem fpfExtLast_last {m : ℕ} (σ : Perm (Fin m)) :
    fpfExtLast σ (Fin.last m) = Fin.last m := by
  apply Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

theorem permLength_fpfExtLast {m : ℕ} (σ : Perm (Fin m)) :
    permLength (fpfExtLast σ) = permLength σ := by
  let p : Fin (m + 1) → Prop := fun x => x ≠ Fin.last m
  have hp : ∀ x, p (fpfExtLast σ x) ↔ p x := by
    intro x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp only [p, fpfExtLast_last]
    · simp only [p, fpfExtLast_castSucc, ne_eq, Fin.castSucc_ne_last, not_false_eq_true]
  rw [permLength_subtypePerm_add hp]
  have h1 : permLength ((fpfExtLast σ).subtypePerm hp) = permLength σ := by
    let e : Fin m ≃ {x : Fin (m + 1) // p x} :=
      { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x => x.val.castPred x.property
        left_inv := fun _ => Fin.castPred_castSucc
        right_inv := fun x => Subtype.ext (Fin.castSucc_castPred x.val x.property) }
    rw [← permLength_equiv_conj e σ]
    congr 1
    ext ⟨x, hx⟩
    have hx' : (e.symm ⟨x, hx⟩).castSucc = x := Fin.castSucc_castPred x hx
    change (fpfExtLast σ x).val = ((σ (e.symm ⟨x, hx⟩)).castSucc : Fin (m + 1)).val
    rw [← fpfExtLast_castSucc, hx']
  have h2 : permLength ((fpfExtLast σ).subtypePerm (p := fun x => ¬ p x)
      (fun x => not_congr (hp x))) = 0 := by
    rw [permLength_eq_zero_iff]
    ext ⟨x, hx⟩
    have hxeq : x = Fin.last m := by simpa [p] using hx
    subst hxeq
    simp [fpfExtLast_last]
  omega

/-- Restrict a permutation of `Fin (m + 1)` fixing `Fin.last m` to `Fin m`. -/
noncomputable def fpfRestrictLast {m : ℕ} (τ : Perm (Fin (m + 1)))
    (hfix : τ (Fin.last m) = Fin.last m) : Perm (Fin m) :=
  Equiv.ofBijective
    (fun i : Fin m => (τ i.castSucc).castPred (fun heq =>
      Fin.castSucc_ne_last i (τ.injective (heq.trans hfix.symm))))
    ⟨fun i j hij => by
       have := congrArg Fin.castSucc hij
       rw [Fin.castSucc_castPred, Fin.castSucc_castPred] at this
       exact Fin.castSucc_injective _ (τ.injective this),
     fun j => by
       have hne : τ⁻¹ j.castSucc ≠ Fin.last m := fun heq =>
         Fin.castSucc_ne_last j (by
           rw [← Equiv.apply_symm_apply τ j.castSucc, ← Perm.inv_def, heq, hfix])
       refine ⟨(τ⁻¹ j.castSucc).castPred hne, ?_⟩
       apply Fin.castSucc_injective
       rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Perm.inv_def]
       exact Equiv.apply_symm_apply τ j.castSucc⟩

theorem fpfExtLast_fpfRestrictLast {m : ℕ} (τ : Perm (Fin (m + 1)))
    (hfix : τ (Fin.last m) = Fin.last m) :
    fpfExtLast (fpfRestrictLast τ hfix) = τ := by
  ext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · rw [fpfExtLast_last, hfix]
  · rw [fpfExtLast_castSucc]
    have hne : τ i.castSucc ≠ Fin.last m := fun heq =>
      Fin.castSucc_ne_last i (τ.injective (heq.trans hfix.symm))
    exact congrArg Fin.val (Fin.castSucc_castPred (τ i.castSucc) hne)

/-- Every permutation of `Fin (m + 1)` is uniquely `swap j last * fpfExtLast σ`. -/
theorem sum_perm_succ_eq {m : ℕ} (F : Perm (Fin (m + 1)) → ℝ) :
    ∑ π, F π = ∑ j : Fin (m + 1), ∑ σ : Perm (Fin m),
      F (swap j (Fin.last m) * fpfExtLast σ) := by
  let e : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) :=
    { toFun := fun p => swap p.1 (Fin.last m) * fpfExtLast p.2
      invFun := fun σ =>
        let j := σ (Fin.last m)
        let τ := swap j (Fin.last m) * σ
        have hfix : τ (Fin.last m) = Fin.last m := by simp [τ, j, Perm.mul_apply]
        (j, fpfRestrictLast τ hfix)
      left_inv := fun ⟨j, σ'⟩ => by
        have hj : (swap j (Fin.last m) * fpfExtLast σ') (Fin.last m) = j := by
          simp [Perm.mul_apply, fpfExtLast_last]
        apply Prod.ext
        · exact hj
        · dsimp only
          set τ := swap ((swap j (Fin.last m) * fpfExtLast σ') (Fin.last m)) (Fin.last m) *
              (swap j (Fin.last m) * fpfExtLast σ')
          have hτ : τ = fpfExtLast σ' := by
            simp only [τ, hj, ← mul_assoc, swap_mul_self, one_mul]
          ext i
          have h1 : (fpfRestrictLast τ (by simp [τ, Perm.mul_apply]) i).castSucc =
              (σ' i).castSucc := by
            rw [← fpfExtLast_castSucc, fpfExtLast_fpfRestrictLast, hτ, fpfExtLast_castSucc]
          exact congrArg Fin.val (Fin.castSucc_injective m h1)
      right_inv := fun σ => by
        dsimp only
        rw [fpfExtLast_fpfRestrictLast]
        simp [← mul_assoc] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- Summing over permutations fixing the last point. -/
theorem sum_ite_fix_last {m : ℕ} (H : Perm (Fin (m + 1)) → ℝ) :
    ∑ τ, (if τ (Fin.last m) = Fin.last m then H τ else 0) =
      ∑ σ : Perm (Fin m), H (fpfExtLast σ) := by
  rw [sum_perm_succ_eq, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, ∑ σ : Perm (Fin m),
      (if (swap i.castSucc (Fin.last m) * fpfExtLast σ) (Fin.last m) = Fin.last m then
        H (swap i.castSucc (Fin.last m) * fpfExtLast σ) else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    rw [Perm.mul_apply, fpfExtLast_last, swap_apply_right]
    exact Fin.castSucc_ne_last i
  rw [Finset.sum_eq_zero (fun i _ => h1 i), zero_add, swap_self, ← Perm.one_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [one_mul, ite_eq_left (fpfExtLast_last σ)]


/-- Unnormalized fixed-point-free weight `s_m = ∑_{π fpf} y^{|π|}`. -/
theorem sum_fpf_succ (m : ℕ) (y : ℝ) :
    ∑ π ∈ fpfPerms (m + 1), y ^ permLength π =
      y * ∑ i : Fin m, ∑ σ : Perm (Fin m),
        (if ∀ x, x ≠ i → σ x ≠ x then y ^ permLength σ else 0) := by
  have hcond : ∀ (i : Fin m) (σ : Perm (Fin m)),
      (∀ x, (swap i.castSucc (Fin.last m) * fpfExtLast σ) x ≠ x) ↔
        (∀ x, x ≠ i → σ x ≠ x) := by
    intro i σ
    rw [Fin.forall_fin_succ']
    have hlast : (swap i.castSucc (Fin.last m) * fpfExtLast σ) (Fin.last m) ≠ Fin.last m := by
      rw [Perm.mul_apply, fpfExtLast_last, swap_apply_right]
      exact Fin.castSucc_ne_last i
    have hx : ∀ x : Fin m, (swap i.castSucc (Fin.last m) * fpfExtLast σ) x.castSucc ≠
        x.castSucc ↔ (x ≠ i → σ x ≠ x) := by
      intro x
      rw [Perm.mul_apply, fpfExtLast_castSucc]
      by_cases hσ : σ x = i
      · rw [hσ, swap_apply_left]
        constructor
        · intro _ hxi h
          exact hxi h.symm
        · intro _
          exact (Fin.castSucc_ne_last x).symm
      · rw [swap_apply_of_ne_of_ne (fun h => hσ (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last _), Ne, Fin.castSucc_inj]
        constructor
        · intro h _
          exact h
        · intro h
          by_cases hxi : x = i
          · subst hxi
            exact hσ
          · exact h hxi
    exact ⟨fun h x => (hx x).1 (h.1 x), fun h => ⟨fun x => (hx x).2 (h x), hlast⟩⟩
  rw [Finset.sum_filter, sum_perm_succ_eq, Fin.sum_univ_castSucc]
  have hzero : ∑ σ : Perm (Fin m),
      (if ∀ x, (swap (Fin.last m) (Fin.last m) * fpfExtLast σ) x ≠ x then
        y ^ permLength (swap (Fin.last m) (Fin.last m) * fpfExtLast σ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ite_eq_right ?_
    intro h
    apply h (Fin.last m)
    rw [swap_self, ← Perm.one_def, one_mul, fpfExtLast_last]
  rw [hzero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hnot : ¬ (fpfExtLast σ).SameCycle i.castSucc (Fin.last m) := fun hsc =>
    Fin.castSucc_ne_last i (hsc.eq_of_right (fpfExtLast_last σ))
  rw [permLength_swap_mul_of_not_sameCycle hnot, permLength_fpfExtLast, pow_succ',
    mul_ite, mul_zero]
  exact if_congr (hcond i σ) rfl rfl

/-- Splitting by whether `i` is fixed. -/
theorem sum_ite_ne_fix_eq (m : ℕ) (y : ℝ) (i : Fin m) :
    ∑ σ : Perm (Fin m), (if ∀ x, x ≠ i → σ x ≠ x then y ^ permLength σ else 0) =
      ∑ π ∈ fpfPerms m, y ^ permLength π +
        ∑ σ : Perm (Fin m), (if ∀ x, σ x = x ↔ x = i then y ^ permLength σ else 0) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hi : σ i = i
  · have h1 : ¬ ∀ x, σ x ≠ x := fun h => h i hi
    have h2 : (∀ x, x ≠ i → σ x ≠ x) ↔ (∀ x, σ x = x ↔ x = i) := by
      constructor
      · intro h x
        constructor
        · intro hx
          by_contra hxi
          exact h x hxi hx
        · intro hx
          rw [hx]
          exact hi
      · intro h x hxi hx
        exact hxi ((h x).1 hx)
    rw [ite_eq_right (fun h => absurd h h1), zero_add]
    exact if_congr h2 rfl rfl
  · have h1 : (∀ x, x ≠ i → σ x ≠ x) ↔ (∀ x, σ x ≠ x) := by
      constructor
      · intro h x
        by_cases hxi : x = i
        · rw [hxi]
          exact hi
        · exact h x hxi
      · intro h x _
        exact h x
    have h2 : ¬ ∀ x, σ x = x ↔ x = i := fun h => hi ((h i).2 rfl)
    rw [ite_eq_right (fun h => absurd h h2), add_zero]
    exact if_congr h1 rfl rfl

/-- Permutations of `Fin (k + 1)` whose only fixed point is `i` carry weight `s_k`. -/
theorem sum_ite_fix_eq_single (k : ℕ) (y : ℝ) (i : Fin (k + 1)) :
    ∑ σ : Perm (Fin (k + 1)), (if ∀ x, σ x = x ↔ x = i then y ^ permLength σ else 0) =
      ∑ π ∈ fpfPerms k, y ^ permLength π := by
  set g : Perm (Fin (k + 1)) := swap i (Fin.last k) with hg
  rw [← Equiv.sum_comp (MulAut.conj g).toEquiv]
  have hpt : ∀ τ : Perm (Fin (k + 1)),
      (if ∀ x, (MulAut.conj g).toEquiv τ x = x ↔ x = i then
        y ^ permLength ((MulAut.conj g).toEquiv τ) else 0) =
      if τ (Fin.last k) = Fin.last k then
        (if ∀ x, τ x = x ↔ x = Fin.last k then y ^ permLength τ else 0) else 0 := by
    intro τ
    have hc : (MulAut.conj g).toEquiv τ = g * τ * g⁻¹ := MulAut.conj_apply g τ
    rw [hc, permLength_conj]
    have hkey : ∀ x, (g * τ * g⁻¹) x = x ↔ τ (g x) = g x := by
      intro x
      rw [Perm.mul_apply, Perm.mul_apply, hg, swap_inv, swap_apply_eq_iff]
    have hxi : ∀ x, x = i ↔ g x = Fin.last k := by
      intro x
      rw [hg, swap_apply_eq_iff, swap_apply_right]
    have hiff : (∀ x, (g * τ * g⁻¹) x = x ↔ x = i) ↔ (∀ x, τ x = x ↔ x = Fin.last k) := by
      constructor
      · intro h x
        have hx := h (g x)
        rw [hkey, hxi, hg, swap_apply_self] at hx
        exact hx
      · intro h x
        rw [hkey, hxi]
        exact h (g x)
    rw [if_congr hiff rfl rfl]
    by_cases hl : τ (Fin.last k) = Fin.last k
    · rw [ite_eq_left hl]
    · rw [ite_eq_right hl]
      exact ite_eq_right fun h => hl ((h (Fin.last k)).2 rfl)
  simp_rw [hpt]
  rw [sum_ite_fix_last, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [permLength_fpfExtLast]
  refine if_congr ?_ rfl rfl
  rw [Fin.forall_fin_succ']
  simp only [fpfExtLast_castSucc, fpfExtLast_last, Fin.castSucc_inj,
    Fin.castSucc_ne_last, iff_false]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem sum_fpf_succ_succ (k : ℕ) (y : ℝ) :
    ∑ π ∈ fpfPerms (k + 2), y ^ permLength π =
      ((k : ℝ) + 1) * y * (∑ π ∈ fpfPerms (k + 1), y ^ permLength π +
        ∑ π ∈ fpfPerms k, y ^ permLength π) := by
  rw [sum_fpf_succ]
  simp_rw [sum_ite_ne_fix_eq, sum_ite_fix_eq_single]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end FpfRecurrence

theorem fpfWeight_zero (y : ℝ) : fpfWeight 0 y = 1 := by
  unfold fpfWeight
  rw [Finset.sum_filter, Fintype.sum_subsingleton _ 1,
    ite_eq_left (fun x : Fin 0 => x.elim0), permLength_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul]

theorem fpfWeight_one (y : ℝ) : fpfWeight 1 y = 0 := by
  unfold fpfWeight
  rw [Finset.sum_filter, Finset.sum_eq_zero, mul_zero]
  intro π _
  exact ite_eq_right fun h => h 0 (Subsingleton.elim _ _)

/-- The fixed-point-free recurrence, as an identity valid for every `y`. -/
theorem fpfWeight_succ_succ_eq (k : ℕ) (y : ℝ) :
    ((k : ℝ) + 2) * fpfWeight (k + 2) y =
      y * (((k : ℝ) + 1) * fpfWeight (k + 1) y + fpfWeight k y) := by
  unfold fpfWeight
  rw [sum_fpf_succ_succ, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
  push_cast
  field_simp
  ring

theorem fpfWeight_succ_succ_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ((k : ℝ) + 2) * fpfWeight (k + 2) y ≤
      y * (((k : ℝ) + 1) * fpfWeight (k + 1) y + fpfWeight k y) := by
  -- The sign hypothesis is not needed: equality holds for every `y`.
  have _hy : 0 ≤ y := hy
  exact (fpfWeight_succ_succ_eq k y).le

theorem sum_mul_pow_le_exp_of_rec (S : ℕ → ℝ) {y t : ℝ} (h0 : S 0 = 1) (h1 : S 1 = 0)
    (hS : ∀ k, 0 ≤ S k)
    (hrec : ∀ k : ℕ, ((k : ℝ) + 2) * S (k + 2) ≤ y * (((k : ℝ) + 1) * S (k + 1) + S k))
    (hy : 0 < y) (ht : 0 ≤ t) (hty : t * y < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), S k * t ^ k ≤
      Real.exp ((-Real.log (1 - t * y) - t * y) / y) := by
  -- The polynomial inequality `(1 - x y) x P'(x) - y x² P(x) ≤ 0`.
  have hD : ∀ x : ℝ, 0 ≤ x → ∀ K : ℕ,
      (1 - x * y) * ∑ k ∈ range (K + 2), (k : ℝ) * S k * x ^ k -
          y * ∑ k ∈ range (K + 2), S k * x ^ (k + 2) ≤
        -y * x ^ (K + 2) * (((K : ℝ) + 1) * S (K + 1) + S K) - y * S (K + 1) * x ^ (K + 3) := by
    intro x hx K
    induction K with
    | zero =>
      simp only [sum_range_succ, sum_range_zero, h0, h1]
      push_cast
      exact le_of_eq (by ring)
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ (fun k => S k * x ^ (k + 2))]
      have hxK : 0 ≤ x ^ (K + 2) := pow_nonneg hx _
      have hr := mul_le_mul_of_nonneg_left (hrec K) hxK
      push_cast
      linear_combination ih + hr
  have hD0 : ∀ x : ℝ, 0 ≤ x →
      (1 - x * y) * ∑ k ∈ range (K + 1), (k : ℝ) * S k * x ^ k -
          y * ∑ k ∈ range (K + 1), S k * x ^ (k + 2) ≤ 0 := by
    intro x hx
    cases K with
    | zero =>
      simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero, zero_add, h0, one_mul]
      have : 0 ≤ y * x ^ 2 := mul_nonneg hy.le (pow_nonneg hx 2)
      linarith
    | succ K =>
      have hb := hD x hx K
      have h2 : 0 ≤ y * x ^ (K + 2) * (((K : ℝ) + 1) * S (K + 1) + S K) :=
        mul_nonneg (mul_nonneg hy.le (pow_nonneg hx _))
          (add_nonneg (mul_nonneg (by positivity) (hS _)) (hS _))
      have h3 : 0 ≤ y * S (K + 1) * x ^ (K + 3) :=
        mul_nonneg (mul_nonneg hy.le (hS _)) (pow_nonneg hx _)
      linarith
  -- The functions.
  set P : ℝ → ℝ := fun x => ∑ k ∈ range (K + 1), S k * x ^ k with hPdef
  set P' : ℝ → ℝ := fun x => ∑ k ∈ range (K + 1), S k * ((k : ℝ) * x ^ (k - 1)) with hP'def
  set G : ℝ → ℝ := fun x => (-Real.log (1 - x * y) - x * y) / y with hGdef
  set G' : ℝ → ℝ := fun x => (-(-(1 * y) / (1 - x * y)) - 1 * y) / y with hG'def
  set φ : ℝ → ℝ := fun x => P x * Real.exp (-G x) with hφdef
  set φ' : ℝ → ℝ := fun x => P' x * Real.exp (-G x) + P x * (Real.exp (-G x) * -G' x)
    with hφ'def
  have hderiv : ∀ x : ℝ, 1 - x * y ≠ 0 → HasDerivAt φ (φ' x) x := by
    intro x hx
    have hP : HasDerivAt P (P' x) x :=
      HasDerivAt.fun_sum (A := fun k x => S k * x ^ k) fun k _ =>
        (hasDerivAt_pow k x).const_mul (S k)
    have hu : HasDerivAt (fun x => 1 - x * y) (-(1 * y)) x :=
      ((hasDerivAt_id' x).mul_const y).const_sub 1
    have hG : HasDerivAt G (G' x) x :=
      (((hu.log hx).neg).sub ((hasDerivAt_id' x).mul_const y)).div_const y
    exact hP.mul hG.neg.exp
  have hpos : ∀ x ∈ Set.Icc 0 t, 0 < 1 - x * y := by
    intro x hx
    have : x * y ≤ t * y := mul_le_mul_of_nonneg_right hx.2 hy.le
    linarith
  have hcont : ContinuousOn φ (Set.Icc 0 t) := fun x hx =>
    (hderiv x (hpos x hx).ne').continuousAt.continuousWithinAt
  have hanti : AntitoneOn φ (Set.Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Icc 0 t) hcont
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact (hderiv x (hpos x (Set.Ioo_subset_Icc_self hx)).ne').hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have hu := hpos x (Set.Ioo_subset_Icc_self hx)
      have hune : 1 - x * y ≠ 0 := hu.ne'
      have hyne : y ≠ 0 := hy.ne'
      have hxP' : x * P' x = ∑ k ∈ range (K + 1), (k : ℝ) * S k * x ^ k := by
        simp only [hP'def]
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        cases k with
        | zero => simp only [Nat.cast_zero, zero_mul, mul_zero]
        | succ k =>
          rw [Nat.add_sub_cancel, pow_succ]
          ring
      have hx2P : x ^ 2 * P x = ∑ k ∈ range (K + 1), S k * x ^ (k + 2) := by
        simp only [hPdef]
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [pow_add]
        ring
      have hDx := hD0 x hx0.le
      rw [← hxP', ← hx2P] at hDx
      have hG'x : G' x = x * y / (1 - x * y) := by
        simp only [hG'def]
        obtain ⟨u, hu'⟩ : ∃ u, u = 1 - x * y := ⟨_, rfl⟩
        have hxy : x * y = 1 - u := by rw [hu']; ring
        rw [← hu', hxy]
        rw [← hu'] at hune
        field_simp
      have hneg : ((1 - x * y) * P' x - x * y * P x) * x ≤ 0 := by linarith
      have hneg' := nonpos_of_mul_nonpos_left hneg hx0
      have heq : φ' x = Real.exp (-G x) * (((1 - x * y) * P' x - x * y * P x) / (1 - x * y)) := by
        simp only [hφ'def]
        rw [hG'x]
        field_simp
        ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (div_nonpos_of_nonpos_of_nonneg hneg' hu.le)
  have hle := hanti (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
  have hP0 : P 0 = 1 := by
    simp only [hPdef]
    rw [sum_range_succ', sum_eq_zero fun k _ => by rw [zero_pow (Nat.succ_ne_zero k), mul_zero],
      zero_add, pow_zero, mul_one, h0]
  have hG0 : G 0 = 0 := by
    simp only [hGdef, zero_mul, sub_zero, Real.log_one, neg_zero, zero_div]
  have hφ0 : φ 0 = 1 := by
    simp only [hφdef]
    rw [hP0, hG0, neg_zero, Real.exp_zero, mul_one]
  rw [hφ0] at hle
  change P t ≤ Real.exp (G t)
  have hφt : φ t = P t / Real.exp (G t) := by
    simp only [hφdef]
    rw [Real.exp_neg, div_eq_mul_inv]
  rw [hφt, div_le_one (Real.exp_pos _)] at hle
  exact hle

theorem one_add_sum_fpfWeight_le_exp {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (hty : t * y < 1)
    (K : ℕ) :
    1 + ∑ k ∈ Finset.Icc 2 K, t ^ k * fpfWeight k y ≤
      Real.exp ((-Real.log (1 - t * y) - t * y) / y) := by
  have heq : ∀ K : ℕ, 1 + ∑ k ∈ Finset.Icc 2 K, t ^ k * fpfWeight k y =
      ∑ k ∈ Finset.range (K + 1), fpfWeight k y * t ^ k := by
    intro K
    induction K with
    | zero =>
      rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, Finset.sum_range_one,
        fpfWeight_zero, pow_zero, mul_one, add_zero]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      rcases Nat.eq_zero_or_pos K with hK | hK
      · subst hK
        rw [Finset.Icc_eq_empty (by norm_num), Finset.Icc_eq_empty (by norm_num),
          Finset.sum_empty, fpfWeight_one, zero_mul, add_zero, add_zero]
      · rw [Finset.sum_Icc_succ_top (by omega), mul_comm (t ^ (K + 1)), add_assoc]
  rw [heq K]
  exact sum_mul_pow_le_exp_of_rec (fun k => fpfWeight k y) (fpfWeight_zero y) (fpfWeight_one y)
    (fun k => fpfWeight_nonneg k hy.le) (fun k => fpfWeight_succ_succ_le k hy.le) hy ht hty K

theorem pow_mul_fpfWeight_le_exp {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) (hty : t * y < 1)
    (k : ℕ) :
    t ^ k * fpfWeight k y ≤ Real.exp ((-Real.log (1 - t * y) - t * y) / y) := by
  refine le_trans ?_ (sum_mul_pow_le_exp_of_rec (fun k => fpfWeight k y) (fpfWeight_zero y)
    (fpfWeight_one y) (fun k => fpfWeight_nonneg k hy.le) (fun k => fpfWeight_succ_succ_le k hy.le)
    hy ht hty k)
  rw [mul_comm]
  exact Finset.single_le_sum (f := fun j => fpfWeight j y * t ^ j)
    (fun j _ => mul_nonneg (fpfWeight_nonneg j hy.le) (pow_nonneg ht j))
    (Finset.self_mem_range_succ k)

theorem neg_log_one_sub_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    -Real.log (1 - q) - q ≤ q ^ 2 / 2 + q ^ 3 / (1 - q) := by
  have habs : |q| = q := abs_of_nonneg hq0
  have h := Real.abs_log_sub_add_sum_range_le (by rw [habs]; exact hq1) 2
  rw [habs] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add] at h
  have h' := (abs_le.1 h).1
  norm_num at h'
  linarith

end FpfExponential

/-! ### Refined Féray–Śniady bound -/

section RefinedFS

open Equiv

/-- `(1 + a) log(1 + a) − a`, the primitive of `log(1 + a)`. -/
noncomputable def logPrim (a : ℝ) : ℝ := (1 + a) * Real.log (1 + a) - a

theorem log_one_add_mul_le_logPrim_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.log (1 + a) ≤ logPrim b - logPrim a := by
  unfold logPrim
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hlog : Real.log (1 + b) - Real.log (1 + a) ≥ 1 - (1 + a) / (1 + b) := by
    rw [← Real.log_div h1b.ne' h1a.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos h1b h1a)
    rwa [inv_div] at h
  have key : (1 + b) * (Real.log (1 + b) - Real.log (1 + a)) ≥ b - a := by
    have := mul_le_mul_of_nonneg_left hlog h1b.le
    have e : (1 + b) * (1 - (1 + a) / (1 + b)) = b - a := by field_simp; ring
    linarith
  nlinarith

/-- `∏_{j<l} (1 + j/l) ≤ (4/e)^l`. -/
theorem prod_one_add_div_le (l : ℕ) :
    ∏ j ∈ Finset.range l, (1 + (j : ℝ) / l) ≤ (4 / Real.exp 1) ^ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hterm : ∀ j ∈ Finset.range l, (1 + (j : ℝ) / l) ≤
      Real.exp (l * (logPrim (((j : ℝ) + 1) / l) - logPrim ((j : ℝ) / l))) := by
    intro j _
    have h1 : 0 < 1 + (j : ℝ) / l := by positivity
    rw [← Real.exp_log h1]
    refine Real.exp_le_exp.2 ?_
    have h := log_one_add_mul_le_logPrim_sub (a := (j : ℝ) / l) (b := ((j : ℝ) + 1) / l)
      (by positivity) (by gcongr; linarith)
    have e : (((j : ℝ) + 1) / l - (j : ℝ) / l) = 1 / l := by field_simp; ring
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hl0.le
    rwa [← mul_assoc, mul_one_div_cancel hl0.ne', one_mul] at this
  refine (Finset.prod_le_prod₀ (fun j _ => by positivity) hterm).trans (le_of_eq ?_)
  rw [← Real.exp_sum, ← Finset.mul_sum]
  have htel : ∑ j ∈ Finset.range l, (logPrim (((j : ℝ) + 1) / l) - logPrim ((j : ℝ) / l)) =
      logPrim ((l : ℝ) / l) - logPrim ((0 : ℕ) / l) := by
    have := Finset.sum_range_sub (fun j : ℕ => logPrim ((j : ℝ) / l)) l
    simpa only [Nat.cast_add, Nat.cast_one] using this
  rw [htel, div_self hl0.ne', Nat.cast_zero, zero_div]
  unfold logPrim
  rw [show (1 : ℝ) + 1 = 2 by norm_num, add_zero, Real.log_one, mul_zero, sub_zero,
    div_pow, ← Real.exp_natCast_mul, mul_one]
  rw [show (4 : ℝ) ^ l = Real.exp (l * Real.log 4) by
    rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity), Real.rpow_natCast]]
  rw [← Real.exp_sub]
  congr 1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- `∑_{σ ∈ S_l} A^{-|σ|} ≤ (4/e)^l` for `l ≤ A`. -/
theorem sum_inv_pow_permLength_le_four_div_exp {l : ℕ} {A : ℝ} (hl : 1 ≤ l) (hlA : (l : ℝ) ≤ A) :
    ∑ σ : Equiv.Perm (Fin l), A⁻¹ ^ permLength σ ≤ (4 / Real.exp 1) ^ l := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hA : 0 < A := hl0.trans_le hlA
  rw [sum_pow_permLength]
  refine le_trans (Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_)
    (prod_one_add_div_le l)
  rw [← div_eq_mul_inv]
  gcongr

/-- The compatibility-count sum of `sum_compatCount_le`, with the Stirling factor kept exact. -/
theorem sum_compatCount_le_refined (μ : YoungDiagram) {l : ℕ} (hl : 1 ≤ l)
    (π : Equiv.Perm (Fin l)) {A : ℝ}
    (hmax : (max (μ.rowLen 0) (μ.colLen 0) : ℝ) ≤ A)
    (hlA : (l : ℝ) ≤ A) (hAn : A ≤ (μ.card : ℝ)) :
    ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => p.1 * p.2 = π),
      (compatCount μ p.1 p.2 : ℝ) ≤
      (16 / Real.exp 1) ^ l * A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) := by
  have hA : 0 < A := lt_of_lt_of_le (by exact_mod_cast hl) hlA
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let S := Finset.univ.filter (fun p : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => p.1 * p.2 = π)
  have hstep1 : ∑ p ∈ S, (compatCount μ p.1 p.2 : ℝ) ≤
      A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) *
        ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hmul : p.1 * p.2 = π := (Finset.mem_filter.mp hp).2
    have hbd := star_forest_bound μ p.1 p.2 hmax hAn hA
    rw [hmul, zpow_neg, zpow_natCast, ← inv_pow] at hbd
    exact hbd
  let φ : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) → Equiv.Perm (Fin l) := fun p =>
    (exists_orbit_reduction p.1 p.2).choose
  have hφ_spec : ∀ p ∈ S,
      let σ₁' := φ p
      let σ₂' := σ₁'⁻¹ * π
      permLength σ₂' = permLength (σ₂' * p.2⁻¹) + permLength p.2 ∧
      permLength σ₁' = excessO p.1 p.2 := by
    intro p hp
    have hmul : p.1 * p.2 = π := (Finset.mem_filter.mp hp).2
    obtain ⟨σ₂', h1, _, h3, _, h5⟩ := (exists_orbit_reduction p.1 p.2).choose_spec
    have hσ2' : σ₂' = (φ p)⁻¹ * π := by
      apply mul_left_cancel (a := φ p)
      rw [h1, hmul, mul_inv_cancel_left]
    dsimp only
    rw [← hσ2']
    exact ⟨h3, h5⟩
  have hstep2 : ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 ≤
      (4 : ℝ) ^ (l - 1) * ∑ σ₁' : Equiv.Perm (Fin l), A⁻¹ ^ permLength σ₁' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ₁' _ => ?_
    have hconst : ∑ p ∈ S.filter (fun p => φ p = σ₁'), A⁻¹ ^ excessO p.1 p.2 =
        ((S.filter (fun p => φ p = σ₁')).card : ℝ) * A⁻¹ ^ permLength σ₁' := by
      have hterm : ∀ p ∈ S.filter (fun p => φ p = σ₁'),
          A⁻¹ ^ excessO p.1 p.2 = A⁻¹ ^ permLength σ₁' := by
        intro p hp
        obtain ⟨hpS, hφp⟩ := Finset.mem_filter.mp hp
        rw [← hφp, (hφ_spec p hpS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard_le : (S.filter (fun p => φ p = σ₁')).card ≤
        (geodesicSet (σ₁'⁻¹ * π)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpS, hφp⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_coe, mem_geodesicSet]
        have hspec := (hφ_spec p hpS).1
        rw [hφp] at hspec
        exact hspec.symm
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 * p₁.2 = π := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have h2 : p₂.1 * p₂.2 = π := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        apply Prod.ext
        · exact mul_right_cancel (b := p₁.2) (by rw [h1, ← h2, heq])
        · exact heq
    have hgeo_le := card_geodesic_le_four_pow_card_sub_one (σ₁'⁻¹ * π)
    simp only [Fintype.card_fin] at hgeo_le
    exact_mod_cast le_trans hcard_le hgeo_le
  have hstep3 := sum_inv_pow_permLength_le_four_div_exp hl hlA
  have h16 : (4 : ℝ) ^ (l - 1) * (4 / Real.exp 1) ^ l ≤ (16 / Real.exp 1) ^ l := by
    have h4 : (4 : ℝ) ^ (l - 1) ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) (Nat.sub_le l 1)
    calc (4 : ℝ) ^ (l - 1) * (4 / Real.exp 1) ^ l ≤ 4 ^ l * (4 / Real.exp 1) ^ l :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (16 / Real.exp 1) ^ l := by rw [← mul_pow]; congr 1; ring
  calc
    ∑ p ∈ S, (compatCount μ p.1 p.2 : ℝ)
        ≤ A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) *
            ∑ p ∈ S, A⁻¹ ^ excessO p.1 p.2 := hstep1
    _ ≤ A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) * (16 / Real.exp 1) ^ l := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hstep2.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))).trans h16
    _ = (16 / Real.exp 1) ^ l * A ^ permLength π * (μ.card : ℝ) ^ (l - permLength π) := by ring

/-- **Refined Féray–Śniady bound**: for `1 ≤ l ≤ n`, `π ∈ S_l ≤ S_n`, and
`max(λ₁, λ'₁, l) ≤ A ≤ n`, `|χ^λ(π) / f^λ| ≤ (16/e)^l A^|π| n^(l-|π|) / n^{\underline l}`. -/
theorem spechtChar_div_dim_le_refined {n : ℕ} (p : Nat.Partition n) {l : ℕ} (hl : 1 ≤ l)
    (h : l ≤ n) (π : Equiv.Perm (Fin l)) {A : ℝ}
    (hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
      ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A)
    (hlA : (l : ℝ) ≤ A) (hAn : A ≤ (n : ℝ)) :
    ‖spechtChar p (embedPerm h π) / spechtChar p 1‖ ≤
      (16 / Real.exp 1 : ℝ) ^ l * A ^ permLength π * (n : ℝ) ^ (l - permLength π) /
        (n.descFactorial l : ℝ) := by
  have hD : (0 : ℝ) < n.descFactorial l := Nat.cast_pos.2 (Nat.descFactorial_pos.2 h)
  have hcard : ((YoungDiagram.ofPartition p).card : ℝ) = n := by
    rw [YoungDiagram.card_ofPartition]
  have hbound := sum_compatCount_le_refined (YoungDiagram.ofPartition p) hl π hmax hlA
    (by rw [hcard]; exact hAn)
  rw [hcard] at hbound
  rw [le_div_iff₀ hD]
  have hsign : ∀ σ : Equiv.Perm (Fin l), ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  calc ‖spechtChar p (embedPerm h π) / spechtChar p 1‖ * (n.descFactorial l : ℝ)
        = ‖(n.descFactorial l : ℂ) * (spechtChar p (embedPerm h π) / spechtChar p 1)‖ := by
          rw [norm_mul, Complex.norm_natCast, mul_comm]
    _ = ‖∑ q ∈ Finset.univ.filter
          (fun q : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => q.1 * q.2 = π),
        ((Equiv.Perm.sign q.1 : ℤ) : ℂ) *
          (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ)‖ := by
          rw [descFactorial_mul_spechtChar_div_eq_sum_compatCount]
    _ ≤ ∑ q ∈ Finset.univ.filter
          (fun q : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => q.1 * q.2 = π),
        ‖((Equiv.Perm.sign q.1 : ℤ) : ℂ) *
          (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ q ∈ Finset.univ.filter
          (fun q : Equiv.Perm (Fin l) × Equiv.Perm (Fin l) => q.1 * q.2 = π),
        (compatCount (YoungDiagram.ofPartition p) q.1 q.2 : ℝ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [norm_mul, hsign, one_mul, Complex.norm_natCast]
    _ ≤ _ := hbound

end RefinedFS

/-! ### Support-range bounds -/

section RangeBounds

open Equiv


section Assembly

variable {N : ℕ}

/-- **Refined small-support bound** in `paper/paper.tex`: if `N^k / N^{\underline k} ≤ Φ^k`, then
`|T_k| ≤ ((16/e) Φ ‖E‖_F)^k S_k(A/N)`. -/
theorem norm_derangSum_le_refined (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {A Φ : ℝ}
    (hmax : (max ((YoungDiagram.ofPartition p).rowLen 0)
      ((YoungDiagram.ofPartition p).colLen 0) : ℝ) ≤ A)
    (hkA : (k : ℝ) ≤ A) (hAN : A ≤ (N : ℝ))
    (hΦ : (N : ℝ) ^ k / (N.descFactorial k : ℝ) ≤ Φ ^ k) :
    ‖derangSum p E k‖ ≤ (16 / Real.exp 1 * Φ * frobNorm E) ^ k * fpfWeight k (A / N) := by
  have h := norm_derangSum_le_sum_fpf p E hkN
  refine h.trans ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD : (0 : ℝ) < N.descFactorial k := Nat.cast_pos.2 (Nat.descFactorial_pos.2 hkN)
  have hterm : ∀ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hkN π) / spechtChar p 1‖ ≤
      (16 / Real.exp 1) ^ k * ((N : ℝ) ^ k / (N.descFactorial k : ℝ)) * (A / N) ^ permLength π := by
    intro π _
    refine (spechtChar_div_dim_le_refined p hk1 hkN π hmax hkA hAN).trans (le_of_eq ?_)
    have hl : permLength π ≤ k := by
      unfold permLength; rw [Fintype.card_fin]; exact Nat.sub_le _ _
    have hNk : (N : ℝ) ^ k = (N : ℝ) ^ (k - permLength π) * (N : ℝ) ^ permLength π := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, hNk]
    field_simp
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hN0 _).ne']
  have hsum : ∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hkN π) / spechtChar p 1‖ ≤
      (16 / Real.exp 1) ^ k * Φ ^ k * ∑ π ∈ fpfPerms k, (A / N) ^ permLength π := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π hπ => (hterm π hπ).trans ?_
    have hA0 : 0 ≤ A := le_trans (Nat.cast_nonneg _) hkA
    gcongr
  have hx0 : 0 ≤ frobNorm E := Real.sqrt_nonneg _
  unfold fpfWeight
  calc frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ *
        ∑ π ∈ fpfPerms k, ‖spechtChar p (embedPerm hkN π) / spechtChar p 1‖)
      ≤ frobNorm E ^ k * ((k.factorial : ℝ)⁻¹ *
        ((16 / Real.exp 1) ^ k * Φ ^ k * ∑ π ∈ fpfPerms k, (A / N) ^ permLength π)) := by
        gcongr
    _ = (16 / Real.exp 1 * Φ * frobNorm E) ^ k * ((k.factorial : ℝ)⁻¹ *
        ∑ π ∈ fpfPerms k, (A / N) ^ permLength π) := by rw [mul_pow, mul_pow]; ring

/-- **Large-support bound** from a skew-dimension bound `f^{p/μ}/f^p ≤ (B/√k)^k`:
`|T_k| ≤ e^{π √(k/6)} (B ‖E‖_F / √k)^k`. -/
theorem norm_derangSum_le_of_skew (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {k : ℕ} (hk : k ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (hskew : ∀ μ : Nat.Partition k,
      YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition p →
      (skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ) ≤ (B / Real.sqrt k) ^ k) :
    ‖derangSum p E k‖ ≤ Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) *
      (B * frobNorm E / Real.sqrt k) ^ k := by
  set X : ℝ := (B / Real.sqrt k) ^ k with hX
  have hX0 : 0 ≤ X := by positivity
  have hμ : ∀ μ : Nat.Partition k,
      (skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ) ≤ X := by
    intro μ
    by_cases hle : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition p
    · exact hskew μ hle
    · rw [skewSYTCount_of_not_le hle, Nat.cast_zero, zero_div]
      exact hX0
  have hsum : ∑ μ : Nat.Partition k,
      ((skewSYTCount (YoungDiagram.ofPartition p) (YoungDiagram.ofPartition μ) : ℝ) /
        (sytCount (YoungDiagram.ofPartition p) : ℝ)) ^ 2 ≤
      Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3)) * X ^ 2 := by
    calc _ ≤ ∑ _μ : Nat.Partition k, X ^ 2 := Finset.sum_le_sum fun μ _ =>
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hμ μ) 2
      _ = (Fintype.card (Nat.Partition k) : ℝ) * X ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_partition_le_exp k) (sq_nonneg _)
  have hsqrt : Real.sqrt (Real.exp (Real.pi * Real.sqrt (2 * (k : ℝ) / 3)) * X ^ 2) =
      Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * X := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq hX0, ← Real.exp_half]
    congr 2
    have h4 : Real.sqrt (2 * (k : ℝ) / 3) = Real.sqrt 4 * Real.sqrt ((k : ℝ) / 6) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have h5 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, h5]; ring
  have h := norm_derangSum_le_orthogonality p E hk
  refine h.trans ?_
  calc frobNorm E ^ k * Real.sqrt _
      ≤ frobNorm E ^ k * (Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * X) := by
        rw [← hsqrt]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
          (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = _ := by
        rw [hX, div_pow, div_pow, mul_pow]
        ring

end Assembly

end RangeBounds

/-! ### Numerical constants -/

section SharpNumerics

section Numerics

theorem exp_le_one_div_one_sub {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    Real.exp z ≤ 1 / (1 - z) := by
  rcases h0.lt_or_eq with h | h
  · exact (Real.exp_bound_div_one_sub_of_interval' h h1).le
  · subst h; norm_num

theorem exp_one_le_num : Real.exp 1 ≤ 27182818286 / 10000000000 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem exp_three_le_num : Real.exp 3 ≤ 200856 / 10000 := by
  have h := exp_one_le_num
  have h0 := (Real.exp_pos 1).le
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  calc Real.exp 1 * Real.exp 1 * Real.exp 1 ≤
        (27182818286 / 10000000000) * (27182818286 / 10000000000) *
          (27182818286 / 10000000000) := by gcongr
    _ ≤ 200856 / 10000 := by norm_num

theorem exp_three_halves_le_num : Real.exp (3 / 2) ≤ 44818 / 10000 := by
  have h := exp_three_le_num
  have h2 : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
    rw [← Real.exp_natCast_mul]; norm_num
  have h0 := (Real.exp_pos (3 / 2)).le
  nlinarith [sq_nonneg (Real.exp (3 / 2) - 44818 / 10000)]

theorem fEnv_le_one_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (h : α / 2 + α ^ 2 / 2 < 1) :
    fEnv α ≤ 1 / (1 - (α / 2 + α ^ 2 / 2)) :=
  (fEnv_le_exp hα0 hα1).trans (exp_le_one_div_one_sub (by positivity) h)

/-- `ρ = 0.996`: `ρ^m ≤ 1 / (200000 s³)` once `m ≥ 4 s` and `s ≥ 10^7`. -/
theorem rho_pow_le {s : ℝ} (hs : 10 ^ 7 ≤ s) {m : ℕ} (hm : 4 * s ≤ m) :
    (996 / 1000 : ℝ) ^ m ≤ 1 / (200000 * s ^ 3) := by
  have hs0 : 0 < s := by linarith
  have hρ : (996 / 1000 : ℝ) ≤ Real.exp (-(4 / 1000)) := by
    have := Real.add_one_le_exp (-(4 / 1000 : ℝ)); linarith
  have h1 : (996 / 1000 : ℝ) ^ m ≤ Real.exp (-(4 / 1000 * m)) := by
    calc (996 / 1000 : ℝ) ^ m ≤ Real.exp (-(4 / 1000)) ^ m := by gcongr
      _ = Real.exp (-(4 / 1000 * m)) := by rw [← Real.exp_natCast_mul]; ring_nf
  refine h1.trans ?_
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by positivity)]
  have hz : 16 / 1000 * s ≤ 4 / 1000 * (m : ℝ) := by linarith
  have h6 := Real.pow_div_factorial_le_exp (4 / 1000 * (m : ℝ)) (by positivity) 6
  have h6' : (16 / 1000 * s) ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp (4 / 1000 * m) := by
    refine le_trans ?_ h6
    gcongr
  rw [show ((Nat.factorial 6 : ℕ) : ℝ) = 720 by norm_num [Nat.factorial]] at h6'
  refine le_trans ?_ h6'
  have hs3 : (10 : ℝ) ^ 21 ≤ s ^ 3 := by
    calc (10 : ℝ) ^ 21 = (10 ^ 7) ^ 3 := by norm_num
      _ ≤ s ^ 3 := by gcongr
  have : (16 / 1000 * s) ^ 6 / 720 = (16 / 1000) ^ 6 / 720 * s ^ 3 * s ^ 3 := by ring
  rw [this]
  have hs3' : 0 ≤ s ^ 3 := by positivity
  nlinarith


theorem pow_split_two {r : ℝ} {k : ℕ} (hk : 2 ≤ k) : r ^ k = r ^ 2 * r ^ (k - 2) := by
  rw [← pow_add]; congr 1; omega

/-- Finishing a large-support (Naruse) term: `e^{π√(k/6)} (B x / √k)^k ≤ x² / s³`. -/
theorem naruse_term_le {x s B T : ℝ} {k : ℕ} (hs : 10 ^ 7 ≤ s) (hk : 4 * s + 2 ≤ k)
    (hx : 0 ≤ x) (hB0 : 0 ≤ B) (hB : B ≤ 399) (hR : B ^ 2 * x ^ 2 ≤ (995 / 1000) ^ 2 * k)
    (hT : T ≤ Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * (B * x / Real.sqrt k) ^ k) :
    T ≤ x ^ 2 / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hskk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  set R := B * x / Real.sqrt k with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hR2 : R ^ 2 = B ^ 2 * x ^ 2 / k := by rw [hRdef, div_pow, mul_pow, hskk]
  have hRθ : R ≤ 995 / 1000 := by
    have : R ^ 2 ≤ (995 / 1000) ^ 2 := by
      rw [hR2, div_le_iff₀ hk0]; linarith
    exact (pow_le_pow_iff_left₀ hR0 (by norm_num) (by norm_num)).1 this
  have hR2' : R ^ 2 ≤ 399 ^ 2 * x ^ 2 := by
    rw [hR2, div_le_iff₀ hk0]
    have hk1 : (1 : ℝ) ≤ k := by linarith
    have h1 : B ^ 2 ≤ 399 ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h2 : B ^ 2 * x ^ 2 ≤ 399 ^ 2 * x ^ 2 := by gcongr
    nlinarith [sq_nonneg x]
  -- `e^{π √(k/6)} ≤ e^{k/1000}`
  have hpi : Real.pi * Real.sqrt (k / 6 : ℝ) ≤ k / 1000 := by
    have h1 : Real.pi * Real.sqrt (k / 6 : ℝ) = Real.sqrt (Real.pi ^ 2 * (k / 6)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
    rw [h1, Real.sqrt_le_left (by positivity)]
    have hpi4 : Real.pi ^ 2 ≤ 16 := by
      have := Real.pi_le_four
      nlinarith [Real.pi_pos]
    have hk7 : (10 : ℝ) ^ 7 ≤ k := by linarith
    have : Real.pi ^ 2 * (k / 6) ≤ 16 * (k / 6) := by gcongr
    nlinarith
  have hexp : Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) ≤
      Real.exp (2 / 1000) * Real.exp (1 / 1000) ^ (k - 2) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 (hpi.trans (le_of_eq ?_))
    rw [Nat.cast_sub hk2]; push_cast; ring
  have he1 : Real.exp (1 / 1000) * (995 / 1000) ≤ 996 / 1000 := by
    have := exp_le_one_div_one_sub (z := 1 / 1000) (by norm_num) (by norm_num)
    have h' : (1 : ℝ) / (1 - 1 / 1000) * (995 / 1000) ≤ 996 / 1000 := by norm_num
    nlinarith
  have he2 : Real.exp (2 / 1000) ≤ 1001 / 1000 * 1001 / 1000 + 1 / 1000 := by
    have := exp_le_one_div_one_sub (z := 2 / 1000) (by norm_num) (by norm_num)
    refine this.trans (by norm_num)
  have hm : 4 * s ≤ ((k - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hk2]; push_cast; linarith
  have hρ := rho_pow_le hs hm
  have hRk : R ^ k ≤ 399 ^ 2 * x ^ 2 * (995 / 1000) ^ (k - 2) := by
    rw [pow_split_two hk2]
    exact mul_le_mul hR2' (pow_le_pow_left₀ hR0 hRθ _) (by positivity) (by positivity)
  calc T ≤ Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) * R ^ k := hT
    _ ≤ (Real.exp (2 / 1000) * Real.exp (1 / 1000) ^ (k - 2)) *
          (399 ^ 2 * x ^ 2 * (995 / 1000) ^ (k - 2)) := by gcongr
    _ = Real.exp (2 / 1000) * 399 ^ 2 * x ^ 2 * (Real.exp (1 / 1000) * (995 / 1000)) ^ (k - 2) := by
          rw [mul_pow]; ring
    _ ≤ (1001 / 1000 * 1001 / 1000 + 1 / 1000) * 399 ^ 2 * x ^ 2 * (996 / 1000) ^ (k - 2) := by
          gcongr
    _ ≤ (1001 / 1000 * 1001 / 1000 + 1 / 1000) * 399 ^ 2 * x ^ 2 * (1 / (200000 * s ^ 3)) := by
          gcongr
    _ ≤ x ^ 2 / s ^ 3 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ x ^ 2 * s ^ 3 := by positivity
          nlinarith

/-- Finishing a moderate-support (Féray–Śniady) term: `r^k ≤ x² / s³` when `r ≤ 0.98`, `r ≤ x`. -/
theorem fs_term_le {x s r T : ℝ} {k : ℕ} (hs : 10 ^ 7 ≤ s) (hk : 4 * s + 2 ≤ k)
    (hr0 : 0 ≤ r) (hr : r ≤ 98 / 100) (hrx : r ^ 2 ≤ x ^ 2) (hT : T ≤ r ^ k) :
    T ≤ x ^ 2 / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hm : 4 * s ≤ ((k - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hk2]; push_cast; linarith
  have hρ := rho_pow_le hs hm
  calc T ≤ r ^ k := hT
    _ = r ^ 2 * r ^ (k - 2) := pow_split_two hk2
    _ ≤ x ^ 2 * (996 / 1000) ^ (k - 2) := by
          refine mul_le_mul hrx (pow_le_pow_left₀ hr0 (by linarith) _) (by positivity)
            (sq_nonneg _)
    _ ≤ x ^ 2 * (1 / (200000 * s ^ 3)) := by gcongr
    _ ≤ x ^ 2 / s ^ 3 := by
          rw [mul_one_div]
          gcongr
          nlinarith [pow_pos hs0 3]

end Numerics

end SharpNumerics

/-! ### Sharp subdiagram derangement bound -/

section SharpMain

open Equiv


section Main

variable {N : ℕ}

/-- Large-support bound through the Frobenius-hook Naruse bound, for `k ≤ α N` and any `B`
dominating the
Frobenius-hook base. -/
theorem norm_derangSum_le_frobeniusHook (p : Nat.Partition N) (E : Matrix (Fin N) (Fin N) ℂ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) {α B : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hkα : (k : ℝ) ≤ α * N)
    (hB : Real.exp (3 / 2 : ℝ) * fEnv α *
      Real.exp (2 * (((YoungDiagram.ofPartition p).rowLen 0 +
        (YoungDiagram.ofPartition p).colLen 0 - 1 : ℕ) : ℝ) * Real.sqrt k / (3 * (N : ℝ))) ≤ B) :
    ‖derangSum p E k‖ ≤ Real.exp (Real.pi * Real.sqrt (k / 6 : ℝ)) *
      (B * frobNorm E / Real.sqrt k) ^ k := by
  have hB0 : 0 ≤ B := le_trans (by
    have : 0 ≤ fEnv α := by unfold fEnv; split_ifs <;> positivity
    positivity) hB
  refine norm_derangSum_le_of_skew p E hkN hB0 fun μ hle => ?_
  have hcard : (YoungDiagram.ofPartition μ).card = k := YoungDiagram.card_ofPartition μ
  have h := skewSYTCount_div_le_frobeniusHook (N := N) (by omega)
    (β := YoungDiagram.ofPartition p) (μ := YoungDiagram.ofPartition μ)
    (YoungDiagram.card_ofPartition p) hle (by rw [hcard]; exact hk1) hα (by rw [hcard]; exact hkα)
  rw [hcard] at h
  refine h.trans ?_
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk1)
  have hf0 : 0 ≤ fEnv α := by unfold fEnv; split_ifs <;> positivity
  gcongr

/-- `2 H √k / (3 N) ≤ (2/3) (W_s + H_s) κ` when `H ≤ (W_s + H_s) s`, `k ≤ κ² N`, `N = s²`. -/
theorem hook_exponent_le {H s k κ c : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) (hH0 : 0 ≤ H)
    (hH : H ≤ c * s) (hkκ : k ≤ κ ^ 2 * s ^ 2) :
    2 * H * Real.sqrt k / (3 * s ^ 2) ≤ 2 / 3 * c * κ := by
  have hsq : Real.sqrt k ≤ κ * s := by
    rw [Real.sqrt_le_left (by positivity)]
    calc k ≤ κ ^ 2 * s ^ 2 := hkκ
      _ = (κ * s) ^ 2 := by ring
  rw [div_le_iff₀ (by positivity)]
  have h1 : H * Real.sqrt k ≤ (c * s) * (κ * s) :=
    mul_le_mul hH hsq (Real.sqrt_nonneg _) (le_trans hH0 hH)
  nlinarith



theorem log_twenty_le : Real.log 20 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  calc (20 : ℝ) ≤ 2.7182818283 * 2.7182818283 * 2.7182818283 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr

/-- The generating-function step in Range II: evaluating the
fixed-point-free exponential formula at `t = u / y`. -/
theorem fs_gen_le {T a x y u : ℝ} {k : ℕ} (hk : 1 ≤ k) (hy : 0 < y) (hu0 : 0 < u) (hu1 : u < 1)
    (hax : 0 ≤ a * x) (hT : T ≤ (a * x) ^ k * fpfWeight k y) :
    T ≤ (a * x * y / u * Real.exp ((-Real.log (1 - u) - u) / (y * k))) ^ k := by
  have h := pow_mul_fpfWeight_le_exp hy (t := u / y) (by positivity)
    (by rw [div_mul_cancel₀ _ hy.ne']; exact hu1) k
  rw [div_mul_cancel₀ _ hy.ne'] at h
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpos : 0 < (u / y) ^ k := by positivity
  have hS : fpfWeight k y ≤ Real.exp ((-Real.log (1 - u) - u) / y) / (u / y) ^ k := by
    rw [le_div_iff₀ hpos, mul_comm]; exact h
  refine hT.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_))
  have : (k : ℝ) * ((-Real.log (1 - u) - u) / (y * k)) = (-Real.log (1 - u) - u) / y := by
    field_simp
  conv_rhs => rw [mul_pow, ← Real.exp_natCast_mul, this]
  rw [div_pow, div_pow, mul_pow (a * x) y k]
  field_simp

/-- A large-support term handled by the Frobenius-hook Naruse bound at level `α`,
with `k ≤ κ² N`. -/
theorem tail_case_naruse (β : Nat.Partition N) (F : Matrix (Fin N) (Fin N) ℂ) {k : ℕ}
    (hkN : k ≤ N) {s : ℝ} (hs7 : 10 ^ 7 ≤ s) (hs0 : 0 < s) (hNs : (N : ℝ) = s ^ 2)
    (hk4 : 4 * s + 2 ≤ k)
    (hHm : (((YoungDiagram.ofPartition β).rowLen 0 + (YoungDiagram.ofPartition β).colLen 0 - 1 : ℕ)
      : ℝ) ≤ 50787 / 10000 * s)
    {α B κ : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hkα : (k : ℝ) ≤ α * N) (hκ : 0 ≤ κ)
    (hkκ : (k : ℝ) ≤ κ ^ 2 * s ^ 2) (hB : B ≤ 399)
    (hBnum : Real.exp (3 / 2) * fEnv α * Real.exp (2 / 3 * (50787 / 10000) * κ) ≤ B)
    (hR : B ^ 2 * frobNorm F ^ 2 ≤ (995 / 1000) ^ 2 * k) :
    ‖derangSum β F k‖ ≤ frobNorm F ^ 2 / s ^ 3 := by
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hf0 : 0 ≤ fEnv α := by unfold fEnv; split_ifs <;> positivity
  have hB0 : 0 ≤ B := le_trans (by positivity) hBnum
  refine naruse_term_le hs7 hk4 (Real.sqrt_nonneg _) hB0 hB hR ?_
  refine norm_derangSum_le_frobeniusHook β F hk1 hkN hα hkα (le_trans ?_ hBnum)
  have hexp := hook_exponent_le (k := k) (κ := κ) (c := 50787 / 10000) hs0 hκ
    (Nat.cast_nonneg _) hHm hkκ
  rw [hNs]
  gcongr

theorem bnum_six : Real.exp (3 / 2) * fEnv (1 / 10 ^ 6) *
    Real.exp (2 / 3 * (50787 / 10000) * (1 / 1000)) ≤ 44971 / 10000 := by
  have he32 := exp_three_halves_le_num
  have h1 : Real.exp (2 / 3 * (50787 / 10000) * (1 / 1000)) ≤
      1 / (1 - 2 / 3 * (50787 / 10000) * (1 / 1000)) :=
    exp_le_one_div_one_sub (by norm_num) (by norm_num)
  have hfe6 : fEnv (1 / 10 ^ 6) ≤ 1000001 / 1000000 :=
    (fEnv_le_one_div (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hf0 : 0 ≤ fEnv (1 / 10 ^ 6) := by unfold fEnv; split_ifs <;> positivity
  refine le_trans ?_ (show (44818 / 10000 * (1000001 / 1000000) *
      (1 / (1 - 2 / 3 * (50787 / 10000) * (1 / 1000))) : ℝ) ≤ 44971 / 10000 by norm_num)
  gcongr

theorem bnum_hundred : Real.exp (3 / 2) * fEnv (1 / 100) *
    Real.exp (2 / 3 * (50787 / 10000) * (1 / 10)) ≤ 682 / 100 := by
  have he32 := exp_three_halves_le_num
  have h1 : Real.exp (2 / 3 * (50787 / 10000) * (1 / 10)) ≤
      1 / (1 - 2 / 3 * (50787 / 10000) * (1 / 10)) :=
    exp_le_one_div_one_sub (by norm_num) (by norm_num)
  have hfe : fEnv (1 / 100) ≤ 1 / (1 - ((1 / 100) / 2 + (1 / 100) ^ 2 / 2)) :=
    fEnv_le_one_div (by norm_num) (by norm_num) (by norm_num)
  have hf0 : 0 ≤ fEnv (1 / 100) := by unfold fEnv; split_ifs <;> positivity
  refine le_trans ?_ (show (44818 / 10000 * (1 / (1 - ((1 / 100) / 2 + (1 / 100) ^ 2 / 2))) *
      (1 / (1 - 2 / 3 * (50787 / 10000) * (1 / 10))) : ℝ) ≤ 682 / 100 by norm_num)
  gcongr

theorem bnum_one : Real.exp (3 / 2) * fEnv 1 *
    Real.exp (2 / 3 * (50787 / 10000) * 1) ≤ 399 := by
  have he32 := exp_three_halves_le_num
  have he3 := exp_three_le_num
  have he1 := exp_one_le_num
  have h1 : Real.exp (2 / 3 * (50787 / 10000) * 1) ≤
      200856 / 10000 * (1 / (1 - (2 / 3 * (50787 / 10000) * 1 - 3))) := by
    calc _ = Real.exp 3 * Real.exp (2 / 3 * (50787 / 10000) * 1 - 3) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 200856 / 10000 * (1 / (1 - (2 / 3 * (50787 / 10000) * 1 - 3))) := by
          gcongr
          exact exp_le_one_div_one_sub (by norm_num) (by norm_num)
  rw [fEnv_one]
  refine le_trans ?_ (show (44818 / 10000 * (27182818286 / 10000000000) *
      ((200856 / 10000) * (1 / (1 - (2 / 3 * (50787 / 10000) * 1 - 3)))) : ℝ) ≤ 399 by
        norm_num)
  gcongr

/-- A moderate-support term handled by the refined Féray–Śniady bound with `A = k`, evaluated
at `t = u N / k`, given a bound `Ebd` on `exp((-log(1-u) - u) N / k²)`. -/
theorem tail_case_fs (β : Nat.Partition N) (F : Matrix (Fin N) (Fin N) ℂ) {k : ℕ}
    (hkN : k ≤ N) {s : ℝ} (hs7 : 10 ^ 7 ≤ s) (hNs : (N : ℝ) = s ^ 2) (hk4 : 4 * s + 2 ≤ k)
    (hmaxk : (max ((YoungDiagram.ofPartition β).rowLen 0)
      ((YoungDiagram.ofPartition β).colLen 0) : ℝ) ≤ k)
    (h6 : (k : ℝ) ≤ 1 / 10 ^ 6 * N) {u Ebd : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hE : Real.exp ((-Real.log (1 - u) - u) / (k ^ 2 / s ^ 2)) ≤ Ebd)
    (hr : 58861 / 10000 / u * Ebd * (frobNorm F * (k / N)) ≤ 98 / 100)
    (hrx : 58861 / 10000 / u * Ebd * (k / N) ≤ 1) :
    ‖derangSum β F k‖ ≤ frobNorm F ^ 2 / s ^ 3 := by
  set x := frobNorm F with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hs0 : 0 < s := by linarith
  have hN0 : (0 : ℝ) < N := by rw [hNs]; positivity
  have hkNr : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hΦ := pow_div_descFactorial_le_fEnv hkN (α := 1 / 10 ^ 6) (by norm_num) (by norm_num) h6
  have h := norm_derangSum_le_refined β F hk1 hkN hmaxk le_rfl hkNr hΦ
  have hfe6 : fEnv (1 / 10 ^ 6) ≤ 1000001 / 1000000 :=
    (fEnv_le_one_div (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hf0 : 0 ≤ fEnv (1 / 10 ^ 6) := by unfold fEnv; split_ifs <;> positivity
  have hea : 16 / Real.exp 1 * fEnv (1 / 10 ^ 6) ≤ 58861 / 10000 := by
    have he := Real.exp_one_gt_d9
    have h1 : 16 / Real.exp 1 ≤ 16 / 2.7182818283 := by gcongr
    calc 16 / Real.exp 1 * fEnv (1 / 10 ^ 6) ≤ 16 / 2.7182818283 * (1000001 / 1000000) := by
          gcongr
      _ ≤ 58861 / 10000 := by norm_num
  have hy0 : (0 : ℝ) < k / N := div_pos hk0 hN0
  have hT : ‖derangSum β F k‖ ≤ (58861 / 10000 * x) ^ k * fpfWeight k (k / N) := by
    refine h.trans ?_
    have hw := fpfWeight_nonneg k hy0.le
    gcongr
  have hg := fs_gen_le (u := u) hk1 hy0 hu0 hu1 (by positivity) hT
  have hyk : (k : ℝ) / N * k = k ^ 2 / s ^ 2 := by rw [hNs]; ring
  rw [hyk] at hg
  have hE0 : 0 ≤ Real.exp ((-Real.log (1 - u) - u) / (k ^ 2 / s ^ 2)) := (Real.exp_pos _).le
  set r := 58861 / 10000 * x * (k / N) / u *
    Real.exp ((-Real.log (1 - u) - u) / (k ^ 2 / s ^ 2)) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hrE : r ≤ 58861 / 10000 / u * Ebd * (x * (k / N)) := by
    rw [hrdef]
    calc 58861 / 10000 * x * (k / N) / u * Real.exp ((-Real.log (1 - u) - u) / (k ^ 2 / s ^ 2))
        = 58861 / 10000 / u * Real.exp ((-Real.log (1 - u) - u) / (k ^ 2 / s ^ 2)) *
            (x * (k / N)) := by ring
      _ ≤ 58861 / 10000 / u * Ebd * (x * (k / N)) := by gcongr
  refine fs_term_le hs7 hk4 hr0 (hrE.trans hr) ?_ hg
  refine pow_le_pow_left₀ hr0 (hrE.trans ?_) 2
  calc 58861 / 10000 / u * Ebd * (x * (k / N)) = x * (58861 / 10000 / u * Ebd * (k / N)) := by
        ring
    _ ≤ x * 1 := mul_le_mul_of_nonneg_left hrx hx0
    _ = x := mul_one x

theorem neg_log_nineteen_twentieths : -Real.log (1 - 19 / 20 : ℝ) - 19 / 20 ≤ 41 / 20 := by
  rw [show (1 : ℝ) - 19 / 20 = (20 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith [log_twenty_le]

theorem neg_log_1023 : -Real.log (1 - 1023 / 1024 : ℝ) - 1023 / 1024 ≤ 59325 / 10000 := by
  rw [show (1 : ℝ) - 1023 / 1024 = ((2 : ℝ) ^ 10)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- `exp(L / (k²/s²)) ≤ 1/(1 - L/m)` once `m s² ≤ k²` and `0 ≤ L < m`. -/
theorem exp_div_ksq_le {L m s : ℝ} {k : ℕ} (hs0 : 0 < s) (hL0 : 0 ≤ L) (hLm : L < m)
    (hk : m * s ^ 2 ≤ (k : ℝ) ^ 2) {L' : ℝ} (hL' : L' ≤ L) :
    Real.exp (L' / (k ^ 2 / s ^ 2)) ≤ 1 / (1 - L / m) := by
  have hm : 0 < m := lt_of_le_of_lt hL0 hLm
  have hkpos : 0 < (k : ℝ) ^ 2 / s ^ 2 := by
    have : 0 < m * s ^ 2 := by positivity
    exact div_pos (lt_of_lt_of_le this hk) (by positivity)
  have hq : L' / (k ^ 2 / s ^ 2) ≤ L / m := by
    rw [div_le_div_iff₀ hkpos hm]
    have h1 : m ≤ (k : ℝ) ^ 2 / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hk
    have h2 : L' * m ≤ L * m := mul_le_mul_of_nonneg_right hL' hm.le
    have h3 : L * m ≤ L * ((k : ℝ) ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_left h1 hL0
    linarith
  have hLm' : L / m < 1 := by rw [div_lt_one hm]; exact hLm
  refine (Real.exp_le_exp.2 hq).trans ?_
  rcases (div_nonneg hL0 hm.le).lt_or_eq with h | h
  · exact (Real.exp_bound_div_one_sub_of_interval' h hLm').le
  · rw [← h]; norm_num

/-- **Tail terms** (Ranges II and III): every `T_k` with `k > 4.0781 √N`
is at most `‖F‖_F² / N^{3/2}`. -/
theorem tail_term_le (β : Nat.Partition N) (F : Matrix (Fin N) (Fin N) ℂ) {k : ℕ} (hkN : k ≤ N)
    {s z : ℝ} (hs7 : 10 ^ 7 ≤ s) (hs0 : 0 < s) (hNs : (N : ℝ) = s ^ 2)
    (hz0 : 0 ≤ z) (hxz : frobNorm F = z * s) (hz : z ≤ 934 / 10 ^ 7)
    (hx3 : frobNorm F ^ 3 ≤ (201 / 1000) ^ 3 * N)
    (hHm : (((YoungDiagram.ofPartition β).rowLen 0 + (YoungDiagram.ofPartition β).colLen 0 - 1 : ℕ)
      : ℝ) ≤ 50787 / 10000 * s)
    (hWs : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ 40781 / 10000 * s)
    (hHs : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ 10006 / 10000 * s)
    (hkW : 40781 / 10000 * s < k) :
    ‖derangSum β F k‖ ≤ frobNorm F ^ 2 / s ^ 3 := by
  set x := frobNorm F with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hk4 : 4 * s + 2 ≤ k := by linarith
  have hkNr : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hmaxk : (max ((YoungDiagram.ofPartition β).rowLen 0)
      ((YoungDiagram.ofPartition β).colLen 0) : ℝ) ≤ k :=
    max_le (by linarith) (by linarith)
  have hx2 : x ^ 2 = z ^ 2 * s ^ 2 := by rw [hxz]; ring
  have hz2 : z ^ 2 ≤ (934 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hz0 hz 2
  have hs2 : 0 < s ^ 2 := by positivity
  by_cases h6 : (k : ℝ) ≤ 1 / 10 ^ 6 * N
  · have hk6 : (k : ℝ) ≤ (1 / 1000) ^ 2 * s ^ 2 := by rw [hNs] at h6; linarith
    by_cases hA : (44971 / 10000) ^ 2 * x ^ 2 ≤ (995 / 1000) ^ 2 * k
    · -- Range IIIa: Frobenius-hook Naruse bound with `α = 10⁻⁶`
      exact tail_case_naruse β F hkN hs7 hs0 hNs hk4 hHm ⟨by norm_num, by norm_num⟩ h6
        (by norm_num) hk6 (by norm_num) bnum_six hA
    · -- Range II: Féray–Śniady with `A = k`
      push Not at hA
      have hkN6 : (k : ℝ) / N ≤ 1 / 10 ^ 6 := by
        rw [div_le_iff₀ (by rw [hNs]; positivity)]; linarith
      by_cases h100 : (k : ℝ) ≤ 100 * s
      · -- Range IIa: `u = 19/20`
        have hk16 : 16 * s ^ 2 ≤ (k : ℝ) ^ 2 := by
          have h1 : 4 * s ≤ (k : ℝ) := by linarith
          calc 16 * s ^ 2 = (4 * s) ^ 2 := by ring
            _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        have hE := exp_div_ksq_le (L := 41 / 20) (m := 16) hs0 (by norm_num) (by norm_num) hk16
          neg_log_nineteen_twentieths
        have hxk : x * (k / N) ≤ 100 * (934 / 10 ^ 7) := by
          rw [hxz, hNs, mul_div_assoc', div_le_iff₀ hs2]
          have h1 : z * s * k ≤ z * s * (100 * s) := mul_le_mul_of_nonneg_left h100 (by positivity)
          have h2 : z * s * (100 * s) = 100 * z * s ^ 2 := by ring
          have h3 : 100 * z * s ^ 2 ≤ 100 * (934 / 10 ^ 7) * s ^ 2 := by gcongr
          linarith
        refine tail_case_fs β F hkN hs7 hNs hk4 hmaxk h6 (u := 19 / 20) (by norm_num)
          (by norm_num) hE ?_ ?_
        · calc 58861 / 10000 / (19 / 20) * (1 / (1 - 41 / 20 / 16)) * (x * (k / N))
              ≤ 58861 / 10000 / (19 / 20) * (1 / (1 - 41 / 20 / 16)) * (100 * (934 / 10 ^ 7)) := by
                gcongr
            _ ≤ 98 / 100 := by norm_num
        · calc 58861 / 10000 / (19 / 20) * (1 / (1 - 41 / 20 / 16)) * ((k : ℝ) / N)
              ≤ 58861 / 10000 / (19 / 20) * (1 / (1 - 41 / 20 / 16)) * (1 / 10 ^ 6) := by
                gcongr
            _ ≤ 1 := by norm_num
      · -- Range IIb: `u = 1023/1024`
        push Not at h100
        have hk16 : 10 ^ 4 * s ^ 2 ≤ (k : ℝ) ^ 2 := by
          calc 10 ^ 4 * s ^ 2 = (100 * s) ^ 2 := by ring
            _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h100.le 2
        have hE := exp_div_ksq_le (L := 59325 / 10000) (m := 10 ^ 4) hs0 (by norm_num)
          (by norm_num) hk16 neg_log_1023
        have hxk : x * (k / N) ≤ (44971 / 10000) ^ 2 * (201 / 1000) ^ 3 / (995 / 1000) ^ 2 := by
          have hN0 : (0 : ℝ) < N := by rw [hNs]; positivity
          rw [mul_div_assoc', div_le_iff₀ hN0, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
          have h1 : (995 / 1000 : ℝ) ^ 2 * (x * k) ≤ (44971 / 10000) ^ 2 * x ^ 3 := by
            have := mul_le_mul_of_nonneg_left hA.le hx0
            have e1 : x * ((995 / 1000 : ℝ) ^ 2 * k) = (995 / 1000) ^ 2 * (x * k) := by ring
            have e2 : x * ((44971 / 10000 : ℝ) ^ 2 * x ^ 2) = (44971 / 10000) ^ 2 * x ^ 3 := by
              ring
            linarith
          have h2 : (44971 / 10000 : ℝ) ^ 2 * x ^ 3 ≤
              (44971 / 10000) ^ 2 * ((201 / 1000) ^ 3 * N) := by gcongr
          linarith
        refine tail_case_fs β F hkN hs7 hNs hk4 hmaxk h6 (u := 1023 / 1024) (by norm_num)
          (by norm_num) hE ?_ ?_
        · calc 58861 / 10000 / (1023 / 1024) * (1 / (1 - 59325 / 10000 / 10 ^ 4)) * (x * (k / N))
              ≤ 58861 / 10000 / (1023 / 1024) * (1 / (1 - 59325 / 10000 / 10 ^ 4)) *
                ((44971 / 10000) ^ 2 * (201 / 1000) ^ 3 / (995 / 1000) ^ 2) := by gcongr
            _ ≤ 98 / 100 := by norm_num
        · calc 58861 / 10000 / (1023 / 1024) * (1 / (1 - 59325 / 10000 / 10 ^ 4)) * ((k : ℝ) / N)
              ≤ 58861 / 10000 / (1023 / 1024) * (1 / (1 - 59325 / 10000 / 10 ^ 4)) *
                (1 / 10 ^ 6) := by gcongr
            _ ≤ 1 := by norm_num
  · push Not at h6
    have hk6 : (1 / 10 ^ 6 : ℝ) * s ^ 2 < k := by rw [← hNs]; exact h6
    by_cases h2 : (k : ℝ) ≤ 1 / 100 * N
    · -- Range IIIb: Frobenius-hook Naruse bound with `α = 1/100`
      have hR : (682 / 100 : ℝ) ^ 2 * x ^ 2 ≤ (995 / 1000) ^ 2 * k := by
        rw [hx2]
        have h1 : (682 / 100 : ℝ) ^ 2 * z ^ 2 ≤ (995 / 1000) ^ 2 * (1 / 10 ^ 6) := by
          calc (682 / 100 : ℝ) ^ 2 * z ^ 2 ≤ (682 / 100) ^ 2 * (934 / 10 ^ 7) ^ 2 := by gcongr
            _ ≤ (995 / 1000) ^ 2 * (1 / 10 ^ 6) := by norm_num
        calc (682 / 100 : ℝ) ^ 2 * (z ^ 2 * s ^ 2) = (682 / 100) ^ 2 * z ^ 2 * s ^ 2 := by ring
          _ ≤ (995 / 1000) ^ 2 * (1 / 10 ^ 6) * s ^ 2 := by gcongr
          _ = (995 / 1000) ^ 2 * (1 / 10 ^ 6 * s ^ 2) := by ring
          _ ≤ (995 / 1000) ^ 2 * k := by gcongr
      exact tail_case_naruse β F hkN hs7 hs0 hNs hk4 hHm ⟨by norm_num, by norm_num⟩ h2
        (by norm_num) (by rw [hNs] at h2; linarith) (by norm_num) bnum_hundred hR
    · -- Range IIIc: Frobenius-hook Naruse bound with `α = 1`
      push Not at h2
      have hk' : (1 / 100 : ℝ) * s ^ 2 < k := by rw [← hNs]; exact h2
      have hR : (399 : ℝ) ^ 2 * x ^ 2 ≤ (995 / 1000) ^ 2 * k := by
        rw [hx2]
        have h1 : (399 : ℝ) ^ 2 * z ^ 2 ≤ (995 / 1000) ^ 2 * (1 / 100) := by
          calc (399 : ℝ) ^ 2 * z ^ 2 ≤ 399 ^ 2 * (934 / 10 ^ 7) ^ 2 := by gcongr
            _ ≤ (995 / 1000) ^ 2 * (1 / 100) := by norm_num
        calc (399 : ℝ) ^ 2 * (z ^ 2 * s ^ 2) = 399 ^ 2 * z ^ 2 * s ^ 2 := by ring
          _ ≤ (995 / 1000) ^ 2 * (1 / 100) * s ^ 2 := by gcongr
          _ = (995 / 1000) ^ 2 * (1 / 100 * s ^ 2) := by ring
          _ ≤ (995 / 1000) ^ 2 * k := by gcongr
      exact tail_case_naruse β F hkN hs7 hs0 hNs hk4 hHm ⟨by norm_num, le_rfl⟩
        (by rw [one_mul]; exact hkNr) (by norm_num) (by rw [hNs] at hkNr; linarith) le_rfl
        bnum_one hR

theorem range_one_exponent_le {q y a2 : ℝ} (hy : 0 < y) (hq0 : 0 ≤ q) (hq1 : q ≤ 23 / 10000)
    (hqy : q ^ 2 / y = (58861 / 10000) ^ 2 * (40781 / 10000) * a2) (ha2 : 0 ≤ a2) :
    (-Real.log (1 - q) - q) / y ≤ 72 * a2 := by
  have hlog := neg_log_one_sub_sub_le hq0 (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have h3 : q ^ 3 / (1 - q) ≤ 231 / 100000 * q ^ 2 := by
    rw [div_le_iff₀ h1q]
    have h4 : q ≤ 231 / 100000 * (1 - q) := by linarith
    have h5 : q ^ 3 = q * q ^ 2 := by ring
    rw [h5]
    have := mul_le_mul_of_nonneg_right h4 (sq_nonneg q)
    linarith
  calc (-Real.log (1 - q) - q) / y ≤ (50231 / 100000 * q ^ 2) / y := by
        gcongr; linarith
    _ = 50231 / 100000 * (q ^ 2 / y) := by ring
    _ = 50231 / 100000 * ((58861 / 10000) ^ 2 * (40781 / 10000)) * a2 := by rw [hqy]; ring
    _ ≤ 72 * a2 := by gcongr; norm_num

theorem frob_cube_le {x : ℝ} (hN0 : (0 : ℝ) < N) (hx0 : 0 ≤ x)
    (hF : x ≤ (201 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    x ^ 3 ≤ (201 / 1000) ^ 3 * N := by
  have h1 : x ^ 3 ≤ ((201 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ hx0 hF 3
  have h2 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  rwa [mul_pow, h2] at h1

theorem z_le_of_cube {x s z : ℝ} (hs0 : 0 < s) (hsbig : (999 : ℝ) / 100 * 10 ^ 9 ≤ s)
    (hxz : x = z * s) (hNs : (N : ℝ) = s ^ 2)
    (hx3 : x ^ 3 ≤ (201 / 1000) ^ 3 * N) : z ≤ 934 / 10 ^ 7 := by
  have h1 : z ^ 3 * s ≤ (201 / 1000) ^ 3 := by
    have h2 : z ^ 3 * s ^ 2 * s ≤ (201 / 1000) ^ 3 * s ^ 2 := by
      have : (z * s) ^ 3 = z ^ 3 * s ^ 2 * s := by ring
      rw [← this, ← hxz, ← hNs]; exact hx3
    have hs2 : 0 < s ^ 2 := by positivity
    have : z ^ 3 * s * s ^ 2 ≤ (201 / 1000) ^ 3 * s ^ 2 := by linarith [h2]
    exact le_of_mul_le_mul_right this hs2
  by_contra hcon
  push Not at hcon
  have h2 : (934 / 10 ^ 7 : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
  have h3 : (934 / 10 ^ 7 : ℝ) ^ 3 * (999 / 100 * 10 ^ 9) ≤ z ^ 3 * s :=
    mul_le_mul h2.le hsbig (by norm_num) (by positivity)
  have h4 : (201 / 1000 : ℝ) ^ 3 < (934 / 10 ^ 7 : ℝ) ^ 3 * (999 / 100 * 10 ^ 9) := by norm_num
  linarith

theorem box_le_of_sqrt {n : ℕ} {s : ℝ} {W H : ℝ} (hs0 : 0 ≤ s) (hNs : (N : ℝ) = s ^ 2)
    (hN1 : (999 : ℝ) / 1000 * n ≤ N) (hW : W ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hH : H ≤ Real.sqrt n) :
    W ≤ 40781 / 10000 * s ∧ H ≤ 10006 / 10000 * s := by
  have hsn0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hsn2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hnN : (n : ℝ) ≤ 1000 / 999 * s ^ 2 := by rw [← hNs]; linarith
  constructor
  · refine hW.trans ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_)
    rw [mul_pow, mul_pow, hsn2]
    calc (1019 / 250 : ℝ) ^ 2 * n ≤ (1019 / 250) ^ 2 * (1000 / 999 * s ^ 2) := by gcongr
      _ ≤ (40781 / 10000) ^ 2 * s ^ 2 := by
          rw [← mul_assoc]; gcongr; norm_num
  · refine hH.trans ((pow_le_pow_iff_left₀ hsn0 (by positivity) two_ne_zero).1 ?_)
    rw [mul_pow, hsn2]
    calc (n : ℝ) ≤ 1000 / 999 * s ^ 2 := hnN
      _ ≤ (10006 / 10000) ^ 2 * s ^ 2 := by gcongr; norm_num

/-- **Range I**: the supports `k ≤ 4.0781 √N`, through the refined
Féray–Śniady bound and the fixed-point-free exponential formula. -/
theorem range_one_le (β : Nat.Partition N) (F : Matrix (Fin N) (Fin N) ℂ) {s z : ℝ} {L : ℕ}
    (hs7 : 10 ^ 7 ≤ s) (hNs : (N : ℝ) = s ^ 2) (hz0 : 0 ≤ z) (hxz : frobNorm F = z * s)
    (hz : z ≤ 934 / 10 ^ 7)
    (hmax : (max ((YoungDiagram.ofPartition β).rowLen 0)
      ((YoungDiagram.ofPartition β).colLen 0) : ℝ) ≤ 40781 / 10000 * s)
    (hL : L = ⌊40781 / 10000 * s⌋₊) :
    1 + ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ L), ‖derangSum β F k‖ ≤
      Real.exp (72 * frobNorm F ^ 2 / s) := by
  set x := frobNorm F with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs7
  set W₀ := 40781 / 10000 * s with hW₀
  have hW₀N : W₀ ≤ N := by
    rw [hNs, hW₀, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hs0.le
  set a : ℝ := 58861 / 10000 with ha
  set y : ℝ := W₀ / N with hy
  have hy' : y = 40781 / 10000 / s := by rw [hy, hW₀, hNs]; field_simp
  have hy0 : 0 < y := by rw [hy']; positivity
  set t := a * x with ht
  have ht0 : 0 ≤ t := by positivity
  set q := t * y with hq
  have hq' : q = a * (40781 / 10000) * z := by
    rw [hq, ht, hy', hxz]; field_simp
  have hq0 : 0 ≤ q := by rw [hq']; positivity
  have hq1 : q ≤ 23 / 10000 := by
    rw [hq', ha]
    calc (58861 / 10000 : ℝ) * (40781 / 10000) * z ≤
          (58861 / 10000) * (40781 / 10000) * (934 / 10 ^ 7) := by gcongr
      _ ≤ 23 / 10000 := by norm_num
  have hfe6 : fEnv (1 / 10 ^ 6) ≤ 1000001 / 1000000 :=
    (fEnv_le_one_div (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)
  have hf0 : 0 ≤ fEnv (1 / 10 ^ 6) := by unfold fEnv; split_ifs <;> positivity
  have hea : 16 / Real.exp 1 * fEnv (1 / 10 ^ 6) ≤ a := by
    have he := Real.exp_one_gt_d9
    have h1 : 16 / Real.exp 1 ≤ 16 / 2.7182818283 := by gcongr
    calc 16 / Real.exp 1 * fEnv (1 / 10 ^ 6) ≤ 16 / 2.7182818283 * (1000001 / 1000000) := by
          gcongr
      _ ≤ a := by rw [ha]; norm_num
  have hterm : ∀ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ L),
      ‖derangSum β F k‖ ≤ t ^ k * fpfWeight k y := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk2, hkN⟩, hkL⟩ := hk
    have hkW : (k : ℝ) ≤ W₀ :=
      (Nat.cast_le.2 (hL ▸ hkL)).trans (Nat.floor_le (by positivity))
    have hk6 : (k : ℝ) ≤ 1 / 10 ^ 6 * N := by
      refine hkW.trans ?_
      rw [hW₀, hNs]
      have : 40781 / 10000 ≤ 1 / 10 ^ 6 * s := by linarith
      calc 40781 / 10000 * s ≤ 1 / 10 ^ 6 * s * s := mul_le_mul_of_nonneg_right this hs0.le
        _ = 1 / 10 ^ 6 * s ^ 2 := by ring
    have hΦ := pow_div_descFactorial_le_fEnv hkN (α := 1 / 10 ^ 6) (by norm_num) (by norm_num)
      hk6
    have h := norm_derangSum_le_refined β F (by omega) hkN hmax hkW hW₀N hΦ
    refine h.trans ?_
    have hw := fpfWeight_nonneg k (le_of_lt hy0)
    rw [ht]
    gcongr
  have hsub : ∑ k ∈ (Finset.Icc 2 N).filter (fun k => k ≤ L), ‖derangSum β F k‖ ≤
      ∑ k ∈ Finset.Icc 2 L, t ^ k * fpfWeight k y := by
    refine (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k _ _
      exact mul_nonneg (pow_nonneg ht0 _) (fpfWeight_nonneg k hy0.le)
  have hq1' : t * y < 1 := by rw [← hq]; linarith
  have hmain := one_add_sum_fpfWeight_le_exp hy0 ht0 hq1' L
  refine (add_le_add le_rfl hsub).trans (hmain.trans (Real.exp_le_exp.2 ?_))
  rw [← hq]
  have hqy : q ^ 2 / y = (58861 / 10000) ^ 2 * (40781 / 10000) * (x ^ 2 / s) := by
    rw [hq, ht, hy', ha]; field_simp
  have h := range_one_exponent_le hy0 hq0 hq1 hqy (by positivity)
  calc (-Real.log (1 - q) - q) / y ≤ 72 * (x ^ 2 / s) := h
    _ = 72 * x ^ 2 / s := by ring

/-- The tail `k > 4.0781 √N` contributes at most `‖F‖_F² / √N`. -/
theorem tail_sum_le (β : Nat.Partition N) (F : Matrix (Fin N) (Fin N) ℂ) {s z : ℝ} {L : ℕ}
    (hs7 : 10 ^ 7 ≤ s) (hs0 : 0 < s) (hNs : (N : ℝ) = s ^ 2)
    (hz0 : 0 ≤ z) (hxz : frobNorm F = z * s) (hz : z ≤ 934 / 10 ^ 7)
    (hx3 : frobNorm F ^ 3 ≤ (201 / 1000) ^ 3 * N)
    (hHm : (((YoungDiagram.ofPartition β).rowLen 0 + (YoungDiagram.ofPartition β).colLen 0 - 1 : ℕ)
      : ℝ) ≤ 50787 / 10000 * s)
    (hWs : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ 40781 / 10000 * s)
    (hHs : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ 10006 / 10000 * s)
    (hL : L = ⌊40781 / 10000 * s⌋₊) :
    ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), ‖derangSum β F k‖ ≤ frobNorm F ^ 2 / s := by
  have hterm : ∀ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L),
      ‖derangSum β F k‖ ≤ frobNorm F ^ 2 / s ^ 3 := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨_, hkN⟩, hkL⟩ := hk
    exact tail_term_le β F hkN hs7 hs0 hNs hz0 hxz hz hx3 hHm hWs hHs
      (Nat.lt_of_floor_lt (by rw [← hL]; omega))
  calc ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), ‖derangSum β F k‖
      ≤ ∑ k ∈ (Finset.Icc 2 N).filter (fun k => ¬k ≤ L), frobNorm F ^ 2 / s ^ 3 :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc 2 N, frobNorm F ^ 2 / s ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = ((N + 1 - 2 : ℕ) : ℝ) * (frobNorm F ^ 2 / s ^ 3) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (frobNorm F ^ 2 / s ^ 3) := by
        gcongr
        exact_mod_cast (by omega : N + 1 - 2 ≤ N)
    _ = frobNorm F ^ 2 / s := by rw [hNs]; field_simp

/-- **Sharp subdiagram derangement bound**: for `n ≥ 10^20`,
`0.999 n ≤ N ≤ n`, `β ⊢ N` with `β₁ ≤ 4.076 √n` and `β'₁ ≤ √n`, and every `F` with zero
diagonal and `‖F‖_F ≤ 0.201 N^{1/3}`, `Re I_β(1 + F) ≤ exp(75 ‖F‖_F² / √N)`. The matrix `F`
need not be Hermitian. -/
theorem derangement_bound_0431 {n : ℕ} (hn : 10 ^ 20 ≤ n) {N : ℕ}
    (hN1 : (999 : ℝ) / 1000 * n ≤ N) (_hN2 : N ≤ n) (β : Nat.Partition N)
    (hW : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hH : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ Real.sqrt n)
    (F : Matrix (Fin N) (Fin N) ℂ) (hdiag : ∀ i, F i i = 0)
    (hF : frobNorm F ≤ (201 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (normImmanant β (1 + F)).re ≤ Real.exp ((75 : ℝ) / Real.sqrt N * frobNorm F ^ 2) := by
  set x := frobNorm F with hxdef
  set s := Real.sqrt (N : ℝ) with hsdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  -- size of `N` and `s = √N`
  have hn' : (10 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn
  have hNr : (999 : ℝ) / 1000 * 10 ^ 20 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left hn' (by norm_num)) hN1
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hNr
  have hNs : (N : ℝ) = s ^ 2 := (Real.sq_sqrt hN0.le).symm
  have hsbig : (999 : ℝ) / 100 * 10 ^ 9 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) hN0.le]
    exact le_trans (by norm_num) hNr
  have hs7 : (10 : ℝ) ^ 7 ≤ s := le_trans (by norm_num) hsbig
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs7
  have hx3 := frob_cube_le hN0 hx0 hF
  set z := x / s with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hxz : x = z * s := by rw [hzdef]; field_simp
  have hz : z ≤ 934 / 10 ^ 7 := z_le_of_cube hs0 hsbig hxz hNs hx3
  obtain ⟨hWs, hHs⟩ := box_le_of_sqrt hs0.le hNs hN1 hW hH
  have hHm : (((YoungDiagram.ofPartition β).rowLen 0 + (YoungDiagram.ofPartition β).colLen 0 - 1 :
      ℕ) : ℝ) ≤ 50787 / 10000 * s := by
    have : (((YoungDiagram.ofPartition β).rowLen 0 + (YoungDiagram.ofPartition β).colLen 0 - 1 :
        ℕ) : ℝ) ≤ ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) +
        (YoungDiagram.ofPartition β).colLen 0 := by
      have := Nat.sub_le ((YoungDiagram.ofPartition β).rowLen 0 +
        (YoungDiagram.ofPartition β).colLen 0) 1
      exact_mod_cast this
    linarith
  have hmax : (max ((YoungDiagram.ofPartition β).rowLen 0)
      ((YoungDiagram.ofPartition β).colLen 0) : ℝ) ≤ 40781 / 10000 * s :=
    max_le hWs (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊40781 / 10000 * s⌋₊ := ⟨_, rfl⟩
  -- the expansion
  rw [normImmanant_one_add_eq_sum_derangSum β F hdiag, Complex.add_re, Complex.one_re,
    Complex.re_sum]
  have hre : ∑ k ∈ Finset.Icc 2 N, (derangSum β F k).re ≤
      ∑ k ∈ Finset.Icc 2 N, ‖derangSum β F k‖ :=
    Finset.sum_le_sum fun k _ => Complex.re_le_norm _
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 N) (fun k => k ≤ L)
    (fun k => ‖derangSum β F k‖)
  have hsmall := range_one_le β F hs7 hNs hz0 hxz hz hmax hL
  have htail := tail_sum_le β F hs7 hs0 hNs hz0 hxz hz hx3 hHm hWs hHs hL
  have hfin := exp_add_le_exp_add (show 0 ≤ 72 * x ^ 2 / s by positivity)
    (show 0 ≤ x ^ 2 / s by positivity)
  have h75 : Real.exp (72 * x ^ 2 / s + x ^ 2 / s) ≤ Real.exp (75 / s * x ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have : 72 * x ^ 2 / s + x ^ 2 / s = 73 / s * x ^ 2 := by ring
    rw [this]
    gcongr
    norm_num
  linarith

end Main

end SharpMain

/-! ### Corollary at `c_eff = 0.045`, `c_der = 96` -/

/-- **Subdiagram derangement bound at `c_eff = 0.045`, `c_der = 96`**, as a
corollary of `derangement_bound_0431`. -/
theorem derangement_bound_0423 {n : ℕ} (hn : 10 ^ 20 ≤ n) {N : ℕ}
    (hN1 : (999 : ℝ) / 1000 * n ≤ N) (hN2 : N ≤ n) (β : Nat.Partition N)
    (hW : ((YoungDiagram.ofPartition β).rowLen 0 : ℝ) ≤ (1019 / 250 : ℝ) * Real.sqrt n)
    (hH : ((YoungDiagram.ofPartition β).colLen 0 : ℝ) ≤ Real.sqrt n)
    (F : Matrix (Fin N) (Fin N) ℂ) (hdiag : ∀ i, F i i = 0)
    (hF : frobNorm F ≤ (45 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    (normImmanant β (1 + F)).re ≤ Real.exp ((96 : ℝ) / Real.sqrt N * frobNorm F ^ 2) := by
  have hF' : frobNorm F ≤ (201 / 1000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
    hF.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine (derangement_bound_0431 hn hN1 hN2 β hW hH F hdiag hF').trans (Real.exp_le_exp.2 ?_)
  gcongr
  norm_num

end Lieb
