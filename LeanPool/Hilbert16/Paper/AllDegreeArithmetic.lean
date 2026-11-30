/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From terminal word length to every sufficiently large degree

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 436–445,
with the rational enclosure at lines 418–421 and the host degree formula at lines 82–88.
This module states DAG node `A04_AllDegreeArithmetic`; `coord/PROOF_ROUTE.md`, Section 4,
records the source corrections. It contains only the numerical conversion. The compiler,
host construction, and conversion to limit cycles are separate DAG obligations.

The source's estimate of the maximum by `10 * √L + 20` fails for small positive `L`.
The statement retains the complete natural degree budget `20 * max 2 ⌈√L / 2⌉₊`.
At degree 343 it retains the constructive strict count bound, avoiding the separate
printed strict comparison of two expressions that both equal 1.
-/

@[expose] public section

namespace Hilbert16.Paper

/-- The terminal word budget gives a host degree below `24 * q ^ j`, and every integer
degree at least 343 admits a layer whose constructive count exceeds `(D / 343) ^ β`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §4.2, lines 436–445;
the rational square-root estimate is at lines 418–421. This is DAG node
`A04_AllDegreeArithmetic`. The four conjuncts state the degree estimate, the threshold
comparison, existence of a positive natural layer, and the count comparison for every
layer satisfying the two degree inequalities. Natural degree budgets specialize the
integer statements by taking `D = (Dnat : ℤ)`. The length is real, so natural word lengths
specialize by casting. The ceiling and the entire degree budget are computed in `ℕ`
before casting to `ℝ`; `λ ^ j`, `q ^ j`, and `367 ^ j` use natural powers, whereas the
exponent `β` uses real powers. All three constants are explicit local abbreviations.

Proof, following the source with the missing elementary details supplied:

1. Put `t = √10593`. The Mathlib leaves `A03_MathlibRealSqSqrt` and
   `A03_MathlibRealSqrtNonneg` give `t ≥ 0` and `t ^ 2 = 10593`.
   Since `100 ^ 2 < 10593`, comparison of nonnegative squares gives `t > 100`.
   Hence `λ > 201 > 14 ^ 2`, and the same square-root facts give `q > 14`.
   The exact integer inequality
   `10593 * 1000000 = 10593000000 < 10593143929 = 102923 ^ 2`
   gives `t < 102923 / 1000`, so `λ < 203923 / 1000`.
   Thus `(24 * q) ^ 2 < 117459648 / 1000 < 117649 = 343 ^ 2`.
   Comparing positive squares proves `24 * q < 343`.

2. For `j ≥ 1`, write `j = k + 1` and put `Q = q ^ j`. Induction gives `q ^ k ≥ 1`,
   since `q > 1`, so `Q ≥ q > 14`. The square-root equation `q ^ 2 = λ` and the
   natural-power laws give `λ ^ j = Q ^ 2`.

3. The exact rational identity
   `(563 / 250) ^ 2 - 507 / 100 = 47 / 31250 > 0`
   shows that `L ≤ (507 / 100) * Q ^ 2 < ((563 / 250) * Q) ^ 2`.
   Since `L ≥ 1`, the nonnegative square-root identities imply `√L < (563 / 250) * Q`.
   Also `20 < (10 / 7) * Q` because `Q > 14`. Therefore
   `10 * √L + 20 < (563 / 25 + 10 / 7) * Q = (4191 / 175) * Q < 24 * Q`;
   the final slack is `24 - 4191 / 175 = 9 / 175 > 0`.
   This remains strict when the assumed upper bound on `L` is an equality.

4. Set `u = √L / 2 ≥ 0` and `c = Nat.ceil u`. The leaf `M_A04_NatCeilLtAddOne`
   gives `(c : ℝ) < u + 1`, hence `20 * (c : ℝ) < 10 * √L + 20 < 24 * Q`.
   Independently `40 < 24 * Q`, because `Q > 14`. Cast the natural maximum to the
   reals and split on its two branches to get `(20 * max 2 c : ℕ) < 24 * Q` after
   casting the left side to `ℝ`. This covers `c ≤ 2` without the source's invalid
   intermediate bound: at `L = 1` the degree budget is 40, but `10 * √L + 20 = 30`.

5. For an integer `D ≥ 343`, step 1 gives `q < (D : ℝ) / 24`, hence
   `1 ≤ (D : ℝ) / 24`. Apply `M_A04_NatPowerBracket` (`exists_nat_pow_near`) with
   `x = (D : ℝ) / 24` and `y = q > 1`. It gives a natural `j` with
   `q ^ j ≤ (D : ℝ) / 24 < q ^ (j + 1)`. Multiplication by positive 24 gives the
   two required degree inequalities. If `j = 0`, the strict upper inequality
   contradicts `q < (D : ℝ) / 24`; therefore `j ≥ 1`.

6. The leaf `M_A04_RealLogPos` gives `log q > 0` and `log 367 > 0`, so `β > 0`.
   For any natural `j`, `M_A04_RealLogNatPow` gives
   `log (q ^ j) = j * log q` and `log (367 ^ j) = j * log 367`.
   Cancellation of the nonzero denominator `log q` yields
   `β * log (q ^ j) = log (367 ^ j)`.
   Both natural powers are positive, so `M_A04_RealPowerLogEquivalence` gives
   `(q ^ j) ^ β = 367 ^ j`. In particular `q ^ β = 367`. Also `q ^ 2 = λ` gives
   `log λ = 2 * log q`, so `β = 2 * log 367 / log λ`, the source exponent.

7. For any bracketed `j` and `D ≥ 343`, positivity and `24 * q < 343` imply
   `0 < (D : ℝ) / 343 < (D : ℝ) / (24 * q)`.
   The strict upper bracket gives `(D : ℝ) / (24 * q) < q ^ j`.
   Twice apply `M_A04_RealRpowStrictMono` with the positive exponent `β`:
   `((D : ℝ) / 343) ^ β < ((D : ℝ) / (24 * q)) ^ β < (q ^ j) ^ β = 367 ^ j`.

8. Combine these conclusions. At the chosen layer, the host degree is below
   `24 * q ^ j ≤ D`, and the constructive count has the strict lower bound just proved.
   At `D = 343` the comparison is `1 < 367 ^ j`, and `j ≥ 1` gives `367 ^ j ≥ 367`.
   No strict comparison between two powers of 1 is used. The exclusion of `j = 0`
   is essential for the degree bound, since at `L = 1` it would assert `40 < 24`.

The single named proof obligation below is left for stage 3; existence of words or fields
is neither assumed nor asserted by this numerical theorem.
-/
theorem all_degree_arithmetic :
    let lam : ℝ := 101 + Real.sqrt 10593
    let q : ℝ := Real.sqrt lam
    let β : ℝ := Real.log 367 / Real.log q
    (∀ (j : ℕ) (L : ℝ), 1 ≤ j → 1 ≤ L → L ≤ (507 / 100 : ℝ) * lam ^ j →
      ((20 * max 2 (Nat.ceil (Real.sqrt L / 2)) : ℕ) : ℝ) < 24 * q ^ j) ∧
    24 * q < 343 ∧
    (∀ D : ℤ, 343 ≤ D → ∃ j : ℕ,
      1 ≤ j ∧ 24 * q ^ j ≤ (D : ℝ) ∧ (D : ℝ) < 24 * q ^ (j + 1)) ∧
    (∀ D : ℤ, 343 ≤ D → ∀ j : ℕ, 1 ≤ j →
      24 * q ^ j ≤ (D : ℝ) → (D : ℝ) < 24 * q ^ (j + 1) →
      ((D : ℝ) / 343) ^ β < (367 : ℝ) ^ j) := by
  dsimp only
  set lam : ℝ := 101 + Real.sqrt 10593
  set q : ℝ := Real.sqrt lam
  set β : ℝ := Real.log 367 / Real.log q
  have ht0 := Real.sqrt_nonneg (10593 : ℝ)
  have ht_sq := Real.sq_sqrt (show (0 : ℝ) ≤ 10593 by norm_num)
  have ht_lower : (100 : ℝ) < Real.sqrt 10593 := by
    exact (sq_lt_sq₀ (by norm_num) ht0).mp (by nlinarith)
  have ht_upper : Real.sqrt 10593 < (102923 / 1000 : ℝ) := by
    exact (sq_lt_sq₀ ht0 (by norm_num)).mp (by nlinarith)
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg lam
  have hq_sq : q ^ 2 = lam := Real.sq_sqrt hlam0
  have hq_lower : 14 < q := by
    apply (sq_lt_sq₀ (by norm_num) hq0).mp
    dsimp [lam] at hq_sq
    nlinarith
  have hq1 : 1 < q := by linarith
  have hq_pos : 0 < q := by linarith
  have hcut : 24 * q < 343 := by
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num) hq0) (by norm_num)).mp
    dsimp [lam] at hq_sq
    nlinarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hβ : 0 < β := div_pos (Real.log_pos (by norm_num)) hlogq
  have hpower (j : ℕ) : (q ^ j) ^ β = (367 : ℝ) ^ j := by
    apply (Real.mul_log_eq_log_iff (pow_pos hq_pos j) (pow_pos (by norm_num) j)).mp
    rw [Real.log_pow, Real.log_pow]
    dsimp [β]
    field_simp
  refine ⟨?_, hcut, ?_, ?_⟩
  · intro j L hj hL1 hL
    have hQlower : 14 < q ^ j :=
      hq_lower.trans_le (le_self_pow₀ hq1.le (Nat.ne_of_gt hj))
    have hQpos : 0 < q ^ j := pow_pos hq_pos j
    have hlam_pow : lam ^ j = (q ^ j) ^ 2 := by
      rw [← hq_sq, ← pow_mul, ← pow_mul, Nat.mul_comm 2 j]
    rw [hlam_pow] at hL
    have hsqrt0 := Real.sqrt_nonneg L
    have hsqrt_sq := Real.sq_sqrt (show 0 ≤ L by linarith)
    have hroot : Real.sqrt L < 563 / 250 * q ^ j := by
      apply (sq_lt_sq₀ hsqrt0 (mul_nonneg (by norm_num) hQpos.le)).mp
      nlinarith [sq_pos_of_pos hQpos]
    have hlinear : 10 * Real.sqrt L + 20 < 24 * q ^ j := by linarith
    have hceil := Nat.ceil_lt_add_one (div_nonneg hsqrt0 (by norm_num : (0 : ℝ) ≤ 2))
    rcases le_total 2 (Nat.ceil (Real.sqrt L / 2)) with hc | hc
    · rw [max_eq_right hc, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    · rw [max_eq_left hc]
      norm_num
      linarith
  · intro D hD
    have hDreal : (343 : ℝ) ≤ D := by exact_mod_cast hD
    obtain ⟨j, hjlo, hjhi⟩ :=
      exists_nat_pow_near (show 1 ≤ (D : ℝ) / 24 by linarith) hq1
    have hj : 1 ≤ j := by
      by_contra h
      have hj0 : j = 0 := by omega
      rw [hj0, pow_one] at hjhi
      linarith
    exact ⟨j, hj, by linarith, by linarith⟩
  · intro D hD j _hj _hjlo hjhi
    have hDreal : (343 : ℝ) ≤ D := by exact_mod_cast hD
    have hQpos : 0 < q ^ j := pow_pos hq_pos j
    have hratio : (D : ℝ) / 343 < q ^ j := by
      rw [pow_succ] at hjhi
      nlinarith [mul_pos (sub_pos.mpr hcut) hQpos]
    calc
      ((D : ℝ) / 343) ^ β < (q ^ j) ^ β :=
        Real.rpow_lt_rpow (by linarith) hratio hβ
      _ = (367 : ℝ) ^ j := hpower j

end Hilbert16.Paper
