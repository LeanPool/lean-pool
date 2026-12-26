/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import LeanPool.LonelyRunnerTen.LonelyRunner.LRC5
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime37
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime41
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime47
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime53
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime59
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime61
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime67
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime71
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime73
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime79
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime83
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime89
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime97
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime101
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime103
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime107
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime109
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime113
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime127
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner7.Prime131

/-!
# Unconditional `LRC 6` (7 runners) and `HypH 7`

Kernel-checked proof of `lrc_six : LRC 6` and `hypH_seven : HypH 7` from `hypH_six`
(`LRC5.lean`), with no hypotheses, no `sorry`, no `native_decide`.

Same route as `LRC5.lean` (general machinery `LRC567.coord_le_of_counterexample`,
`Sieve567.prime_dvd_of_checkPrime`, `Sieve567.lrc_of_sieve`):

1. coordinate bound `v_i ≤ 21^5 = 4084101` (`HypH 6`);
2. forced divisor `lcm(2..7) = 420`;
3. prime sieve over `P6 = [37, 41, 47, ..., 127, 131]` (20 primes, `43` omitted: it has a
   five-class cover).  The only orbit leaf is the tight orbit `(1,..,6)`, closed by
   `tight_lift_hasLR_of_tight` with `tight_6_37` (`K + 1 = 7` prime, `Tight 6 37`).  All other
   leaves (e.g. the classes of `(1,3,4,5,7,24)`, `(1,12,13,14,15,27)`) are closed by dyadic
   lifting trees (`DT`, `dchk_sound`) with explicit witness times;
4. glue: `420 · ∏ P6 > 4084101 ^ 6`.

Static certificates are verified directly inside Lean's kernel (`decide +kernel`).
-/

@[expose] public section

namespace LonelyRunner

namespace Sieve567

private theorem orbit6_getD (j : Fin 6) : (([1, 2, 3, 4, 5, 6] : List ℕ).getD j 0 : ℤ) =
  (j : ℕ) + 1 := by
  fin_cases j <;> rfl

/-- Orbit leaves for `K = 6`: the tight orbit, via `Tight 6 37`. -/
theorem horb6 {q : ℕ} (hq : q.Prime) (hq37 : 37 ≤ q) :
    ∀ o : ℕ, ∀ v : Fin 6 → ℕ, IsPrimitive v →
      IsTightOrbitLift 6 q (fun j => (orbits6.getD o []).getD j 0) (fun i => (v i : ℤ)) →
        HasLR v := by
  intro o v hprim hlift
  rcases o with _ | o
  · obtain ⟨b, b', ε, σ, hbb, hε, hw⟩ := hlift
    have hcop : Nat.Coprime q (6 + 1) :=
      (Nat.coprime_primes hq (by norm_num)).mpr (by omega)
    refine tight_lift_hasLR_of_tight tight_6_37 hq37 hcop hprim ⟨b, b', ε, σ, hbb, hε, fun i => ?_⟩
    have := hw i
    simp only [orbits6, List.getD_cons_zero] at this
    rwa [orbit6_getD] at this
  · exfalso
    obtain ⟨b, b', ε, σ, -, -, hw⟩ := hlift
    have hall : ∀ i, q ∣ v i := by
      intro i
      have h2 : ((v i : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by simpa [orbits6] using hw i
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h2)
    exact hq.one_lt.ne' (hprim q hall)

theorem dvd6_37 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    37 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_37
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_41 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    41 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_41
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_47 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    47 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_47
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_53 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    53 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_53
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_59 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    59 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_59
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_61 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    61 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_61
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_67 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    67 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_67
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_71 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    71 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_71
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_73 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    73 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_73
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_79 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    79 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_79
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_83 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    83 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_83
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_89 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    89 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_89
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_97 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    97 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_97
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_101 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    101 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_101
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_103 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    103 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_103
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_107 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    107 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_107
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_109 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    109 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_109
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_113 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    113 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_113
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_127 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    127 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_127
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem dvd6_131 (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    131 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_six (by norm_num) (by norm_num) (by norm_num) chk6_131
    (horb6 (by norm_num) (by norm_num)) hv hprim

theorem P6_dvd (v : Fin 6 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P6, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd6_37 v hv hprim
  · exact dvd6_41 v hv hprim
  · exact dvd6_47 v hv hprim
  · exact dvd6_53 v hv hprim
  · exact dvd6_59 v hv hprim
  · exact dvd6_61 v hv hprim
  · exact dvd6_67 v hv hprim
  · exact dvd6_71 v hv hprim
  · exact dvd6_73 v hv hprim
  · exact dvd6_79 v hv hprim
  · exact dvd6_83 v hv hprim
  · exact dvd6_89 v hv hprim
  · exact dvd6_97 v hv hprim
  · exact dvd6_101 v hv hprim
  · exact dvd6_103 v hv hprim
  · exact dvd6_107 v hv hprim
  · exact dvd6_109 v hv hprim
  · exact dvd6_113 v hv hprim
  · exact dvd6_127 v hv hprim
  · exact dvd6_131 v hv hprim

theorem lcm_Icc_2_7 : (Finset.Icc 2 (6 + 1)).lcm id = 420 := by decide

end Sieve567

open Sieve567 in
/-- **`LRC 6` (seven lonely runners), unconditional.** -/
theorem lrc_six : LRC 6 := by
  refine lrc_of_sieve P6 4084101 ?_ ?_ ?_ (by decide) ?_ P6_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_six hv hprim i
    simpa using this
  · intro q hq
    simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_7]
    simp only [P6, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_7]; decide

/-- `HypH 7`: `LRC m` for every `m < 7`. -/
theorem hypH_seven : HypH 7 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_six m h
  · subst h; exact lrc_six

end LonelyRunner
