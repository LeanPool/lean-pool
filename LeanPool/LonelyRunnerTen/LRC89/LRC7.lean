/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.NormNum.Prime
public import LeanPool.LonelyRunnerTen.LonelyRunner.LRC6
public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasBridge
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P23
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P29
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P31
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P37
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P41
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P43
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P47
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P53
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P59
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P61
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P67
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P71
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P73
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P79
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P83
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P89
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P97
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P101
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P103
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P107
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P109
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P113
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P127
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P131
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P137
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P139
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P149
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P151
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P157
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P163
public import LeanPool.LonelyRunnerTen.LRC89.LRC7.P167

/-!
# Unconditional `LRC 7` (8 Runners) and `HypH 8` — Pure-Kernel Segmented Lane-Farkas Proof

Proves `LonelyRunner.lrc_seven : LRC 7` and `LonelyRunner.hypH_eight : HypH 8` unconditionally
from the preceding case `LonelyRunner.hypH_seven` and the following ingredients.

1. Coordinate bound `v_i ≤ 28^6 = 481890304` (`LRC567.coord_le_of_counterexample`, `HypH 7`).
2. Forced divisor `lcm(2..8) = 840`.
3. 31 pure-kernel 8-bit lane-packed Farkas + inline dyadic shards (`LRC89.LRC7.P23 .. P167`)
   with `allowTight = false` (since `N = 8 = 2^3` closes every tight orbit directly inside
   2-adic lifting).
4. Product sieve glue: `840 · ∏ PL7 > 481890304 ^ 7`.
-/

@[expose] public section

namespace LonelyRunner

namespace Sieve567

/-- Primes with residue-cover certificates for seven moving runners. -/
def PL7 : List ℕ :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

theorem PL7_dvd (v : Fin 7 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ PL7, q ∣ ∏ i, v i := by
  intro q hq
  simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P23 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P29 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P31 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P37 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P41 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P43 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P47 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P53 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P59 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P61 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P67 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P71 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P73 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P79 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P83 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P89 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P97 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P101 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P103 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P107 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P109 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P113 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P127 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P131 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P137 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P139 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P149 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P151 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P157 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P163 v hv hprim
  · exact prime_dvd_P7_of_segGate (by norm_num) (by decide) hypH_seven LRC7.gate_K7_P167 v hv hprim

theorem lcm_Icc_2_8 : (Finset.Icc 2 (7 + 1)).lcm id = 840 := by decide

end Sieve567

open Sieve567 in
/-- **`LRC 7` (eight lonely runners), unconditional.** -/
theorem lrc_seven : LRC 7 := by
  refine lrc_of_sieve PL7 481890304 ?_ ?_ ?_ (by decide) ?_ PL7_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_seven hv hprim i
    simpa using this
  · intro q hq
    simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_8]
    simp only [PL7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_8]; decide

/-- `HypH 8`: `LRC m` for every `m < 8`. -/
theorem hypH_eight : HypH 8 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_seven m h
  · subst h; exact lrc_seven

end LonelyRunner
