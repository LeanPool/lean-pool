/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.LRC7
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics
public import LeanPool.LonelyRunnerTen.LRC89.KZBasis
public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasBridge
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P67
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P71
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P73
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P79
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P83
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P89
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P97
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P101
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P103
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P107
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P109
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P113
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P127
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P131
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P137
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P139
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P149
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P151
public import LeanPool.LonelyRunnerTen.LRC89.LRC8.P157

/-!
# Unconditional `LRC 8` (9 Runners) and `HypH 9` — Pure-Kernel Zero-Trust Proof

Proves `LonelyRunner.lrc_eight : LRC 8` and `LonelyRunner.hypH_nine : HypH 9` unconditionally
in Lean 4's kernel (`0 sorry`, `0 axiom`, `0 native_decide`, zero external certificate files):

1. **KZ Flag Covolume Bound (`LRC89.KZBasis.hypFlagCovolume_8`):**
   Unconditional Korkine–Zolotarev projected-lattice & rational collision covolume bound.
2. **Composite Tight-Orbit Refutation (`LRC89.Tight89.tight_contra_P8`):**
   Block-shift cylinder-mask refutation of `IsTightLift 8 q` (`N = 9 = 3^2`) across `q ∈ P8`.
3. **19 Pure-Kernel 8-Bit Lane-Farkas + Inline Dyadic Shards (`LRC89.LRC8.P67 .. P157`):**
   Verified by `decide +kernel` via `LaneFarkasVM.verifyPrimeGate` + `prime_dvd_P8_of_gate`.
4. **Squared-Rational Sieve Glue (`FlagNumerics.lrc8_of_sieve`):**
   Combines `D_8 = lcm(2..9) = 2520` and `∏_{q ∈ P8} q` against the exact flag product bound.
-/

@[expose] public section

namespace LonelyRunner

theorem P8_dvd (v : Fin 8 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P8, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P8, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P67 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P71 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P73 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P79 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P83 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P89 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P97 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P101 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P103 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P107 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P109 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P113 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P127 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P131 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P137 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P139 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P149 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P151 v hv hprim
  · exact prime_dvd_P8_of_segGate (by decide) (by decide) hypH_eight LRC8.gate_K8_P157 v hv hprim

/-- **`LRC 8` (nine lonely runners), unconditional.** -/
theorem lrc_eight : LRC 8 :=
  lrc8_of_sieve hypFlagCovolume_8 hypH_eight P8_dvd

/-- `HypH 9`: `LRC m` for every `m < 9`. -/
theorem hypH_nine : HypH 9 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_eight m h
  · subst h; exact lrc_eight

end LonelyRunner
