/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.LRC8
public import LeanPool.LonelyRunnerTen.LonelyRunner.UpTo15.FlagNumerics
public import LeanPool.LonelyRunnerTen.LRC89.KZBasis
public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasBridge
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P83
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P89
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P97
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P101
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P103
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P107
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P109
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P113
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P127
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P131
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P137
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P139
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P149
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P151
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P157
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P163
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P167
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P173
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P179
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P181
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P191
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P193
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P197
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P199
public import LeanPool.LonelyRunnerTen.LRC89.LRC9.P211

/-!
# Unconditional `LRC 9` (10 Runners) and `HypH 10` — Pure-Kernel Zero-Trust Proof

Proves `LonelyRunner.lrc_nine : LRC 9` and `LonelyRunner.hypH_ten : HypH 10` unconditionally
in Lean 4's kernel (`0 sorry`, `0 axiom`, `0 native_decide`, zero external certificate files):

1. **KZ Flag Covolume Bound (`LRC89.KZBasis.hypFlagCovolume_9`):**
   Unconditional Korkine–Zolotarev projected-lattice & rational collision covolume bound.
2. **Composite Tight-Orbit Refutation (`LRC89.Tight89.tight_contra_P9`):**
   Block-shift cylinder-mask refutation of `IsTightLift 9 q` (`N = 10 = 2 · 5`) across `q ∈ P9`.
3. **25 Pure-Kernel 8-Bit Lane-Farkas + Inline Dyadic Shards (`LRC89.LRC9.P83 .. P211`):**
   Verified by `decide +kernel` via `LaneFarkasVM.verifyPrimeGate` + `prime_dvd_P9_of_gate`.
4. **Squared-Rational Sieve Glue (`FlagNumerics.lrc9_of_sieve`):**
   Combines `D_9 = lcm(2..10) = 2520` and `∏_{q ∈ P9} q` against the exact flag product bound.
-/

@[expose] public section

namespace LonelyRunner

theorem P9_dvd (v : Fin 9 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P9, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P9, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P83 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P89 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P97 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P101 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P103 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P107 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P109 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P113 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P127 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P131 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P137 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P139 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P149 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P151 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P157 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P163 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P167 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P173 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P179 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P181 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P191 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P193 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P197 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P199 v hv hprim
  · exact prime_dvd_P9_of_segGate (by decide) (by decide) hypH_nine LRC9.gate_K9_P211 v hv hprim

/-- **`LRC 9` (ten lonely runners), unconditional.** -/
theorem lrc_nine : LRC 9 :=
  lrc9_of_sieve hypFlagCovolume_9 hypH_nine P9_dvd

/-- `HypH 10`: `LRC m` for every `m < 10`. -/
theorem hypH_ten : HypH 10 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_nine m h
  · subst h; exact lrc_nine

end LonelyRunner
