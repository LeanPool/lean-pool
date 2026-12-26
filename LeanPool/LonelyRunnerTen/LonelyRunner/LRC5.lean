/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Soundness
public import LeanPool.LonelyRunnerTen.LonelyRunner.LRC4
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime83
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime101
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime103
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime107
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime131
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime149
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime151
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime163
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime167
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime173
public import LeanPool.LonelyRunnerTen.LonelyRunner.Sieve.Runner6.Prime179

/-!
# Unconditional `LRC 5` (6 runners) and `HypH 6`

Kernel-checked proof of `lrc_five : LRC 5` and `hypH_six : HypH 6` from `hypH_five`
(`LRC4.lean`), with no hypotheses, no `sorry`, no `native_decide`.

## Route (sieve with static certificates)

1. **Coordinate bound** (`LRC567.coord_le_of_counterexample`, valid for every `n`):
   under `HypH n` every coordinate of a primitive counterexample `v : Fin n → ℕ` is at most
   `(n (n + 1) / 2) ^ (n - 1)`.  Proof: Dirichlet's pigeonhole gives `1 ≤ j ≤ Q^(n-1)` and an
   integer vector `z` with `|j v_m - V z_m| < V / Q` (`Q = n (n + 1) / 2`, `V = v_{i0}`); if
   `V > Q^(n-1)` then `z` is not parallel to `v` (primitivity), the mediant combination
   `w = (z_i + z_k) v - (v_i + v_k) z` of two adjacent slopes has no zero coordinate and the
   collision `|w_i| = |w_k|`, so `LRC (≤ n - 1)` gives a point of `span(v, z)` with all
   coordinate distances `≥ 1/n`, and rounding the `z`-coefficient costs `< 1/(n(n+1))`:
   a witness `≥ 1/(n+1)` for `v`, contradiction.  For `n = 5`: `v_i ≤ 15^4 = 50625`.
2. **Forced divisor** `lcm(2..6) = 60` (`lcm_dvd_prod_of_counterexample`).
3. **Prime sieve** (`Sieve567.prime_dvd_of_checkPrime`): for each `q` in
   `P5 = [83, 101, 103, 107, 131, 149, 151, 163, 167, 173, 179]` a static certificate
   (`Cert`) is replayed by the kernel (`decide +kernel`): a branch-and-bound proof that every
   cover of the folded times `1..(q-1)/2` by at most `5` bad-sets containing class `1` is a
   unit multiple of the tight orbit `(1,2,3,4,5)` or the sporadic orbit `(1,3,4,5,9)`.
   Bitmask tables are packed into one natural number (`look`), prune nodes carry a sparse
   counting witness `(k, W)` checked by a 4-plane binary counter.  Orbit leaves are closed by
   `hasLR_tightOrbitLift` with `HypTightOrbit 5 q w` discharged per prime by explicit witness
   times at levels `d = 2, 3` (`checkHypOrbitQ`).  Non-orbit leaves (none occur at `K = 5`;
   used by `LRC6.lean`) are closed by a dyadic lifting tree (`DT`, `dchk`, `dchk_sound`): every
   lift of the leaf to level `2^(e+1) q` is refuted by one of the listed witness times (checked
   for all `2^K` lifts at once with bitmasks) or recursed into, and the recursion ends at
   all-even vectors, impossible for a primitive `v` scaled by an odd unit.
4. **Glue** (`Sieve567.lrc_of_sieve`): `60 · ∏ P5 > 50625 ^ 5`.

The packed tables, certificate trees, and lifting witnesses are in `Sieve/Runner6/`.
-/

@[expose] public section

namespace LonelyRunner

namespace Sieve567

/-! ## `K = 5` data and instance -/

/-- Orbit leaves for `K = 5` at a prime `q`, from the per-prime `HypTightOrbit` checks. -/
theorem horb5 {q : ℕ} (hq : q.Prime) {a2 a3 b2 b3 : List ℕ}
    (ha2 : checkHypOrbitQ 5 q 2 (fun j => (orbits5.getD 0 []).getD j 0) a2 = true)
    (ha3 : checkHypOrbitQ 5 q 3 (fun j => (orbits5.getD 0 []).getD j 0) a3 = true)
    (hb2 : checkHypOrbitQ 5 q 2 (fun j => (orbits5.getD 1 []).getD j 0) b2 = true)
    (hb3 : checkHypOrbitQ 5 q 3 (fun j => (orbits5.getD 1 []).getD j 0) b3 = true) :
    ∀ o : ℕ, ∀ v : Fin 5 → ℕ, IsPrimitive v →
      IsTightOrbitLift 5 q (fun j => (orbits5.getD o []).getD j 0) (fun i => (v i : ℤ)) →
        HasLR v := by
  intro o v hprim hlift
  have hq0 : 0 < q := hq.pos
  rcases o with _ | _ | o
  · refine hasLR_tightOrbitLift (by decide) ?_ (hypTightOrbit5_of_checks hq0 ha2 ha3) hprim hlift
    intro n hn; exact Nat.dvd_one.mp (hn 0)
  · refine hasLR_tightOrbitLift (by decide) ?_ (hypTightOrbit5_of_checks hq0 hb2 hb3) hprim hlift
    intro n hn; exact Nat.dvd_one.mp (hn 0)
  · exfalso
    obtain ⟨b, b', ε, σ, -, -, hw⟩ := hlift
    have hall : ∀ i, q ∣ v i := by
      intro i
      have h2 : ((v i : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by simpa [orbits5] using hw i
      exact Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp h2)
    exact hq.one_lt.ne' (hprim q hall)

theorem dvd5_83 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    83 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_83
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime83Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime83Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime83Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime83Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_101 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    101 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_101
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime101Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime101Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime101Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime101Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_103 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    103 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_103
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime103Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime103Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime103Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime103Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_107 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    107 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_107
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime107Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime107Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime107Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime107Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_131 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    131 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_131
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime131Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime131Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime131Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime131Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_149 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    149 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_149
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime149Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime149Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime149Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime149Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_151 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    151 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_151
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime151Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime151Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime151Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime151Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_163 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    163 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_163
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime163Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime163Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime163Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime163Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_167 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    167 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_167
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime167Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime167Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime167Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime167Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_173 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    173 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_173
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime173Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime173Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime173Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime173Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem dvd5_179 (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    179 ∣ ∏ i, v i :=
  prime_dvd_of_checkPrime hypH_five (by norm_num) (by norm_num) (by norm_num) chk5_179
    (horb5 (by norm_num)
      (a2 := orbitWitnessTimes5Prime179Orbit0Modulus2)
      (a3 := orbitWitnessTimes5Prime179Orbit0Modulus3)
      (b2 := orbitWitnessTimes5Prime179Orbit1Modulus2)
      (b3 := orbitWitnessTimes5Prime179Orbit1Modulus3)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) hv hprim

theorem P5_dvd (v : Fin 5 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    ∀ q ∈ P5, q ∣ ∏ i, v i := by
  intro q hq
  simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd5_83 v hv hprim
  · exact dvd5_101 v hv hprim
  · exact dvd5_103 v hv hprim
  · exact dvd5_107 v hv hprim
  · exact dvd5_131 v hv hprim
  · exact dvd5_149 v hv hprim
  · exact dvd5_151 v hv hprim
  · exact dvd5_163 v hv hprim
  · exact dvd5_167 v hv hprim
  · exact dvd5_173 v hv hprim
  · exact dvd5_179 v hv hprim

theorem lcm_Icc_2_6 : (Finset.Icc 2 (5 + 1)).lcm id = 60 := by decide

end Sieve567

open Sieve567 in
/-- **`LRC 5` (six lonely runners), unconditional.** -/
theorem lrc_five : LRC 5 := by
  refine lrc_of_sieve P5 50625 ?_ ?_ ?_ (by decide) ?_ P5_dvd
  · intro v hv hprim i
    have := LRC567.coord_le_of_counterexample hypH_five hv hprim i
    simpa using this
  · intro q hq
    simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    rw [lcm_Icc_2_6]
    simp only [P5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rw [lcm_Icc_2_6]; decide

/-- `HypH 6`: `LRC m` for every `m < 6`. -/
theorem hypH_six : HypH 6 := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
  · exact hypH_five m h
  · subst h; exact lrc_five

end LonelyRunner
