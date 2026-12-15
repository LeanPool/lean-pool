/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import LeanPool.Collatz.KrasikovGen.Replay00
public import LeanPool.Collatz.KrasikovGen.Replay01
public import LeanPool.Collatz.KrasikovGen.Replay02
public import LeanPool.Collatz.KrasikovGen.Replay03
public import LeanPool.Collatz.KrasikovGen.Replay04
public import LeanPool.Collatz.KrasikovGen.Replay05
public import LeanPool.Collatz.KrasikovGen.Replay06
public import LeanPool.Collatz.KrasikovGen.Replay07
public import LeanPool.Collatz.KrasikovGen.Replay08
public import LeanPool.Collatz.KrasikovGen.Replay09
public import LeanPool.Collatz.KrasikovGen.Replay10
public import LeanPool.Collatz.KrasikovGen.Replay11
public import LeanPool.Collatz.KrasikovGen.Replay12
public import LeanPool.Collatz.KrasikovGen.Replay13
public import LeanPool.Collatz.KrasikovGen.Replay14
public import LeanPool.Collatz.KrasikovGen.Replay15
public import LeanPool.Collatz.KrasikovGen.Replay16
public import LeanPool.Collatz.KrasikovGen.Replay17
public import LeanPool.Collatz.KrasikovGen.Replay18
public import LeanPool.Collatz.KrasikovGen.Replay19
public import LeanPool.Collatz.KrasikovGen.Replay20
public import LeanPool.Collatz.KrasikovGen.Replay21
public import LeanPool.Collatz.KrasikovGen.Replay22
public import LeanPool.Collatz.KrasikovGen.Replay23
public import LeanPool.Collatz.KrasikovGen.Replay24
public import LeanPool.Collatz.KrasikovGen.Replay25
public import LeanPool.Collatz.KrasikovGen.Replay26

/-! # The Krasikov lower bound using weights modulo nine powers of three -/

public section

namespace Collatz

theorem kgc9 : KGCert (kgTab KGC 21) (kgTab KGW 41) 19683 30 40 := by
  apply kgCert_of_kall
  have checks1Through3 := kallFrom_append kgc9_1 kgc9_2
  have checks0Through3 := kallFrom_append kgc9_0 checks1Through3
  have checks4Through6 := kallFrom_append kgc9_4 kgc9_5
  have checks3Through6 := kallFrom_append kgc9_3 checks4Through6
  have checks0Through6 := kallFrom_append checks0Through3 checks3Through6
  have checks7Through9 := kallFrom_append kgc9_7 kgc9_8
  have checks6Through9 := kallFrom_append kgc9_6 checks7Through9
  have checks9Through11 := kallFrom_append kgc9_9 kgc9_10
  have checks11Through13 := kallFrom_append kgc9_11 kgc9_12
  have checks9Through13 := kallFrom_append checks9Through11 checks11Through13
  have checks6Through13 := kallFrom_append checks6Through9 checks9Through13
  have checks0Through13 := kallFrom_append checks0Through6 checks6Through13
  have checks14Through16 := kallFrom_append kgc9_14 kgc9_15
  have checks13Through16 := kallFrom_append kgc9_13 checks14Through16
  have checks16Through18 := kallFrom_append kgc9_16 kgc9_17
  have checks18Through20 := kallFrom_append kgc9_18 kgc9_19
  have checks16Through20 := kallFrom_append checks16Through18 checks18Through20
  have checks13Through20 := kallFrom_append checks13Through16 checks16Through20
  have checks21Through23 := kallFrom_append kgc9_21 kgc9_22
  have checks20Through23 := kallFrom_append kgc9_20 checks21Through23
  have checks23Through25 := kallFrom_append kgc9_23 kgc9_24
  have checks25Through27 := kallFrom_append kgc9_25 kgc9_26
  have checks23Through27 := kallFrom_append checks23Through25 checks25Through27
  have checks20Through27 := kallFrom_append checks20Through23 checks23Through27
  have checks13Through27 := kallFrom_append checks13Through20 checks20Through27
  have checks0Through27 := kallFrom_append checks0Through13 checks13Through27
  have h := checks0Through27
  simpa [kallFrom] using h

theorem kgc9_five : 0 < kgTab KGC 21 (5 % 19683) := by decide +kernel

open Classical in
/-- **At least `κ N^(303/625)` integers `n ≤ N` reach `1`** (`303/625 = 0.4848`), by Krasikov's
method with constants mod `3^9`. -/
theorem card_reachesOne_ge_rpow_krasikov :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 5 ≤ N →
      κ * (N : ℝ) ^ ((303 : ℝ) / 625) ≤ (((Finset.range (N + 1)).filter ReachesOne).card : ℝ) := by
  obtain ⟨κ, hκ, h⟩ := card_reachesOne_ge_gen (by norm_num) (by norm_num) (by norm_num) kgc9 kgw9
    kgc9_five
  refine ⟨κ, hκ, fun N hN => ?_⟩
  have := h N hN
  rwa [show ((303 : ℕ) : ℝ) / ((625 : ℕ) : ℝ) = (303 : ℝ) / 625 by norm_num] at this

end Collatz
