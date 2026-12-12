/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveStages.Stage23

/-!
# `θ` on `[10⁶, 10⁹)` from the sieve chain

`sieve_table3`: `θ(t) ≤ t + 0.1√t` and `t − θ(t) ≤ 2√t` for `10⁶ ≤ t < 10⁹`; `sieve_table2` is its
restriction to `[10⁶, 2·10⁸)`, `sieve_table` the weaker `θ(t) ≤ t + 3√t`, `t − θ(t) ≤ 5√t` on
`[10⁶, 5·10⁷)`. The chain starts from the state of the
trial-division table at `10⁶` (`SmallTab.stage117`). Each checkpoint uses a kernel-checked chunk
(`Prelim/PsiSieveChunks`, from the upstream `scripts/gen_psi_sieve.py`): `outerT` (primes `≤ 7100`)
below `5·10⁷`, `outerT2` (primes `≤ 14142`) on `[5·10⁷, 2·10⁸)`, `outerT3` (primes `≤ 31622`) above.
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- **`θ` on `[10⁶, 10⁹)`**: `θ(t) ≤ t + 0.1√t` and `t − θ(t) ≤ 2√t`. -/
theorem sieve_table3 {t : ℝ} (h1 : 1000000 ≤ t) (h2 : t < 1000000000) : RtT 2 1 1 10 t :=
  (stg2813).1 t h1 (by exact_mod_cast h2)

/-- `θ(t) ≤ t + 0.1√t` and `t − θ(t) ≤ 2√t` on `[10⁶, 2·10⁸)`. -/
theorem sieve_table2 {t : ℝ} (h1 : 1000000 ≤ t) (h2 : t < 200000000) : RtT 2 1 1 10 t :=
  sieve_table3 h1 (by linarith)

/-- `θ(t) ≤ t + 3√t` and `t − θ(t) ≤ 5√t` on `[10⁶, 5·10⁷)`. -/
theorem sieve_table {t : ℝ} (h1 : 1000000 ≤ t) (h2 : t < 50000000) : RtT 5 1 3 1 t := by
  have h := sieve_table2 h1 (by linarith)
  have hs : 0 ≤ √t := Real.sqrt_nonneg t
  unfold RtT at h ⊢
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end TernaryGoldbach.Prelim.SieveTab
