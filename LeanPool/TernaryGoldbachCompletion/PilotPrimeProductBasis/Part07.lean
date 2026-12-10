/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.PilotPrimeProductBasis.Modulus
public import LeanPool.TernaryGoldbachCompletion.PrimeProductCheck

/-! # Divisibility certificates for consecutive factors -/

@[expose] public section

namespace SmallGoldbach.PilotPrimeProduct

private theorem interval28 : rangeProduct 9 329001 11750 ∣ modulus ^ 11747 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval29 : rangeProduct 9 340751 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval30 : rangeProduct 9 352501 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval31 : rangeProduct 9 364251 11750 ∣ modulus ^ 11752 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product28Depth10 : rangeProduct 10 329001 23500 ∣ modulus ^ 23497 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 329001)
    (size := 23500) (left := 11747) (right := 11750)
    (by decide) interval28 interval29

private theorem product30Depth10 : rangeProduct 10 352501 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 352501)
    (size := 23500) (left := 11748) (right := 11752)
    (by decide) interval30 interval31

theorem part7 : rangeProduct 11 329001 47000 ∣ modulus ^ 46997 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 329001)
    (size := 47000) (left := 23497) (right := 23500)
    (by decide) product28Depth10 product30Depth10

end SmallGoldbach.PilotPrimeProduct
