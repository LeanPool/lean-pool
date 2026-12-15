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

private theorem interval32 : rangeProduct 9 376001 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval33 : rangeProduct 9 387751 11750 ∣ modulus ^ 11754 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval34 : rangeProduct 9 399501 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval35 : rangeProduct 9 411251 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product32Depth10 : rangeProduct 10 376001 23500 ∣ modulus ^ 23502 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 376001)
    (size := 23500) (left := 11748) (right := 11754)
    (by decide) interval32 interval33

private theorem product34Depth10 : rangeProduct 10 399501 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 399501)
    (size := 23500) (left := 11748) (right := 11750)
    (by decide) interval34 interval35

theorem part8 : rangeProduct 11 376001 47000 ∣ modulus ^ 47000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 376001)
    (size := 47000) (left := 23502) (right := 23498)
    (by decide) product32Depth10 product34Depth10

end SmallGoldbach.PilotPrimeProduct
