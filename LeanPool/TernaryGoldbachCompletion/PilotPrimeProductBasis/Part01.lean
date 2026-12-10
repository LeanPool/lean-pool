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

private theorem interval4 : rangeProduct 9 47001 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval5 : rangeProduct 9 58751 11750 ∣ modulus ^ 11754 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval6 : rangeProduct 9 70501 11750 ∣ modulus ^ 11751 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval7 : rangeProduct 9 82251 11750 ∣ modulus ^ 11747 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product4Depth10 : rangeProduct 10 47001 23500 ∣ modulus ^ 23502 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 47001)
    (size := 23500) (left := 11748) (right := 11754)
    (by decide) interval4 interval5

private theorem product6Depth10 : rangeProduct 10 70501 23500 ∣ modulus ^ 23498 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 70501)
    (size := 23500) (left := 11751) (right := 11747)
    (by decide) interval6 interval7

theorem part1 : rangeProduct 11 47001 47000 ∣ modulus ^ 47000 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 47001)
    (size := 47000) (left := 23502) (right := 23498)
    (by decide) product4Depth10 product6Depth10

end SmallGoldbach.PilotPrimeProduct
