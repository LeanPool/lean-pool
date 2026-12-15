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

private theorem interval12 : rangeProduct 9 141001 11750 ∣ modulus ^ 11748 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval13 : rangeProduct 9 152751 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval14 : rangeProduct 9 164501 11750 ∣ modulus ^ 11747 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval15 : rangeProduct 9 176251 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product12Depth10 : rangeProduct 10 141001 23500 ∣ modulus ^ 23501 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 141001)
    (size := 23500) (left := 11748) (right := 11753)
    (by decide) interval12 interval13

private theorem product14Depth10 : rangeProduct 10 164501 23500 ∣ modulus ^ 23497 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 164501)
    (size := 23500) (left := 11747) (right := 11750)
    (by decide) interval14 interval15

theorem part3 : rangeProduct 11 141001 47000 ∣ modulus ^ 46998 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 141001)
    (size := 47000) (left := 23501) (right := 23497)
    (by decide) product12Depth10 product14Depth10

end SmallGoldbach.PilotPrimeProduct
