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

private theorem interval56 : rangeProduct 9 658001 11750 ∣ modulus ^ 11747 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval57 : rangeProduct 9 669751 11750 ∣ modulus ^ 11750 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval58 : rangeProduct 9 681501 11750 ∣ modulus ^ 11753 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem interval59 : rangeProduct 9 693251 11750 ∣ modulus ^ 11747 :=
  rangeProduct_dvd_power (by decide +kernel)

private theorem product56Depth10 : rangeProduct 10 658001 23500 ∣ modulus ^ 23497 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 658001)
    (size := 23500) (left := 11747) (right := 11750)
    (by decide) interval56 interval57

private theorem product58Depth10 : rangeProduct 10 681501 23500 ∣ modulus ^ 23500 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 9) (start := 681501)
    (size := 23500) (left := 11753) (right := 11747)
    (by decide) interval58 interval59

theorem part14 : rangeProduct 11 658001 47000 ∣ modulus ^ 46997 :=
  join_rangeProduct_dvd_power (base := modulus) (depth := 10) (start := 658001)
    (size := 47000) (left := 23497) (right := 23500)
    (by decide) product56Depth10 product58Depth10

end SmallGoldbach.PilotPrimeProduct
