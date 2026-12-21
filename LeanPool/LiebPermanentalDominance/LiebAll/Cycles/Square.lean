/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Schedule
import Mathlib.Tactic.NormNum

/-! # The polynomial comparison for the square of side twelve

This proves the comparison for a concrete rational polynomial. The list
is a target for the separate character and support coefficient estimates.
All the endpoint comparisons below are checked by kernel reduction.
-/

public section

namespace LiebAll.Cycles.Square

open Real

/-- The common denominator of the square-shape comparison coefficients. -/
@[expose] def unitScale : ℕ := 10^82

/-- Coefficients in units of `10⁻⁸²`, rounded up to at most four significant
digits. Chosen from the order 144, height 12 calculation
with support cutoff 20. The constant term is added separately. -/
@[expose] def positiveCoeffs : List ℕ :=
  [1053 * 10^77, 2196 * 10^75, 1093 * 10^74, 9111 * 10^72,
   8716 * 10^71, 1088 * 10^71, 1509 * 10^70, 2046 * 10^69,
   2411 * 10^68, 2390 * 10^67, 2021 * 10^66, 1670 * 10^65,
   1402 * 10^64, 1196 * 10^63, 1038 * 10^62, 9154 * 10^60,
   8227 * 10^59, 7535 * 10^58, 7042 * 10^57, 6726 * 10^56,
   6574 * 10^55, 6590 * 10^54, 6784 * 10^53, 7176 * 10^52,
   7793 * 10^51, 8662 * 10^50, 9792 * 10^49, 1116 * 10^49,
   1269 * 10^48, 1422 * 10^47, 1551 * 10^46, 1629 * 10^45,
   1630 * 10^44, 1541 * 10^43, 1369 * 10^42, 1147 * 10^41,
   9295 * 10^39, 7804 * 10^38, 7619 * 10^37, 9266 * 10^36,
   1317 * 10^36, 1962 * 10^35, 2876 * 10^34, 4039 * 10^33,
   5378 * 10^32, 6756 * 10^31, 7978 * 10^30, 8827 * 10^29,
   9119 * 10^28, 8764 * 10^27, 7807 * 10^26, 6417 * 10^25,
   4845 * 10^24, 3343 * 10^23, 2096 * 10^22, 1187 * 10^21,
   6020 * 10^19, 2718 * 10^18, 1082 * 10^17, 3752 * 10^15,
   1122 * 10^14, 2851 * 10^12, 6058 * 10^10, 1068 * 10^9,
   1677 * 10^7, 4400 * 10^5, 3765 * 10^4, 4312 * 10^3,
   4695 * 10^2, 4695 * 10^1, 3944, 185]

/-- The scaled series coefficients including the unit constant term. -/
@[expose] def coeffs : List ℕ := unitScale :: positiveCoeffs

theorem verified : verify unitScale positiveCoeffs 144 18
    [(.base, 55), (.low, 58), (.mid, 126), (.mid, 194), (.high, 362), (.high, 530)] =
      true := by
  decide +kernel

/-- All four affine lower bounds suffice for the square polynomial. -/
theorem comparison {x : ℝ} (hx : 0 ≤ x) :
    egf coeffs x ≤ unitScale * exp (max (max (279849 / 5000000 * x) (1/10 * x - 306/125))
      (max (3/25 * x - 18/5) (7/50 * x - 936/125))) := by
  have h := verify_sound verified hx
  norm_num [envelope] at h
  exact h

end LiebAll.Cycles.Square
