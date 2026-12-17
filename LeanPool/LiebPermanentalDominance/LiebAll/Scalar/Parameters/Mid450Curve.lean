/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.CoverSubdivisions
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Curve.Boxes01To04
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Curve.Boxes05To06
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Curve.Boxes07To08
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid450Curve.Boxes09To09

/-! # Curve coverage for the mid response at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

private theorem mid450_curve_subdivision_1222122 :
    mid450.cover false 18 1048576000 1258291200 6606028800 7549747200 = true := by
  exact cover_of_lower_upper mid450 false 17 1048576000 1258291200 6606028800 7549747200
    (by decide +kernel) mid450_curve_box_6 mid450_curve_box_7

private theorem mid450_curve_subdivision_122212 :
    mid450.cover false 19 838860800 1258291200 6606028800 7549747200 = true := by
  exact cover_of_left_right mid450 false 18 838860800 1258291200 6606028800 7549747200
    (by decide +kernel) mid450_curve_box_5 mid450_curve_subdivision_1222122

private theorem mid450_curve_subdivision_12221 :
    mid450.cover false 20 838860800 1258291200 5662310400 7549747200 = true := by
  exact cover_of_lower_upper mid450 false 19 838860800 1258291200 5662310400 7549747200
    (by decide +kernel) mid450_curve_box_4 mid450_curve_subdivision_122212

private theorem mid450_curve_subdivision_12222 :
    mid450.cover false 20 1258291200 1677721600 5662310400 7549747200 = true := by
  exact cover_of_lower_upper mid450 false 19 1258291200 1677721600 5662310400 7549747200
    (by decide +kernel) mid450_curve_box_8 mid450_curve_box_9

private theorem mid450_curve_subdivision_1222 :
    mid450.cover false 21 838860800 1677721600 5662310400 7549747200 = true := by
  exact cover_of_left_right mid450 false 20 838860800 1677721600 5662310400 7549747200
    (by decide +kernel) mid450_curve_subdivision_12221 mid450_curve_subdivision_12222

private theorem mid450_curve_subdivision_122 :
    mid450.cover false 22 838860800 1677721600 3774873600 7549747200 = true := by
  exact cover_of_lower_upper mid450 false 21 838860800 1677721600 3774873600 7549747200
    (by decide +kernel) mid450_curve_box_3 mid450_curve_subdivision_1222

private theorem mid450_curve_subdivision_12 :
    mid450.cover false 23 0 1677721600 3774873600 7549747200 = true := by
  exact cover_of_left_right mid450 false 22 0 1677721600 3774873600 7549747200
    (by decide +kernel) mid450_curve_box_2 mid450_curve_subdivision_122

private theorem mid450_curve_subdivision_1 :
    mid450.cover false 24 0 1677721600 0 7549747200 = true := by
  exact cover_of_lower_upper mid450 false 23 0 1677721600 0 7549747200
    (by decide +kernel) mid450_curve_box_1 mid450_curve_subdivision_12

theorem mid450_curve : mid450.cover false 24 0 K 0 (K*450/100) = true := by
  exact mid450_curve_subdivision_1

end Lieb.Scalar.Data
