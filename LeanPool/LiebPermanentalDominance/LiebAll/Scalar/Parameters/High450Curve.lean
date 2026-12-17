/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.CoverSubdivisions
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes01To04
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes05To08
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes09To11
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes12To13
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes14To15
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High450Curve.Boxes16To16

/-! # Curve coverage for the high response at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

private theorem high450_curve_subdivision_1222121222 :
    high450.cover false 15 943718400 1048576000 7313817600 7549747200 = true := by
  exact cover_of_left_right high450 false 14 943718400 1048576000 7313817600 7549747200
    (by decide +kernel) high450_curve_box_8 high450_curve_box_9

private theorem high450_curve_subdivision_122212122 :
    high450.cover false 16 943718400 1048576000 7077888000 7549747200 = true := by
  exact cover_of_lower_upper high450 false 15 943718400 1048576000 7077888000 7549747200
    (by decide +kernel) high450_curve_box_7 high450_curve_subdivision_1222121222

private theorem high450_curve_subdivision_12221212 :
    high450.cover false 17 838860800 1048576000 7077888000 7549747200 = true := by
  exact cover_of_left_right high450 false 16 838860800 1048576000 7077888000 7549747200
    (by decide +kernel) high450_curve_box_6 high450_curve_subdivision_122212122

private theorem high450_curve_subdivision_1222121 :
    high450.cover false 18 838860800 1048576000 6606028800 7549747200 = true := by
  exact cover_of_lower_upper high450 false 17 838860800 1048576000 6606028800 7549747200
    (by decide +kernel) high450_curve_box_5 high450_curve_subdivision_12221212

private theorem high450_curve_subdivision_1222122212 :
    high450.cover false 15 1048576000 1153433600 7313817600 7549747200 = true := by
  exact cover_of_left_right high450 false 14 1048576000 1153433600 7313817600 7549747200
    (by decide +kernel) high450_curve_box_12 high450_curve_box_13

private theorem high450_curve_subdivision_122212221 :
    high450.cover false 16 1048576000 1153433600 7077888000 7549747200 = true := by
  exact cover_of_lower_upper high450 false 15 1048576000 1153433600 7077888000 7549747200
    (by decide +kernel) high450_curve_box_11 high450_curve_subdivision_1222122212

private theorem high450_curve_subdivision_12221222 :
    high450.cover false 17 1048576000 1258291200 7077888000 7549747200 = true := by
  exact cover_of_left_right high450 false 16 1048576000 1258291200 7077888000 7549747200
    (by decide +kernel) high450_curve_subdivision_122212221 high450_curve_box_14

private theorem high450_curve_subdivision_1222122 :
    high450.cover false 18 1048576000 1258291200 6606028800 7549747200 = true := by
  exact cover_of_lower_upper high450 false 17 1048576000 1258291200 6606028800 7549747200
    (by decide +kernel) high450_curve_box_10 high450_curve_subdivision_12221222

private theorem high450_curve_subdivision_122212 :
    high450.cover false 19 838860800 1258291200 6606028800 7549747200 = true := by
  exact cover_of_left_right high450 false 18 838860800 1258291200 6606028800 7549747200
    (by decide +kernel) high450_curve_subdivision_1222121 high450_curve_subdivision_1222122

private theorem high450_curve_subdivision_12221 :
    high450.cover false 20 838860800 1258291200 5662310400 7549747200 = true := by
  exact cover_of_lower_upper high450 false 19 838860800 1258291200 5662310400 7549747200
    (by decide +kernel) high450_curve_box_4 high450_curve_subdivision_122212

private theorem high450_curve_subdivision_12222 :
    high450.cover false 20 1258291200 1677721600 5662310400 7549747200 = true := by
  exact cover_of_lower_upper high450 false 19 1258291200 1677721600 5662310400 7549747200
    (by decide +kernel) high450_curve_box_15 high450_curve_box_16

private theorem high450_curve_subdivision_1222 :
    high450.cover false 21 838860800 1677721600 5662310400 7549747200 = true := by
  exact cover_of_left_right high450 false 20 838860800 1677721600 5662310400 7549747200
    (by decide +kernel) high450_curve_subdivision_12221 high450_curve_subdivision_12222

private theorem high450_curve_subdivision_122 :
    high450.cover false 22 838860800 1677721600 3774873600 7549747200 = true := by
  exact cover_of_lower_upper high450 false 21 838860800 1677721600 3774873600 7549747200
    (by decide +kernel) high450_curve_box_3 high450_curve_subdivision_1222

private theorem high450_curve_subdivision_12 :
    high450.cover false 23 0 1677721600 3774873600 7549747200 = true := by
  exact cover_of_left_right high450 false 22 0 1677721600 3774873600 7549747200
    (by decide +kernel) high450_curve_box_2 high450_curve_subdivision_122

private theorem high450_curve_subdivision_1 :
    high450.cover false 24 0 1677721600 0 7549747200 = true := by
  exact cover_of_lower_upper high450 false 23 0 1677721600 0 7549747200
    (by decide +kernel) high450_curve_box_1 high450_curve_subdivision_12

theorem high450_curve : high450.cover false 24 0 K 0 (K*450/100) = true := by
  exact high450_curve_subdivision_1

end Lieb.Scalar.Data
