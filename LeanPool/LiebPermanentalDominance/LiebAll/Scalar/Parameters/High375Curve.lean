/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.CoverSubdivisions
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve.Boxes01To04
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve.Boxes05To07
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve.Boxes08To11
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve.Boxes12To14
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.High375Curve.Boxes15To16

/-! # Curve coverage for the high response at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

private theorem high375_curve_subdivision_122121222 :
    high375.cover false 16 943718400 1048576000 5950668800 6291456000 = true := by
  exact cover_of_left_right high375 false 15 943718400 1048576000 5950668800 6291456000
    (by decide +kernel) high375_curve_box_7 high375_curve_box_8

private theorem high375_curve_subdivision_12212122 :
    high375.cover false 17 943718400 1048576000 5609881600 6291456000 = true := by
  exact cover_of_lower_upper high375 false 16 943718400 1048576000 5609881600 6291456000
    (by decide +kernel) high375_curve_box_6 high375_curve_subdivision_122121222

private theorem high375_curve_subdivision_1221212 :
    high375.cover false 18 838860800 1048576000 5609881600 6291456000 = true := by
  exact cover_of_left_right high375 false 17 838860800 1048576000 5609881600 6291456000
    (by decide +kernel) high375_curve_box_5 high375_curve_subdivision_12212122

private theorem high375_curve_subdivision_122121 :
    high375.cover false 19 838860800 1048576000 4928307200 6291456000 = true := by
  exact cover_of_lower_upper high375 false 18 838860800 1048576000 4928307200 6291456000
    (by decide +kernel) high375_curve_box_4 high375_curve_subdivision_1221212

private theorem high375_curve_subdivision_122122212 :
    high375.cover false 16 1048576000 1153433600 5950668800 6291456000 = true := by
  exact cover_of_left_right high375 false 15 1048576000 1153433600 5950668800 6291456000
    (by decide +kernel) high375_curve_box_11 high375_curve_box_12

private theorem high375_curve_subdivision_12212221 :
    high375.cover false 17 1048576000 1153433600 5609881600 6291456000 = true := by
  exact cover_of_lower_upper high375 false 16 1048576000 1153433600 5609881600 6291456000
    (by decide +kernel) high375_curve_box_10 high375_curve_subdivision_122122212

private theorem high375_curve_subdivision_1221222 :
    high375.cover false 18 1048576000 1258291200 5609881600 6291456000 = true := by
  exact cover_of_left_right high375 false 17 1048576000 1258291200 5609881600 6291456000
    (by decide +kernel) high375_curve_subdivision_12212221 high375_curve_box_13

private theorem high375_curve_subdivision_122122 :
    high375.cover false 19 1048576000 1258291200 4928307200 6291456000 = true := by
  exact cover_of_lower_upper high375 false 18 1048576000 1258291200 4928307200 6291456000
    (by decide +kernel) high375_curve_box_9 high375_curve_subdivision_1221222

private theorem high375_curve_subdivision_12212 :
    high375.cover false 20 838860800 1258291200 4928307200 6291456000 = true := by
  exact cover_of_left_right high375 false 19 838860800 1258291200 4928307200 6291456000
    (by decide +kernel) high375_curve_subdivision_122121 high375_curve_subdivision_122122

private theorem high375_curve_subdivision_1221 :
    high375.cover false 21 838860800 1258291200 3565158400 6291456000 = true := by
  exact cover_of_lower_upper high375 false 20 838860800 1258291200 3565158400 6291456000
    (by decide +kernel) high375_curve_box_3 high375_curve_subdivision_12212

private theorem high375_curve_subdivision_12222 :
    high375.cover false 20 1258291200 1677721600 4928307200 6291456000 = true := by
  exact cover_of_left_right high375 false 19 1258291200 1677721600 4928307200 6291456000
    (by decide +kernel) high375_curve_box_15 high375_curve_box_16

private theorem high375_curve_subdivision_1222 :
    high375.cover false 21 1258291200 1677721600 3565158400 6291456000 = true := by
  exact cover_of_lower_upper high375 false 20 1258291200 1677721600 3565158400 6291456000
    (by decide +kernel) high375_curve_box_14 high375_curve_subdivision_12222

private theorem high375_curve_subdivision_122 :
    high375.cover false 22 838860800 1677721600 3565158400 6291456000 = true := by
  exact cover_of_left_right high375 false 21 838860800 1677721600 3565158400 6291456000
    (by decide +kernel) high375_curve_subdivision_1221 high375_curve_subdivision_1222

private theorem high375_curve_subdivision_12 :
    high375.cover false 23 838860800 1677721600 0 6291456000 = true := by
  exact cover_of_lower_upper high375 false 22 838860800 1677721600 0 6291456000
    (by decide +kernel) high375_curve_box_2 high375_curve_subdivision_122

private theorem high375_curve_subdivision_1 :
    high375.cover false 24 0 1677721600 0 6291456000 = true := by
  exact cover_of_left_right high375 false 23 0 1677721600 0 6291456000
    (by decide +kernel) high375_curve_box_1 high375_curve_subdivision_12

theorem high375_curve : high375.cover false 24 0 K 0 (K*375/100) = true := by
  exact high375_curve_subdivision_1

end Lieb.Scalar.Data
