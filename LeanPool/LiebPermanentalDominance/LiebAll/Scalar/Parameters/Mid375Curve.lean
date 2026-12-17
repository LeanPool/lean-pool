/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.CoverSubdivisions
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes01To04
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes05To08
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes09To11
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes12To15
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes16To17
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes18To20
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes21To22
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes23To25
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Mid375Curve.Boxes26To27

/-! # Curve coverage for the mid response at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

private theorem mid375_curve_subdivision_12212122222 :
    mid375.cover false 14 996147200 1048576000 6121062400 6291456000 = true := by
  exact cover_of_left_right mid375 false 13 996147200 1048576000 6121062400 6291456000
    (by decide +kernel) mid375_curve_box_9 mid375_curve_box_10

private theorem mid375_curve_subdivision_1221212222 :
    mid375.cover false 15 996147200 1048576000 5950668800 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 14 996147200 1048576000 5950668800 6291456000
    (by decide +kernel) mid375_curve_box_8 mid375_curve_subdivision_12212122222

private theorem mid375_curve_subdivision_122121222 :
    mid375.cover false 16 943718400 1048576000 5950668800 6291456000 = true := by
  exact cover_of_left_right mid375 false 15 943718400 1048576000 5950668800 6291456000
    (by decide +kernel) mid375_curve_box_7 mid375_curve_subdivision_1221212222

private theorem mid375_curve_subdivision_12212122 :
    mid375.cover false 17 943718400 1048576000 5609881600 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 16 943718400 1048576000 5609881600 6291456000
    (by decide +kernel) mid375_curve_box_6 mid375_curve_subdivision_122121222

private theorem mid375_curve_subdivision_1221212 :
    mid375.cover false 18 838860800 1048576000 5609881600 6291456000 = true := by
  exact cover_of_left_right mid375 false 17 838860800 1048576000 5609881600 6291456000
    (by decide +kernel) mid375_curve_box_5 mid375_curve_subdivision_12212122

private theorem mid375_curve_subdivision_122121 :
    mid375.cover false 19 838860800 1048576000 4928307200 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 18 838860800 1048576000 4928307200 6291456000
    (by decide +kernel) mid375_curve_box_4 mid375_curve_subdivision_1221212

private theorem mid375_curve_subdivision_122122212121 :
    mid375.cover false 13 1048576000 1074790400 6121062400 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 12 1048576000 1074790400 6121062400 6291456000
    (by decide +kernel) mid375_curve_box_14 mid375_curve_box_15

private theorem mid375_curve_subdivision_12212221212 :
    mid375.cover false 14 1048576000 1101004800 6121062400 6291456000 = true := by
  exact cover_of_left_right mid375 false 13 1048576000 1101004800 6121062400 6291456000
    (by decide +kernel) mid375_curve_subdivision_122122212121 mid375_curve_box_16

private theorem mid375_curve_subdivision_1221222121 :
    mid375.cover false 15 1048576000 1101004800 5950668800 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 14 1048576000 1101004800 5950668800 6291456000
    (by decide +kernel) mid375_curve_box_13 mid375_curve_subdivision_12212221212

private theorem mid375_curve_subdivision_12212221222 :
    mid375.cover false 14 1101004800 1153433600 6121062400 6291456000 = true := by
  exact cover_of_left_right mid375 false 13 1101004800 1153433600 6121062400 6291456000
    (by decide +kernel) mid375_curve_box_18 mid375_curve_box_19

private theorem mid375_curve_subdivision_1221222122 :
    mid375.cover false 15 1101004800 1153433600 5950668800 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 14 1101004800 1153433600 5950668800 6291456000
    (by decide +kernel) mid375_curve_box_17 mid375_curve_subdivision_12212221222

private theorem mid375_curve_subdivision_122122212 :
    mid375.cover false 16 1048576000 1153433600 5950668800 6291456000 = true := by
  exact cover_of_left_right mid375 false 15 1048576000 1153433600 5950668800 6291456000
    (by decide +kernel) mid375_curve_subdivision_1221222121 mid375_curve_subdivision_1221222122

private theorem mid375_curve_subdivision_12212221 :
    mid375.cover false 17 1048576000 1153433600 5609881600 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 16 1048576000 1153433600 5609881600 6291456000
    (by decide +kernel) mid375_curve_box_12 mid375_curve_subdivision_122122212

private theorem mid375_curve_subdivision_122122222 :
    mid375.cover false 16 1153433600 1258291200 5950668800 6291456000 = true := by
  exact cover_of_left_right mid375 false 15 1153433600 1258291200 5950668800 6291456000
    (by decide +kernel) mid375_curve_box_21 mid375_curve_box_22

private theorem mid375_curve_subdivision_12212222 :
    mid375.cover false 17 1153433600 1258291200 5609881600 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 16 1153433600 1258291200 5609881600 6291456000
    (by decide +kernel) mid375_curve_box_20 mid375_curve_subdivision_122122222

private theorem mid375_curve_subdivision_1221222 :
    mid375.cover false 18 1048576000 1258291200 5609881600 6291456000 = true := by
  exact cover_of_left_right mid375 false 17 1048576000 1258291200 5609881600 6291456000
    (by decide +kernel) mid375_curve_subdivision_12212221 mid375_curve_subdivision_12212222

private theorem mid375_curve_subdivision_122122 :
    mid375.cover false 19 1048576000 1258291200 4928307200 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 18 1048576000 1258291200 4928307200 6291456000
    (by decide +kernel) mid375_curve_box_11 mid375_curve_subdivision_1221222

private theorem mid375_curve_subdivision_12212 :
    mid375.cover false 20 838860800 1258291200 4928307200 6291456000 = true := by
  exact cover_of_left_right mid375 false 19 838860800 1258291200 4928307200 6291456000
    (by decide +kernel) mid375_curve_subdivision_122121 mid375_curve_subdivision_122122

private theorem mid375_curve_subdivision_1221 :
    mid375.cover false 21 838860800 1258291200 3565158400 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 20 838860800 1258291200 3565158400 6291456000
    (by decide +kernel) mid375_curve_box_3 mid375_curve_subdivision_12212

private theorem mid375_curve_subdivision_1222212 :
    mid375.cover false 18 1258291200 1468006400 5609881600 6291456000 = true := by
  exact cover_of_left_right mid375 false 17 1258291200 1468006400 5609881600 6291456000
    (by decide +kernel) mid375_curve_box_25 mid375_curve_box_26

private theorem mid375_curve_subdivision_122221 :
    mid375.cover false 19 1258291200 1468006400 4928307200 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 18 1258291200 1468006400 4928307200 6291456000
    (by decide +kernel) mid375_curve_box_24 mid375_curve_subdivision_1222212

private theorem mid375_curve_subdivision_12222 :
    mid375.cover false 20 1258291200 1677721600 4928307200 6291456000 = true := by
  exact cover_of_left_right mid375 false 19 1258291200 1677721600 4928307200 6291456000
    (by decide +kernel) mid375_curve_subdivision_122221 mid375_curve_box_27

private theorem mid375_curve_subdivision_1222 :
    mid375.cover false 21 1258291200 1677721600 3565158400 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 20 1258291200 1677721600 3565158400 6291456000
    (by decide +kernel) mid375_curve_box_23 mid375_curve_subdivision_12222

private theorem mid375_curve_subdivision_122 :
    mid375.cover false 22 838860800 1677721600 3565158400 6291456000 = true := by
  exact cover_of_left_right mid375 false 21 838860800 1677721600 3565158400 6291456000
    (by decide +kernel) mid375_curve_subdivision_1221 mid375_curve_subdivision_1222

private theorem mid375_curve_subdivision_12 :
    mid375.cover false 23 838860800 1677721600 0 6291456000 = true := by
  exact cover_of_lower_upper mid375 false 22 838860800 1677721600 0 6291456000
    (by decide +kernel) mid375_curve_box_2 mid375_curve_subdivision_122

private theorem mid375_curve_subdivision_1 :
    mid375.cover false 24 0 1677721600 0 6291456000 = true := by
  exact cover_of_left_right mid375 false 23 0 1677721600 0 6291456000
    (by decide +kernel) mid375_curve_box_1 mid375_curve_subdivision_12

theorem mid375_curve : mid375.cover false 24 0 K 0 (K*375/100) = true := by
  exact mid375_curve_subdivision_1

end Lieb.Scalar.Data
