/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1221
public import LeanPool.Collatz.Certificate.Sieve.Replay1222
public import LeanPool.Collatz.Certificate.Sieve.Replay1223
public import LeanPool.Collatz.Certificate.Sieve.Replay1224
public import LeanPool.Collatz.Certificate.Sieve.Replay1225
public import LeanPool.Collatz.Certificate.Sieve.Replay1226
public import LeanPool.Collatz.Certificate.Sieve.Replay1227
public import LeanPool.Collatz.Certificate.Sieve.Replay1228
public import LeanPool.Collatz.Certificate.Sieve.Replay1229
public import LeanPool.Collatz.Certificate.Sieve.Replay1230
public import LeanPool.Collatz.Certificate.Sieve.Replay1231
public import LeanPool.Collatz.Certificate.Sieve.Replay1232
public import LeanPool.Collatz.Certificate.Sieve.Replay1233
public import LeanPool.Collatz.Certificate.Sieve.Replay1234
public import LeanPool.Collatz.Certificate.Sieve.Replay1235
public import LeanPool.Collatz.Certificate.Sieve.Replay1236
public import LeanPool.Collatz.Certificate.Sieve.Replay1237
public import LeanPool.Collatz.Certificate.Sieve.Replay1238
public import LeanPool.Collatz.Certificate.Sieve.Replay1239
public import LeanPool.Collatz.Certificate.Sieve.Replay1240
public import LeanPool.Collatz.Certificate.Sieve.Replay1241
public import LeanPool.Collatz.Certificate.Sieve.Replay1242
public import LeanPool.Collatz.Certificate.Sieve.Replay1243
public import LeanPool.Collatz.Certificate.Sieve.Replay1244
public import LeanPool.Collatz.Certificate.Sieve.Replay1245
public import LeanPool.Collatz.Certificate.Sieve.Replay1246
public import LeanPool.Collatz.Certificate.Sieve.Replay1247
public import LeanPool.Collatz.Certificate.Sieve.Replay1248
public import LeanPool.Collatz.Certificate.Sieve.Replay1249
public import LeanPool.Collatz.Certificate.Sieve.Replay1250
public import LeanPool.Collatz.Certificate.Sieve.Replay1251
public import LeanPool.Collatz.Certificate.Sieve.Replay1252
public import LeanPool.Collatz.Certificate.Sieve.Replay1253
public import LeanPool.Collatz.Certificate.Sieve.Replay1254
public import LeanPool.Collatz.Certificate.Sieve.Replay1255
public import LeanPool.Collatz.Certificate.Sieve.Replay1256
public import LeanPool.Collatz.Certificate.Sieve.Replay1257
public import LeanPool.Collatz.Certificate.Sieve.Replay1258
public import LeanPool.Collatz.Certificate.Sieve.Replay1259
public import LeanPool.Collatz.Certificate.Sieve.Replay1260
public import LeanPool.Collatz.Certificate.Sieve.Replay1261
public import LeanPool.Collatz.Certificate.Sieve.Replay1262
public import LeanPool.Collatz.Certificate.Sieve.Replay1263
public import LeanPool.Collatz.Certificate.Sieve.Replay1264
public import LeanPool.Collatz.Certificate.Sieve.Replay1265
public import LeanPool.Collatz.Certificate.Sieve.Replay1266
public import LeanPool.Collatz.Certificate.Sieve.Replay1267
public import LeanPool.Collatz.Certificate.Sieve.Replay1268
public import LeanPool.Collatz.Certificate.Sieve.Replay1269
public import LeanPool.Collatz.Certificate.Sieve.Replay1270
public import LeanPool.Collatz.Certificate.Sieve.Replay1271
public import LeanPool.Collatz.Certificate.Sieve.Replay1272
public import LeanPool.Collatz.Certificate.Sieve.Replay1273
public import LeanPool.Collatz.Certificate.Sieve.Replay1274
public import LeanPool.Collatz.Certificate.Sieve.Replay1275
public import LeanPool.Collatz.Certificate.Sieve.Replay1276
public import LeanPool.Collatz.Certificate.Sieve.Replay1277
public import LeanPool.Collatz.Certificate.Sieve.Replay1278
public import LeanPool.Collatz.Certificate.Sieve.Replay1279
public import LeanPool.Collatz.Certificate.Sieve.Replay1280
public import LeanPool.Collatz.Certificate.Sieve.Replay1281
public import LeanPool.Collatz.Certificate.Sieve.Replay1282
public import LeanPool.Collatz.Certificate.Sieve.Replay1283
public import LeanPool.Collatz.Certificate.Sieve.Replay1284
public import LeanPool.Collatz.Certificate.Sieve.Replay1285
public import LeanPool.Collatz.Certificate.Sieve.Replay1286
public import LeanPool.Collatz.Certificate.Sieve.Replay1287
public import LeanPool.Collatz.Certificate.Sieve.Replay1288
public import LeanPool.Collatz.Certificate.Sieve.Replay1289
public import LeanPool.Collatz.Certificate.Sieve.Replay1290
public import LeanPool.Collatz.Certificate.Sieve.Replay1291
public import LeanPool.Collatz.Certificate.Sieve.Replay1292
public import LeanPool.Collatz.Certificate.Sieve.Replay1293
public import LeanPool.Collatz.Certificate.Sieve.Replay1294
public import LeanPool.Collatz.Certificate.Sieve.Replay1295
public import LeanPool.Collatz.Certificate.Sieve.Replay1296
public import LeanPool.Collatz.Certificate.Sieve.Replay1297
public import LeanPool.Collatz.Certificate.Sieve.Replay1298
public import LeanPool.Collatz.Certificate.Sieve.Replay1299
public import LeanPool.Collatz.Certificate.Sieve.Replay1300
public import LeanPool.Collatz.Certificate.Sieve.Replay1301

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_33279 :
    boundedSieve 434 1000 8 16 33279 = true :=
  boundedSieve_of_children class_17_33279 class_17_98815

private theorem class_15_511 :
    boundedSieve 434 1000 9 15 511 = true :=
  boundedSieve_of_children class_16_511 class_16_33279

private theorem class_16_16895 :
    boundedSieve 434 1000 8 16 16895 = true :=
  boundedSieve_of_children class_17_16895 class_17_82431

private theorem class_16_49663 :
    boundedSieve 434 1000 8 16 49663 = true :=
  boundedSieve_of_children class_17_49663 class_17_115199

private theorem class_15_16895 :
    boundedSieve 434 1000 9 15 16895 = true :=
  boundedSieve_of_children class_16_16895 class_16_49663

private theorem class_14_511 :
    boundedSieve 434 1000 10 14 511 = true :=
  boundedSieve_of_children class_15_511 class_15_16895

private theorem class_16_8703 :
    boundedSieve 434 1000 8 16 8703 = true :=
  boundedSieve_of_children class_17_8703 class_17_74239

private theorem class_16_41471 :
    boundedSieve 434 1000 8 16 41471 = true :=
  boundedSieve_of_children class_17_41471 class_17_107007

private theorem class_15_8703 :
    boundedSieve 434 1000 9 15 8703 = true :=
  boundedSieve_of_children class_16_8703 class_16_41471

private theorem class_16_25087 :
    boundedSieve 434 1000 8 16 25087 = true :=
  boundedSieve_of_children class_17_25087 class_17_90623

private theorem class_16_57855 :
    boundedSieve 434 1000 8 16 57855 = true :=
  boundedSieve_of_children class_17_57855 class_17_123391

private theorem class_15_25087 :
    boundedSieve 434 1000 9 15 25087 = true :=
  boundedSieve_of_children class_16_25087 class_16_57855

private theorem class_14_8703 :
    boundedSieve 434 1000 10 14 8703 = true :=
  boundedSieve_of_children class_15_8703 class_15_25087

private theorem class_13_511 :
    boundedSieve 434 1000 11 13 511 = true :=
  boundedSieve_of_children class_14_511 class_14_8703

private theorem class_16_4607 :
    boundedSieve 434 1000 8 16 4607 = true :=
  boundedSieve_of_children class_17_4607 class_17_70143

private theorem class_16_37375 :
    boundedSieve 434 1000 8 16 37375 = true :=
  boundedSieve_of_children class_17_37375 class_17_102911

private theorem class_15_4607 :
    boundedSieve 434 1000 9 15 4607 = true :=
  boundedSieve_of_children class_16_4607 class_16_37375

private theorem class_16_20991 :
    boundedSieve 434 1000 8 16 20991 = true :=
  boundedSieve_of_children class_17_20991 class_17_86527

private theorem class_15_20991 :
    boundedSieve 434 1000 9 15 20991 = true :=
  boundedSieve_of_children class_16_20991 class_16_53759

private theorem class_14_4607 :
    boundedSieve 434 1000 10 14 4607 = true :=
  boundedSieve_of_children class_15_4607 class_15_20991

private theorem class_16_61951 :
    boundedSieve 434 1000 8 16 61951 = true :=
  boundedSieve_of_children class_17_61951 class_17_127487

private theorem class_15_29183 :
    boundedSieve 434 1000 9 15 29183 = true :=
  boundedSieve_of_children class_16_29183 class_16_61951

private theorem class_14_12799 :
    boundedSieve 434 1000 10 14 12799 = true :=
  boundedSieve_of_children class_15_12799 class_15_29183

private theorem class_13_4607 :
    boundedSieve 434 1000 11 13 4607 = true :=
  boundedSieve_of_children class_14_4607 class_14_12799

private theorem class_12_511 :
    boundedSieve 434 1000 12 12 511 = true :=
  boundedSieve_of_children class_13_511 class_13_4607

private theorem class_16_2559 :
    boundedSieve 434 1000 8 16 2559 = true :=
  boundedSieve_of_children class_17_2559 class_17_68095

private theorem class_16_35327 :
    boundedSieve 434 1000 8 16 35327 = true :=
  boundedSieve_of_children class_17_35327 class_17_100863

private theorem class_15_2559 :
    boundedSieve 434 1000 9 15 2559 = true :=
  boundedSieve_of_children class_16_2559 class_16_35327

private theorem class_16_18943 :
    boundedSieve 434 1000 8 16 18943 = true :=
  boundedSieve_of_children class_17_18943 class_17_84479

private theorem class_16_51711 :
    boundedSieve 434 1000 8 16 51711 = true :=
  boundedSieve_of_children class_17_51711 class_17_117247

private theorem class_15_18943 :
    boundedSieve 434 1000 9 15 18943 = true :=
  boundedSieve_of_children class_16_18943 class_16_51711

private theorem class_14_2559 :
    boundedSieve 434 1000 10 14 2559 = true :=
  boundedSieve_of_children class_15_2559 class_15_18943

private theorem class_16_10751 :
    boundedSieve 434 1000 8 16 10751 = true :=
  boundedSieve_of_children class_17_10751 class_17_76287

private theorem class_16_43519 :
    boundedSieve 434 1000 8 16 43519 = true :=
  boundedSieve_of_children class_17_43519 class_17_109055

private theorem class_15_10751 :
    boundedSieve 434 1000 9 15 10751 = true :=
  boundedSieve_of_children class_16_10751 class_16_43519

private theorem class_17_27135 :
    boundedSieve 434 1000 7 17 27135 = true :=
  boundedSieve_of_children class_18_27135 class_18_158207

private theorem class_16_27135 :
    boundedSieve 434 1000 8 16 27135 = true :=
  boundedSieve_of_children class_17_27135 class_17_92671

private theorem class_16_59903 :
    boundedSieve 434 1000 8 16 59903 = true :=
  boundedSieve_of_children class_17_59903 class_17_125439

private theorem class_15_27135 :
    boundedSieve 434 1000 9 15 27135 = true :=
  boundedSieve_of_children class_16_27135 class_16_59903

private theorem class_14_10751 :
    boundedSieve 434 1000 10 14 10751 = true :=
  boundedSieve_of_children class_15_10751 class_15_27135

private theorem class_13_2559 :
    boundedSieve 434 1000 11 13 2559 = true :=
  boundedSieve_of_children class_14_2559 class_14_10751

private theorem class_16_6655 :
    boundedSieve 434 1000 8 16 6655 = true :=
  boundedSieve_of_children class_17_6655 class_17_72191

private theorem class_15_6655 :
    boundedSieve 434 1000 9 15 6655 = true :=
  boundedSieve_of_children class_16_6655 class_16_39423

private theorem class_16_23039 :
    boundedSieve 434 1000 8 16 23039 = true :=
  boundedSieve_of_children class_17_23039 class_17_88575

private theorem class_16_55807 :
    boundedSieve 434 1000 8 16 55807 = true :=
  boundedSieve_of_children class_17_55807 class_17_121343

private theorem class_15_23039 :
    boundedSieve 434 1000 9 15 23039 = true :=
  boundedSieve_of_children class_16_23039 class_16_55807

private theorem class_14_6655 :
    boundedSieve 434 1000 10 14 6655 = true :=
  boundedSieve_of_children class_15_6655 class_15_23039

private theorem class_16_14847 :
    boundedSieve 434 1000 8 16 14847 = true :=
  boundedSieve_of_children class_17_14847 class_17_80383

private theorem class_16_47615 :
    boundedSieve 434 1000 8 16 47615 = true :=
  boundedSieve_of_children class_17_47615 class_17_113151

private theorem class_15_14847 :
    boundedSieve 434 1000 9 15 14847 = true :=
  boundedSieve_of_children class_16_14847 class_16_47615

private theorem class_16_31231 :
    boundedSieve 434 1000 8 16 31231 = true :=
  boundedSieve_of_children class_17_31231 class_17_96767

private theorem class_16_63999 :
    boundedSieve 434 1000 8 16 63999 = true :=
  boundedSieve_of_children class_17_63999 class_17_129535

private theorem class_15_31231 :
    boundedSieve 434 1000 9 15 31231 = true :=
  boundedSieve_of_children class_16_31231 class_16_63999

private theorem class_14_14847 :
    boundedSieve 434 1000 10 14 14847 = true :=
  boundedSieve_of_children class_15_14847 class_15_31231

private theorem class_13_6655 :
    boundedSieve 434 1000 11 13 6655 = true :=
  boundedSieve_of_children class_14_6655 class_14_14847

private theorem class_12_2559 :
    boundedSieve 434 1000 12 12 2559 = true :=
  boundedSieve_of_children class_13_2559 class_13_6655

private theorem class_11_511 :
    boundedSieve 434 1000 13 11 511 = true :=
  boundedSieve_of_children class_12_511 class_12_2559

private theorem class_16_50687 :
    boundedSieve 434 1000 8 16 50687 = true :=
  boundedSieve_of_children class_17_50687 class_17_116223

private theorem class_15_17919 :
    boundedSieve 434 1000 9 15 17919 = true :=
  boundedSieve_of_children class_16_17919 class_16_50687

private theorem class_14_1535 :
    boundedSieve 434 1000 10 14 1535 = true :=
  boundedSieve_of_children class_15_1535 class_15_17919

private theorem class_16_9727 :
    boundedSieve 434 1000 8 16 9727 = true :=
  boundedSieve_of_children class_17_9727 class_17_75263

private theorem class_15_9727 :
    boundedSieve 434 1000 9 15 9727 = true :=
  boundedSieve_of_children class_16_9727 class_16_42495

private theorem class_16_26111 :
    boundedSieve 434 1000 8 16 26111 = true :=
  boundedSieve_of_children class_17_26111 class_17_91647

private theorem class_16_58879 :
    boundedSieve 434 1000 8 16 58879 = true :=
  boundedSieve_of_children class_17_58879 class_17_124415

private theorem class_15_26111 :
    boundedSieve 434 1000 9 15 26111 = true :=
  boundedSieve_of_children class_16_26111 class_16_58879

private theorem class_14_9727 :
    boundedSieve 434 1000 10 14 9727 = true :=
  boundedSieve_of_children class_15_9727 class_15_26111

private theorem class_13_1535 :
    boundedSieve 434 1000 11 13 1535 = true :=
  boundedSieve_of_children class_14_1535 class_14_9727

private theorem class_16_13823 :
    boundedSieve 434 1000 8 16 13823 = true :=
  boundedSieve_of_children class_17_13823 class_17_79359

private theorem class_15_13823 :
    boundedSieve 434 1000 9 15 13823 = true :=
  boundedSieve_of_children class_16_13823 class_16_46591

private theorem class_14_13823 :
    boundedSieve 434 1000 10 14 13823 = true :=
  boundedSieve_of_children class_15_13823 class_15_30207

private theorem class_13_5631 :
    boundedSieve 434 1000 11 13 5631 = true :=
  boundedSieve_of_children class_14_5631 class_14_13823

private theorem class_12_1535 :
    boundedSieve 434 1000 12 12 1535 = true :=
  boundedSieve_of_children class_13_1535 class_13_5631

private theorem class_16_36351 :
    boundedSieve 434 1000 8 16 36351 = true :=
  boundedSieve_of_children class_17_36351 class_17_101887

private theorem class_15_3583 :
    boundedSieve 434 1000 9 15 3583 = true :=
  boundedSieve_of_children class_16_3583 class_16_36351

private theorem class_14_3583 :
    boundedSieve 434 1000 10 14 3583 = true :=
  boundedSieve_of_children class_15_3583 class_15_19967

private theorem class_16_11775 :
    boundedSieve 434 1000 8 16 11775 = true :=
  boundedSieve_of_children class_17_11775 class_17_77311

private theorem class_16_44543 :
    boundedSieve 434 1000 8 16 44543 = true :=
  boundedSieve_of_children class_17_44543 class_17_110079

private theorem class_15_11775 :
    boundedSieve 434 1000 9 15 11775 = true :=
  boundedSieve_of_children class_16_11775 class_16_44543

private theorem class_16_60927 :
    boundedSieve 434 1000 8 16 60927 = true :=
  boundedSieve_of_children class_17_60927 class_17_126463

private theorem class_15_28159 :
    boundedSieve 434 1000 9 15 28159 = true :=
  boundedSieve_of_children class_16_28159 class_16_60927

private theorem class_14_11775 :
    boundedSieve 434 1000 10 14 11775 = true :=
  boundedSieve_of_children class_15_11775 class_15_28159

private theorem class_13_3583 :
    boundedSieve 434 1000 11 13 3583 = true :=
  boundedSieve_of_children class_14_3583 class_14_11775

private theorem class_16_7679 :
    boundedSieve 434 1000 8 16 7679 = true :=
  boundedSieve_of_children class_17_7679 class_17_73215

private theorem class_15_7679 :
    boundedSieve 434 1000 9 15 7679 = true :=
  boundedSieve_of_children class_16_7679 class_16_40447

private theorem class_16_24063 :
    boundedSieve 434 1000 8 16 24063 = true :=
  boundedSieve_of_children class_17_24063 class_17_89599

private theorem class_16_56831 :
    boundedSieve 434 1000 8 16 56831 = true :=
  boundedSieve_of_children class_17_56831 class_17_122367

private theorem class_15_24063 :
    boundedSieve 434 1000 9 15 24063 = true :=
  boundedSieve_of_children class_16_24063 class_16_56831

private theorem class_14_7679 :
    boundedSieve 434 1000 10 14 7679 = true :=
  boundedSieve_of_children class_15_7679 class_15_24063

private theorem class_16_15871 :
    boundedSieve 434 1000 8 16 15871 = true :=
  boundedSieve_of_children class_17_15871 class_17_81407

private theorem class_16_48639 :
    boundedSieve 434 1000 8 16 48639 = true :=
  boundedSieve_of_children class_17_48639 class_17_114175

private theorem class_15_15871 :
    boundedSieve 434 1000 9 15 15871 = true :=
  boundedSieve_of_children class_16_15871 class_16_48639

private theorem class_16_32255 :
    boundedSieve 434 1000 8 16 32255 = true :=
  boundedSieve_of_children class_17_32255 class_17_97791

private theorem class_16_65023 :
    boundedSieve 434 1000 8 16 65023 = true :=
  boundedSieve_of_children class_17_65023 class_17_130559

private theorem class_15_32255 :
    boundedSieve 434 1000 9 15 32255 = true :=
  boundedSieve_of_children class_16_32255 class_16_65023

private theorem class_14_15871 :
    boundedSieve 434 1000 10 14 15871 = true :=
  boundedSieve_of_children class_15_15871 class_15_32255

private theorem class_13_7679 :
    boundedSieve 434 1000 11 13 7679 = true :=
  boundedSieve_of_children class_14_7679 class_14_15871

private theorem class_12_3583 :
    boundedSieve 434 1000 12 12 3583 = true :=
  boundedSieve_of_children class_13_3583 class_13_7679

private theorem class_11_1535 :
    boundedSieve 434 1000 13 11 1535 = true :=
  boundedSieve_of_children class_12_1535 class_12_3583

private theorem class_10_511 :
    boundedSieve 434 1000 14 10 511 = true :=
  boundedSieve_of_children class_11_511 class_11_1535

private theorem singleton_496 : kallFrom (boundedSieve 434 1000 14 10) 496 1 = true :=
  kallFrom_single class_10_496

private theorem singleton_497 : kallFrom (boundedSieve 434 1000 14 10) 497 1 = true :=
  kallFrom_single class_10_497

private theorem range_496_498 : kallFrom (boundedSieve 434 1000 14 10) 496 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_496 singleton_497

private theorem singleton_498 : kallFrom (boundedSieve 434 1000 14 10) 498 1 = true :=
  kallFrom_single class_10_498

private theorem singleton_499 : kallFrom (boundedSieve 434 1000 14 10) 499 1 = true :=
  kallFrom_single class_10_499

private theorem range_498_500 : kallFrom (boundedSieve 434 1000 14 10) 498 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_498 singleton_499

private theorem range_496_500 : kallFrom (boundedSieve 434 1000 14 10) 496 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_496_498 range_498_500

private theorem singleton_500 : kallFrom (boundedSieve 434 1000 14 10) 500 1 = true :=
  kallFrom_single class_10_500

private theorem singleton_501 : kallFrom (boundedSieve 434 1000 14 10) 501 1 = true :=
  kallFrom_single class_10_501

private theorem range_500_502 : kallFrom (boundedSieve 434 1000 14 10) 500 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_500 singleton_501

private theorem singleton_502 : kallFrom (boundedSieve 434 1000 14 10) 502 1 = true :=
  kallFrom_single class_10_502

private theorem singleton_503 : kallFrom (boundedSieve 434 1000 14 10) 503 1 = true :=
  kallFrom_single class_10_503

private theorem range_502_504 : kallFrom (boundedSieve 434 1000 14 10) 502 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_502 singleton_503

private theorem range_500_504 : kallFrom (boundedSieve 434 1000 14 10) 500 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_500_502 range_502_504

private theorem range_496_504 : kallFrom (boundedSieve 434 1000 14 10) 496 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_496_500 range_500_504

private theorem singleton_504 : kallFrom (boundedSieve 434 1000 14 10) 504 1 = true :=
  kallFrom_single class_10_504

private theorem singleton_505 : kallFrom (boundedSieve 434 1000 14 10) 505 1 = true :=
  kallFrom_single class_10_505

private theorem range_504_506 : kallFrom (boundedSieve 434 1000 14 10) 504 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_504 singleton_505

private theorem singleton_506 : kallFrom (boundedSieve 434 1000 14 10) 506 1 = true :=
  kallFrom_single class_10_506

private theorem singleton_507 : kallFrom (boundedSieve 434 1000 14 10) 507 1 = true :=
  kallFrom_single class_10_507

private theorem range_506_508 : kallFrom (boundedSieve 434 1000 14 10) 506 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_506 singleton_507

private theorem range_504_508 : kallFrom (boundedSieve 434 1000 14 10) 504 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_504_506 range_506_508

private theorem singleton_508 : kallFrom (boundedSieve 434 1000 14 10) 508 1 = true :=
  kallFrom_single class_10_508

private theorem singleton_509 : kallFrom (boundedSieve 434 1000 14 10) 509 1 = true :=
  kallFrom_single class_10_509

private theorem range_508_510 : kallFrom (boundedSieve 434 1000 14 10) 508 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_508 singleton_509

private theorem singleton_510 : kallFrom (boundedSieve 434 1000 14 10) 510 1 = true :=
  kallFrom_single class_10_510

private theorem singleton_511 : kallFrom (boundedSieve 434 1000 14 10) 511 1 = true :=
  kallFrom_single class_10_511

private theorem range_510_512 : kallFrom (boundedSieve 434 1000 14 10) 510 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_510 singleton_511

private theorem range_508_512 : kallFrom (boundedSieve 434 1000 14 10) 508 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_508_510 range_510_512

private theorem range_504_512 : kallFrom (boundedSieve 434 1000 14 10) 504 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_504_508 range_508_512

private theorem range_496_512 : kallFrom (boundedSieve 434 1000 14 10) 496 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_496_504 range_504_512

theorem block_496_512 : kallFrom (boundedSieve 434 1000 14 10) 496 16 = true := range_496_512

end Collatz.Certificate
