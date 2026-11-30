/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0946
public import LeanPool.Collatz.Certificate.Sieve.Replay0947
public import LeanPool.Collatz.Certificate.Sieve.Replay0948
public import LeanPool.Collatz.Certificate.Sieve.Replay0949
public import LeanPool.Collatz.Certificate.Sieve.Replay0950
public import LeanPool.Collatz.Certificate.Sieve.Replay0951
public import LeanPool.Collatz.Certificate.Sieve.Replay0952
public import LeanPool.Collatz.Certificate.Sieve.Replay0953
public import LeanPool.Collatz.Certificate.Sieve.Replay0954
public import LeanPool.Collatz.Certificate.Sieve.Replay0955
public import LeanPool.Collatz.Certificate.Sieve.Replay0956
public import LeanPool.Collatz.Certificate.Sieve.Replay0957
public import LeanPool.Collatz.Certificate.Sieve.Replay0958
public import LeanPool.Collatz.Certificate.Sieve.Replay0959
public import LeanPool.Collatz.Certificate.Sieve.Replay0960
public import LeanPool.Collatz.Certificate.Sieve.Replay0961
public import LeanPool.Collatz.Certificate.Sieve.Replay0962
public import LeanPool.Collatz.Certificate.Sieve.Replay0963
public import LeanPool.Collatz.Certificate.Sieve.Replay0964
public import LeanPool.Collatz.Certificate.Sieve.Replay0965
public import LeanPool.Collatz.Certificate.Sieve.Replay0966
public import LeanPool.Collatz.Certificate.Sieve.Replay0967
public import LeanPool.Collatz.Certificate.Sieve.Replay0968
public import LeanPool.Collatz.Certificate.Sieve.Replay0969
public import LeanPool.Collatz.Certificate.Sieve.Replay0970
public import LeanPool.Collatz.Certificate.Sieve.Replay0971
public import LeanPool.Collatz.Certificate.Sieve.Replay0972
public import LeanPool.Collatz.Certificate.Sieve.Replay0973
public import LeanPool.Collatz.Certificate.Sieve.Replay0974
public import LeanPool.Collatz.Certificate.Sieve.Replay0975
public import LeanPool.Collatz.Certificate.Sieve.Replay0976
public import LeanPool.Collatz.Certificate.Sieve.Replay0977
public import LeanPool.Collatz.Certificate.Sieve.Replay0978
public import LeanPool.Collatz.Certificate.Sieve.Replay0979
public import LeanPool.Collatz.Certificate.Sieve.Replay0980
public import LeanPool.Collatz.Certificate.Sieve.Replay0981
public import LeanPool.Collatz.Certificate.Sieve.Replay0982
public import LeanPool.Collatz.Certificate.Sieve.Replay0983
public import LeanPool.Collatz.Certificate.Sieve.Replay0984
public import LeanPool.Collatz.Certificate.Sieve.Replay0985
public import LeanPool.Collatz.Certificate.Sieve.Replay0986
public import LeanPool.Collatz.Certificate.Sieve.Replay0987
public import LeanPool.Collatz.Certificate.Sieve.Replay0988
public import LeanPool.Collatz.Certificate.Sieve.Replay0989
public import LeanPool.Collatz.Certificate.Sieve.Replay0990
public import LeanPool.Collatz.Certificate.Sieve.Replay0991
public import LeanPool.Collatz.Certificate.Sieve.Replay0992
public import LeanPool.Collatz.Certificate.Sieve.Replay0993
public import LeanPool.Collatz.Certificate.Sieve.Replay0994
public import LeanPool.Collatz.Certificate.Sieve.Replay0995
public import LeanPool.Collatz.Certificate.Sieve.Replay0996
public import LeanPool.Collatz.Certificate.Sieve.Replay0997
public import LeanPool.Collatz.Certificate.Sieve.Replay0998
public import LeanPool.Collatz.Certificate.Sieve.Replay0999
public import LeanPool.Collatz.Certificate.Sieve.Replay1000
public import LeanPool.Collatz.Certificate.Sieve.Replay1001
public import LeanPool.Collatz.Certificate.Sieve.Replay1002
public import LeanPool.Collatz.Certificate.Sieve.Replay1003
public import LeanPool.Collatz.Certificate.Sieve.Replay1004
public import LeanPool.Collatz.Certificate.Sieve.Replay1005
public import LeanPool.Collatz.Certificate.Sieve.Replay1006
public import LeanPool.Collatz.Certificate.Sieve.Replay1007
public import LeanPool.Collatz.Certificate.Sieve.Replay1008
public import LeanPool.Collatz.Certificate.Sieve.Replay1009
public import LeanPool.Collatz.Certificate.Sieve.Replay1010
public import LeanPool.Collatz.Certificate.Sieve.Replay1011

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_41371 :
    boundedSieve 434 1000 8 16 41371 = true :=
  boundedSieve_of_children class_17_41371 class_17_106907

private theorem class_15_8603 :
    boundedSieve 434 1000 9 15 8603 = true :=
  boundedSieve_of_children class_16_8603 class_16_41371

private theorem class_14_8603 :
    boundedSieve 434 1000 10 14 8603 = true :=
  boundedSieve_of_children class_15_8603 class_15_24987

private theorem class_13_411 :
    boundedSieve 434 1000 11 13 411 = true :=
  boundedSieve_of_children class_14_411 class_14_8603

private theorem class_12_411 :
    boundedSieve 434 1000 12 12 411 = true :=
  boundedSieve_of_children class_13_411 class_13_4507

private theorem class_16_35227 :
    boundedSieve 434 1000 8 16 35227 = true :=
  boundedSieve_of_children class_17_35227 class_17_100763

private theorem class_15_2459 :
    boundedSieve 434 1000 9 15 2459 = true :=
  boundedSieve_of_children class_16_2459 class_16_35227

private theorem class_14_2459 :
    boundedSieve 434 1000 10 14 2459 = true :=
  boundedSieve_of_children class_15_2459 class_15_18843

private theorem class_16_10651 :
    boundedSieve 434 1000 8 16 10651 = true :=
  boundedSieve_of_children class_17_10651 class_17_76187

private theorem class_16_43419 :
    boundedSieve 434 1000 8 16 43419 = true :=
  boundedSieve_of_children class_17_43419 class_17_108955

private theorem class_15_10651 :
    boundedSieve 434 1000 9 15 10651 = true :=
  boundedSieve_of_children class_16_10651 class_16_43419

private theorem class_16_59803 :
    boundedSieve 434 1000 8 16 59803 = true :=
  boundedSieve_of_children class_17_59803 class_17_125339

private theorem class_15_27035 :
    boundedSieve 434 1000 9 15 27035 = true :=
  boundedSieve_of_children class_16_27035 class_16_59803

private theorem class_14_10651 :
    boundedSieve 434 1000 10 14 10651 = true :=
  boundedSieve_of_children class_15_10651 class_15_27035

private theorem class_13_2459 :
    boundedSieve 434 1000 11 13 2459 = true :=
  boundedSieve_of_children class_14_2459 class_14_10651

private theorem class_16_63899 :
    boundedSieve 434 1000 8 16 63899 = true :=
  boundedSieve_of_children class_17_63899 class_17_129435

private theorem class_15_31131 :
    boundedSieve 434 1000 9 15 31131 = true :=
  boundedSieve_of_children class_16_31131 class_16_63899

private theorem class_14_14747 :
    boundedSieve 434 1000 10 14 14747 = true :=
  boundedSieve_of_children class_15_14747 class_15_31131

private theorem class_13_6555 :
    boundedSieve 434 1000 11 13 6555 = true :=
  boundedSieve_of_children class_14_6555 class_14_14747

private theorem class_12_2459 :
    boundedSieve 434 1000 12 12 2459 = true :=
  boundedSieve_of_children class_13_2459 class_13_6555

private theorem class_11_411 :
    boundedSieve 434 1000 13 11 411 = true :=
  boundedSieve_of_children class_12_411 class_12_2459

private theorem class_16_7579 :
    boundedSieve 434 1000 8 16 7579 = true :=
  boundedSieve_of_children class_17_7579 class_17_73115

private theorem class_15_7579 :
    boundedSieve 434 1000 9 15 7579 = true :=
  boundedSieve_of_children class_16_7579 class_16_40347

private theorem class_14_7579 :
    boundedSieve 434 1000 10 14 7579 = true :=
  boundedSieve_of_children class_15_7579 class_15_23963

private theorem class_13_7579 :
    boundedSieve 434 1000 11 13 7579 = true :=
  boundedSieve_of_children class_14_7579 class_14_15771

private theorem class_12_3483 :
    boundedSieve 434 1000 12 12 3483 = true :=
  boundedSieve_of_children class_13_3483 class_13_7579

private theorem class_11_1435 :
    boundedSieve 434 1000 13 11 1435 = true :=
  boundedSieve_of_children class_12_1435 class_12_3483

private theorem class_10_411 :
    boundedSieve 434 1000 14 10 411 = true :=
  boundedSieve_of_children class_11_411 class_11_1435

private theorem class_16_41375 :
    boundedSieve 434 1000 8 16 41375 = true :=
  boundedSieve_of_children class_17_41375 class_17_106911

private theorem class_15_8607 :
    boundedSieve 434 1000 9 15 8607 = true :=
  boundedSieve_of_children class_16_8607 class_16_41375

private theorem class_14_8607 :
    boundedSieve 434 1000 10 14 8607 = true :=
  boundedSieve_of_children class_15_8607 class_15_24991

private theorem class_13_415 :
    boundedSieve 434 1000 11 13 415 = true :=
  boundedSieve_of_children class_14_415 class_14_8607

private theorem class_16_37279 :
    boundedSieve 434 1000 8 16 37279 = true :=
  boundedSieve_of_children class_17_37279 class_17_102815

private theorem class_15_4511 :
    boundedSieve 434 1000 9 15 4511 = true :=
  boundedSieve_of_children class_16_4511 class_16_37279

private theorem class_16_20895 :
    boundedSieve 434 1000 8 16 20895 = true :=
  boundedSieve_of_children class_17_20895 class_17_86431

private theorem class_16_53663 :
    boundedSieve 434 1000 8 16 53663 = true :=
  boundedSieve_of_children class_17_53663 class_17_119199

private theorem class_15_20895 :
    boundedSieve 434 1000 9 15 20895 = true :=
  boundedSieve_of_children class_16_20895 class_16_53663

private theorem class_14_4511 :
    boundedSieve 434 1000 10 14 4511 = true :=
  boundedSieve_of_children class_15_4511 class_15_20895

private theorem class_16_12703 :
    boundedSieve 434 1000 8 16 12703 = true :=
  boundedSieve_of_children class_17_12703 class_17_78239

private theorem class_15_12703 :
    boundedSieve 434 1000 9 15 12703 = true :=
  boundedSieve_of_children class_16_12703 class_16_45471

private theorem class_14_12703 :
    boundedSieve 434 1000 10 14 12703 = true :=
  boundedSieve_of_children class_15_12703 class_15_29087

private theorem class_13_4511 :
    boundedSieve 434 1000 11 13 4511 = true :=
  boundedSieve_of_children class_14_4511 class_14_12703

private theorem class_12_415 :
    boundedSieve 434 1000 12 12 415 = true :=
  boundedSieve_of_children class_13_415 class_13_4511

private theorem class_16_18847 :
    boundedSieve 434 1000 8 16 18847 = true :=
  boundedSieve_of_children class_17_18847 class_17_84383

private theorem class_15_18847 :
    boundedSieve 434 1000 9 15 18847 = true :=
  boundedSieve_of_children class_16_18847 class_16_51615

private theorem class_14_2463 :
    boundedSieve 434 1000 10 14 2463 = true :=
  boundedSieve_of_children class_15_2463 class_15_18847

private theorem class_13_2463 :
    boundedSieve 434 1000 11 13 2463 = true :=
  boundedSieve_of_children class_14_2463 class_14_10655

private theorem class_12_2463 :
    boundedSieve 434 1000 12 12 2463 = true :=
  boundedSieve_of_children class_13_2463 class_13_6559

private theorem class_11_415 :
    boundedSieve 434 1000 13 11 415 = true :=
  boundedSieve_of_children class_12_415 class_12_2463

private theorem class_16_34207 :
    boundedSieve 434 1000 8 16 34207 = true :=
  boundedSieve_of_children class_17_34207 class_17_99743

private theorem class_15_1439 :
    boundedSieve 434 1000 9 15 1439 = true :=
  boundedSieve_of_children class_16_1439 class_16_34207

private theorem class_16_17823 :
    boundedSieve 434 1000 8 16 17823 = true :=
  boundedSieve_of_children class_17_17823 class_17_83359

private theorem class_16_50591 :
    boundedSieve 434 1000 8 16 50591 = true :=
  boundedSieve_of_children class_17_50591 class_17_116127

private theorem class_15_17823 :
    boundedSieve 434 1000 9 15 17823 = true :=
  boundedSieve_of_children class_16_17823 class_16_50591

private theorem class_14_1439 :
    boundedSieve 434 1000 10 14 1439 = true :=
  boundedSieve_of_children class_15_1439 class_15_17823

private theorem class_16_9631 :
    boundedSieve 434 1000 8 16 9631 = true :=
  boundedSieve_of_children class_17_9631 class_17_75167

private theorem class_15_9631 :
    boundedSieve 434 1000 9 15 9631 = true :=
  boundedSieve_of_children class_16_9631 class_16_42399

private theorem class_14_9631 :
    boundedSieve 434 1000 10 14 9631 = true :=
  boundedSieve_of_children class_15_9631 class_15_26015

private theorem class_13_1439 :
    boundedSieve 434 1000 11 13 1439 = true :=
  boundedSieve_of_children class_14_1439 class_14_9631

private theorem class_16_5535 :
    boundedSieve 434 1000 8 16 5535 = true :=
  boundedSieve_of_children class_17_5535 class_17_71071

private theorem class_16_38303 :
    boundedSieve 434 1000 8 16 38303 = true :=
  boundedSieve_of_children class_17_38303 class_17_103839

private theorem class_15_5535 :
    boundedSieve 434 1000 9 15 5535 = true :=
  boundedSieve_of_children class_16_5535 class_16_38303

private theorem class_16_21919 :
    boundedSieve 434 1000 8 16 21919 = true :=
  boundedSieve_of_children class_17_21919 class_17_87455

private theorem class_17_120223 :
    boundedSieve 434 1000 7 17 120223 = true :=
  boundedSieve_of_children class_18_120223 class_18_251295

private theorem class_16_54687 :
    boundedSieve 434 1000 8 16 54687 = true :=
  boundedSieve_of_children class_17_54687 class_17_120223

private theorem class_15_21919 :
    boundedSieve 434 1000 9 15 21919 = true :=
  boundedSieve_of_children class_16_21919 class_16_54687

private theorem class_14_5535 :
    boundedSieve 434 1000 10 14 5535 = true :=
  boundedSieve_of_children class_15_5535 class_15_21919

private theorem class_16_46495 :
    boundedSieve 434 1000 8 16 46495 = true :=
  boundedSieve_of_children class_17_46495 class_17_112031

private theorem class_15_13727 :
    boundedSieve 434 1000 9 15 13727 = true :=
  boundedSieve_of_children class_16_13727 class_16_46495

private theorem class_16_30111 :
    boundedSieve 434 1000 8 16 30111 = true :=
  boundedSieve_of_children class_17_30111 class_17_95647

private theorem class_16_62879 :
    boundedSieve 434 1000 8 16 62879 = true :=
  boundedSieve_of_children class_17_62879 class_17_128415

private theorem class_15_30111 :
    boundedSieve 434 1000 9 15 30111 = true :=
  boundedSieve_of_children class_16_30111 class_16_62879

private theorem class_14_13727 :
    boundedSieve 434 1000 10 14 13727 = true :=
  boundedSieve_of_children class_15_13727 class_15_30111

private theorem class_13_5535 :
    boundedSieve 434 1000 11 13 5535 = true :=
  boundedSieve_of_children class_14_5535 class_14_13727

private theorem class_12_1439 :
    boundedSieve 434 1000 12 12 1439 = true :=
  boundedSieve_of_children class_13_1439 class_13_5535

private theorem class_16_52639 :
    boundedSieve 434 1000 8 16 52639 = true :=
  boundedSieve_of_children class_17_52639 class_17_118175

private theorem class_15_19871 :
    boundedSieve 434 1000 9 15 19871 = true :=
  boundedSieve_of_children class_16_19871 class_16_52639

private theorem class_14_3487 :
    boundedSieve 434 1000 10 14 3487 = true :=
  boundedSieve_of_children class_15_3487 class_15_19871

private theorem class_13_3487 :
    boundedSieve 434 1000 11 13 3487 = true :=
  boundedSieve_of_children class_14_3487 class_14_11679

private theorem class_16_23967 :
    boundedSieve 434 1000 8 16 23967 = true :=
  boundedSieve_of_children class_17_23967 class_17_89503

private theorem class_15_23967 :
    boundedSieve 434 1000 9 15 23967 = true :=
  boundedSieve_of_children class_16_23967 class_16_56735

private theorem class_14_7583 :
    boundedSieve 434 1000 10 14 7583 = true :=
  boundedSieve_of_children class_15_7583 class_15_23967

private theorem class_16_48543 :
    boundedSieve 434 1000 8 16 48543 = true :=
  boundedSieve_of_children class_17_48543 class_17_114079

private theorem class_15_15775 :
    boundedSieve 434 1000 9 15 15775 = true :=
  boundedSieve_of_children class_16_15775 class_16_48543

private theorem class_16_32159 :
    boundedSieve 434 1000 8 16 32159 = true :=
  boundedSieve_of_children class_17_32159 class_17_97695

private theorem class_16_64927 :
    boundedSieve 434 1000 8 16 64927 = true :=
  boundedSieve_of_children class_17_64927 class_17_130463

private theorem class_15_32159 :
    boundedSieve 434 1000 9 15 32159 = true :=
  boundedSieve_of_children class_16_32159 class_16_64927

private theorem class_14_15775 :
    boundedSieve 434 1000 10 14 15775 = true :=
  boundedSieve_of_children class_15_15775 class_15_32159

private theorem class_13_7583 :
    boundedSieve 434 1000 11 13 7583 = true :=
  boundedSieve_of_children class_14_7583 class_14_15775

private theorem class_12_3487 :
    boundedSieve 434 1000 12 12 3487 = true :=
  boundedSieve_of_children class_13_3487 class_13_7583

private theorem class_11_1439 :
    boundedSieve 434 1000 13 11 1439 = true :=
  boundedSieve_of_children class_12_1439 class_12_3487

private theorem class_10_415 :
    boundedSieve 434 1000 14 10 415 = true :=
  boundedSieve_of_children class_11_415 class_11_1439

private theorem singleton_400 : kallFrom (boundedSieve 434 1000 14 10) 400 1 = true :=
  kallFrom_single class_10_400

private theorem singleton_401 : kallFrom (boundedSieve 434 1000 14 10) 401 1 = true :=
  kallFrom_single class_10_401

private theorem range_400_402 : kallFrom (boundedSieve 434 1000 14 10) 400 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_400 singleton_401

private theorem singleton_402 : kallFrom (boundedSieve 434 1000 14 10) 402 1 = true :=
  kallFrom_single class_10_402

private theorem singleton_403 : kallFrom (boundedSieve 434 1000 14 10) 403 1 = true :=
  kallFrom_single class_10_403

private theorem range_402_404 : kallFrom (boundedSieve 434 1000 14 10) 402 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_402 singleton_403

private theorem range_400_404 : kallFrom (boundedSieve 434 1000 14 10) 400 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_400_402 range_402_404

private theorem singleton_404 : kallFrom (boundedSieve 434 1000 14 10) 404 1 = true :=
  kallFrom_single class_10_404

private theorem singleton_405 : kallFrom (boundedSieve 434 1000 14 10) 405 1 = true :=
  kallFrom_single class_10_405

private theorem range_404_406 : kallFrom (boundedSieve 434 1000 14 10) 404 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_404 singleton_405

private theorem singleton_406 : kallFrom (boundedSieve 434 1000 14 10) 406 1 = true :=
  kallFrom_single class_10_406

private theorem singleton_407 : kallFrom (boundedSieve 434 1000 14 10) 407 1 = true :=
  kallFrom_single class_10_407

private theorem range_406_408 : kallFrom (boundedSieve 434 1000 14 10) 406 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_406 singleton_407

private theorem range_404_408 : kallFrom (boundedSieve 434 1000 14 10) 404 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_404_406 range_406_408

private theorem range_400_408 : kallFrom (boundedSieve 434 1000 14 10) 400 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_400_404 range_404_408

private theorem singleton_408 : kallFrom (boundedSieve 434 1000 14 10) 408 1 = true :=
  kallFrom_single class_10_408

private theorem singleton_409 : kallFrom (boundedSieve 434 1000 14 10) 409 1 = true :=
  kallFrom_single class_10_409

private theorem range_408_410 : kallFrom (boundedSieve 434 1000 14 10) 408 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_408 singleton_409

private theorem singleton_410 : kallFrom (boundedSieve 434 1000 14 10) 410 1 = true :=
  kallFrom_single class_10_410

private theorem singleton_411 : kallFrom (boundedSieve 434 1000 14 10) 411 1 = true :=
  kallFrom_single class_10_411

private theorem range_410_412 : kallFrom (boundedSieve 434 1000 14 10) 410 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_410 singleton_411

private theorem range_408_412 : kallFrom (boundedSieve 434 1000 14 10) 408 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_408_410 range_410_412

private theorem singleton_412 : kallFrom (boundedSieve 434 1000 14 10) 412 1 = true :=
  kallFrom_single class_10_412

private theorem singleton_413 : kallFrom (boundedSieve 434 1000 14 10) 413 1 = true :=
  kallFrom_single class_10_413

private theorem range_412_414 : kallFrom (boundedSieve 434 1000 14 10) 412 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_412 singleton_413

private theorem singleton_414 : kallFrom (boundedSieve 434 1000 14 10) 414 1 = true :=
  kallFrom_single class_10_414

private theorem singleton_415 : kallFrom (boundedSieve 434 1000 14 10) 415 1 = true :=
  kallFrom_single class_10_415

private theorem range_414_416 : kallFrom (boundedSieve 434 1000 14 10) 414 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_414 singleton_415

private theorem range_412_416 : kallFrom (boundedSieve 434 1000 14 10) 412 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_412_414 range_414_416

private theorem range_408_416 : kallFrom (boundedSieve 434 1000 14 10) 408 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_408_412 range_412_416

private theorem range_400_416 : kallFrom (boundedSieve 434 1000 14 10) 400 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_400_408 range_408_416

theorem block_400_416 : kallFrom (boundedSieve 434 1000 14 10) 400 16 = true := range_400_416

end Collatz.Certificate
