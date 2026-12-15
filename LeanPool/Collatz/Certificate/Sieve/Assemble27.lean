/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1011
public import LeanPool.Collatz.Certificate.Sieve.Replay1012
public import LeanPool.Collatz.Certificate.Sieve.Replay1013
public import LeanPool.Collatz.Certificate.Sieve.Replay1014
public import LeanPool.Collatz.Certificate.Sieve.Replay1015
public import LeanPool.Collatz.Certificate.Sieve.Replay1016
public import LeanPool.Collatz.Certificate.Sieve.Replay1017
public import LeanPool.Collatz.Certificate.Sieve.Replay1018
public import LeanPool.Collatz.Certificate.Sieve.Replay1019
public import LeanPool.Collatz.Certificate.Sieve.Replay1020
public import LeanPool.Collatz.Certificate.Sieve.Replay1021
public import LeanPool.Collatz.Certificate.Sieve.Replay1022
public import LeanPool.Collatz.Certificate.Sieve.Replay1023
public import LeanPool.Collatz.Certificate.Sieve.Replay1024
public import LeanPool.Collatz.Certificate.Sieve.Replay1025
public import LeanPool.Collatz.Certificate.Sieve.Replay1026
public import LeanPool.Collatz.Certificate.Sieve.Replay1027
public import LeanPool.Collatz.Certificate.Sieve.Replay1028
public import LeanPool.Collatz.Certificate.Sieve.Replay1029
public import LeanPool.Collatz.Certificate.Sieve.Replay1030
public import LeanPool.Collatz.Certificate.Sieve.Replay1031
public import LeanPool.Collatz.Certificate.Sieve.Replay1032
public import LeanPool.Collatz.Certificate.Sieve.Replay1033
public import LeanPool.Collatz.Certificate.Sieve.Replay1034
public import LeanPool.Collatz.Certificate.Sieve.Replay1035
public import LeanPool.Collatz.Certificate.Sieve.Replay1036
public import LeanPool.Collatz.Certificate.Sieve.Replay1037
public import LeanPool.Collatz.Certificate.Sieve.Replay1038
public import LeanPool.Collatz.Certificate.Sieve.Replay1039
public import LeanPool.Collatz.Certificate.Sieve.Replay1040
public import LeanPool.Collatz.Certificate.Sieve.Replay1041
public import LeanPool.Collatz.Certificate.Sieve.Replay1042
public import LeanPool.Collatz.Certificate.Sieve.Replay1043
public import LeanPool.Collatz.Certificate.Sieve.Replay1044
public import LeanPool.Collatz.Certificate.Sieve.Replay1045
public import LeanPool.Collatz.Certificate.Sieve.Replay1046
public import LeanPool.Collatz.Certificate.Sieve.Replay1047
public import LeanPool.Collatz.Certificate.Sieve.Replay1048
public import LeanPool.Collatz.Certificate.Sieve.Replay1049
public import LeanPool.Collatz.Certificate.Sieve.Replay1050
public import LeanPool.Collatz.Certificate.Sieve.Replay1051
public import LeanPool.Collatz.Certificate.Sieve.Replay1052
public import LeanPool.Collatz.Certificate.Sieve.Replay1053
public import LeanPool.Collatz.Certificate.Sieve.Replay1054
public import LeanPool.Collatz.Certificate.Sieve.Replay1055
public import LeanPool.Collatz.Certificate.Sieve.Replay1056
public import LeanPool.Collatz.Certificate.Sieve.Replay1057
public import LeanPool.Collatz.Certificate.Sieve.Replay1058
public import LeanPool.Collatz.Certificate.Sieve.Replay1059
public import LeanPool.Collatz.Certificate.Sieve.Replay1060
public import LeanPool.Collatz.Certificate.Sieve.Replay1061
public import LeanPool.Collatz.Certificate.Sieve.Replay1062
public import LeanPool.Collatz.Certificate.Sieve.Replay1063
public import LeanPool.Collatz.Certificate.Sieve.Replay1064
public import LeanPool.Collatz.Certificate.Sieve.Replay1065
public import LeanPool.Collatz.Certificate.Sieve.Replay1066
public import LeanPool.Collatz.Certificate.Sieve.Replay1067
public import LeanPool.Collatz.Certificate.Sieve.Replay1068
public import LeanPool.Collatz.Certificate.Sieve.Replay1069
public import LeanPool.Collatz.Certificate.Sieve.Replay1070
public import LeanPool.Collatz.Certificate.Sieve.Replay1071
public import LeanPool.Collatz.Certificate.Sieve.Replay1072
public import LeanPool.Collatz.Certificate.Sieve.Replay1073
public import LeanPool.Collatz.Certificate.Sieve.Replay1074
public import LeanPool.Collatz.Certificate.Sieve.Replay1075
public import LeanPool.Collatz.Certificate.Sieve.Replay1076
public import LeanPool.Collatz.Certificate.Sieve.Replay1077
public import LeanPool.Collatz.Certificate.Sieve.Replay1078
public import LeanPool.Collatz.Certificate.Sieve.Replay1079
public import LeanPool.Collatz.Certificate.Sieve.Replay1080
public import LeanPool.Collatz.Certificate.Sieve.Replay1081
public import LeanPool.Collatz.Certificate.Sieve.Replay1082
public import LeanPool.Collatz.Certificate.Sieve.Replay1083
public import LeanPool.Collatz.Certificate.Sieve.Replay1084
public import LeanPool.Collatz.Certificate.Sieve.Replay1085
public import LeanPool.Collatz.Certificate.Sieve.Replay1086
public import LeanPool.Collatz.Certificate.Sieve.Replay1087
public import LeanPool.Collatz.Certificate.Sieve.Replay1088
public import LeanPool.Collatz.Certificate.Sieve.Replay1089
public import LeanPool.Collatz.Certificate.Sieve.Replay1090
public import LeanPool.Collatz.Certificate.Sieve.Replay1091
public import LeanPool.Collatz.Certificate.Sieve.Replay1092

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_447 :
    boundedSieve 434 1000 8 16 447 = true :=
  boundedSieve_of_children class_17_447 class_17_65983

private theorem class_15_447 :
    boundedSieve 434 1000 9 15 447 = true :=
  boundedSieve_of_children class_16_447 class_16_33215

private theorem class_14_447 :
    boundedSieve 434 1000 10 14 447 = true :=
  boundedSieve_of_children class_15_447 class_15_16831

private theorem class_16_8639 :
    boundedSieve 434 1000 8 16 8639 = true :=
  boundedSieve_of_children class_17_8639 class_17_74175

private theorem class_16_41407 :
    boundedSieve 434 1000 8 16 41407 = true :=
  boundedSieve_of_children class_17_41407 class_17_106943

private theorem class_15_8639 :
    boundedSieve 434 1000 9 15 8639 = true :=
  boundedSieve_of_children class_16_8639 class_16_41407

private theorem class_16_25023 :
    boundedSieve 434 1000 8 16 25023 = true :=
  boundedSieve_of_children class_17_25023 class_17_90559

private theorem class_15_25023 :
    boundedSieve 434 1000 9 15 25023 = true :=
  boundedSieve_of_children class_16_25023 class_16_57791

private theorem class_14_8639 :
    boundedSieve 434 1000 10 14 8639 = true :=
  boundedSieve_of_children class_15_8639 class_15_25023

private theorem class_13_447 :
    boundedSieve 434 1000 11 13 447 = true :=
  boundedSieve_of_children class_14_447 class_14_8639

private theorem class_16_29119 :
    boundedSieve 434 1000 8 16 29119 = true :=
  boundedSieve_of_children class_17_29119 class_17_94655

private theorem class_15_29119 :
    boundedSieve 434 1000 9 15 29119 = true :=
  boundedSieve_of_children class_16_29119 class_16_61887

private theorem class_14_12735 :
    boundedSieve 434 1000 10 14 12735 = true :=
  boundedSieve_of_children class_15_12735 class_15_29119

private theorem class_13_4543 :
    boundedSieve 434 1000 11 13 4543 = true :=
  boundedSieve_of_children class_14_4543 class_14_12735

private theorem class_12_447 :
    boundedSieve 434 1000 12 12 447 = true :=
  boundedSieve_of_children class_13_447 class_13_4543

private theorem class_16_51647 :
    boundedSieve 434 1000 8 16 51647 = true :=
  boundedSieve_of_children class_17_51647 class_17_117183

private theorem class_15_18879 :
    boundedSieve 434 1000 9 15 18879 = true :=
  boundedSieve_of_children class_16_18879 class_16_51647

private theorem class_14_2495 :
    boundedSieve 434 1000 10 14 2495 = true :=
  boundedSieve_of_children class_15_2495 class_15_18879

private theorem class_16_10687 :
    boundedSieve 434 1000 8 16 10687 = true :=
  boundedSieve_of_children class_17_10687 class_17_76223

private theorem class_15_10687 :
    boundedSieve 434 1000 9 15 10687 = true :=
  boundedSieve_of_children class_16_10687 class_16_43455

private theorem class_16_27071 :
    boundedSieve 434 1000 8 16 27071 = true :=
  boundedSieve_of_children class_17_27071 class_17_92607

private theorem class_16_59839 :
    boundedSieve 434 1000 8 16 59839 = true :=
  boundedSieve_of_children class_17_59839 class_17_125375

private theorem class_15_27071 :
    boundedSieve 434 1000 9 15 27071 = true :=
  boundedSieve_of_children class_16_27071 class_16_59839

private theorem class_14_10687 :
    boundedSieve 434 1000 10 14 10687 = true :=
  boundedSieve_of_children class_15_10687 class_15_27071

private theorem class_13_2495 :
    boundedSieve 434 1000 11 13 2495 = true :=
  boundedSieve_of_children class_14_2495 class_14_10687

private theorem class_16_6591 :
    boundedSieve 434 1000 8 16 6591 = true :=
  boundedSieve_of_children class_17_6591 class_17_72127

private theorem class_16_39359 :
    boundedSieve 434 1000 8 16 39359 = true :=
  boundedSieve_of_children class_17_39359 class_17_104895

private theorem class_15_6591 :
    boundedSieve 434 1000 9 15 6591 = true :=
  boundedSieve_of_children class_16_6591 class_16_39359

private theorem class_16_22975 :
    boundedSieve 434 1000 8 16 22975 = true :=
  boundedSieve_of_children class_17_22975 class_17_88511

private theorem class_15_22975 :
    boundedSieve 434 1000 9 15 22975 = true :=
  boundedSieve_of_children class_16_22975 class_16_55743

private theorem class_14_6591 :
    boundedSieve 434 1000 10 14 6591 = true :=
  boundedSieve_of_children class_15_6591 class_15_22975

private theorem class_16_14783 :
    boundedSieve 434 1000 8 16 14783 = true :=
  boundedSieve_of_children class_17_14783 class_17_80319

private theorem class_16_47551 :
    boundedSieve 434 1000 8 16 47551 = true :=
  boundedSieve_of_children class_17_47551 class_17_113087

private theorem class_15_14783 :
    boundedSieve 434 1000 9 15 14783 = true :=
  boundedSieve_of_children class_16_14783 class_16_47551

private theorem class_16_31167 :
    boundedSieve 434 1000 8 16 31167 = true :=
  boundedSieve_of_children class_17_31167 class_17_96703

private theorem class_16_63935 :
    boundedSieve 434 1000 8 16 63935 = true :=
  boundedSieve_of_children class_17_63935 class_17_129471

private theorem class_15_31167 :
    boundedSieve 434 1000 9 15 31167 = true :=
  boundedSieve_of_children class_16_31167 class_16_63935

private theorem class_14_14783 :
    boundedSieve 434 1000 10 14 14783 = true :=
  boundedSieve_of_children class_15_14783 class_15_31167

private theorem class_13_6591 :
    boundedSieve 434 1000 11 13 6591 = true :=
  boundedSieve_of_children class_14_6591 class_14_14783

private theorem class_12_2495 :
    boundedSieve 434 1000 12 12 2495 = true :=
  boundedSieve_of_children class_13_2495 class_13_6591

private theorem class_11_447 :
    boundedSieve 434 1000 13 11 447 = true :=
  boundedSieve_of_children class_12_447 class_12_2495

private theorem class_16_1471 :
    boundedSieve 434 1000 8 16 1471 = true :=
  boundedSieve_of_children class_17_1471 class_17_67007

private theorem class_16_34239 :
    boundedSieve 434 1000 8 16 34239 = true :=
  boundedSieve_of_children class_17_34239 class_17_99775

private theorem class_15_1471 :
    boundedSieve 434 1000 9 15 1471 = true :=
  boundedSieve_of_children class_16_1471 class_16_34239

private theorem class_16_17855 :
    boundedSieve 434 1000 8 16 17855 = true :=
  boundedSieve_of_children class_17_17855 class_17_83391

private theorem class_16_50623 :
    boundedSieve 434 1000 8 16 50623 = true :=
  boundedSieve_of_children class_17_50623 class_17_116159

private theorem class_15_17855 :
    boundedSieve 434 1000 9 15 17855 = true :=
  boundedSieve_of_children class_16_17855 class_16_50623

private theorem class_14_1471 :
    boundedSieve 434 1000 10 14 1471 = true :=
  boundedSieve_of_children class_15_1471 class_15_17855

private theorem class_16_9663 :
    boundedSieve 434 1000 8 16 9663 = true :=
  boundedSieve_of_children class_17_9663 class_17_75199

private theorem class_17_42431 :
    boundedSieve 434 1000 7 17 42431 = true :=
  boundedSieve_of_children class_18_42431 class_18_173503

private theorem class_16_42431 :
    boundedSieve 434 1000 8 16 42431 = true :=
  boundedSieve_of_children class_17_42431 class_17_107967

private theorem class_15_9663 :
    boundedSieve 434 1000 9 15 9663 = true :=
  boundedSieve_of_children class_16_9663 class_16_42431

private theorem class_16_26047 :
    boundedSieve 434 1000 8 16 26047 = true :=
  boundedSieve_of_children class_17_26047 class_17_91583

private theorem class_16_58815 :
    boundedSieve 434 1000 8 16 58815 = true :=
  boundedSieve_of_children class_17_58815 class_17_124351

private theorem class_15_26047 :
    boundedSieve 434 1000 9 15 26047 = true :=
  boundedSieve_of_children class_16_26047 class_16_58815

private theorem class_14_9663 :
    boundedSieve 434 1000 10 14 9663 = true :=
  boundedSieve_of_children class_15_9663 class_15_26047

private theorem class_13_1471 :
    boundedSieve 434 1000 11 13 1471 = true :=
  boundedSieve_of_children class_14_1471 class_14_9663

private theorem class_16_5567 :
    boundedSieve 434 1000 8 16 5567 = true :=
  boundedSieve_of_children class_17_5567 class_17_71103

private theorem class_16_38335 :
    boundedSieve 434 1000 8 16 38335 = true :=
  boundedSieve_of_children class_17_38335 class_17_103871

private theorem class_15_5567 :
    boundedSieve 434 1000 9 15 5567 = true :=
  boundedSieve_of_children class_16_5567 class_16_38335

private theorem class_16_21951 :
    boundedSieve 434 1000 8 16 21951 = true :=
  boundedSieve_of_children class_17_21951 class_17_87487

private theorem class_15_21951 :
    boundedSieve 434 1000 9 15 21951 = true :=
  boundedSieve_of_children class_16_21951 class_16_54719

private theorem class_14_5567 :
    boundedSieve 434 1000 10 14 5567 = true :=
  boundedSieve_of_children class_15_5567 class_15_21951

private theorem class_16_13759 :
    boundedSieve 434 1000 8 16 13759 = true :=
  boundedSieve_of_children class_17_13759 class_17_79295

private theorem class_16_46527 :
    boundedSieve 434 1000 8 16 46527 = true :=
  boundedSieve_of_children class_17_46527 class_17_112063

private theorem class_15_13759 :
    boundedSieve 434 1000 9 15 13759 = true :=
  boundedSieve_of_children class_16_13759 class_16_46527

private theorem class_16_30143 :
    boundedSieve 434 1000 8 16 30143 = true :=
  boundedSieve_of_children class_17_30143 class_17_95679

private theorem class_16_62911 :
    boundedSieve 434 1000 8 16 62911 = true :=
  boundedSieve_of_children class_17_62911 class_17_128447

private theorem class_15_30143 :
    boundedSieve 434 1000 9 15 30143 = true :=
  boundedSieve_of_children class_16_30143 class_16_62911

private theorem class_14_13759 :
    boundedSieve 434 1000 10 14 13759 = true :=
  boundedSieve_of_children class_15_13759 class_15_30143

private theorem class_13_5567 :
    boundedSieve 434 1000 11 13 5567 = true :=
  boundedSieve_of_children class_14_5567 class_14_13759

private theorem class_12_1471 :
    boundedSieve 434 1000 12 12 1471 = true :=
  boundedSieve_of_children class_13_1471 class_13_5567

private theorem class_16_36287 :
    boundedSieve 434 1000 8 16 36287 = true :=
  boundedSieve_of_children class_17_36287 class_17_101823

private theorem class_15_3519 :
    boundedSieve 434 1000 9 15 3519 = true :=
  boundedSieve_of_children class_16_3519 class_16_36287

private theorem class_16_19903 :
    boundedSieve 434 1000 8 16 19903 = true :=
  boundedSieve_of_children class_17_19903 class_17_85439

private theorem class_16_52671 :
    boundedSieve 434 1000 8 16 52671 = true :=
  boundedSieve_of_children class_17_52671 class_17_118207

private theorem class_15_19903 :
    boundedSieve 434 1000 9 15 19903 = true :=
  boundedSieve_of_children class_16_19903 class_16_52671

private theorem class_14_3519 :
    boundedSieve 434 1000 10 14 3519 = true :=
  boundedSieve_of_children class_15_3519 class_15_19903

private theorem class_16_11711 :
    boundedSieve 434 1000 8 16 11711 = true :=
  boundedSieve_of_children class_17_11711 class_17_77247

private theorem class_15_11711 :
    boundedSieve 434 1000 9 15 11711 = true :=
  boundedSieve_of_children class_16_11711 class_16_44479

private theorem class_14_11711 :
    boundedSieve 434 1000 10 14 11711 = true :=
  boundedSieve_of_children class_15_11711 class_15_28095

private theorem class_13_3519 :
    boundedSieve 434 1000 11 13 3519 = true :=
  boundedSieve_of_children class_14_3519 class_14_11711

private theorem class_16_7615 :
    boundedSieve 434 1000 8 16 7615 = true :=
  boundedSieve_of_children class_17_7615 class_17_73151

private theorem class_16_40383 :
    boundedSieve 434 1000 8 16 40383 = true :=
  boundedSieve_of_children class_17_40383 class_17_105919

private theorem class_15_7615 :
    boundedSieve 434 1000 9 15 7615 = true :=
  boundedSieve_of_children class_16_7615 class_16_40383

private theorem class_16_23999 :
    boundedSieve 434 1000 8 16 23999 = true :=
  boundedSieve_of_children class_17_23999 class_17_89535

private theorem class_16_56767 :
    boundedSieve 434 1000 8 16 56767 = true :=
  boundedSieve_of_children class_17_56767 class_17_122303

private theorem class_15_23999 :
    boundedSieve 434 1000 9 15 23999 = true :=
  boundedSieve_of_children class_16_23999 class_16_56767

private theorem class_14_7615 :
    boundedSieve 434 1000 10 14 7615 = true :=
  boundedSieve_of_children class_15_7615 class_15_23999

private theorem class_16_48575 :
    boundedSieve 434 1000 8 16 48575 = true :=
  boundedSieve_of_children class_17_48575 class_17_114111

private theorem class_15_15807 :
    boundedSieve 434 1000 9 15 15807 = true :=
  boundedSieve_of_children class_16_15807 class_16_48575

private theorem class_16_32191 :
    boundedSieve 434 1000 8 16 32191 = true :=
  boundedSieve_of_children class_17_32191 class_17_97727

private theorem class_16_64959 :
    boundedSieve 434 1000 8 16 64959 = true :=
  boundedSieve_of_children class_17_64959 class_17_130495

private theorem class_15_32191 :
    boundedSieve 434 1000 9 15 32191 = true :=
  boundedSieve_of_children class_16_32191 class_16_64959

private theorem class_14_15807 :
    boundedSieve 434 1000 10 14 15807 = true :=
  boundedSieve_of_children class_15_15807 class_15_32191

private theorem class_13_7615 :
    boundedSieve 434 1000 11 13 7615 = true :=
  boundedSieve_of_children class_14_7615 class_14_15807

private theorem class_12_3519 :
    boundedSieve 434 1000 12 12 3519 = true :=
  boundedSieve_of_children class_13_3519 class_13_7615

private theorem class_11_1471 :
    boundedSieve 434 1000 13 11 1471 = true :=
  boundedSieve_of_children class_12_1471 class_12_3519

private theorem class_10_447 :
    boundedSieve 434 1000 14 10 447 = true :=
  boundedSieve_of_children class_11_447 class_11_1471

private theorem singleton_432 : kallFrom (boundedSieve 434 1000 14 10) 432 1 = true :=
  kallFrom_single class_10_432

private theorem singleton_433 : kallFrom (boundedSieve 434 1000 14 10) 433 1 = true :=
  kallFrom_single class_10_433

private theorem range_432_434 : kallFrom (boundedSieve 434 1000 14 10) 432 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_432 singleton_433

private theorem singleton_434 : kallFrom (boundedSieve 434 1000 14 10) 434 1 = true :=
  kallFrom_single class_10_434

private theorem singleton_435 : kallFrom (boundedSieve 434 1000 14 10) 435 1 = true :=
  kallFrom_single class_10_435

private theorem range_434_436 : kallFrom (boundedSieve 434 1000 14 10) 434 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_434 singleton_435

private theorem range_432_436 : kallFrom (boundedSieve 434 1000 14 10) 432 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_432_434 range_434_436

private theorem singleton_436 : kallFrom (boundedSieve 434 1000 14 10) 436 1 = true :=
  kallFrom_single class_10_436

private theorem singleton_437 : kallFrom (boundedSieve 434 1000 14 10) 437 1 = true :=
  kallFrom_single class_10_437

private theorem range_436_438 : kallFrom (boundedSieve 434 1000 14 10) 436 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_436 singleton_437

private theorem singleton_438 : kallFrom (boundedSieve 434 1000 14 10) 438 1 = true :=
  kallFrom_single class_10_438

private theorem singleton_439 : kallFrom (boundedSieve 434 1000 14 10) 439 1 = true :=
  kallFrom_single class_10_439

private theorem range_438_440 : kallFrom (boundedSieve 434 1000 14 10) 438 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_438 singleton_439

private theorem range_436_440 : kallFrom (boundedSieve 434 1000 14 10) 436 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_436_438 range_438_440

private theorem range_432_440 : kallFrom (boundedSieve 434 1000 14 10) 432 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_432_436 range_436_440

private theorem singleton_440 : kallFrom (boundedSieve 434 1000 14 10) 440 1 = true :=
  kallFrom_single class_10_440

private theorem singleton_441 : kallFrom (boundedSieve 434 1000 14 10) 441 1 = true :=
  kallFrom_single class_10_441

private theorem range_440_442 : kallFrom (boundedSieve 434 1000 14 10) 440 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_440 singleton_441

private theorem singleton_442 : kallFrom (boundedSieve 434 1000 14 10) 442 1 = true :=
  kallFrom_single class_10_442

private theorem singleton_443 : kallFrom (boundedSieve 434 1000 14 10) 443 1 = true :=
  kallFrom_single class_10_443

private theorem range_442_444 : kallFrom (boundedSieve 434 1000 14 10) 442 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_442 singleton_443

private theorem range_440_444 : kallFrom (boundedSieve 434 1000 14 10) 440 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_440_442 range_442_444

private theorem singleton_444 : kallFrom (boundedSieve 434 1000 14 10) 444 1 = true :=
  kallFrom_single class_10_444

private theorem singleton_445 : kallFrom (boundedSieve 434 1000 14 10) 445 1 = true :=
  kallFrom_single class_10_445

private theorem range_444_446 : kallFrom (boundedSieve 434 1000 14 10) 444 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_444 singleton_445

private theorem singleton_446 : kallFrom (boundedSieve 434 1000 14 10) 446 1 = true :=
  kallFrom_single class_10_446

private theorem singleton_447 : kallFrom (boundedSieve 434 1000 14 10) 447 1 = true :=
  kallFrom_single class_10_447

private theorem range_446_448 : kallFrom (boundedSieve 434 1000 14 10) 446 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_446 singleton_447

private theorem range_444_448 : kallFrom (boundedSieve 434 1000 14 10) 444 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_444_446 range_446_448

private theorem range_440_448 : kallFrom (boundedSieve 434 1000 14 10) 440 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_440_444 range_444_448

private theorem range_432_448 : kallFrom (boundedSieve 434 1000 14 10) 432 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_432_440 range_440_448

theorem block_432_448 : kallFrom (boundedSieve 434 1000 14 10) 432 16 = true := range_432_448

end Collatz.Certificate
