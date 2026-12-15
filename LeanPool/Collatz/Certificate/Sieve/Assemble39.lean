/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay1434
public import LeanPool.Collatz.Certificate.Sieve.Replay1435
public import LeanPool.Collatz.Certificate.Sieve.Replay1436
public import LeanPool.Collatz.Certificate.Sieve.Replay1437
public import LeanPool.Collatz.Certificate.Sieve.Replay1438
public import LeanPool.Collatz.Certificate.Sieve.Replay1439
public import LeanPool.Collatz.Certificate.Sieve.Replay1440
public import LeanPool.Collatz.Certificate.Sieve.Replay1441
public import LeanPool.Collatz.Certificate.Sieve.Replay1442
public import LeanPool.Collatz.Certificate.Sieve.Replay1443
public import LeanPool.Collatz.Certificate.Sieve.Replay1444
public import LeanPool.Collatz.Certificate.Sieve.Replay1445
public import LeanPool.Collatz.Certificate.Sieve.Replay1446
public import LeanPool.Collatz.Certificate.Sieve.Replay1447
public import LeanPool.Collatz.Certificate.Sieve.Replay1448
public import LeanPool.Collatz.Certificate.Sieve.Replay1449
public import LeanPool.Collatz.Certificate.Sieve.Replay1450
public import LeanPool.Collatz.Certificate.Sieve.Replay1451
public import LeanPool.Collatz.Certificate.Sieve.Replay1452
public import LeanPool.Collatz.Certificate.Sieve.Replay1453
public import LeanPool.Collatz.Certificate.Sieve.Replay1454
public import LeanPool.Collatz.Certificate.Sieve.Replay1455
public import LeanPool.Collatz.Certificate.Sieve.Replay1456
public import LeanPool.Collatz.Certificate.Sieve.Replay1457
public import LeanPool.Collatz.Certificate.Sieve.Replay1458
public import LeanPool.Collatz.Certificate.Sieve.Replay1459
public import LeanPool.Collatz.Certificate.Sieve.Replay1460
public import LeanPool.Collatz.Certificate.Sieve.Replay1461
public import LeanPool.Collatz.Certificate.Sieve.Replay1462
public import LeanPool.Collatz.Certificate.Sieve.Replay1463
public import LeanPool.Collatz.Certificate.Sieve.Replay1464
public import LeanPool.Collatz.Certificate.Sieve.Replay1465
public import LeanPool.Collatz.Certificate.Sieve.Replay1466
public import LeanPool.Collatz.Certificate.Sieve.Replay1467
public import LeanPool.Collatz.Certificate.Sieve.Replay1468
public import LeanPool.Collatz.Certificate.Sieve.Replay1469
public import LeanPool.Collatz.Certificate.Sieve.Replay1470
public import LeanPool.Collatz.Certificate.Sieve.Replay1471
public import LeanPool.Collatz.Certificate.Sieve.Replay1472
public import LeanPool.Collatz.Certificate.Sieve.Replay1473
public import LeanPool.Collatz.Certificate.Sieve.Replay1474
public import LeanPool.Collatz.Certificate.Sieve.Replay1475
public import LeanPool.Collatz.Certificate.Sieve.Replay1476
public import LeanPool.Collatz.Certificate.Sieve.Replay1477
public import LeanPool.Collatz.Certificate.Sieve.Replay1478
public import LeanPool.Collatz.Certificate.Sieve.Replay1479
public import LeanPool.Collatz.Certificate.Sieve.Replay1480
public import LeanPool.Collatz.Certificate.Sieve.Replay1481
public import LeanPool.Collatz.Certificate.Sieve.Replay1482
public import LeanPool.Collatz.Certificate.Sieve.Replay1483
public import LeanPool.Collatz.Certificate.Sieve.Replay1484
public import LeanPool.Collatz.Certificate.Sieve.Replay1485
public import LeanPool.Collatz.Certificate.Sieve.Replay1486
public import LeanPool.Collatz.Certificate.Sieve.Replay1487
public import LeanPool.Collatz.Certificate.Sieve.Replay1488
public import LeanPool.Collatz.Certificate.Sieve.Replay1489
public import LeanPool.Collatz.Certificate.Sieve.Replay1490
public import LeanPool.Collatz.Certificate.Sieve.Replay1491
public import LeanPool.Collatz.Certificate.Sieve.Replay1492
public import LeanPool.Collatz.Certificate.Sieve.Replay1493
public import LeanPool.Collatz.Certificate.Sieve.Replay1494
public import LeanPool.Collatz.Certificate.Sieve.Replay1495
public import LeanPool.Collatz.Certificate.Sieve.Replay1496
public import LeanPool.Collatz.Certificate.Sieve.Replay1497
public import LeanPool.Collatz.Certificate.Sieve.Replay1498
public import LeanPool.Collatz.Certificate.Sieve.Replay1499
public import LeanPool.Collatz.Certificate.Sieve.Replay1500
public import LeanPool.Collatz.Certificate.Sieve.Replay1501
public import LeanPool.Collatz.Certificate.Sieve.Replay1502
public import LeanPool.Collatz.Certificate.Sieve.Replay1503
public import LeanPool.Collatz.Certificate.Sieve.Replay1504
public import LeanPool.Collatz.Certificate.Sieve.Replay1505
public import LeanPool.Collatz.Certificate.Sieve.Replay1506
public import LeanPool.Collatz.Certificate.Sieve.Replay1507
public import LeanPool.Collatz.Certificate.Sieve.Replay1508
public import LeanPool.Collatz.Certificate.Sieve.Replay1509
public import LeanPool.Collatz.Certificate.Sieve.Replay1510
public import LeanPool.Collatz.Certificate.Sieve.Replay1511
public import LeanPool.Collatz.Certificate.Sieve.Replay1512
public import LeanPool.Collatz.Certificate.Sieve.Replay1513
public import LeanPool.Collatz.Certificate.Sieve.Replay1514
public import LeanPool.Collatz.Certificate.Sieve.Replay1515

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_639 :
    boundedSieve 434 1000 8 16 639 = true :=
  boundedSieve_of_children class_17_639 class_17_66175

private theorem class_16_33407 :
    boundedSieve 434 1000 8 16 33407 = true :=
  boundedSieve_of_children class_17_33407 class_17_98943

private theorem class_15_639 :
    boundedSieve 434 1000 9 15 639 = true :=
  boundedSieve_of_children class_16_639 class_16_33407

private theorem class_16_17023 :
    boundedSieve 434 1000 8 16 17023 = true :=
  boundedSieve_of_children class_17_17023 class_17_82559

private theorem class_16_49791 :
    boundedSieve 434 1000 8 16 49791 = true :=
  boundedSieve_of_children class_17_49791 class_17_115327

private theorem class_15_17023 :
    boundedSieve 434 1000 9 15 17023 = true :=
  boundedSieve_of_children class_16_17023 class_16_49791

private theorem class_14_639 :
    boundedSieve 434 1000 10 14 639 = true :=
  boundedSieve_of_children class_15_639 class_15_17023

private theorem class_16_8831 :
    boundedSieve 434 1000 8 16 8831 = true :=
  boundedSieve_of_children class_17_8831 class_17_74367

private theorem class_15_8831 :
    boundedSieve 434 1000 9 15 8831 = true :=
  boundedSieve_of_children class_16_8831 class_16_41599

private theorem class_16_25215 :
    boundedSieve 434 1000 8 16 25215 = true :=
  boundedSieve_of_children class_17_25215 class_17_90751

private theorem class_16_57983 :
    boundedSieve 434 1000 8 16 57983 = true :=
  boundedSieve_of_children class_17_57983 class_17_123519

private theorem class_15_25215 :
    boundedSieve 434 1000 9 15 25215 = true :=
  boundedSieve_of_children class_16_25215 class_16_57983

private theorem class_14_8831 :
    boundedSieve 434 1000 10 14 8831 = true :=
  boundedSieve_of_children class_15_8831 class_15_25215

private theorem class_13_639 :
    boundedSieve 434 1000 11 13 639 = true :=
  boundedSieve_of_children class_14_639 class_14_8831

private theorem class_16_37503 :
    boundedSieve 434 1000 8 16 37503 = true :=
  boundedSieve_of_children class_17_37503 class_17_103039

private theorem class_15_4735 :
    boundedSieve 434 1000 9 15 4735 = true :=
  boundedSieve_of_children class_16_4735 class_16_37503

private theorem class_14_4735 :
    boundedSieve 434 1000 10 14 4735 = true :=
  boundedSieve_of_children class_15_4735 class_15_21119

private theorem class_16_12927 :
    boundedSieve 434 1000 8 16 12927 = true :=
  boundedSieve_of_children class_17_12927 class_17_78463

private theorem class_16_45695 :
    boundedSieve 434 1000 8 16 45695 = true :=
  boundedSieve_of_children class_17_45695 class_17_111231

private theorem class_15_12927 :
    boundedSieve 434 1000 9 15 12927 = true :=
  boundedSieve_of_children class_16_12927 class_16_45695

private theorem class_16_62079 :
    boundedSieve 434 1000 8 16 62079 = true :=
  boundedSieve_of_children class_17_62079 class_17_127615

private theorem class_15_29311 :
    boundedSieve 434 1000 9 15 29311 = true :=
  boundedSieve_of_children class_16_29311 class_16_62079

private theorem class_14_12927 :
    boundedSieve 434 1000 10 14 12927 = true :=
  boundedSieve_of_children class_15_12927 class_15_29311

private theorem class_13_4735 :
    boundedSieve 434 1000 11 13 4735 = true :=
  boundedSieve_of_children class_14_4735 class_14_12927

private theorem class_12_639 :
    boundedSieve 434 1000 12 12 639 = true :=
  boundedSieve_of_children class_13_639 class_13_4735

private theorem class_16_51839 :
    boundedSieve 434 1000 8 16 51839 = true :=
  boundedSieve_of_children class_17_51839 class_17_117375

private theorem class_15_19071 :
    boundedSieve 434 1000 9 15 19071 = true :=
  boundedSieve_of_children class_16_19071 class_16_51839

private theorem class_14_2687 :
    boundedSieve 434 1000 10 14 2687 = true :=
  boundedSieve_of_children class_15_2687 class_15_19071

private theorem class_16_10879 :
    boundedSieve 434 1000 8 16 10879 = true :=
  boundedSieve_of_children class_17_10879 class_17_76415

private theorem class_15_10879 :
    boundedSieve 434 1000 9 15 10879 = true :=
  boundedSieve_of_children class_16_10879 class_16_43647

private theorem class_16_27263 :
    boundedSieve 434 1000 8 16 27263 = true :=
  boundedSieve_of_children class_17_27263 class_17_92799

private theorem class_16_60031 :
    boundedSieve 434 1000 8 16 60031 = true :=
  boundedSieve_of_children class_17_60031 class_17_125567

private theorem class_15_27263 :
    boundedSieve 434 1000 9 15 27263 = true :=
  boundedSieve_of_children class_16_27263 class_16_60031

private theorem class_14_10879 :
    boundedSieve 434 1000 10 14 10879 = true :=
  boundedSieve_of_children class_15_10879 class_15_27263

private theorem class_13_2687 :
    boundedSieve 434 1000 11 13 2687 = true :=
  boundedSieve_of_children class_14_2687 class_14_10879

private theorem class_16_14975 :
    boundedSieve 434 1000 8 16 14975 = true :=
  boundedSieve_of_children class_17_14975 class_17_80511

private theorem class_15_14975 :
    boundedSieve 434 1000 9 15 14975 = true :=
  boundedSieve_of_children class_16_14975 class_16_47743

private theorem class_14_14975 :
    boundedSieve 434 1000 10 14 14975 = true :=
  boundedSieve_of_children class_15_14975 class_15_31359

private theorem class_13_6783 :
    boundedSieve 434 1000 11 13 6783 = true :=
  boundedSieve_of_children class_14_6783 class_14_14975

private theorem class_12_2687 :
    boundedSieve 434 1000 12 12 2687 = true :=
  boundedSieve_of_children class_13_2687 class_13_6783

private theorem class_11_639 :
    boundedSieve 434 1000 13 11 639 = true :=
  boundedSieve_of_children class_12_639 class_12_2687

private theorem class_16_34431 :
    boundedSieve 434 1000 8 16 34431 = true :=
  boundedSieve_of_children class_17_34431 class_17_99967

private theorem class_15_1663 :
    boundedSieve 434 1000 9 15 1663 = true :=
  boundedSieve_of_children class_16_1663 class_16_34431

private theorem class_16_18047 :
    boundedSieve 434 1000 8 16 18047 = true :=
  boundedSieve_of_children class_17_18047 class_17_83583

private theorem class_16_50815 :
    boundedSieve 434 1000 8 16 50815 = true :=
  boundedSieve_of_children class_17_50815 class_17_116351

private theorem class_15_18047 :
    boundedSieve 434 1000 9 15 18047 = true :=
  boundedSieve_of_children class_16_18047 class_16_50815

private theorem class_14_1663 :
    boundedSieve 434 1000 10 14 1663 = true :=
  boundedSieve_of_children class_15_1663 class_15_18047

private theorem class_16_9855 :
    boundedSieve 434 1000 8 16 9855 = true :=
  boundedSieve_of_children class_17_9855 class_17_75391

private theorem class_16_42623 :
    boundedSieve 434 1000 8 16 42623 = true :=
  boundedSieve_of_children class_17_42623 class_17_108159

private theorem class_15_9855 :
    boundedSieve 434 1000 9 15 9855 = true :=
  boundedSieve_of_children class_16_9855 class_16_42623

private theorem class_16_26239 :
    boundedSieve 434 1000 8 16 26239 = true :=
  boundedSieve_of_children class_17_26239 class_17_91775

private theorem class_16_59007 :
    boundedSieve 434 1000 8 16 59007 = true :=
  boundedSieve_of_children class_17_59007 class_17_124543

private theorem class_15_26239 :
    boundedSieve 434 1000 9 15 26239 = true :=
  boundedSieve_of_children class_16_26239 class_16_59007

private theorem class_14_9855 :
    boundedSieve 434 1000 10 14 9855 = true :=
  boundedSieve_of_children class_15_9855 class_15_26239

private theorem class_13_1663 :
    boundedSieve 434 1000 11 13 1663 = true :=
  boundedSieve_of_children class_14_1663 class_14_9855

private theorem class_16_5759 :
    boundedSieve 434 1000 8 16 5759 = true :=
  boundedSieve_of_children class_17_5759 class_17_71295

private theorem class_16_38527 :
    boundedSieve 434 1000 8 16 38527 = true :=
  boundedSieve_of_children class_17_38527 class_17_104063

private theorem class_15_5759 :
    boundedSieve 434 1000 9 15 5759 = true :=
  boundedSieve_of_children class_16_5759 class_16_38527

private theorem class_16_22143 :
    boundedSieve 434 1000 8 16 22143 = true :=
  boundedSieve_of_children class_17_22143 class_17_87679

private theorem class_15_22143 :
    boundedSieve 434 1000 9 15 22143 = true :=
  boundedSieve_of_children class_16_22143 class_16_54911

private theorem class_14_5759 :
    boundedSieve 434 1000 10 14 5759 = true :=
  boundedSieve_of_children class_15_5759 class_15_22143

private theorem class_16_63103 :
    boundedSieve 434 1000 8 16 63103 = true :=
  boundedSieve_of_children class_17_63103 class_17_128639

private theorem class_15_30335 :
    boundedSieve 434 1000 9 15 30335 = true :=
  boundedSieve_of_children class_16_30335 class_16_63103

private theorem class_14_13951 :
    boundedSieve 434 1000 10 14 13951 = true :=
  boundedSieve_of_children class_15_13951 class_15_30335

private theorem class_13_5759 :
    boundedSieve 434 1000 11 13 5759 = true :=
  boundedSieve_of_children class_14_5759 class_14_13951

private theorem class_12_1663 :
    boundedSieve 434 1000 12 12 1663 = true :=
  boundedSieve_of_children class_13_1663 class_13_5759

private theorem class_16_3711 :
    boundedSieve 434 1000 8 16 3711 = true :=
  boundedSieve_of_children class_17_3711 class_17_69247

private theorem class_16_36479 :
    boundedSieve 434 1000 8 16 36479 = true :=
  boundedSieve_of_children class_17_36479 class_17_102015

private theorem class_15_3711 :
    boundedSieve 434 1000 9 15 3711 = true :=
  boundedSieve_of_children class_16_3711 class_16_36479

private theorem class_16_20095 :
    boundedSieve 434 1000 8 16 20095 = true :=
  boundedSieve_of_children class_17_20095 class_17_85631

private theorem class_16_52863 :
    boundedSieve 434 1000 8 16 52863 = true :=
  boundedSieve_of_children class_17_52863 class_17_118399

private theorem class_15_20095 :
    boundedSieve 434 1000 9 15 20095 = true :=
  boundedSieve_of_children class_16_20095 class_16_52863

private theorem class_14_3711 :
    boundedSieve 434 1000 10 14 3711 = true :=
  boundedSieve_of_children class_15_3711 class_15_20095

private theorem class_16_11903 :
    boundedSieve 434 1000 8 16 11903 = true :=
  boundedSieve_of_children class_17_11903 class_17_77439

private theorem class_16_44671 :
    boundedSieve 434 1000 8 16 44671 = true :=
  boundedSieve_of_children class_17_44671 class_17_110207

private theorem class_15_11903 :
    boundedSieve 434 1000 9 15 11903 = true :=
  boundedSieve_of_children class_16_11903 class_16_44671

private theorem class_17_28287 :
    boundedSieve 434 1000 7 17 28287 = true :=
  boundedSieve_of_children class_18_28287 class_18_159359

private theorem class_16_28287 :
    boundedSieve 434 1000 8 16 28287 = true :=
  boundedSieve_of_children class_17_28287 class_17_93823

private theorem class_16_61055 :
    boundedSieve 434 1000 8 16 61055 = true :=
  boundedSieve_of_children class_17_61055 class_17_126591

private theorem class_15_28287 :
    boundedSieve 434 1000 9 15 28287 = true :=
  boundedSieve_of_children class_16_28287 class_16_61055

private theorem class_14_11903 :
    boundedSieve 434 1000 10 14 11903 = true :=
  boundedSieve_of_children class_15_11903 class_15_28287

private theorem class_13_3711 :
    boundedSieve 434 1000 11 13 3711 = true :=
  boundedSieve_of_children class_14_3711 class_14_11903

private theorem class_16_7807 :
    boundedSieve 434 1000 8 16 7807 = true :=
  boundedSieve_of_children class_17_7807 class_17_73343

private theorem class_15_7807 :
    boundedSieve 434 1000 9 15 7807 = true :=
  boundedSieve_of_children class_16_7807 class_16_40575

private theorem class_16_24191 :
    boundedSieve 434 1000 8 16 24191 = true :=
  boundedSieve_of_children class_17_24191 class_17_89727

private theorem class_16_56959 :
    boundedSieve 434 1000 8 16 56959 = true :=
  boundedSieve_of_children class_17_56959 class_17_122495

private theorem class_15_24191 :
    boundedSieve 434 1000 9 15 24191 = true :=
  boundedSieve_of_children class_16_24191 class_16_56959

private theorem class_14_7807 :
    boundedSieve 434 1000 10 14 7807 = true :=
  boundedSieve_of_children class_15_7807 class_15_24191

private theorem class_16_15999 :
    boundedSieve 434 1000 8 16 15999 = true :=
  boundedSieve_of_children class_17_15999 class_17_81535

private theorem class_16_48767 :
    boundedSieve 434 1000 8 16 48767 = true :=
  boundedSieve_of_children class_17_48767 class_17_114303

private theorem class_15_15999 :
    boundedSieve 434 1000 9 15 15999 = true :=
  boundedSieve_of_children class_16_15999 class_16_48767

private theorem class_16_32383 :
    boundedSieve 434 1000 8 16 32383 = true :=
  boundedSieve_of_children class_17_32383 class_17_97919

private theorem class_16_65151 :
    boundedSieve 434 1000 8 16 65151 = true :=
  boundedSieve_of_children class_17_65151 class_17_130687

private theorem class_15_32383 :
    boundedSieve 434 1000 9 15 32383 = true :=
  boundedSieve_of_children class_16_32383 class_16_65151

private theorem class_14_15999 :
    boundedSieve 434 1000 10 14 15999 = true :=
  boundedSieve_of_children class_15_15999 class_15_32383

private theorem class_13_7807 :
    boundedSieve 434 1000 11 13 7807 = true :=
  boundedSieve_of_children class_14_7807 class_14_15999

private theorem class_12_3711 :
    boundedSieve 434 1000 12 12 3711 = true :=
  boundedSieve_of_children class_13_3711 class_13_7807

private theorem class_11_1663 :
    boundedSieve 434 1000 13 11 1663 = true :=
  boundedSieve_of_children class_12_1663 class_12_3711

private theorem class_10_639 :
    boundedSieve 434 1000 14 10 639 = true :=
  boundedSieve_of_children class_11_639 class_11_1663

private theorem singleton_624 : kallFrom (boundedSieve 434 1000 14 10) 624 1 = true :=
  kallFrom_single class_10_624

private theorem singleton_625 : kallFrom (boundedSieve 434 1000 14 10) 625 1 = true :=
  kallFrom_single class_10_625

private theorem range_624_626 : kallFrom (boundedSieve 434 1000 14 10) 624 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_624 singleton_625

private theorem singleton_626 : kallFrom (boundedSieve 434 1000 14 10) 626 1 = true :=
  kallFrom_single class_10_626

private theorem singleton_627 : kallFrom (boundedSieve 434 1000 14 10) 627 1 = true :=
  kallFrom_single class_10_627

private theorem range_626_628 : kallFrom (boundedSieve 434 1000 14 10) 626 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_626 singleton_627

private theorem range_624_628 : kallFrom (boundedSieve 434 1000 14 10) 624 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_624_626 range_626_628

private theorem singleton_628 : kallFrom (boundedSieve 434 1000 14 10) 628 1 = true :=
  kallFrom_single class_10_628

private theorem singleton_629 : kallFrom (boundedSieve 434 1000 14 10) 629 1 = true :=
  kallFrom_single class_10_629

private theorem range_628_630 : kallFrom (boundedSieve 434 1000 14 10) 628 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_628 singleton_629

private theorem singleton_630 : kallFrom (boundedSieve 434 1000 14 10) 630 1 = true :=
  kallFrom_single class_10_630

private theorem singleton_631 : kallFrom (boundedSieve 434 1000 14 10) 631 1 = true :=
  kallFrom_single class_10_631

private theorem range_630_632 : kallFrom (boundedSieve 434 1000 14 10) 630 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_630 singleton_631

private theorem range_628_632 : kallFrom (boundedSieve 434 1000 14 10) 628 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_628_630 range_630_632

private theorem range_624_632 : kallFrom (boundedSieve 434 1000 14 10) 624 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_624_628 range_628_632

private theorem singleton_632 : kallFrom (boundedSieve 434 1000 14 10) 632 1 = true :=
  kallFrom_single class_10_632

private theorem singleton_633 : kallFrom (boundedSieve 434 1000 14 10) 633 1 = true :=
  kallFrom_single class_10_633

private theorem range_632_634 : kallFrom (boundedSieve 434 1000 14 10) 632 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_632 singleton_633

private theorem singleton_634 : kallFrom (boundedSieve 434 1000 14 10) 634 1 = true :=
  kallFrom_single class_10_634

private theorem singleton_635 : kallFrom (boundedSieve 434 1000 14 10) 635 1 = true :=
  kallFrom_single class_10_635

private theorem range_634_636 : kallFrom (boundedSieve 434 1000 14 10) 634 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_634 singleton_635

private theorem range_632_636 : kallFrom (boundedSieve 434 1000 14 10) 632 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_632_634 range_634_636

private theorem singleton_636 : kallFrom (boundedSieve 434 1000 14 10) 636 1 = true :=
  kallFrom_single class_10_636

private theorem singleton_637 : kallFrom (boundedSieve 434 1000 14 10) 637 1 = true :=
  kallFrom_single class_10_637

private theorem range_636_638 : kallFrom (boundedSieve 434 1000 14 10) 636 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_636 singleton_637

private theorem singleton_638 : kallFrom (boundedSieve 434 1000 14 10) 638 1 = true :=
  kallFrom_single class_10_638

private theorem singleton_639 : kallFrom (boundedSieve 434 1000 14 10) 639 1 = true :=
  kallFrom_single class_10_639

private theorem range_638_640 : kallFrom (boundedSieve 434 1000 14 10) 638 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_638 singleton_639

private theorem range_636_640 : kallFrom (boundedSieve 434 1000 14 10) 636 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_636_638 range_638_640

private theorem range_632_640 : kallFrom (boundedSieve 434 1000 14 10) 632 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_632_636 range_636_640

private theorem range_624_640 : kallFrom (boundedSieve 434 1000 14 10) 624 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_624_632 range_632_640

theorem block_624_640 : kallFrom (boundedSieve 434 1000 14 10) 624 16 = true := range_624_640

end Collatz.Certificate
