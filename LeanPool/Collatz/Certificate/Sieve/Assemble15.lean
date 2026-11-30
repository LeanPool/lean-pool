/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0631
public import LeanPool.Collatz.Certificate.Sieve.Replay0632
public import LeanPool.Collatz.Certificate.Sieve.Replay0633
public import LeanPool.Collatz.Certificate.Sieve.Replay0634
public import LeanPool.Collatz.Certificate.Sieve.Replay0635
public import LeanPool.Collatz.Certificate.Sieve.Replay0636
public import LeanPool.Collatz.Certificate.Sieve.Replay0637
public import LeanPool.Collatz.Certificate.Sieve.Replay0638
public import LeanPool.Collatz.Certificate.Sieve.Replay0639
public import LeanPool.Collatz.Certificate.Sieve.Replay0640
public import LeanPool.Collatz.Certificate.Sieve.Replay0641
public import LeanPool.Collatz.Certificate.Sieve.Replay0642
public import LeanPool.Collatz.Certificate.Sieve.Replay0643
public import LeanPool.Collatz.Certificate.Sieve.Replay0644
public import LeanPool.Collatz.Certificate.Sieve.Replay0645
public import LeanPool.Collatz.Certificate.Sieve.Replay0646
public import LeanPool.Collatz.Certificate.Sieve.Replay0647
public import LeanPool.Collatz.Certificate.Sieve.Replay0648
public import LeanPool.Collatz.Certificate.Sieve.Replay0649
public import LeanPool.Collatz.Certificate.Sieve.Replay0650
public import LeanPool.Collatz.Certificate.Sieve.Replay0651
public import LeanPool.Collatz.Certificate.Sieve.Replay0652
public import LeanPool.Collatz.Certificate.Sieve.Replay0653
public import LeanPool.Collatz.Certificate.Sieve.Replay0654
public import LeanPool.Collatz.Certificate.Sieve.Replay0655
public import LeanPool.Collatz.Certificate.Sieve.Replay0656
public import LeanPool.Collatz.Certificate.Sieve.Replay0657
public import LeanPool.Collatz.Certificate.Sieve.Replay0658
public import LeanPool.Collatz.Certificate.Sieve.Replay0659
public import LeanPool.Collatz.Certificate.Sieve.Replay0660
public import LeanPool.Collatz.Certificate.Sieve.Replay0661
public import LeanPool.Collatz.Certificate.Sieve.Replay0662
public import LeanPool.Collatz.Certificate.Sieve.Replay0663
public import LeanPool.Collatz.Certificate.Sieve.Replay0664
public import LeanPool.Collatz.Certificate.Sieve.Replay0665
public import LeanPool.Collatz.Certificate.Sieve.Replay0666
public import LeanPool.Collatz.Certificate.Sieve.Replay0667
public import LeanPool.Collatz.Certificate.Sieve.Replay0668
public import LeanPool.Collatz.Certificate.Sieve.Replay0669
public import LeanPool.Collatz.Certificate.Sieve.Replay0670
public import LeanPool.Collatz.Certificate.Sieve.Replay0671
public import LeanPool.Collatz.Certificate.Sieve.Replay0672
public import LeanPool.Collatz.Certificate.Sieve.Replay0673
public import LeanPool.Collatz.Certificate.Sieve.Replay0674
public import LeanPool.Collatz.Certificate.Sieve.Replay0675
public import LeanPool.Collatz.Certificate.Sieve.Replay0676
public import LeanPool.Collatz.Certificate.Sieve.Replay0677
public import LeanPool.Collatz.Certificate.Sieve.Replay0678
public import LeanPool.Collatz.Certificate.Sieve.Replay0679
public import LeanPool.Collatz.Certificate.Sieve.Replay0680
public import LeanPool.Collatz.Certificate.Sieve.Replay0681
public import LeanPool.Collatz.Certificate.Sieve.Replay0682
public import LeanPool.Collatz.Certificate.Sieve.Replay0683
public import LeanPool.Collatz.Certificate.Sieve.Replay0684
public import LeanPool.Collatz.Certificate.Sieve.Replay0685
public import LeanPool.Collatz.Certificate.Sieve.Replay0686
public import LeanPool.Collatz.Certificate.Sieve.Replay0687
public import LeanPool.Collatz.Certificate.Sieve.Replay0688
public import LeanPool.Collatz.Certificate.Sieve.Replay0689
public import LeanPool.Collatz.Certificate.Sieve.Replay0690
public import LeanPool.Collatz.Certificate.Sieve.Replay0691
public import LeanPool.Collatz.Certificate.Sieve.Replay0692
public import LeanPool.Collatz.Certificate.Sieve.Replay0693
public import LeanPool.Collatz.Certificate.Sieve.Replay0694
public import LeanPool.Collatz.Certificate.Sieve.Replay0695
public import LeanPool.Collatz.Certificate.Sieve.Replay0696
public import LeanPool.Collatz.Certificate.Sieve.Replay0697
public import LeanPool.Collatz.Certificate.Sieve.Replay0698
public import LeanPool.Collatz.Certificate.Sieve.Replay0699
public import LeanPool.Collatz.Certificate.Sieve.Replay0700
public import LeanPool.Collatz.Certificate.Sieve.Replay0701
public import LeanPool.Collatz.Certificate.Sieve.Replay0702
public import LeanPool.Collatz.Certificate.Sieve.Replay0703
public import LeanPool.Collatz.Certificate.Sieve.Replay0704
public import LeanPool.Collatz.Certificate.Sieve.Replay0705
public import LeanPool.Collatz.Certificate.Sieve.Replay0706
public import LeanPool.Collatz.Certificate.Sieve.Replay0707
public import LeanPool.Collatz.Certificate.Sieve.Replay0708
public import LeanPool.Collatz.Certificate.Sieve.Replay0709
public import LeanPool.Collatz.Certificate.Sieve.Replay0710
public import LeanPool.Collatz.Certificate.Sieve.Replay0711
public import LeanPool.Collatz.Certificate.Sieve.Replay0712
public import LeanPool.Collatz.Certificate.Sieve.Replay0713
public import LeanPool.Collatz.Certificate.Sieve.Replay0714
public import LeanPool.Collatz.Certificate.Sieve.Replay0715
public import LeanPool.Collatz.Certificate.Sieve.Replay0716
public import LeanPool.Collatz.Certificate.Sieve.Replay0717
public import LeanPool.Collatz.Certificate.Sieve.Replay0718
public import LeanPool.Collatz.Certificate.Sieve.Replay0719
public import LeanPool.Collatz.Certificate.Sieve.Replay0720
public import LeanPool.Collatz.Certificate.Sieve.Replay0721
public import LeanPool.Collatz.Certificate.Sieve.Replay0722

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_251 :
    boundedSieve 434 1000 8 16 251 = true :=
  boundedSieve_of_children class_17_251 class_17_65787

private theorem class_15_251 :
    boundedSieve 434 1000 9 15 251 = true :=
  boundedSieve_of_children class_16_251 class_16_33019

private theorem class_14_251 :
    boundedSieve 434 1000 10 14 251 = true :=
  boundedSieve_of_children class_15_251 class_15_16635

private theorem class_16_8443 :
    boundedSieve 434 1000 8 16 8443 = true :=
  boundedSieve_of_children class_17_8443 class_17_73979

private theorem class_16_41211 :
    boundedSieve 434 1000 8 16 41211 = true :=
  boundedSieve_of_children class_17_41211 class_17_106747

private theorem class_15_8443 :
    boundedSieve 434 1000 9 15 8443 = true :=
  boundedSieve_of_children class_16_8443 class_16_41211

private theorem class_16_24827 :
    boundedSieve 434 1000 8 16 24827 = true :=
  boundedSieve_of_children class_17_24827 class_17_90363

private theorem class_15_24827 :
    boundedSieve 434 1000 9 15 24827 = true :=
  boundedSieve_of_children class_16_24827 class_16_57595

private theorem class_14_8443 :
    boundedSieve 434 1000 10 14 8443 = true :=
  boundedSieve_of_children class_15_8443 class_15_24827

private theorem class_13_251 :
    boundedSieve 434 1000 11 13 251 = true :=
  boundedSieve_of_children class_14_251 class_14_8443

private theorem class_16_37115 :
    boundedSieve 434 1000 8 16 37115 = true :=
  boundedSieve_of_children class_17_37115 class_17_102651

private theorem class_15_4347 :
    boundedSieve 434 1000 9 15 4347 = true :=
  boundedSieve_of_children class_16_4347 class_16_37115

private theorem class_16_20731 :
    boundedSieve 434 1000 8 16 20731 = true :=
  boundedSieve_of_children class_17_20731 class_17_86267

private theorem class_16_53499 :
    boundedSieve 434 1000 8 16 53499 = true :=
  boundedSieve_of_children class_17_53499 class_17_119035

private theorem class_15_20731 :
    boundedSieve 434 1000 9 15 20731 = true :=
  boundedSieve_of_children class_16_20731 class_16_53499

private theorem class_14_4347 :
    boundedSieve 434 1000 10 14 4347 = true :=
  boundedSieve_of_children class_15_4347 class_15_20731

private theorem class_16_12539 :
    boundedSieve 434 1000 8 16 12539 = true :=
  boundedSieve_of_children class_17_12539 class_17_78075

private theorem class_16_45307 :
    boundedSieve 434 1000 8 16 45307 = true :=
  boundedSieve_of_children class_17_45307 class_17_110843

private theorem class_15_12539 :
    boundedSieve 434 1000 9 15 12539 = true :=
  boundedSieve_of_children class_16_12539 class_16_45307

private theorem class_16_28923 :
    boundedSieve 434 1000 8 16 28923 = true :=
  boundedSieve_of_children class_17_28923 class_17_94459

private theorem class_16_61691 :
    boundedSieve 434 1000 8 16 61691 = true :=
  boundedSieve_of_children class_17_61691 class_17_127227

private theorem class_15_28923 :
    boundedSieve 434 1000 9 15 28923 = true :=
  boundedSieve_of_children class_16_28923 class_16_61691

private theorem class_14_12539 :
    boundedSieve 434 1000 10 14 12539 = true :=
  boundedSieve_of_children class_15_12539 class_15_28923

private theorem class_13_4347 :
    boundedSieve 434 1000 11 13 4347 = true :=
  boundedSieve_of_children class_14_4347 class_14_12539

private theorem class_12_251 :
    boundedSieve 434 1000 12 12 251 = true :=
  boundedSieve_of_children class_13_251 class_13_4347

private theorem class_16_43259 :
    boundedSieve 434 1000 8 16 43259 = true :=
  boundedSieve_of_children class_17_43259 class_17_108795

private theorem class_15_10491 :
    boundedSieve 434 1000 9 15 10491 = true :=
  boundedSieve_of_children class_16_10491 class_16_43259

private theorem class_14_10491 :
    boundedSieve 434 1000 10 14 10491 = true :=
  boundedSieve_of_children class_15_10491 class_15_26875

private theorem class_13_2299 :
    boundedSieve 434 1000 11 13 2299 = true :=
  boundedSieve_of_children class_14_2299 class_14_10491

private theorem class_16_39163 :
    boundedSieve 434 1000 8 16 39163 = true :=
  boundedSieve_of_children class_17_39163 class_17_104699

private theorem class_15_6395 :
    boundedSieve 434 1000 9 15 6395 = true :=
  boundedSieve_of_children class_16_6395 class_16_39163

private theorem class_16_22779 :
    boundedSieve 434 1000 8 16 22779 = true :=
  boundedSieve_of_children class_17_22779 class_17_88315

private theorem class_16_55547 :
    boundedSieve 434 1000 8 16 55547 = true :=
  boundedSieve_of_children class_17_55547 class_17_121083

private theorem class_15_22779 :
    boundedSieve 434 1000 9 15 22779 = true :=
  boundedSieve_of_children class_16_22779 class_16_55547

private theorem class_14_6395 :
    boundedSieve 434 1000 10 14 6395 = true :=
  boundedSieve_of_children class_15_6395 class_15_22779

private theorem class_16_14587 :
    boundedSieve 434 1000 8 16 14587 = true :=
  boundedSieve_of_children class_17_14587 class_17_80123

private theorem class_15_14587 :
    boundedSieve 434 1000 9 15 14587 = true :=
  boundedSieve_of_children class_16_14587 class_16_47355

private theorem class_14_14587 :
    boundedSieve 434 1000 10 14 14587 = true :=
  boundedSieve_of_children class_15_14587 class_15_30971

private theorem class_13_6395 :
    boundedSieve 434 1000 11 13 6395 = true :=
  boundedSieve_of_children class_14_6395 class_14_14587

private theorem class_12_2299 :
    boundedSieve 434 1000 12 12 2299 = true :=
  boundedSieve_of_children class_13_2299 class_13_6395

private theorem class_11_251 :
    boundedSieve 434 1000 13 11 251 = true :=
  boundedSieve_of_children class_12_251 class_12_2299

private theorem class_16_9467 :
    boundedSieve 434 1000 8 16 9467 = true :=
  boundedSieve_of_children class_17_9467 class_17_75003

private theorem class_15_9467 :
    boundedSieve 434 1000 9 15 9467 = true :=
  boundedSieve_of_children class_16_9467 class_16_42235

private theorem class_14_9467 :
    boundedSieve 434 1000 10 14 9467 = true :=
  boundedSieve_of_children class_15_9467 class_15_25851

private theorem class_13_1275 :
    boundedSieve 434 1000 11 13 1275 = true :=
  boundedSieve_of_children class_14_1275 class_14_9467

private theorem class_12_1275 :
    boundedSieve 434 1000 12 12 1275 = true :=
  boundedSieve_of_children class_13_1275 class_13_5371

private theorem class_16_3323 :
    boundedSieve 434 1000 8 16 3323 = true :=
  boundedSieve_of_children class_17_3323 class_17_68859

private theorem class_15_3323 :
    boundedSieve 434 1000 9 15 3323 = true :=
  boundedSieve_of_children class_16_3323 class_16_36091

private theorem class_14_3323 :
    boundedSieve 434 1000 10 14 3323 = true :=
  boundedSieve_of_children class_15_3323 class_15_19707

private theorem class_16_11515 :
    boundedSieve 434 1000 8 16 11515 = true :=
  boundedSieve_of_children class_17_11515 class_17_77051

private theorem class_16_44283 :
    boundedSieve 434 1000 8 16 44283 = true :=
  boundedSieve_of_children class_17_44283 class_17_109819

private theorem class_15_11515 :
    boundedSieve 434 1000 9 15 11515 = true :=
  boundedSieve_of_children class_16_11515 class_16_44283

private theorem class_16_27899 :
    boundedSieve 434 1000 8 16 27899 = true :=
  boundedSieve_of_children class_17_27899 class_17_93435

private theorem class_15_27899 :
    boundedSieve 434 1000 9 15 27899 = true :=
  boundedSieve_of_children class_16_27899 class_16_60667

private theorem class_14_11515 :
    boundedSieve 434 1000 10 14 11515 = true :=
  boundedSieve_of_children class_15_11515 class_15_27899

private theorem class_13_3323 :
    boundedSieve 434 1000 11 13 3323 = true :=
  boundedSieve_of_children class_14_3323 class_14_11515

private theorem class_16_31995 :
    boundedSieve 434 1000 8 16 31995 = true :=
  boundedSieve_of_children class_17_31995 class_17_97531

private theorem class_15_31995 :
    boundedSieve 434 1000 9 15 31995 = true :=
  boundedSieve_of_children class_16_31995 class_16_64763

private theorem class_14_15611 :
    boundedSieve 434 1000 10 14 15611 = true :=
  boundedSieve_of_children class_15_15611 class_15_31995

private theorem class_13_7419 :
    boundedSieve 434 1000 11 13 7419 = true :=
  boundedSieve_of_children class_14_7419 class_14_15611

private theorem class_12_3323 :
    boundedSieve 434 1000 12 12 3323 = true :=
  boundedSieve_of_children class_13_3323 class_13_7419

private theorem class_11_1275 :
    boundedSieve 434 1000 13 11 1275 = true :=
  boundedSieve_of_children class_12_1275 class_12_3323

private theorem class_10_251 :
    boundedSieve 434 1000 14 10 251 = true :=
  boundedSieve_of_children class_11_251 class_11_1275

private theorem class_16_20735 :
    boundedSieve 434 1000 8 16 20735 = true :=
  boundedSieve_of_children class_17_20735 class_17_86271

private theorem class_15_20735 :
    boundedSieve 434 1000 9 15 20735 = true :=
  boundedSieve_of_children class_16_20735 class_16_53503

private theorem class_14_4351 :
    boundedSieve 434 1000 10 14 4351 = true :=
  boundedSieve_of_children class_15_4351 class_15_20735

private theorem class_13_4351 :
    boundedSieve 434 1000 11 13 4351 = true :=
  boundedSieve_of_children class_14_4351 class_14_12543

private theorem class_12_255 :
    boundedSieve 434 1000 12 12 255 = true :=
  boundedSieve_of_children class_13_255 class_13_4351

private theorem class_16_43263 :
    boundedSieve 434 1000 8 16 43263 = true :=
  boundedSieve_of_children class_17_43263 class_17_108799

private theorem class_15_10495 :
    boundedSieve 434 1000 9 15 10495 = true :=
  boundedSieve_of_children class_16_10495 class_16_43263

private theorem class_14_10495 :
    boundedSieve 434 1000 10 14 10495 = true :=
  boundedSieve_of_children class_15_10495 class_15_26879

private theorem class_13_2303 :
    boundedSieve 434 1000 11 13 2303 = true :=
  boundedSieve_of_children class_14_2303 class_14_10495

private theorem class_16_39167 :
    boundedSieve 434 1000 8 16 39167 = true :=
  boundedSieve_of_children class_17_39167 class_17_104703

private theorem class_15_6399 :
    boundedSieve 434 1000 9 15 6399 = true :=
  boundedSieve_of_children class_16_6399 class_16_39167

private theorem class_16_22783 :
    boundedSieve 434 1000 8 16 22783 = true :=
  boundedSieve_of_children class_17_22783 class_17_88319

private theorem class_16_55551 :
    boundedSieve 434 1000 8 16 55551 = true :=
  boundedSieve_of_children class_17_55551 class_17_121087

private theorem class_15_22783 :
    boundedSieve 434 1000 9 15 22783 = true :=
  boundedSieve_of_children class_16_22783 class_16_55551

private theorem class_14_6399 :
    boundedSieve 434 1000 10 14 6399 = true :=
  boundedSieve_of_children class_15_6399 class_15_22783

private theorem class_16_14591 :
    boundedSieve 434 1000 8 16 14591 = true :=
  boundedSieve_of_children class_17_14591 class_17_80127

private theorem class_15_14591 :
    boundedSieve 434 1000 9 15 14591 = true :=
  boundedSieve_of_children class_16_14591 class_16_47359

private theorem class_14_14591 :
    boundedSieve 434 1000 10 14 14591 = true :=
  boundedSieve_of_children class_15_14591 class_15_30975

private theorem class_13_6399 :
    boundedSieve 434 1000 11 13 6399 = true :=
  boundedSieve_of_children class_14_6399 class_14_14591

private theorem class_12_2303 :
    boundedSieve 434 1000 12 12 2303 = true :=
  boundedSieve_of_children class_13_2303 class_13_6399

private theorem class_11_255 :
    boundedSieve 434 1000 13 11 255 = true :=
  boundedSieve_of_children class_12_255 class_12_2303

private theorem class_16_1279 :
    boundedSieve 434 1000 8 16 1279 = true :=
  boundedSieve_of_children class_17_1279 class_17_66815

private theorem class_16_34047 :
    boundedSieve 434 1000 8 16 34047 = true :=
  boundedSieve_of_children class_17_34047 class_17_99583

private theorem class_15_1279 :
    boundedSieve 434 1000 9 15 1279 = true :=
  boundedSieve_of_children class_16_1279 class_16_34047

private theorem class_16_50431 :
    boundedSieve 434 1000 8 16 50431 = true :=
  boundedSieve_of_children class_17_50431 class_17_115967

private theorem class_15_17663 :
    boundedSieve 434 1000 9 15 17663 = true :=
  boundedSieve_of_children class_16_17663 class_16_50431

private theorem class_14_1279 :
    boundedSieve 434 1000 10 14 1279 = true :=
  boundedSieve_of_children class_15_1279 class_15_17663

private theorem class_16_25855 :
    boundedSieve 434 1000 8 16 25855 = true :=
  boundedSieve_of_children class_17_25855 class_17_91391

private theorem class_15_25855 :
    boundedSieve 434 1000 9 15 25855 = true :=
  boundedSieve_of_children class_16_25855 class_16_58623

private theorem class_14_9471 :
    boundedSieve 434 1000 10 14 9471 = true :=
  boundedSieve_of_children class_15_9471 class_15_25855

private theorem class_13_1279 :
    boundedSieve 434 1000 11 13 1279 = true :=
  boundedSieve_of_children class_14_1279 class_14_9471

private theorem class_16_54527 :
    boundedSieve 434 1000 8 16 54527 = true :=
  boundedSieve_of_children class_17_54527 class_17_120063

private theorem class_15_21759 :
    boundedSieve 434 1000 9 15 21759 = true :=
  boundedSieve_of_children class_16_21759 class_16_54527

private theorem class_14_5375 :
    boundedSieve 434 1000 10 14 5375 = true :=
  boundedSieve_of_children class_15_5375 class_15_21759

private theorem class_13_5375 :
    boundedSieve 434 1000 11 13 5375 = true :=
  boundedSieve_of_children class_14_5375 class_14_13567

private theorem class_12_1279 :
    boundedSieve 434 1000 12 12 1279 = true :=
  boundedSieve_of_children class_13_1279 class_13_5375

private theorem class_16_36095 :
    boundedSieve 434 1000 8 16 36095 = true :=
  boundedSieve_of_children class_17_36095 class_17_101631

private theorem class_15_3327 :
    boundedSieve 434 1000 9 15 3327 = true :=
  boundedSieve_of_children class_16_3327 class_16_36095

private theorem class_16_19711 :
    boundedSieve 434 1000 8 16 19711 = true :=
  boundedSieve_of_children class_17_19711 class_17_85247

private theorem class_16_52479 :
    boundedSieve 434 1000 8 16 52479 = true :=
  boundedSieve_of_children class_17_52479 class_17_118015

private theorem class_15_19711 :
    boundedSieve 434 1000 9 15 19711 = true :=
  boundedSieve_of_children class_16_19711 class_16_52479

private theorem class_14_3327 :
    boundedSieve 434 1000 10 14 3327 = true :=
  boundedSieve_of_children class_15_3327 class_15_19711

private theorem class_16_11519 :
    boundedSieve 434 1000 8 16 11519 = true :=
  boundedSieve_of_children class_17_11519 class_17_77055

private theorem class_15_11519 :
    boundedSieve 434 1000 9 15 11519 = true :=
  boundedSieve_of_children class_16_11519 class_16_44287

private theorem class_14_11519 :
    boundedSieve 434 1000 10 14 11519 = true :=
  boundedSieve_of_children class_15_11519 class_15_27903

private theorem class_13_3327 :
    boundedSieve 434 1000 11 13 3327 = true :=
  boundedSieve_of_children class_14_3327 class_14_11519

private theorem class_16_7423 :
    boundedSieve 434 1000 8 16 7423 = true :=
  boundedSieve_of_children class_17_7423 class_17_72959

private theorem class_16_40191 :
    boundedSieve 434 1000 8 16 40191 = true :=
  boundedSieve_of_children class_17_40191 class_17_105727

private theorem class_15_7423 :
    boundedSieve 434 1000 9 15 7423 = true :=
  boundedSieve_of_children class_16_7423 class_16_40191

private theorem class_16_23807 :
    boundedSieve 434 1000 8 16 23807 = true :=
  boundedSieve_of_children class_17_23807 class_17_89343

private theorem class_16_56575 :
    boundedSieve 434 1000 8 16 56575 = true :=
  boundedSieve_of_children class_17_56575 class_17_122111

private theorem class_15_23807 :
    boundedSieve 434 1000 9 15 23807 = true :=
  boundedSieve_of_children class_16_23807 class_16_56575

private theorem class_14_7423 :
    boundedSieve 434 1000 10 14 7423 = true :=
  boundedSieve_of_children class_15_7423 class_15_23807

private theorem class_16_48383 :
    boundedSieve 434 1000 8 16 48383 = true :=
  boundedSieve_of_children class_17_48383 class_17_113919

private theorem class_15_15615 :
    boundedSieve 434 1000 9 15 15615 = true :=
  boundedSieve_of_children class_16_15615 class_16_48383

private theorem class_16_31999 :
    boundedSieve 434 1000 8 16 31999 = true :=
  boundedSieve_of_children class_17_31999 class_17_97535

private theorem class_16_64767 :
    boundedSieve 434 1000 8 16 64767 = true :=
  boundedSieve_of_children class_17_64767 class_17_130303

private theorem class_15_31999 :
    boundedSieve 434 1000 9 15 31999 = true :=
  boundedSieve_of_children class_16_31999 class_16_64767

private theorem class_14_15615 :
    boundedSieve 434 1000 10 14 15615 = true :=
  boundedSieve_of_children class_15_15615 class_15_31999

private theorem class_13_7423 :
    boundedSieve 434 1000 11 13 7423 = true :=
  boundedSieve_of_children class_14_7423 class_14_15615

private theorem class_12_3327 :
    boundedSieve 434 1000 12 12 3327 = true :=
  boundedSieve_of_children class_13_3327 class_13_7423

private theorem class_11_1279 :
    boundedSieve 434 1000 13 11 1279 = true :=
  boundedSieve_of_children class_12_1279 class_12_3327

private theorem class_10_255 :
    boundedSieve 434 1000 14 10 255 = true :=
  boundedSieve_of_children class_11_255 class_11_1279

private theorem singleton_240 : kallFrom (boundedSieve 434 1000 14 10) 240 1 = true :=
  kallFrom_single class_10_240

private theorem singleton_241 : kallFrom (boundedSieve 434 1000 14 10) 241 1 = true :=
  kallFrom_single class_10_241

private theorem range_240_242 : kallFrom (boundedSieve 434 1000 14 10) 240 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_240 singleton_241

private theorem singleton_242 : kallFrom (boundedSieve 434 1000 14 10) 242 1 = true :=
  kallFrom_single class_10_242

private theorem singleton_243 : kallFrom (boundedSieve 434 1000 14 10) 243 1 = true :=
  kallFrom_single class_10_243

private theorem range_242_244 : kallFrom (boundedSieve 434 1000 14 10) 242 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_242 singleton_243

private theorem range_240_244 : kallFrom (boundedSieve 434 1000 14 10) 240 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_240_242 range_242_244

private theorem singleton_244 : kallFrom (boundedSieve 434 1000 14 10) 244 1 = true :=
  kallFrom_single class_10_244

private theorem singleton_245 : kallFrom (boundedSieve 434 1000 14 10) 245 1 = true :=
  kallFrom_single class_10_245

private theorem range_244_246 : kallFrom (boundedSieve 434 1000 14 10) 244 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_244 singleton_245

private theorem singleton_246 : kallFrom (boundedSieve 434 1000 14 10) 246 1 = true :=
  kallFrom_single class_10_246

private theorem singleton_247 : kallFrom (boundedSieve 434 1000 14 10) 247 1 = true :=
  kallFrom_single class_10_247

private theorem range_246_248 : kallFrom (boundedSieve 434 1000 14 10) 246 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_246 singleton_247

private theorem range_244_248 : kallFrom (boundedSieve 434 1000 14 10) 244 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_244_246 range_246_248

private theorem range_240_248 : kallFrom (boundedSieve 434 1000 14 10) 240 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_240_244 range_244_248

private theorem singleton_248 : kallFrom (boundedSieve 434 1000 14 10) 248 1 = true :=
  kallFrom_single class_10_248

private theorem singleton_249 : kallFrom (boundedSieve 434 1000 14 10) 249 1 = true :=
  kallFrom_single class_10_249

private theorem range_248_250 : kallFrom (boundedSieve 434 1000 14 10) 248 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_248 singleton_249

private theorem singleton_250 : kallFrom (boundedSieve 434 1000 14 10) 250 1 = true :=
  kallFrom_single class_10_250

private theorem singleton_251 : kallFrom (boundedSieve 434 1000 14 10) 251 1 = true :=
  kallFrom_single class_10_251

private theorem range_250_252 : kallFrom (boundedSieve 434 1000 14 10) 250 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_250 singleton_251

private theorem range_248_252 : kallFrom (boundedSieve 434 1000 14 10) 248 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_248_250 range_250_252

private theorem singleton_252 : kallFrom (boundedSieve 434 1000 14 10) 252 1 = true :=
  kallFrom_single class_10_252

private theorem singleton_253 : kallFrom (boundedSieve 434 1000 14 10) 253 1 = true :=
  kallFrom_single class_10_253

private theorem range_252_254 : kallFrom (boundedSieve 434 1000 14 10) 252 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_252 singleton_253

private theorem singleton_254 : kallFrom (boundedSieve 434 1000 14 10) 254 1 = true :=
  kallFrom_single class_10_254

private theorem singleton_255 : kallFrom (boundedSieve 434 1000 14 10) 255 1 = true :=
  kallFrom_single class_10_255

private theorem range_254_256 : kallFrom (boundedSieve 434 1000 14 10) 254 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_254 singleton_255

private theorem range_252_256 : kallFrom (boundedSieve 434 1000 14 10) 252 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_252_254 range_254_256

private theorem range_248_256 : kallFrom (boundedSieve 434 1000 14 10) 248 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_248_252 range_252_256

private theorem range_240_256 : kallFrom (boundedSieve 434 1000 14 10) 240 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_240_248 range_248_256

theorem block_240_256 : kallFrom (boundedSieve 434 1000 14 10) 240 16 = true := range_240_256

end Collatz.Certificate
