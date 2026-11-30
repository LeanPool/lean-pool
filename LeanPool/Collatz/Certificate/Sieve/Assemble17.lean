/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0722
public import LeanPool.Collatz.Certificate.Sieve.Replay0723
public import LeanPool.Collatz.Certificate.Sieve.Replay0724
public import LeanPool.Collatz.Certificate.Sieve.Replay0725
public import LeanPool.Collatz.Certificate.Sieve.Replay0726
public import LeanPool.Collatz.Certificate.Sieve.Replay0727
public import LeanPool.Collatz.Certificate.Sieve.Replay0728
public import LeanPool.Collatz.Certificate.Sieve.Replay0729
public import LeanPool.Collatz.Certificate.Sieve.Replay0730
public import LeanPool.Collatz.Certificate.Sieve.Replay0731
public import LeanPool.Collatz.Certificate.Sieve.Replay0732
public import LeanPool.Collatz.Certificate.Sieve.Replay0733
public import LeanPool.Collatz.Certificate.Sieve.Replay0734
public import LeanPool.Collatz.Certificate.Sieve.Replay0735
public import LeanPool.Collatz.Certificate.Sieve.Replay0736
public import LeanPool.Collatz.Certificate.Sieve.Replay0737
public import LeanPool.Collatz.Certificate.Sieve.Replay0738
public import LeanPool.Collatz.Certificate.Sieve.Replay0739
public import LeanPool.Collatz.Certificate.Sieve.Replay0740
public import LeanPool.Collatz.Certificate.Sieve.Replay0741
public import LeanPool.Collatz.Certificate.Sieve.Replay0742
public import LeanPool.Collatz.Certificate.Sieve.Replay0743
public import LeanPool.Collatz.Certificate.Sieve.Replay0744
public import LeanPool.Collatz.Certificate.Sieve.Replay0745
public import LeanPool.Collatz.Certificate.Sieve.Replay0746
public import LeanPool.Collatz.Certificate.Sieve.Replay0747
public import LeanPool.Collatz.Certificate.Sieve.Replay0748
public import LeanPool.Collatz.Certificate.Sieve.Replay0749
public import LeanPool.Collatz.Certificate.Sieve.Replay0750
public import LeanPool.Collatz.Certificate.Sieve.Replay0751
public import LeanPool.Collatz.Certificate.Sieve.Replay0752
public import LeanPool.Collatz.Certificate.Sieve.Replay0753
public import LeanPool.Collatz.Certificate.Sieve.Replay0754
public import LeanPool.Collatz.Certificate.Sieve.Replay0755
public import LeanPool.Collatz.Certificate.Sieve.Replay0756
public import LeanPool.Collatz.Certificate.Sieve.Replay0757
public import LeanPool.Collatz.Certificate.Sieve.Replay0758
public import LeanPool.Collatz.Certificate.Sieve.Replay0759
public import LeanPool.Collatz.Certificate.Sieve.Replay0760
public import LeanPool.Collatz.Certificate.Sieve.Replay0761
public import LeanPool.Collatz.Certificate.Sieve.Replay0762
public import LeanPool.Collatz.Certificate.Sieve.Replay0763
public import LeanPool.Collatz.Certificate.Sieve.Replay0764
public import LeanPool.Collatz.Certificate.Sieve.Replay0765
public import LeanPool.Collatz.Certificate.Sieve.Replay0766
public import LeanPool.Collatz.Certificate.Sieve.Replay0767
public import LeanPool.Collatz.Certificate.Sieve.Replay0768

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_283 :
    boundedSieve 434 1000 8 16 283 = true :=
  boundedSieve_of_children class_17_283 class_17_65819

private theorem class_16_33051 :
    boundedSieve 434 1000 8 16 33051 = true :=
  boundedSieve_of_children class_17_33051 class_17_98587

private theorem class_15_283 :
    boundedSieve 434 1000 9 15 283 = true :=
  boundedSieve_of_children class_16_283 class_16_33051

private theorem class_16_49435 :
    boundedSieve 434 1000 8 16 49435 = true :=
  boundedSieve_of_children class_17_49435 class_17_114971

private theorem class_15_16667 :
    boundedSieve 434 1000 9 15 16667 = true :=
  boundedSieve_of_children class_16_16667 class_16_49435

private theorem class_14_283 :
    boundedSieve 434 1000 10 14 283 = true :=
  boundedSieve_of_children class_15_283 class_15_16667

private theorem class_16_24859 :
    boundedSieve 434 1000 8 16 24859 = true :=
  boundedSieve_of_children class_17_24859 class_17_90395

private theorem class_15_24859 :
    boundedSieve 434 1000 9 15 24859 = true :=
  boundedSieve_of_children class_16_24859 class_16_57627

private theorem class_14_8475 :
    boundedSieve 434 1000 10 14 8475 = true :=
  boundedSieve_of_children class_15_8475 class_15_24859

private theorem class_13_283 :
    boundedSieve 434 1000 11 13 283 = true :=
  boundedSieve_of_children class_14_283 class_14_8475

private theorem class_16_53531 :
    boundedSieve 434 1000 8 16 53531 = true :=
  boundedSieve_of_children class_17_53531 class_17_119067

private theorem class_15_20763 :
    boundedSieve 434 1000 9 15 20763 = true :=
  boundedSieve_of_children class_16_20763 class_16_53531

private theorem class_14_4379 :
    boundedSieve 434 1000 10 14 4379 = true :=
  boundedSieve_of_children class_15_4379 class_15_20763

private theorem class_13_4379 :
    boundedSieve 434 1000 11 13 4379 = true :=
  boundedSieve_of_children class_14_4379 class_14_12571

private theorem class_12_283 :
    boundedSieve 434 1000 12 12 283 = true :=
  boundedSieve_of_children class_13_283 class_13_4379

private theorem class_16_31003 :
    boundedSieve 434 1000 8 16 31003 = true :=
  boundedSieve_of_children class_17_31003 class_17_96539

private theorem class_15_31003 :
    boundedSieve 434 1000 9 15 31003 = true :=
  boundedSieve_of_children class_16_31003 class_16_63771

private theorem class_14_14619 :
    boundedSieve 434 1000 10 14 14619 = true :=
  boundedSieve_of_children class_15_14619 class_15_31003

private theorem class_13_6427 :
    boundedSieve 434 1000 11 13 6427 = true :=
  boundedSieve_of_children class_14_6427 class_14_14619

private theorem class_12_2331 :
    boundedSieve 434 1000 12 12 2331 = true :=
  boundedSieve_of_children class_13_2331 class_13_6427

private theorem class_11_283 :
    boundedSieve 434 1000 13 11 283 = true :=
  boundedSieve_of_children class_12_283 class_12_2331

private theorem class_16_1307 :
    boundedSieve 434 1000 8 16 1307 = true :=
  boundedSieve_of_children class_17_1307 class_17_66843

private theorem class_16_34075 :
    boundedSieve 434 1000 8 16 34075 = true :=
  boundedSieve_of_children class_17_34075 class_17_99611

private theorem class_15_1307 :
    boundedSieve 434 1000 9 15 1307 = true :=
  boundedSieve_of_children class_16_1307 class_16_34075

private theorem class_16_17691 :
    boundedSieve 434 1000 8 16 17691 = true :=
  boundedSieve_of_children class_17_17691 class_17_83227

private theorem class_16_50459 :
    boundedSieve 434 1000 8 16 50459 = true :=
  boundedSieve_of_children class_17_50459 class_17_115995

private theorem class_15_17691 :
    boundedSieve 434 1000 9 15 17691 = true :=
  boundedSieve_of_children class_16_17691 class_16_50459

private theorem class_14_1307 :
    boundedSieve 434 1000 10 14 1307 = true :=
  boundedSieve_of_children class_15_1307 class_15_17691

private theorem class_16_9499 :
    boundedSieve 434 1000 8 16 9499 = true :=
  boundedSieve_of_children class_17_9499 class_17_75035

private theorem class_16_42267 :
    boundedSieve 434 1000 8 16 42267 = true :=
  boundedSieve_of_children class_17_42267 class_17_107803

private theorem class_15_9499 :
    boundedSieve 434 1000 9 15 9499 = true :=
  boundedSieve_of_children class_16_9499 class_16_42267

private theorem class_16_58651 :
    boundedSieve 434 1000 8 16 58651 = true :=
  boundedSieve_of_children class_17_58651 class_17_124187

private theorem class_15_25883 :
    boundedSieve 434 1000 9 15 25883 = true :=
  boundedSieve_of_children class_16_25883 class_16_58651

private theorem class_14_9499 :
    boundedSieve 434 1000 10 14 9499 = true :=
  boundedSieve_of_children class_15_9499 class_15_25883

private theorem class_13_1307 :
    boundedSieve 434 1000 11 13 1307 = true :=
  boundedSieve_of_children class_14_1307 class_14_9499

private theorem class_16_21787 :
    boundedSieve 434 1000 8 16 21787 = true :=
  boundedSieve_of_children class_17_21787 class_17_87323

private theorem class_15_21787 :
    boundedSieve 434 1000 9 15 21787 = true :=
  boundedSieve_of_children class_16_21787 class_16_54555

private theorem class_14_5403 :
    boundedSieve 434 1000 10 14 5403 = true :=
  boundedSieve_of_children class_15_5403 class_15_21787

private theorem class_16_46363 :
    boundedSieve 434 1000 8 16 46363 = true :=
  boundedSieve_of_children class_17_46363 class_17_111899

private theorem class_15_13595 :
    boundedSieve 434 1000 9 15 13595 = true :=
  boundedSieve_of_children class_16_13595 class_16_46363

private theorem class_16_29979 :
    boundedSieve 434 1000 8 16 29979 = true :=
  boundedSieve_of_children class_17_29979 class_17_95515

private theorem class_16_62747 :
    boundedSieve 434 1000 8 16 62747 = true :=
  boundedSieve_of_children class_17_62747 class_17_128283

private theorem class_15_29979 :
    boundedSieve 434 1000 9 15 29979 = true :=
  boundedSieve_of_children class_16_29979 class_16_62747

private theorem class_14_13595 :
    boundedSieve 434 1000 10 14 13595 = true :=
  boundedSieve_of_children class_15_13595 class_15_29979

private theorem class_13_5403 :
    boundedSieve 434 1000 11 13 5403 = true :=
  boundedSieve_of_children class_14_5403 class_14_13595

private theorem class_12_1307 :
    boundedSieve 434 1000 12 12 1307 = true :=
  boundedSieve_of_children class_13_1307 class_13_5403

private theorem class_16_36123 :
    boundedSieve 434 1000 8 16 36123 = true :=
  boundedSieve_of_children class_17_36123 class_17_101659

private theorem class_15_3355 :
    boundedSieve 434 1000 9 15 3355 = true :=
  boundedSieve_of_children class_16_3355 class_16_36123

private theorem class_14_3355 :
    boundedSieve 434 1000 10 14 3355 = true :=
  boundedSieve_of_children class_15_3355 class_15_19739

private theorem class_16_11547 :
    boundedSieve 434 1000 8 16 11547 = true :=
  boundedSieve_of_children class_17_11547 class_17_77083

private theorem class_16_44315 :
    boundedSieve 434 1000 8 16 44315 = true :=
  boundedSieve_of_children class_17_44315 class_17_109851

private theorem class_15_11547 :
    boundedSieve 434 1000 9 15 11547 = true :=
  boundedSieve_of_children class_16_11547 class_16_44315

private theorem class_16_60699 :
    boundedSieve 434 1000 8 16 60699 = true :=
  boundedSieve_of_children class_17_60699 class_17_126235

private theorem class_15_27931 :
    boundedSieve 434 1000 9 15 27931 = true :=
  boundedSieve_of_children class_16_27931 class_16_60699

private theorem class_14_11547 :
    boundedSieve 434 1000 10 14 11547 = true :=
  boundedSieve_of_children class_15_11547 class_15_27931

private theorem class_13_3355 :
    boundedSieve 434 1000 11 13 3355 = true :=
  boundedSieve_of_children class_14_3355 class_14_11547

private theorem class_16_64795 :
    boundedSieve 434 1000 8 16 64795 = true :=
  boundedSieve_of_children class_17_64795 class_17_130331

private theorem class_15_32027 :
    boundedSieve 434 1000 9 15 32027 = true :=
  boundedSieve_of_children class_16_32027 class_16_64795

private theorem class_14_15643 :
    boundedSieve 434 1000 10 14 15643 = true :=
  boundedSieve_of_children class_15_15643 class_15_32027

private theorem class_13_7451 :
    boundedSieve 434 1000 11 13 7451 = true :=
  boundedSieve_of_children class_14_7451 class_14_15643

private theorem class_12_3355 :
    boundedSieve 434 1000 12 12 3355 = true :=
  boundedSieve_of_children class_13_3355 class_13_7451

private theorem class_11_1307 :
    boundedSieve 434 1000 13 11 1307 = true :=
  boundedSieve_of_children class_12_1307 class_12_3355

private theorem class_10_283 :
    boundedSieve 434 1000 14 10 283 = true :=
  boundedSieve_of_children class_11_283 class_11_1307

private theorem singleton_272 : kallFrom (boundedSieve 434 1000 14 10) 272 1 = true :=
  kallFrom_single class_10_272

private theorem singleton_273 : kallFrom (boundedSieve 434 1000 14 10) 273 1 = true :=
  kallFrom_single class_10_273

private theorem range_272_274 : kallFrom (boundedSieve 434 1000 14 10) 272 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_272 singleton_273

private theorem singleton_274 : kallFrom (boundedSieve 434 1000 14 10) 274 1 = true :=
  kallFrom_single class_10_274

private theorem singleton_275 : kallFrom (boundedSieve 434 1000 14 10) 275 1 = true :=
  kallFrom_single class_10_275

private theorem range_274_276 : kallFrom (boundedSieve 434 1000 14 10) 274 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_274 singleton_275

private theorem range_272_276 : kallFrom (boundedSieve 434 1000 14 10) 272 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_272_274 range_274_276

private theorem singleton_276 : kallFrom (boundedSieve 434 1000 14 10) 276 1 = true :=
  kallFrom_single class_10_276

private theorem singleton_277 : kallFrom (boundedSieve 434 1000 14 10) 277 1 = true :=
  kallFrom_single class_10_277

private theorem range_276_278 : kallFrom (boundedSieve 434 1000 14 10) 276 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_276 singleton_277

private theorem singleton_278 : kallFrom (boundedSieve 434 1000 14 10) 278 1 = true :=
  kallFrom_single class_10_278

private theorem singleton_279 : kallFrom (boundedSieve 434 1000 14 10) 279 1 = true :=
  kallFrom_single class_10_279

private theorem range_278_280 : kallFrom (boundedSieve 434 1000 14 10) 278 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_278 singleton_279

private theorem range_276_280 : kallFrom (boundedSieve 434 1000 14 10) 276 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_276_278 range_278_280

private theorem range_272_280 : kallFrom (boundedSieve 434 1000 14 10) 272 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_272_276 range_276_280

private theorem singleton_280 : kallFrom (boundedSieve 434 1000 14 10) 280 1 = true :=
  kallFrom_single class_10_280

private theorem singleton_281 : kallFrom (boundedSieve 434 1000 14 10) 281 1 = true :=
  kallFrom_single class_10_281

private theorem range_280_282 : kallFrom (boundedSieve 434 1000 14 10) 280 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_280 singleton_281

private theorem singleton_282 : kallFrom (boundedSieve 434 1000 14 10) 282 1 = true :=
  kallFrom_single class_10_282

private theorem singleton_283 : kallFrom (boundedSieve 434 1000 14 10) 283 1 = true :=
  kallFrom_single class_10_283

private theorem range_282_284 : kallFrom (boundedSieve 434 1000 14 10) 282 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_282 singleton_283

private theorem range_280_284 : kallFrom (boundedSieve 434 1000 14 10) 280 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_280_282 range_282_284

private theorem singleton_284 : kallFrom (boundedSieve 434 1000 14 10) 284 1 = true :=
  kallFrom_single class_10_284

private theorem singleton_285 : kallFrom (boundedSieve 434 1000 14 10) 285 1 = true :=
  kallFrom_single class_10_285

private theorem range_284_286 : kallFrom (boundedSieve 434 1000 14 10) 284 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_284 singleton_285

private theorem singleton_286 : kallFrom (boundedSieve 434 1000 14 10) 286 1 = true :=
  kallFrom_single class_10_286

private theorem singleton_287 : kallFrom (boundedSieve 434 1000 14 10) 287 1 = true :=
  kallFrom_single class_10_287

private theorem range_286_288 : kallFrom (boundedSieve 434 1000 14 10) 286 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_286 singleton_287

private theorem range_284_288 : kallFrom (boundedSieve 434 1000 14 10) 284 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_284_286 range_286_288

private theorem range_280_288 : kallFrom (boundedSieve 434 1000 14 10) 280 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_280_284 range_284_288

private theorem range_272_288 : kallFrom (boundedSieve 434 1000 14 10) 272 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_272_280 range_280_288

theorem block_272_288 : kallFrom (boundedSieve 434 1000 14 10) 272 16 = true := range_272_288

end Collatz.Certificate
