/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0833
public import LeanPool.Collatz.Certificate.Sieve.Replay0834
public import LeanPool.Collatz.Certificate.Sieve.Replay0835
public import LeanPool.Collatz.Certificate.Sieve.Replay0836
public import LeanPool.Collatz.Certificate.Sieve.Replay0837
public import LeanPool.Collatz.Certificate.Sieve.Replay0838
public import LeanPool.Collatz.Certificate.Sieve.Replay0839
public import LeanPool.Collatz.Certificate.Sieve.Replay0840
public import LeanPool.Collatz.Certificate.Sieve.Replay0841
public import LeanPool.Collatz.Certificate.Sieve.Replay0842
public import LeanPool.Collatz.Certificate.Sieve.Replay0843
public import LeanPool.Collatz.Certificate.Sieve.Replay0844
public import LeanPool.Collatz.Certificate.Sieve.Replay0845
public import LeanPool.Collatz.Certificate.Sieve.Replay0846
public import LeanPool.Collatz.Certificate.Sieve.Replay0847
public import LeanPool.Collatz.Certificate.Sieve.Replay0848
public import LeanPool.Collatz.Certificate.Sieve.Replay0849
public import LeanPool.Collatz.Certificate.Sieve.Replay0850
public import LeanPool.Collatz.Certificate.Sieve.Replay0851
public import LeanPool.Collatz.Certificate.Sieve.Replay0852
public import LeanPool.Collatz.Certificate.Sieve.Replay0853
public import LeanPool.Collatz.Certificate.Sieve.Replay0854
public import LeanPool.Collatz.Certificate.Sieve.Replay0855
public import LeanPool.Collatz.Certificate.Sieve.Replay0856
public import LeanPool.Collatz.Certificate.Sieve.Replay0857
public import LeanPool.Collatz.Certificate.Sieve.Replay0858
public import LeanPool.Collatz.Certificate.Sieve.Replay0859
public import LeanPool.Collatz.Certificate.Sieve.Replay0860
public import LeanPool.Collatz.Certificate.Sieve.Replay0861
public import LeanPool.Collatz.Certificate.Sieve.Replay0862
public import LeanPool.Collatz.Certificate.Sieve.Replay0863
public import LeanPool.Collatz.Certificate.Sieve.Replay0864
public import LeanPool.Collatz.Certificate.Sieve.Replay0865
public import LeanPool.Collatz.Certificate.Sieve.Replay0866
public import LeanPool.Collatz.Certificate.Sieve.Replay0867
public import LeanPool.Collatz.Certificate.Sieve.Replay0868
public import LeanPool.Collatz.Certificate.Sieve.Replay0869
public import LeanPool.Collatz.Certificate.Sieve.Replay0870
public import LeanPool.Collatz.Certificate.Sieve.Replay0871
public import LeanPool.Collatz.Certificate.Sieve.Replay0872
public import LeanPool.Collatz.Certificate.Sieve.Replay0873
public import LeanPool.Collatz.Certificate.Sieve.Replay0874
public import LeanPool.Collatz.Certificate.Sieve.Replay0875
public import LeanPool.Collatz.Certificate.Sieve.Replay0876
public import LeanPool.Collatz.Certificate.Sieve.Replay0877
public import LeanPool.Collatz.Certificate.Sieve.Replay0878
public import LeanPool.Collatz.Certificate.Sieve.Replay0879
public import LeanPool.Collatz.Certificate.Sieve.Replay0880

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_327 :
    boundedSieve 434 1000 8 16 327 = true :=
  boundedSieve_of_children class_17_327 class_17_65863

private theorem class_15_327 :
    boundedSieve 434 1000 9 15 327 = true :=
  boundedSieve_of_children class_16_327 class_16_33095

private theorem class_16_16711 :
    boundedSieve 434 1000 8 16 16711 = true :=
  boundedSieve_of_children class_17_16711 class_17_82247

private theorem class_16_49479 :
    boundedSieve 434 1000 8 16 49479 = true :=
  boundedSieve_of_children class_17_49479 class_17_115015

private theorem class_15_16711 :
    boundedSieve 434 1000 9 15 16711 = true :=
  boundedSieve_of_children class_16_16711 class_16_49479

private theorem class_14_327 :
    boundedSieve 434 1000 10 14 327 = true :=
  boundedSieve_of_children class_15_327 class_15_16711

private theorem class_16_41287 :
    boundedSieve 434 1000 8 16 41287 = true :=
  boundedSieve_of_children class_17_41287 class_17_106823

private theorem class_15_8519 :
    boundedSieve 434 1000 9 15 8519 = true :=
  boundedSieve_of_children class_16_8519 class_16_41287

private theorem class_14_8519 :
    boundedSieve 434 1000 10 14 8519 = true :=
  boundedSieve_of_children class_15_8519 class_15_24903

private theorem class_13_327 :
    boundedSieve 434 1000 11 13 327 = true :=
  boundedSieve_of_children class_14_327 class_14_8519

private theorem class_16_4423 :
    boundedSieve 434 1000 8 16 4423 = true :=
  boundedSieve_of_children class_17_4423 class_17_69959

private theorem class_15_4423 :
    boundedSieve 434 1000 9 15 4423 = true :=
  boundedSieve_of_children class_16_4423 class_16_37191

private theorem class_14_4423 :
    boundedSieve 434 1000 10 14 4423 = true :=
  boundedSieve_of_children class_15_4423 class_15_20807

private theorem class_13_4423 :
    boundedSieve 434 1000 11 13 4423 = true :=
  boundedSieve_of_children class_14_4423 class_14_12615

private theorem class_12_327 :
    boundedSieve 434 1000 12 12 327 = true :=
  boundedSieve_of_children class_13_327 class_13_4423

private theorem class_16_2375 :
    boundedSieve 434 1000 8 16 2375 = true :=
  boundedSieve_of_children class_17_2375 class_17_67911

private theorem class_16_35143 :
    boundedSieve 434 1000 8 16 35143 = true :=
  boundedSieve_of_children class_17_35143 class_17_100679

private theorem class_15_2375 :
    boundedSieve 434 1000 9 15 2375 = true :=
  boundedSieve_of_children class_16_2375 class_16_35143

private theorem class_16_51527 :
    boundedSieve 434 1000 8 16 51527 = true :=
  boundedSieve_of_children class_17_51527 class_17_117063

private theorem class_15_18759 :
    boundedSieve 434 1000 9 15 18759 = true :=
  boundedSieve_of_children class_16_18759 class_16_51527

private theorem class_14_2375 :
    boundedSieve 434 1000 10 14 2375 = true :=
  boundedSieve_of_children class_15_2375 class_15_18759

private theorem class_16_26951 :
    boundedSieve 434 1000 8 16 26951 = true :=
  boundedSieve_of_children class_17_26951 class_17_92487

private theorem class_15_26951 :
    boundedSieve 434 1000 9 15 26951 = true :=
  boundedSieve_of_children class_16_26951 class_16_59719

private theorem class_14_10567 :
    boundedSieve 434 1000 10 14 10567 = true :=
  boundedSieve_of_children class_15_10567 class_15_26951

private theorem class_13_2375 :
    boundedSieve 434 1000 11 13 2375 = true :=
  boundedSieve_of_children class_14_2375 class_14_10567

private theorem class_16_6471 :
    boundedSieve 434 1000 8 16 6471 = true :=
  boundedSieve_of_children class_17_6471 class_17_72007

private theorem class_16_39239 :
    boundedSieve 434 1000 8 16 39239 = true :=
  boundedSieve_of_children class_17_39239 class_17_104775

private theorem class_15_6471 :
    boundedSieve 434 1000 9 15 6471 = true :=
  boundedSieve_of_children class_16_6471 class_16_39239

private theorem class_16_22855 :
    boundedSieve 434 1000 8 16 22855 = true :=
  boundedSieve_of_children class_17_22855 class_17_88391

private theorem class_16_55623 :
    boundedSieve 434 1000 8 16 55623 = true :=
  boundedSieve_of_children class_17_55623 class_17_121159

private theorem class_15_22855 :
    boundedSieve 434 1000 9 15 22855 = true :=
  boundedSieve_of_children class_16_22855 class_16_55623

private theorem class_14_6471 :
    boundedSieve 434 1000 10 14 6471 = true :=
  boundedSieve_of_children class_15_6471 class_15_22855

private theorem class_16_14663 :
    boundedSieve 434 1000 8 16 14663 = true :=
  boundedSieve_of_children class_17_14663 class_17_80199

private theorem class_16_47431 :
    boundedSieve 434 1000 8 16 47431 = true :=
  boundedSieve_of_children class_17_47431 class_17_112967

private theorem class_15_14663 :
    boundedSieve 434 1000 9 15 14663 = true :=
  boundedSieve_of_children class_16_14663 class_16_47431

private theorem class_16_63815 :
    boundedSieve 434 1000 8 16 63815 = true :=
  boundedSieve_of_children class_17_63815 class_17_129351

private theorem class_15_31047 :
    boundedSieve 434 1000 9 15 31047 = true :=
  boundedSieve_of_children class_16_31047 class_16_63815

private theorem class_14_14663 :
    boundedSieve 434 1000 10 14 14663 = true :=
  boundedSieve_of_children class_15_14663 class_15_31047

private theorem class_13_6471 :
    boundedSieve 434 1000 11 13 6471 = true :=
  boundedSieve_of_children class_14_6471 class_14_14663

private theorem class_12_2375 :
    boundedSieve 434 1000 12 12 2375 = true :=
  boundedSieve_of_children class_13_2375 class_13_6471

private theorem class_11_327 :
    boundedSieve 434 1000 13 11 327 = true :=
  boundedSieve_of_children class_12_327 class_12_2375

private theorem class_16_58695 :
    boundedSieve 434 1000 8 16 58695 = true :=
  boundedSieve_of_children class_17_58695 class_17_124231

private theorem class_15_25927 :
    boundedSieve 434 1000 9 15 25927 = true :=
  boundedSieve_of_children class_16_25927 class_16_58695

private theorem class_14_9543 :
    boundedSieve 434 1000 10 14 9543 = true :=
  boundedSieve_of_children class_15_9543 class_15_25927

private theorem class_13_1351 :
    boundedSieve 434 1000 11 13 1351 = true :=
  boundedSieve_of_children class_14_1351 class_14_9543

private theorem class_16_5447 :
    boundedSieve 434 1000 8 16 5447 = true :=
  boundedSieve_of_children class_17_5447 class_17_70983

private theorem class_16_38215 :
    boundedSieve 434 1000 8 16 38215 = true :=
  boundedSieve_of_children class_17_38215 class_17_103751

private theorem class_15_5447 :
    boundedSieve 434 1000 9 15 5447 = true :=
  boundedSieve_of_children class_16_5447 class_16_38215

private theorem class_16_54599 :
    boundedSieve 434 1000 8 16 54599 = true :=
  boundedSieve_of_children class_17_54599 class_17_120135

private theorem class_15_21831 :
    boundedSieve 434 1000 9 15 21831 = true :=
  boundedSieve_of_children class_16_21831 class_16_54599

private theorem class_14_5447 :
    boundedSieve 434 1000 10 14 5447 = true :=
  boundedSieve_of_children class_15_5447 class_15_21831

private theorem class_16_30023 :
    boundedSieve 434 1000 8 16 30023 = true :=
  boundedSieve_of_children class_17_30023 class_17_95559

private theorem class_15_30023 :
    boundedSieve 434 1000 9 15 30023 = true :=
  boundedSieve_of_children class_16_30023 class_16_62791

private theorem class_14_13639 :
    boundedSieve 434 1000 10 14 13639 = true :=
  boundedSieve_of_children class_15_13639 class_15_30023

private theorem class_13_5447 :
    boundedSieve 434 1000 11 13 5447 = true :=
  boundedSieve_of_children class_14_5447 class_14_13639

private theorem class_12_1351 :
    boundedSieve 434 1000 12 12 1351 = true :=
  boundedSieve_of_children class_13_1351 class_13_5447

private theorem class_16_36167 :
    boundedSieve 434 1000 8 16 36167 = true :=
  boundedSieve_of_children class_17_36167 class_17_101703

private theorem class_15_3399 :
    boundedSieve 434 1000 9 15 3399 = true :=
  boundedSieve_of_children class_16_3399 class_16_36167

private theorem class_14_3399 :
    boundedSieve 434 1000 10 14 3399 = true :=
  boundedSieve_of_children class_15_3399 class_15_19783

private theorem class_13_3399 :
    boundedSieve 434 1000 11 13 3399 = true :=
  boundedSieve_of_children class_14_3399 class_14_11591

private theorem class_12_3399 :
    boundedSieve 434 1000 12 12 3399 = true :=
  boundedSieve_of_children class_13_3399 class_13_7495

private theorem class_11_1351 :
    boundedSieve 434 1000 13 11 1351 = true :=
  boundedSieve_of_children class_12_1351 class_12_3399

private theorem class_10_327 :
    boundedSieve 434 1000 14 10 327 = true :=
  boundedSieve_of_children class_11_327 class_11_1351

private theorem singleton_320 : kallFrom (boundedSieve 434 1000 14 10) 320 1 = true :=
  kallFrom_single class_10_320

private theorem singleton_321 : kallFrom (boundedSieve 434 1000 14 10) 321 1 = true :=
  kallFrom_single class_10_321

private theorem range_320_322 : kallFrom (boundedSieve 434 1000 14 10) 320 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_320 singleton_321

private theorem singleton_322 : kallFrom (boundedSieve 434 1000 14 10) 322 1 = true :=
  kallFrom_single class_10_322

private theorem singleton_323 : kallFrom (boundedSieve 434 1000 14 10) 323 1 = true :=
  kallFrom_single class_10_323

private theorem range_322_324 : kallFrom (boundedSieve 434 1000 14 10) 322 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_322 singleton_323

private theorem range_320_324 : kallFrom (boundedSieve 434 1000 14 10) 320 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_320_322 range_322_324

private theorem singleton_324 : kallFrom (boundedSieve 434 1000 14 10) 324 1 = true :=
  kallFrom_single class_10_324

private theorem singleton_325 : kallFrom (boundedSieve 434 1000 14 10) 325 1 = true :=
  kallFrom_single class_10_325

private theorem range_324_326 : kallFrom (boundedSieve 434 1000 14 10) 324 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_324 singleton_325

private theorem singleton_326 : kallFrom (boundedSieve 434 1000 14 10) 326 1 = true :=
  kallFrom_single class_10_326

private theorem singleton_327 : kallFrom (boundedSieve 434 1000 14 10) 327 1 = true :=
  kallFrom_single class_10_327

private theorem range_326_328 : kallFrom (boundedSieve 434 1000 14 10) 326 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_326 singleton_327

private theorem range_324_328 : kallFrom (boundedSieve 434 1000 14 10) 324 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_324_326 range_326_328

private theorem range_320_328 : kallFrom (boundedSieve 434 1000 14 10) 320 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_320_324 range_324_328

private theorem singleton_328 : kallFrom (boundedSieve 434 1000 14 10) 328 1 = true :=
  kallFrom_single class_10_328

private theorem singleton_329 : kallFrom (boundedSieve 434 1000 14 10) 329 1 = true :=
  kallFrom_single class_10_329

private theorem range_328_330 : kallFrom (boundedSieve 434 1000 14 10) 328 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_328 singleton_329

private theorem singleton_330 : kallFrom (boundedSieve 434 1000 14 10) 330 1 = true :=
  kallFrom_single class_10_330

private theorem singleton_331 : kallFrom (boundedSieve 434 1000 14 10) 331 1 = true :=
  kallFrom_single class_10_331

private theorem range_330_332 : kallFrom (boundedSieve 434 1000 14 10) 330 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_330 singleton_331

private theorem range_328_332 : kallFrom (boundedSieve 434 1000 14 10) 328 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_328_330 range_330_332

private theorem singleton_332 : kallFrom (boundedSieve 434 1000 14 10) 332 1 = true :=
  kallFrom_single class_10_332

private theorem singleton_333 : kallFrom (boundedSieve 434 1000 14 10) 333 1 = true :=
  kallFrom_single class_10_333

private theorem range_332_334 : kallFrom (boundedSieve 434 1000 14 10) 332 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_332 singleton_333

private theorem singleton_334 : kallFrom (boundedSieve 434 1000 14 10) 334 1 = true :=
  kallFrom_single class_10_334

private theorem singleton_335 : kallFrom (boundedSieve 434 1000 14 10) 335 1 = true :=
  kallFrom_single class_10_335

private theorem range_334_336 : kallFrom (boundedSieve 434 1000 14 10) 334 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_334 singleton_335

private theorem range_332_336 : kallFrom (boundedSieve 434 1000 14 10) 332 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_332_334 range_334_336

private theorem range_328_336 : kallFrom (boundedSieve 434 1000 14 10) 328 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_328_332 range_332_336

private theorem range_320_336 : kallFrom (boundedSieve 434 1000 14 10) 320 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_320_328 range_328_336

theorem block_320_336 : kallFrom (boundedSieve 434 1000 14 10) 320 16 = true := range_320_336

end Collatz.Certificate
