/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0786
public import LeanPool.Collatz.Certificate.Sieve.Replay0787
public import LeanPool.Collatz.Certificate.Sieve.Replay0788
public import LeanPool.Collatz.Certificate.Sieve.Replay0789
public import LeanPool.Collatz.Certificate.Sieve.Replay0790
public import LeanPool.Collatz.Certificate.Sieve.Replay0791
public import LeanPool.Collatz.Certificate.Sieve.Replay0792
public import LeanPool.Collatz.Certificate.Sieve.Replay0793
public import LeanPool.Collatz.Certificate.Sieve.Replay0794
public import LeanPool.Collatz.Certificate.Sieve.Replay0795
public import LeanPool.Collatz.Certificate.Sieve.Replay0796
public import LeanPool.Collatz.Certificate.Sieve.Replay0797
public import LeanPool.Collatz.Certificate.Sieve.Replay0798
public import LeanPool.Collatz.Certificate.Sieve.Replay0799
public import LeanPool.Collatz.Certificate.Sieve.Replay0800
public import LeanPool.Collatz.Certificate.Sieve.Replay0801
public import LeanPool.Collatz.Certificate.Sieve.Replay0802
public import LeanPool.Collatz.Certificate.Sieve.Replay0803
public import LeanPool.Collatz.Certificate.Sieve.Replay0804
public import LeanPool.Collatz.Certificate.Sieve.Replay0805
public import LeanPool.Collatz.Certificate.Sieve.Replay0806
public import LeanPool.Collatz.Certificate.Sieve.Replay0807
public import LeanPool.Collatz.Certificate.Sieve.Replay0808
public import LeanPool.Collatz.Certificate.Sieve.Replay0809
public import LeanPool.Collatz.Certificate.Sieve.Replay0810
public import LeanPool.Collatz.Certificate.Sieve.Replay0811
public import LeanPool.Collatz.Certificate.Sieve.Replay0812
public import LeanPool.Collatz.Certificate.Sieve.Replay0813
public import LeanPool.Collatz.Certificate.Sieve.Replay0814
public import LeanPool.Collatz.Certificate.Sieve.Replay0815
public import LeanPool.Collatz.Certificate.Sieve.Replay0816
public import LeanPool.Collatz.Certificate.Sieve.Replay0817
public import LeanPool.Collatz.Certificate.Sieve.Replay0818
public import LeanPool.Collatz.Certificate.Sieve.Replay0819
public import LeanPool.Collatz.Certificate.Sieve.Replay0820
public import LeanPool.Collatz.Certificate.Sieve.Replay0821
public import LeanPool.Collatz.Certificate.Sieve.Replay0822
public import LeanPool.Collatz.Certificate.Sieve.Replay0823
public import LeanPool.Collatz.Certificate.Sieve.Replay0824
public import LeanPool.Collatz.Certificate.Sieve.Replay0825
public import LeanPool.Collatz.Certificate.Sieve.Replay0826
public import LeanPool.Collatz.Certificate.Sieve.Replay0827
public import LeanPool.Collatz.Certificate.Sieve.Replay0828
public import LeanPool.Collatz.Certificate.Sieve.Replay0829
public import LeanPool.Collatz.Certificate.Sieve.Replay0830
public import LeanPool.Collatz.Certificate.Sieve.Replay0831
public import LeanPool.Collatz.Certificate.Sieve.Replay0832
public import LeanPool.Collatz.Certificate.Sieve.Replay0833

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_16703 :
    boundedSieve 434 1000 8 16 16703 = true :=
  boundedSieve_of_children class_17_16703 class_17_82239

private theorem class_15_16703 :
    boundedSieve 434 1000 9 15 16703 = true :=
  boundedSieve_of_children class_16_16703 class_16_49471

private theorem class_14_319 :
    boundedSieve 434 1000 10 14 319 = true :=
  boundedSieve_of_children class_15_319 class_15_16703

private theorem class_16_41279 :
    boundedSieve 434 1000 8 16 41279 = true :=
  boundedSieve_of_children class_17_41279 class_17_106815

private theorem class_15_8511 :
    boundedSieve 434 1000 9 15 8511 = true :=
  boundedSieve_of_children class_16_8511 class_16_41279

private theorem class_16_24895 :
    boundedSieve 434 1000 8 16 24895 = true :=
  boundedSieve_of_children class_17_24895 class_17_90431

private theorem class_16_57663 :
    boundedSieve 434 1000 8 16 57663 = true :=
  boundedSieve_of_children class_17_57663 class_17_123199

private theorem class_15_24895 :
    boundedSieve 434 1000 9 15 24895 = true :=
  boundedSieve_of_children class_16_24895 class_16_57663

private theorem class_14_8511 :
    boundedSieve 434 1000 10 14 8511 = true :=
  boundedSieve_of_children class_15_8511 class_15_24895

private theorem class_13_319 :
    boundedSieve 434 1000 11 13 319 = true :=
  boundedSieve_of_children class_14_319 class_14_8511

private theorem class_16_4415 :
    boundedSieve 434 1000 8 16 4415 = true :=
  boundedSieve_of_children class_17_4415 class_17_69951

private theorem class_16_37183 :
    boundedSieve 434 1000 8 16 37183 = true :=
  boundedSieve_of_children class_17_37183 class_17_102719

private theorem class_15_4415 :
    boundedSieve 434 1000 9 15 4415 = true :=
  boundedSieve_of_children class_16_4415 class_16_37183

private theorem class_16_53567 :
    boundedSieve 434 1000 8 16 53567 = true :=
  boundedSieve_of_children class_17_53567 class_17_119103

private theorem class_15_20799 :
    boundedSieve 434 1000 9 15 20799 = true :=
  boundedSieve_of_children class_16_20799 class_16_53567

private theorem class_14_4415 :
    boundedSieve 434 1000 10 14 4415 = true :=
  boundedSieve_of_children class_15_4415 class_15_20799

private theorem class_16_12607 :
    boundedSieve 434 1000 8 16 12607 = true :=
  boundedSieve_of_children class_17_12607 class_17_78143

private theorem class_16_45375 :
    boundedSieve 434 1000 8 16 45375 = true :=
  boundedSieve_of_children class_17_45375 class_17_110911

private theorem class_15_12607 :
    boundedSieve 434 1000 9 15 12607 = true :=
  boundedSieve_of_children class_16_12607 class_16_45375

private theorem class_16_28991 :
    boundedSieve 434 1000 8 16 28991 = true :=
  boundedSieve_of_children class_17_28991 class_17_94527

private theorem class_16_61759 :
    boundedSieve 434 1000 8 16 61759 = true :=
  boundedSieve_of_children class_17_61759 class_17_127295

private theorem class_15_28991 :
    boundedSieve 434 1000 9 15 28991 = true :=
  boundedSieve_of_children class_16_28991 class_16_61759

private theorem class_14_12607 :
    boundedSieve 434 1000 10 14 12607 = true :=
  boundedSieve_of_children class_15_12607 class_15_28991

private theorem class_13_4415 :
    boundedSieve 434 1000 11 13 4415 = true :=
  boundedSieve_of_children class_14_4415 class_14_12607

private theorem class_12_319 :
    boundedSieve 434 1000 12 12 319 = true :=
  boundedSieve_of_children class_13_319 class_13_4415

private theorem class_16_59711 :
    boundedSieve 434 1000 8 16 59711 = true :=
  boundedSieve_of_children class_17_59711 class_17_125247

private theorem class_15_26943 :
    boundedSieve 434 1000 9 15 26943 = true :=
  boundedSieve_of_children class_16_26943 class_16_59711

private theorem class_14_10559 :
    boundedSieve 434 1000 10 14 10559 = true :=
  boundedSieve_of_children class_15_10559 class_15_26943

private theorem class_13_2367 :
    boundedSieve 434 1000 11 13 2367 = true :=
  boundedSieve_of_children class_14_2367 class_14_10559

private theorem class_16_6463 :
    boundedSieve 434 1000 8 16 6463 = true :=
  boundedSieve_of_children class_17_6463 class_17_71999

private theorem class_16_39231 :
    boundedSieve 434 1000 8 16 39231 = true :=
  boundedSieve_of_children class_17_39231 class_17_104767

private theorem class_15_6463 :
    boundedSieve 434 1000 9 15 6463 = true :=
  boundedSieve_of_children class_16_6463 class_16_39231

private theorem class_16_55615 :
    boundedSieve 434 1000 8 16 55615 = true :=
  boundedSieve_of_children class_17_55615 class_17_121151

private theorem class_15_22847 :
    boundedSieve 434 1000 9 15 22847 = true :=
  boundedSieve_of_children class_16_22847 class_16_55615

private theorem class_14_6463 :
    boundedSieve 434 1000 10 14 6463 = true :=
  boundedSieve_of_children class_15_6463 class_15_22847

private theorem class_16_31039 :
    boundedSieve 434 1000 8 16 31039 = true :=
  boundedSieve_of_children class_17_31039 class_17_96575

private theorem class_15_31039 :
    boundedSieve 434 1000 9 15 31039 = true :=
  boundedSieve_of_children class_16_31039 class_16_63807

private theorem class_14_14655 :
    boundedSieve 434 1000 10 14 14655 = true :=
  boundedSieve_of_children class_15_14655 class_15_31039

private theorem class_13_6463 :
    boundedSieve 434 1000 11 13 6463 = true :=
  boundedSieve_of_children class_14_6463 class_14_14655

private theorem class_12_2367 :
    boundedSieve 434 1000 12 12 2367 = true :=
  boundedSieve_of_children class_13_2367 class_13_6463

private theorem class_11_319 :
    boundedSieve 434 1000 13 11 319 = true :=
  boundedSieve_of_children class_12_319 class_12_2367

private theorem class_16_25919 :
    boundedSieve 434 1000 8 16 25919 = true :=
  boundedSieve_of_children class_17_25919 class_17_91455

private theorem class_15_25919 :
    boundedSieve 434 1000 9 15 25919 = true :=
  boundedSieve_of_children class_16_25919 class_16_58687

private theorem class_14_9535 :
    boundedSieve 434 1000 10 14 9535 = true :=
  boundedSieve_of_children class_15_9535 class_15_25919

private theorem class_13_1343 :
    boundedSieve 434 1000 11 13 1343 = true :=
  boundedSieve_of_children class_14_1343 class_14_9535

private theorem class_12_1343 :
    boundedSieve 434 1000 12 12 1343 = true :=
  boundedSieve_of_children class_13_1343 class_13_5439

private theorem class_16_19775 :
    boundedSieve 434 1000 8 16 19775 = true :=
  boundedSieve_of_children class_17_19775 class_17_85311

private theorem class_15_19775 :
    boundedSieve 434 1000 9 15 19775 = true :=
  boundedSieve_of_children class_16_19775 class_16_52543

private theorem class_14_3391 :
    boundedSieve 434 1000 10 14 3391 = true :=
  boundedSieve_of_children class_15_3391 class_15_19775

private theorem class_16_44351 :
    boundedSieve 434 1000 8 16 44351 = true :=
  boundedSieve_of_children class_17_44351 class_17_109887

private theorem class_15_11583 :
    boundedSieve 434 1000 9 15 11583 = true :=
  boundedSieve_of_children class_16_11583 class_16_44351

private theorem class_16_27967 :
    boundedSieve 434 1000 8 16 27967 = true :=
  boundedSieve_of_children class_17_27967 class_17_93503

private theorem class_16_60735 :
    boundedSieve 434 1000 8 16 60735 = true :=
  boundedSieve_of_children class_17_60735 class_17_126271

private theorem class_15_27967 :
    boundedSieve 434 1000 9 15 27967 = true :=
  boundedSieve_of_children class_16_27967 class_16_60735

private theorem class_14_11583 :
    boundedSieve 434 1000 10 14 11583 = true :=
  boundedSieve_of_children class_15_11583 class_15_27967

private theorem class_13_3391 :
    boundedSieve 434 1000 11 13 3391 = true :=
  boundedSieve_of_children class_14_3391 class_14_11583

private theorem class_16_48447 :
    boundedSieve 434 1000 8 16 48447 = true :=
  boundedSieve_of_children class_17_48447 class_17_113983

private theorem class_15_15679 :
    boundedSieve 434 1000 9 15 15679 = true :=
  boundedSieve_of_children class_16_15679 class_16_48447

private theorem class_14_15679 :
    boundedSieve 434 1000 10 14 15679 = true :=
  boundedSieve_of_children class_15_15679 class_15_32063

private theorem class_13_7487 :
    boundedSieve 434 1000 11 13 7487 = true :=
  boundedSieve_of_children class_14_7487 class_14_15679

private theorem class_12_3391 :
    boundedSieve 434 1000 12 12 3391 = true :=
  boundedSieve_of_children class_13_3391 class_13_7487

private theorem class_11_1343 :
    boundedSieve 434 1000 13 11 1343 = true :=
  boundedSieve_of_children class_12_1343 class_12_3391

private theorem class_10_319 :
    boundedSieve 434 1000 14 10 319 = true :=
  boundedSieve_of_children class_11_319 class_11_1343

private theorem singleton_304 : kallFrom (boundedSieve 434 1000 14 10) 304 1 = true :=
  kallFrom_single class_10_304

private theorem singleton_305 : kallFrom (boundedSieve 434 1000 14 10) 305 1 = true :=
  kallFrom_single class_10_305

private theorem range_304_306 : kallFrom (boundedSieve 434 1000 14 10) 304 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_304 singleton_305

private theorem singleton_306 : kallFrom (boundedSieve 434 1000 14 10) 306 1 = true :=
  kallFrom_single class_10_306

private theorem singleton_307 : kallFrom (boundedSieve 434 1000 14 10) 307 1 = true :=
  kallFrom_single class_10_307

private theorem range_306_308 : kallFrom (boundedSieve 434 1000 14 10) 306 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_306 singleton_307

private theorem range_304_308 : kallFrom (boundedSieve 434 1000 14 10) 304 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_304_306 range_306_308

private theorem singleton_308 : kallFrom (boundedSieve 434 1000 14 10) 308 1 = true :=
  kallFrom_single class_10_308

private theorem singleton_309 : kallFrom (boundedSieve 434 1000 14 10) 309 1 = true :=
  kallFrom_single class_10_309

private theorem range_308_310 : kallFrom (boundedSieve 434 1000 14 10) 308 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_308 singleton_309

private theorem singleton_310 : kallFrom (boundedSieve 434 1000 14 10) 310 1 = true :=
  kallFrom_single class_10_310

private theorem singleton_311 : kallFrom (boundedSieve 434 1000 14 10) 311 1 = true :=
  kallFrom_single class_10_311

private theorem range_310_312 : kallFrom (boundedSieve 434 1000 14 10) 310 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_310 singleton_311

private theorem range_308_312 : kallFrom (boundedSieve 434 1000 14 10) 308 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_308_310 range_310_312

private theorem range_304_312 : kallFrom (boundedSieve 434 1000 14 10) 304 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_304_308 range_308_312

private theorem singleton_312 : kallFrom (boundedSieve 434 1000 14 10) 312 1 = true :=
  kallFrom_single class_10_312

private theorem singleton_313 : kallFrom (boundedSieve 434 1000 14 10) 313 1 = true :=
  kallFrom_single class_10_313

private theorem range_312_314 : kallFrom (boundedSieve 434 1000 14 10) 312 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_312 singleton_313

private theorem singleton_314 : kallFrom (boundedSieve 434 1000 14 10) 314 1 = true :=
  kallFrom_single class_10_314

private theorem singleton_315 : kallFrom (boundedSieve 434 1000 14 10) 315 1 = true :=
  kallFrom_single class_10_315

private theorem range_314_316 : kallFrom (boundedSieve 434 1000 14 10) 314 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_314 singleton_315

private theorem range_312_316 : kallFrom (boundedSieve 434 1000 14 10) 312 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_312_314 range_314_316

private theorem singleton_316 : kallFrom (boundedSieve 434 1000 14 10) 316 1 = true :=
  kallFrom_single class_10_316

private theorem singleton_317 : kallFrom (boundedSieve 434 1000 14 10) 317 1 = true :=
  kallFrom_single class_10_317

private theorem range_316_318 : kallFrom (boundedSieve 434 1000 14 10) 316 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_316 singleton_317

private theorem singleton_318 : kallFrom (boundedSieve 434 1000 14 10) 318 1 = true :=
  kallFrom_single class_10_318

private theorem singleton_319 : kallFrom (boundedSieve 434 1000 14 10) 319 1 = true :=
  kallFrom_single class_10_319

private theorem range_318_320 : kallFrom (boundedSieve 434 1000 14 10) 318 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_318 singleton_319

private theorem range_316_320 : kallFrom (boundedSieve 434 1000 14 10) 316 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_316_318 range_318_320

private theorem range_312_320 : kallFrom (boundedSieve 434 1000 14 10) 312 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_312_316 range_316_320

private theorem range_304_320 : kallFrom (boundedSieve 434 1000 14 10) 304 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_304_312 range_312_320

theorem block_304_320 : kallFrom (boundedSieve 434 1000 14 10) 304 16 = true := range_304_320

end Collatz.Certificate
