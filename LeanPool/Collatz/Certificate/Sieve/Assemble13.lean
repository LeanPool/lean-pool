/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0513
public import LeanPool.Collatz.Certificate.Sieve.Replay0514
public import LeanPool.Collatz.Certificate.Sieve.Replay0515
public import LeanPool.Collatz.Certificate.Sieve.Replay0516
public import LeanPool.Collatz.Certificate.Sieve.Replay0517
public import LeanPool.Collatz.Certificate.Sieve.Replay0518
public import LeanPool.Collatz.Certificate.Sieve.Replay0519
public import LeanPool.Collatz.Certificate.Sieve.Replay0520
public import LeanPool.Collatz.Certificate.Sieve.Replay0521
public import LeanPool.Collatz.Certificate.Sieve.Replay0522
public import LeanPool.Collatz.Certificate.Sieve.Replay0523
public import LeanPool.Collatz.Certificate.Sieve.Replay0524
public import LeanPool.Collatz.Certificate.Sieve.Replay0525
public import LeanPool.Collatz.Certificate.Sieve.Replay0526
public import LeanPool.Collatz.Certificate.Sieve.Replay0527
public import LeanPool.Collatz.Certificate.Sieve.Replay0528
public import LeanPool.Collatz.Certificate.Sieve.Replay0529
public import LeanPool.Collatz.Certificate.Sieve.Replay0530
public import LeanPool.Collatz.Certificate.Sieve.Replay0531
public import LeanPool.Collatz.Certificate.Sieve.Replay0532
public import LeanPool.Collatz.Certificate.Sieve.Replay0533
public import LeanPool.Collatz.Certificate.Sieve.Replay0534

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_223 :
    boundedSieve 434 1000 8 16 223 = true :=
  boundedSieve_of_children class_17_223 class_17_65759

private theorem class_16_32991 :
    boundedSieve 434 1000 8 16 32991 = true :=
  boundedSieve_of_children class_17_32991 class_17_98527

private theorem class_15_223 :
    boundedSieve 434 1000 9 15 223 = true :=
  boundedSieve_of_children class_16_223 class_16_32991

private theorem class_16_49375 :
    boundedSieve 434 1000 8 16 49375 = true :=
  boundedSieve_of_children class_17_49375 class_17_114911

private theorem class_15_16607 :
    boundedSieve 434 1000 9 15 16607 = true :=
  boundedSieve_of_children class_16_16607 class_16_49375

private theorem class_14_223 :
    boundedSieve 434 1000 10 14 223 = true :=
  boundedSieve_of_children class_15_223 class_15_16607

private theorem class_16_24799 :
    boundedSieve 434 1000 8 16 24799 = true :=
  boundedSieve_of_children class_17_24799 class_17_90335

private theorem class_15_24799 :
    boundedSieve 434 1000 9 15 24799 = true :=
  boundedSieve_of_children class_16_24799 class_16_57567

private theorem class_14_8415 :
    boundedSieve 434 1000 10 14 8415 = true :=
  boundedSieve_of_children class_15_8415 class_15_24799

private theorem class_13_223 :
    boundedSieve 434 1000 11 13 223 = true :=
  boundedSieve_of_children class_14_223 class_14_8415

private theorem class_16_53471 :
    boundedSieve 434 1000 8 16 53471 = true :=
  boundedSieve_of_children class_17_53471 class_17_119007

private theorem class_15_20703 :
    boundedSieve 434 1000 9 15 20703 = true :=
  boundedSieve_of_children class_16_20703 class_16_53471

private theorem class_14_4319 :
    boundedSieve 434 1000 10 14 4319 = true :=
  boundedSieve_of_children class_15_4319 class_15_20703

private theorem class_13_4319 :
    boundedSieve 434 1000 11 13 4319 = true :=
  boundedSieve_of_children class_14_4319 class_14_12511

private theorem class_12_223 :
    boundedSieve 434 1000 12 12 223 = true :=
  boundedSieve_of_children class_13_223 class_13_4319

private theorem class_16_30943 :
    boundedSieve 434 1000 8 16 30943 = true :=
  boundedSieve_of_children class_17_30943 class_17_96479

private theorem class_15_30943 :
    boundedSieve 434 1000 9 15 30943 = true :=
  boundedSieve_of_children class_16_30943 class_16_63711

private theorem class_14_14559 :
    boundedSieve 434 1000 10 14 14559 = true :=
  boundedSieve_of_children class_15_14559 class_15_30943

private theorem class_13_6367 :
    boundedSieve 434 1000 11 13 6367 = true :=
  boundedSieve_of_children class_14_6367 class_14_14559

private theorem class_12_2271 :
    boundedSieve 434 1000 12 12 2271 = true :=
  boundedSieve_of_children class_13_2271 class_13_6367

private theorem class_11_223 :
    boundedSieve 434 1000 13 11 223 = true :=
  boundedSieve_of_children class_12_223 class_12_2271

private theorem class_16_62687 :
    boundedSieve 434 1000 8 16 62687 = true :=
  boundedSieve_of_children class_17_62687 class_17_128223

private theorem class_15_29919 :
    boundedSieve 434 1000 9 15 29919 = true :=
  boundedSieve_of_children class_16_29919 class_16_62687

private theorem class_14_13535 :
    boundedSieve 434 1000 10 14 13535 = true :=
  boundedSieve_of_children class_15_13535 class_15_29919

private theorem class_13_5343 :
    boundedSieve 434 1000 11 13 5343 = true :=
  boundedSieve_of_children class_14_5343 class_14_13535

private theorem class_12_1247 :
    boundedSieve 434 1000 12 12 1247 = true :=
  boundedSieve_of_children class_13_1247 class_13_5343

private theorem class_11_1247 :
    boundedSieve 434 1000 13 11 1247 = true :=
  boundedSieve_of_children class_12_1247 class_12_3295

private theorem class_10_223 :
    boundedSieve 434 1000 14 10 223 = true :=
  boundedSieve_of_children class_11_223 class_11_1247

private theorem singleton_208 : kallFrom (boundedSieve 434 1000 14 10) 208 1 = true :=
  kallFrom_single class_10_208

private theorem singleton_209 : kallFrom (boundedSieve 434 1000 14 10) 209 1 = true :=
  kallFrom_single class_10_209

private theorem range_208_210 : kallFrom (boundedSieve 434 1000 14 10) 208 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_208 singleton_209

private theorem singleton_210 : kallFrom (boundedSieve 434 1000 14 10) 210 1 = true :=
  kallFrom_single class_10_210

private theorem singleton_211 : kallFrom (boundedSieve 434 1000 14 10) 211 1 = true :=
  kallFrom_single class_10_211

private theorem range_210_212 : kallFrom (boundedSieve 434 1000 14 10) 210 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_210 singleton_211

private theorem range_208_212 : kallFrom (boundedSieve 434 1000 14 10) 208 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_208_210 range_210_212

private theorem singleton_212 : kallFrom (boundedSieve 434 1000 14 10) 212 1 = true :=
  kallFrom_single class_10_212

private theorem singleton_213 : kallFrom (boundedSieve 434 1000 14 10) 213 1 = true :=
  kallFrom_single class_10_213

private theorem range_212_214 : kallFrom (boundedSieve 434 1000 14 10) 212 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_212 singleton_213

private theorem singleton_214 : kallFrom (boundedSieve 434 1000 14 10) 214 1 = true :=
  kallFrom_single class_10_214

private theorem singleton_215 : kallFrom (boundedSieve 434 1000 14 10) 215 1 = true :=
  kallFrom_single class_10_215

private theorem range_214_216 : kallFrom (boundedSieve 434 1000 14 10) 214 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_214 singleton_215

private theorem range_212_216 : kallFrom (boundedSieve 434 1000 14 10) 212 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_212_214 range_214_216

private theorem range_208_216 : kallFrom (boundedSieve 434 1000 14 10) 208 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_208_212 range_212_216

private theorem singleton_216 : kallFrom (boundedSieve 434 1000 14 10) 216 1 = true :=
  kallFrom_single class_10_216

private theorem singleton_217 : kallFrom (boundedSieve 434 1000 14 10) 217 1 = true :=
  kallFrom_single class_10_217

private theorem range_216_218 : kallFrom (boundedSieve 434 1000 14 10) 216 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_216 singleton_217

private theorem singleton_218 : kallFrom (boundedSieve 434 1000 14 10) 218 1 = true :=
  kallFrom_single class_10_218

private theorem singleton_219 : kallFrom (boundedSieve 434 1000 14 10) 219 1 = true :=
  kallFrom_single class_10_219

private theorem range_218_220 : kallFrom (boundedSieve 434 1000 14 10) 218 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_218 singleton_219

private theorem range_216_220 : kallFrom (boundedSieve 434 1000 14 10) 216 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_216_218 range_218_220

private theorem singleton_220 : kallFrom (boundedSieve 434 1000 14 10) 220 1 = true :=
  kallFrom_single class_10_220

private theorem singleton_221 : kallFrom (boundedSieve 434 1000 14 10) 221 1 = true :=
  kallFrom_single class_10_221

private theorem range_220_222 : kallFrom (boundedSieve 434 1000 14 10) 220 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_220 singleton_221

private theorem singleton_222 : kallFrom (boundedSieve 434 1000 14 10) 222 1 = true :=
  kallFrom_single class_10_222

private theorem singleton_223 : kallFrom (boundedSieve 434 1000 14 10) 223 1 = true :=
  kallFrom_single class_10_223

private theorem range_222_224 : kallFrom (boundedSieve 434 1000 14 10) 222 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_222 singleton_223

private theorem range_220_224 : kallFrom (boundedSieve 434 1000 14 10) 220 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_220_222 range_222_224

private theorem range_216_224 : kallFrom (boundedSieve 434 1000 14 10) 216 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_216_220 range_220_224

private theorem range_208_224 : kallFrom (boundedSieve 434 1000 14 10) 208 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_208_216 range_216_224

theorem block_208_224 : kallFrom (boundedSieve 434 1000 14 10) 208 16 = true := range_208_224

end Collatz.Certificate
