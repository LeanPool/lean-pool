/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0496
public import LeanPool.Collatz.Certificate.Sieve.Replay0497
public import LeanPool.Collatz.Certificate.Sieve.Replay0498
public import LeanPool.Collatz.Certificate.Sieve.Replay0499
public import LeanPool.Collatz.Certificate.Sieve.Replay0500
public import LeanPool.Collatz.Certificate.Sieve.Replay0501
public import LeanPool.Collatz.Certificate.Sieve.Replay0502
public import LeanPool.Collatz.Certificate.Sieve.Replay0503
public import LeanPool.Collatz.Certificate.Sieve.Replay0504
public import LeanPool.Collatz.Certificate.Sieve.Replay0505
public import LeanPool.Collatz.Certificate.Sieve.Replay0506
public import LeanPool.Collatz.Certificate.Sieve.Replay0507
public import LeanPool.Collatz.Certificate.Sieve.Replay0508
public import LeanPool.Collatz.Certificate.Sieve.Replay0509
public import LeanPool.Collatz.Certificate.Sieve.Replay0510
public import LeanPool.Collatz.Certificate.Sieve.Replay0511
public import LeanPool.Collatz.Certificate.Sieve.Replay0512
public import LeanPool.Collatz.Certificate.Sieve.Replay0513

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_4303 :
    boundedSieve 434 1000 8 16 4303 = true :=
  boundedSieve_of_children class_17_4303 class_17_69839

private theorem class_15_4303 :
    boundedSieve 434 1000 9 15 4303 = true :=
  boundedSieve_of_children class_16_4303 class_16_37071

private theorem class_14_4303 :
    boundedSieve 434 1000 10 14 4303 = true :=
  boundedSieve_of_children class_15_4303 class_15_20687

private theorem class_13_4303 :
    boundedSieve 434 1000 11 13 4303 = true :=
  boundedSieve_of_children class_14_4303 class_14_12495

private theorem class_12_207 :
    boundedSieve 434 1000 12 12 207 = true :=
  boundedSieve_of_children class_13_207 class_13_4303

private theorem class_16_26831 :
    boundedSieve 434 1000 8 16 26831 = true :=
  boundedSieve_of_children class_17_26831 class_17_92367

private theorem class_15_26831 :
    boundedSieve 434 1000 9 15 26831 = true :=
  boundedSieve_of_children class_16_26831 class_16_59599

private theorem class_14_10447 :
    boundedSieve 434 1000 10 14 10447 = true :=
  boundedSieve_of_children class_15_10447 class_15_26831

private theorem class_13_2255 :
    boundedSieve 434 1000 11 13 2255 = true :=
  boundedSieve_of_children class_14_2255 class_14_10447

private theorem class_16_6351 :
    boundedSieve 434 1000 8 16 6351 = true :=
  boundedSieve_of_children class_17_6351 class_17_71887

private theorem class_16_39119 :
    boundedSieve 434 1000 8 16 39119 = true :=
  boundedSieve_of_children class_17_39119 class_17_104655

private theorem class_15_6351 :
    boundedSieve 434 1000 9 15 6351 = true :=
  boundedSieve_of_children class_16_6351 class_16_39119

private theorem class_16_22735 :
    boundedSieve 434 1000 8 16 22735 = true :=
  boundedSieve_of_children class_17_22735 class_17_88271

private theorem class_15_22735 :
    boundedSieve 434 1000 9 15 22735 = true :=
  boundedSieve_of_children class_16_22735 class_16_55503

private theorem class_14_6351 :
    boundedSieve 434 1000 10 14 6351 = true :=
  boundedSieve_of_children class_15_6351 class_15_22735

private theorem class_16_63695 :
    boundedSieve 434 1000 8 16 63695 = true :=
  boundedSieve_of_children class_17_63695 class_17_129231

private theorem class_15_30927 :
    boundedSieve 434 1000 9 15 30927 = true :=
  boundedSieve_of_children class_16_30927 class_16_63695

private theorem class_14_14543 :
    boundedSieve 434 1000 10 14 14543 = true :=
  boundedSieve_of_children class_15_14543 class_15_30927

private theorem class_13_6351 :
    boundedSieve 434 1000 11 13 6351 = true :=
  boundedSieve_of_children class_14_6351 class_14_14543

private theorem class_12_2255 :
    boundedSieve 434 1000 12 12 2255 = true :=
  boundedSieve_of_children class_13_2255 class_13_6351

private theorem class_11_207 :
    boundedSieve 434 1000 13 11 207 = true :=
  boundedSieve_of_children class_12_207 class_12_2255

private theorem class_16_36047 :
    boundedSieve 434 1000 8 16 36047 = true :=
  boundedSieve_of_children class_17_36047 class_17_101583

private theorem class_15_3279 :
    boundedSieve 434 1000 9 15 3279 = true :=
  boundedSieve_of_children class_16_3279 class_16_36047

private theorem class_14_3279 :
    boundedSieve 434 1000 10 14 3279 = true :=
  boundedSieve_of_children class_15_3279 class_15_19663

private theorem class_13_3279 :
    boundedSieve 434 1000 11 13 3279 = true :=
  boundedSieve_of_children class_14_3279 class_14_11471

private theorem class_12_3279 :
    boundedSieve 434 1000 12 12 3279 = true :=
  boundedSieve_of_children class_13_3279 class_13_7375

private theorem class_11_1231 :
    boundedSieve 434 1000 13 11 1231 = true :=
  boundedSieve_of_children class_12_1231 class_12_3279

private theorem class_10_207 :
    boundedSieve 434 1000 14 10 207 = true :=
  boundedSieve_of_children class_11_207 class_11_1231

private theorem singleton_192 : kallFrom (boundedSieve 434 1000 14 10) 192 1 = true :=
  kallFrom_single class_10_192

private theorem singleton_193 : kallFrom (boundedSieve 434 1000 14 10) 193 1 = true :=
  kallFrom_single class_10_193

private theorem range_192_194 : kallFrom (boundedSieve 434 1000 14 10) 192 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_192 singleton_193

private theorem singleton_194 : kallFrom (boundedSieve 434 1000 14 10) 194 1 = true :=
  kallFrom_single class_10_194

private theorem singleton_195 : kallFrom (boundedSieve 434 1000 14 10) 195 1 = true :=
  kallFrom_single class_10_195

private theorem range_194_196 : kallFrom (boundedSieve 434 1000 14 10) 194 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_194 singleton_195

private theorem range_192_196 : kallFrom (boundedSieve 434 1000 14 10) 192 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_192_194 range_194_196

private theorem singleton_196 : kallFrom (boundedSieve 434 1000 14 10) 196 1 = true :=
  kallFrom_single class_10_196

private theorem singleton_197 : kallFrom (boundedSieve 434 1000 14 10) 197 1 = true :=
  kallFrom_single class_10_197

private theorem range_196_198 : kallFrom (boundedSieve 434 1000 14 10) 196 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_196 singleton_197

private theorem singleton_198 : kallFrom (boundedSieve 434 1000 14 10) 198 1 = true :=
  kallFrom_single class_10_198

private theorem singleton_199 : kallFrom (boundedSieve 434 1000 14 10) 199 1 = true :=
  kallFrom_single class_10_199

private theorem range_198_200 : kallFrom (boundedSieve 434 1000 14 10) 198 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_198 singleton_199

private theorem range_196_200 : kallFrom (boundedSieve 434 1000 14 10) 196 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_196_198 range_198_200

private theorem range_192_200 : kallFrom (boundedSieve 434 1000 14 10) 192 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_192_196 range_196_200

private theorem singleton_200 : kallFrom (boundedSieve 434 1000 14 10) 200 1 = true :=
  kallFrom_single class_10_200

private theorem singleton_201 : kallFrom (boundedSieve 434 1000 14 10) 201 1 = true :=
  kallFrom_single class_10_201

private theorem range_200_202 : kallFrom (boundedSieve 434 1000 14 10) 200 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_200 singleton_201

private theorem singleton_202 : kallFrom (boundedSieve 434 1000 14 10) 202 1 = true :=
  kallFrom_single class_10_202

private theorem singleton_203 : kallFrom (boundedSieve 434 1000 14 10) 203 1 = true :=
  kallFrom_single class_10_203

private theorem range_202_204 : kallFrom (boundedSieve 434 1000 14 10) 202 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_202 singleton_203

private theorem range_200_204 : kallFrom (boundedSieve 434 1000 14 10) 200 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_200_202 range_202_204

private theorem singleton_204 : kallFrom (boundedSieve 434 1000 14 10) 204 1 = true :=
  kallFrom_single class_10_204

private theorem singleton_205 : kallFrom (boundedSieve 434 1000 14 10) 205 1 = true :=
  kallFrom_single class_10_205

private theorem range_204_206 : kallFrom (boundedSieve 434 1000 14 10) 204 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_204 singleton_205

private theorem singleton_206 : kallFrom (boundedSieve 434 1000 14 10) 206 1 = true :=
  kallFrom_single class_10_206

private theorem singleton_207 : kallFrom (boundedSieve 434 1000 14 10) 207 1 = true :=
  kallFrom_single class_10_207

private theorem range_206_208 : kallFrom (boundedSieve 434 1000 14 10) 206 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_206 singleton_207

private theorem range_204_208 : kallFrom (boundedSieve 434 1000 14 10) 204 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_204_206 range_206_208

private theorem range_200_208 : kallFrom (boundedSieve 434 1000 14 10) 200 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_200_204 range_204_208

private theorem range_192_208 : kallFrom (boundedSieve 434 1000 14 10) 192 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_192_200 range_200_208

theorem block_192_208 : kallFrom (boundedSieve 434 1000 14 10) 192 16 = true := range_192_208

end Collatz.Certificate
