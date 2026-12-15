/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0479
public import LeanPool.Collatz.Certificate.Sieve.Replay0480
public import LeanPool.Collatz.Certificate.Sieve.Replay0481
public import LeanPool.Collatz.Certificate.Sieve.Replay0482
public import LeanPool.Collatz.Certificate.Sieve.Replay0483
public import LeanPool.Collatz.Certificate.Sieve.Replay0484
public import LeanPool.Collatz.Certificate.Sieve.Replay0485
public import LeanPool.Collatz.Certificate.Sieve.Replay0486
public import LeanPool.Collatz.Certificate.Sieve.Replay0487
public import LeanPool.Collatz.Certificate.Sieve.Replay0488
public import LeanPool.Collatz.Certificate.Sieve.Replay0489
public import LeanPool.Collatz.Certificate.Sieve.Replay0490
public import LeanPool.Collatz.Certificate.Sieve.Replay0491
public import LeanPool.Collatz.Certificate.Sieve.Replay0492
public import LeanPool.Collatz.Certificate.Sieve.Replay0493
public import LeanPool.Collatz.Certificate.Sieve.Replay0494
public import LeanPool.Collatz.Certificate.Sieve.Replay0495
public import LeanPool.Collatz.Certificate.Sieve.Replay0496

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_45247 :
    boundedSieve 434 1000 8 16 45247 = true :=
  boundedSieve_of_children class_17_45247 class_17_110783

private theorem class_15_12479 :
    boundedSieve 434 1000 9 15 12479 = true :=
  boundedSieve_of_children class_16_12479 class_16_45247

private theorem class_14_12479 :
    boundedSieve 434 1000 10 14 12479 = true :=
  boundedSieve_of_children class_15_12479 class_15_28863

private theorem class_13_4287 :
    boundedSieve 434 1000 11 13 4287 = true :=
  boundedSieve_of_children class_14_4287 class_14_12479

private theorem class_12_191 :
    boundedSieve 434 1000 12 12 191 = true :=
  boundedSieve_of_children class_13_191 class_13_4287

private theorem class_11_191 :
    boundedSieve 434 1000 13 11 191 = true :=
  boundedSieve_of_children class_12_191 class_12_2239

private theorem class_16_13503 :
    boundedSieve 434 1000 8 16 13503 = true :=
  boundedSieve_of_children class_17_13503 class_17_79039

private theorem class_15_13503 :
    boundedSieve 434 1000 9 15 13503 = true :=
  boundedSieve_of_children class_16_13503 class_16_46271

private theorem class_14_13503 :
    boundedSieve 434 1000 10 14 13503 = true :=
  boundedSieve_of_children class_15_13503 class_15_29887

private theorem class_13_5311 :
    boundedSieve 434 1000 11 13 5311 = true :=
  boundedSieve_of_children class_14_5311 class_14_13503

private theorem class_12_1215 :
    boundedSieve 434 1000 12 12 1215 = true :=
  boundedSieve_of_children class_13_1215 class_13_5311

private theorem class_16_36031 :
    boundedSieve 434 1000 8 16 36031 = true :=
  boundedSieve_of_children class_17_36031 class_17_101567

private theorem class_15_3263 :
    boundedSieve 434 1000 9 15 3263 = true :=
  boundedSieve_of_children class_16_3263 class_16_36031

private theorem class_14_3263 :
    boundedSieve 434 1000 10 14 3263 = true :=
  boundedSieve_of_children class_15_3263 class_15_19647

private theorem class_13_3263 :
    boundedSieve 434 1000 11 13 3263 = true :=
  boundedSieve_of_children class_14_3263 class_14_11455

private theorem class_16_7359 :
    boundedSieve 434 1000 8 16 7359 = true :=
  boundedSieve_of_children class_17_7359 class_17_72895

private theorem class_15_7359 :
    boundedSieve 434 1000 9 15 7359 = true :=
  boundedSieve_of_children class_16_7359 class_16_40127

private theorem class_14_7359 :
    boundedSieve 434 1000 10 14 7359 = true :=
  boundedSieve_of_children class_15_7359 class_15_23743

private theorem class_16_15551 :
    boundedSieve 434 1000 8 16 15551 = true :=
  boundedSieve_of_children class_17_15551 class_17_81087

private theorem class_16_48319 :
    boundedSieve 434 1000 8 16 48319 = true :=
  boundedSieve_of_children class_17_48319 class_17_113855

private theorem class_15_15551 :
    boundedSieve 434 1000 9 15 15551 = true :=
  boundedSieve_of_children class_16_15551 class_16_48319

private theorem class_16_31935 :
    boundedSieve 434 1000 8 16 31935 = true :=
  boundedSieve_of_children class_17_31935 class_17_97471

private theorem class_15_31935 :
    boundedSieve 434 1000 9 15 31935 = true :=
  boundedSieve_of_children class_16_31935 class_16_64703

private theorem class_14_15551 :
    boundedSieve 434 1000 10 14 15551 = true :=
  boundedSieve_of_children class_15_15551 class_15_31935

private theorem class_13_7359 :
    boundedSieve 434 1000 11 13 7359 = true :=
  boundedSieve_of_children class_14_7359 class_14_15551

private theorem class_12_3263 :
    boundedSieve 434 1000 12 12 3263 = true :=
  boundedSieve_of_children class_13_3263 class_13_7359

private theorem class_11_1215 :
    boundedSieve 434 1000 13 11 1215 = true :=
  boundedSieve_of_children class_12_1215 class_12_3263

private theorem class_10_191 :
    boundedSieve 434 1000 14 10 191 = true :=
  boundedSieve_of_children class_11_191 class_11_1215

private theorem singleton_176 : kallFrom (boundedSieve 434 1000 14 10) 176 1 = true :=
  kallFrom_single class_10_176

private theorem singleton_177 : kallFrom (boundedSieve 434 1000 14 10) 177 1 = true :=
  kallFrom_single class_10_177

private theorem range_176_178 : kallFrom (boundedSieve 434 1000 14 10) 176 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_176 singleton_177

private theorem singleton_178 : kallFrom (boundedSieve 434 1000 14 10) 178 1 = true :=
  kallFrom_single class_10_178

private theorem singleton_179 : kallFrom (boundedSieve 434 1000 14 10) 179 1 = true :=
  kallFrom_single class_10_179

private theorem range_178_180 : kallFrom (boundedSieve 434 1000 14 10) 178 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_178 singleton_179

private theorem range_176_180 : kallFrom (boundedSieve 434 1000 14 10) 176 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_176_178 range_178_180

private theorem singleton_180 : kallFrom (boundedSieve 434 1000 14 10) 180 1 = true :=
  kallFrom_single class_10_180

private theorem singleton_181 : kallFrom (boundedSieve 434 1000 14 10) 181 1 = true :=
  kallFrom_single class_10_181

private theorem range_180_182 : kallFrom (boundedSieve 434 1000 14 10) 180 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_180 singleton_181

private theorem singleton_182 : kallFrom (boundedSieve 434 1000 14 10) 182 1 = true :=
  kallFrom_single class_10_182

private theorem singleton_183 : kallFrom (boundedSieve 434 1000 14 10) 183 1 = true :=
  kallFrom_single class_10_183

private theorem range_182_184 : kallFrom (boundedSieve 434 1000 14 10) 182 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_182 singleton_183

private theorem range_180_184 : kallFrom (boundedSieve 434 1000 14 10) 180 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_180_182 range_182_184

private theorem range_176_184 : kallFrom (boundedSieve 434 1000 14 10) 176 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_176_180 range_180_184

private theorem singleton_184 : kallFrom (boundedSieve 434 1000 14 10) 184 1 = true :=
  kallFrom_single class_10_184

private theorem singleton_185 : kallFrom (boundedSieve 434 1000 14 10) 185 1 = true :=
  kallFrom_single class_10_185

private theorem range_184_186 : kallFrom (boundedSieve 434 1000 14 10) 184 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_184 singleton_185

private theorem singleton_186 : kallFrom (boundedSieve 434 1000 14 10) 186 1 = true :=
  kallFrom_single class_10_186

private theorem singleton_187 : kallFrom (boundedSieve 434 1000 14 10) 187 1 = true :=
  kallFrom_single class_10_187

private theorem range_186_188 : kallFrom (boundedSieve 434 1000 14 10) 186 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_186 singleton_187

private theorem range_184_188 : kallFrom (boundedSieve 434 1000 14 10) 184 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_184_186 range_186_188

private theorem singleton_188 : kallFrom (boundedSieve 434 1000 14 10) 188 1 = true :=
  kallFrom_single class_10_188

private theorem singleton_189 : kallFrom (boundedSieve 434 1000 14 10) 189 1 = true :=
  kallFrom_single class_10_189

private theorem range_188_190 : kallFrom (boundedSieve 434 1000 14 10) 188 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_188 singleton_189

private theorem singleton_190 : kallFrom (boundedSieve 434 1000 14 10) 190 1 = true :=
  kallFrom_single class_10_190

private theorem singleton_191 : kallFrom (boundedSieve 434 1000 14 10) 191 1 = true :=
  kallFrom_single class_10_191

private theorem range_190_192 : kallFrom (boundedSieve 434 1000 14 10) 190 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_190 singleton_191

private theorem range_188_192 : kallFrom (boundedSieve 434 1000 14 10) 188 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_188_190 range_190_192

private theorem range_184_192 : kallFrom (boundedSieve 434 1000 14 10) 184 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_184_188 range_188_192

private theorem range_176_192 : kallFrom (boundedSieve 434 1000 14 10) 176 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_176_184 range_184_192

theorem block_176_192 : kallFrom (boundedSieve 434 1000 14 10) 176 16 = true := range_176_192

end Collatz.Certificate
