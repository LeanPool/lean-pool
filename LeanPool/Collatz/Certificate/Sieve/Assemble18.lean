/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0768
public import LeanPool.Collatz.Certificate.Sieve.Replay0769
public import LeanPool.Collatz.Certificate.Sieve.Replay0770
public import LeanPool.Collatz.Certificate.Sieve.Replay0771
public import LeanPool.Collatz.Certificate.Sieve.Replay0772
public import LeanPool.Collatz.Certificate.Sieve.Replay0773
public import LeanPool.Collatz.Certificate.Sieve.Replay0774
public import LeanPool.Collatz.Certificate.Sieve.Replay0775
public import LeanPool.Collatz.Certificate.Sieve.Replay0776
public import LeanPool.Collatz.Certificate.Sieve.Replay0777
public import LeanPool.Collatz.Certificate.Sieve.Replay0778
public import LeanPool.Collatz.Certificate.Sieve.Replay0779
public import LeanPool.Collatz.Certificate.Sieve.Replay0780
public import LeanPool.Collatz.Certificate.Sieve.Replay0781
public import LeanPool.Collatz.Certificate.Sieve.Replay0782
public import LeanPool.Collatz.Certificate.Sieve.Replay0783
public import LeanPool.Collatz.Certificate.Sieve.Replay0784
public import LeanPool.Collatz.Certificate.Sieve.Replay0785
public import LeanPool.Collatz.Certificate.Sieve.Replay0786

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_28975 :
    boundedSieve 434 1000 8 16 28975 = true :=
  boundedSieve_of_children class_17_28975 class_17_94511

private theorem class_15_28975 :
    boundedSieve 434 1000 9 15 28975 = true :=
  boundedSieve_of_children class_16_28975 class_16_61743

private theorem class_14_12591 :
    boundedSieve 434 1000 10 14 12591 = true :=
  boundedSieve_of_children class_15_12591 class_15_28975

private theorem class_13_4399 :
    boundedSieve 434 1000 11 13 4399 = true :=
  boundedSieve_of_children class_14_4399 class_14_12591

private theorem class_12_303 :
    boundedSieve 434 1000 12 12 303 = true :=
  boundedSieve_of_children class_13_303 class_13_4399

private theorem class_11_303 :
    boundedSieve 434 1000 13 11 303 = true :=
  boundedSieve_of_children class_12_303 class_12_2351

private theorem class_16_62767 :
    boundedSieve 434 1000 8 16 62767 = true :=
  boundedSieve_of_children class_17_62767 class_17_128303

private theorem class_15_29999 :
    boundedSieve 434 1000 9 15 29999 = true :=
  boundedSieve_of_children class_16_29999 class_16_62767

private theorem class_14_13615 :
    boundedSieve 434 1000 10 14 13615 = true :=
  boundedSieve_of_children class_15_13615 class_15_29999

private theorem class_13_5423 :
    boundedSieve 434 1000 11 13 5423 = true :=
  boundedSieve_of_children class_14_5423 class_14_13615

private theorem class_12_1327 :
    boundedSieve 434 1000 12 12 1327 = true :=
  boundedSieve_of_children class_13_1327 class_13_5423

private theorem class_16_19759 :
    boundedSieve 434 1000 8 16 19759 = true :=
  boundedSieve_of_children class_17_19759 class_17_85295

private theorem class_15_19759 :
    boundedSieve 434 1000 9 15 19759 = true :=
  boundedSieve_of_children class_16_19759 class_16_52527

private theorem class_14_3375 :
    boundedSieve 434 1000 10 14 3375 = true :=
  boundedSieve_of_children class_15_3375 class_15_19759

private theorem class_13_3375 :
    boundedSieve 434 1000 11 13 3375 = true :=
  boundedSieve_of_children class_14_3375 class_14_11567

private theorem class_16_56623 :
    boundedSieve 434 1000 8 16 56623 = true :=
  boundedSieve_of_children class_17_56623 class_17_122159

private theorem class_15_23855 :
    boundedSieve 434 1000 9 15 23855 = true :=
  boundedSieve_of_children class_16_23855 class_16_56623

private theorem class_14_7471 :
    boundedSieve 434 1000 10 14 7471 = true :=
  boundedSieve_of_children class_15_7471 class_15_23855

private theorem class_16_15663 :
    boundedSieve 434 1000 8 16 15663 = true :=
  boundedSieve_of_children class_17_15663 class_17_81199

private theorem class_15_15663 :
    boundedSieve 434 1000 9 15 15663 = true :=
  boundedSieve_of_children class_16_15663 class_16_48431

private theorem class_16_32047 :
    boundedSieve 434 1000 8 16 32047 = true :=
  boundedSieve_of_children class_17_32047 class_17_97583

private theorem class_16_64815 :
    boundedSieve 434 1000 8 16 64815 = true :=
  boundedSieve_of_children class_17_64815 class_17_130351

private theorem class_15_32047 :
    boundedSieve 434 1000 9 15 32047 = true :=
  boundedSieve_of_children class_16_32047 class_16_64815

private theorem class_14_15663 :
    boundedSieve 434 1000 10 14 15663 = true :=
  boundedSieve_of_children class_15_15663 class_15_32047

private theorem class_13_7471 :
    boundedSieve 434 1000 11 13 7471 = true :=
  boundedSieve_of_children class_14_7471 class_14_15663

private theorem class_12_3375 :
    boundedSieve 434 1000 12 12 3375 = true :=
  boundedSieve_of_children class_13_3375 class_13_7471

private theorem class_11_1327 :
    boundedSieve 434 1000 13 11 1327 = true :=
  boundedSieve_of_children class_12_1327 class_12_3375

private theorem class_10_303 :
    boundedSieve 434 1000 14 10 303 = true :=
  boundedSieve_of_children class_11_303 class_11_1327

private theorem singleton_288 : kallFrom (boundedSieve 434 1000 14 10) 288 1 = true :=
  kallFrom_single class_10_288

private theorem singleton_289 : kallFrom (boundedSieve 434 1000 14 10) 289 1 = true :=
  kallFrom_single class_10_289

private theorem range_288_290 : kallFrom (boundedSieve 434 1000 14 10) 288 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_288 singleton_289

private theorem singleton_290 : kallFrom (boundedSieve 434 1000 14 10) 290 1 = true :=
  kallFrom_single class_10_290

private theorem singleton_291 : kallFrom (boundedSieve 434 1000 14 10) 291 1 = true :=
  kallFrom_single class_10_291

private theorem range_290_292 : kallFrom (boundedSieve 434 1000 14 10) 290 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_290 singleton_291

private theorem range_288_292 : kallFrom (boundedSieve 434 1000 14 10) 288 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_288_290 range_290_292

private theorem singleton_292 : kallFrom (boundedSieve 434 1000 14 10) 292 1 = true :=
  kallFrom_single class_10_292

private theorem singleton_293 : kallFrom (boundedSieve 434 1000 14 10) 293 1 = true :=
  kallFrom_single class_10_293

private theorem range_292_294 : kallFrom (boundedSieve 434 1000 14 10) 292 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_292 singleton_293

private theorem singleton_294 : kallFrom (boundedSieve 434 1000 14 10) 294 1 = true :=
  kallFrom_single class_10_294

private theorem singleton_295 : kallFrom (boundedSieve 434 1000 14 10) 295 1 = true :=
  kallFrom_single class_10_295

private theorem range_294_296 : kallFrom (boundedSieve 434 1000 14 10) 294 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_294 singleton_295

private theorem range_292_296 : kallFrom (boundedSieve 434 1000 14 10) 292 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_292_294 range_294_296

private theorem range_288_296 : kallFrom (boundedSieve 434 1000 14 10) 288 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_288_292 range_292_296

private theorem singleton_296 : kallFrom (boundedSieve 434 1000 14 10) 296 1 = true :=
  kallFrom_single class_10_296

private theorem singleton_297 : kallFrom (boundedSieve 434 1000 14 10) 297 1 = true :=
  kallFrom_single class_10_297

private theorem range_296_298 : kallFrom (boundedSieve 434 1000 14 10) 296 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_296 singleton_297

private theorem singleton_298 : kallFrom (boundedSieve 434 1000 14 10) 298 1 = true :=
  kallFrom_single class_10_298

private theorem singleton_299 : kallFrom (boundedSieve 434 1000 14 10) 299 1 = true :=
  kallFrom_single class_10_299

private theorem range_298_300 : kallFrom (boundedSieve 434 1000 14 10) 298 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_298 singleton_299

private theorem range_296_300 : kallFrom (boundedSieve 434 1000 14 10) 296 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_296_298 range_298_300

private theorem singleton_300 : kallFrom (boundedSieve 434 1000 14 10) 300 1 = true :=
  kallFrom_single class_10_300

private theorem singleton_301 : kallFrom (boundedSieve 434 1000 14 10) 301 1 = true :=
  kallFrom_single class_10_301

private theorem range_300_302 : kallFrom (boundedSieve 434 1000 14 10) 300 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_300 singleton_301

private theorem singleton_302 : kallFrom (boundedSieve 434 1000 14 10) 302 1 = true :=
  kallFrom_single class_10_302

private theorem singleton_303 : kallFrom (boundedSieve 434 1000 14 10) 303 1 = true :=
  kallFrom_single class_10_303

private theorem range_302_304 : kallFrom (boundedSieve 434 1000 14 10) 302 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_302 singleton_303

private theorem range_300_304 : kallFrom (boundedSieve 434 1000 14 10) 300 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_300_302 range_302_304

private theorem range_296_304 : kallFrom (boundedSieve 434 1000 14 10) 296 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_296_300 range_300_304

private theorem range_288_304 : kallFrom (boundedSieve 434 1000 14 10) 288 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_288_296 range_296_304

theorem block_288_304 : kallFrom (boundedSieve 434 1000 14 10) 288 16 = true := range_288_304

end Collatz.Certificate
