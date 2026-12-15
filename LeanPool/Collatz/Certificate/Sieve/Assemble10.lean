/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0430
public import LeanPool.Collatz.Certificate.Sieve.Replay0431
public import LeanPool.Collatz.Certificate.Sieve.Replay0432
public import LeanPool.Collatz.Certificate.Sieve.Replay0433
public import LeanPool.Collatz.Certificate.Sieve.Replay0434
public import LeanPool.Collatz.Certificate.Sieve.Replay0435
public import LeanPool.Collatz.Certificate.Sieve.Replay0436
public import LeanPool.Collatz.Certificate.Sieve.Replay0437
public import LeanPool.Collatz.Certificate.Sieve.Replay0438
public import LeanPool.Collatz.Certificate.Sieve.Replay0439
public import LeanPool.Collatz.Certificate.Sieve.Replay0440
public import LeanPool.Collatz.Certificate.Sieve.Replay0441
public import LeanPool.Collatz.Certificate.Sieve.Replay0442
public import LeanPool.Collatz.Certificate.Sieve.Replay0443
public import LeanPool.Collatz.Certificate.Sieve.Replay0444
public import LeanPool.Collatz.Certificate.Sieve.Replay0445
public import LeanPool.Collatz.Certificate.Sieve.Replay0446
public import LeanPool.Collatz.Certificate.Sieve.Replay0447
public import LeanPool.Collatz.Certificate.Sieve.Replay0448
public import LeanPool.Collatz.Certificate.Sieve.Replay0449
public import LeanPool.Collatz.Certificate.Sieve.Replay0450
public import LeanPool.Collatz.Certificate.Sieve.Replay0451
public import LeanPool.Collatz.Certificate.Sieve.Replay0452
public import LeanPool.Collatz.Certificate.Sieve.Replay0453
public import LeanPool.Collatz.Certificate.Sieve.Replay0454
public import LeanPool.Collatz.Certificate.Sieve.Replay0455
public import LeanPool.Collatz.Certificate.Sieve.Replay0456
public import LeanPool.Collatz.Certificate.Sieve.Replay0457
public import LeanPool.Collatz.Certificate.Sieve.Replay0458
public import LeanPool.Collatz.Certificate.Sieve.Replay0459
public import LeanPool.Collatz.Certificate.Sieve.Replay0460
public import LeanPool.Collatz.Certificate.Sieve.Replay0461
public import LeanPool.Collatz.Certificate.Sieve.Replay0462
public import LeanPool.Collatz.Certificate.Sieve.Replay0463
public import LeanPool.Collatz.Certificate.Sieve.Replay0464
public import LeanPool.Collatz.Certificate.Sieve.Replay0465
public import LeanPool.Collatz.Certificate.Sieve.Replay0466
public import LeanPool.Collatz.Certificate.Sieve.Replay0467
public import LeanPool.Collatz.Certificate.Sieve.Replay0468
public import LeanPool.Collatz.Certificate.Sieve.Replay0469
public import LeanPool.Collatz.Certificate.Sieve.Replay0470
public import LeanPool.Collatz.Certificate.Sieve.Replay0471
public import LeanPool.Collatz.Certificate.Sieve.Replay0472
public import LeanPool.Collatz.Certificate.Sieve.Replay0473
public import LeanPool.Collatz.Certificate.Sieve.Replay0474
public import LeanPool.Collatz.Certificate.Sieve.Replay0475
public import LeanPool.Collatz.Certificate.Sieve.Replay0476
public import LeanPool.Collatz.Certificate.Sieve.Replay0477
public import LeanPool.Collatz.Certificate.Sieve.Replay0478
public import LeanPool.Collatz.Certificate.Sieve.Replay0479

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_167 :
    boundedSieve 434 1000 8 16 167 = true :=
  boundedSieve_of_children class_17_167 class_17_65703

private theorem class_15_167 :
    boundedSieve 434 1000 9 15 167 = true :=
  boundedSieve_of_children class_16_167 class_16_32935

private theorem class_16_16551 :
    boundedSieve 434 1000 8 16 16551 = true :=
  boundedSieve_of_children class_17_16551 class_17_82087

private theorem class_16_49319 :
    boundedSieve 434 1000 8 16 49319 = true :=
  boundedSieve_of_children class_17_49319 class_17_114855

private theorem class_15_16551 :
    boundedSieve 434 1000 9 15 16551 = true :=
  boundedSieve_of_children class_16_16551 class_16_49319

private theorem class_14_167 :
    boundedSieve 434 1000 10 14 167 = true :=
  boundedSieve_of_children class_15_167 class_15_16551

private theorem class_16_8359 :
    boundedSieve 434 1000 8 16 8359 = true :=
  boundedSieve_of_children class_17_8359 class_17_73895

private theorem class_16_41127 :
    boundedSieve 434 1000 8 16 41127 = true :=
  boundedSieve_of_children class_17_41127 class_17_106663

private theorem class_15_8359 :
    boundedSieve 434 1000 9 15 8359 = true :=
  boundedSieve_of_children class_16_8359 class_16_41127

private theorem class_16_24743 :
    boundedSieve 434 1000 8 16 24743 = true :=
  boundedSieve_of_children class_17_24743 class_17_90279

private theorem class_16_57511 :
    boundedSieve 434 1000 8 16 57511 = true :=
  boundedSieve_of_children class_17_57511 class_17_123047

private theorem class_15_24743 :
    boundedSieve 434 1000 9 15 24743 = true :=
  boundedSieve_of_children class_16_24743 class_16_57511

private theorem class_14_8359 :
    boundedSieve 434 1000 10 14 8359 = true :=
  boundedSieve_of_children class_15_8359 class_15_24743

private theorem class_13_167 :
    boundedSieve 434 1000 11 13 167 = true :=
  boundedSieve_of_children class_14_167 class_14_8359

private theorem class_16_4263 :
    boundedSieve 434 1000 8 16 4263 = true :=
  boundedSieve_of_children class_17_4263 class_17_69799

private theorem class_16_37031 :
    boundedSieve 434 1000 8 16 37031 = true :=
  boundedSieve_of_children class_17_37031 class_17_102567

private theorem class_15_4263 :
    boundedSieve 434 1000 9 15 4263 = true :=
  boundedSieve_of_children class_16_4263 class_16_37031

private theorem class_16_53415 :
    boundedSieve 434 1000 8 16 53415 = true :=
  boundedSieve_of_children class_17_53415 class_17_118951

private theorem class_15_20647 :
    boundedSieve 434 1000 9 15 20647 = true :=
  boundedSieve_of_children class_16_20647 class_16_53415

private theorem class_14_4263 :
    boundedSieve 434 1000 10 14 4263 = true :=
  boundedSieve_of_children class_15_4263 class_15_20647

private theorem class_16_28839 :
    boundedSieve 434 1000 8 16 28839 = true :=
  boundedSieve_of_children class_17_28839 class_17_94375

private theorem class_15_28839 :
    boundedSieve 434 1000 9 15 28839 = true :=
  boundedSieve_of_children class_16_28839 class_16_61607

private theorem class_14_12455 :
    boundedSieve 434 1000 10 14 12455 = true :=
  boundedSieve_of_children class_15_12455 class_15_28839

private theorem class_13_4263 :
    boundedSieve 434 1000 11 13 4263 = true :=
  boundedSieve_of_children class_14_4263 class_14_12455

private theorem class_12_167 :
    boundedSieve 434 1000 12 12 167 = true :=
  boundedSieve_of_children class_13_167 class_13_4263

private theorem class_16_2215 :
    boundedSieve 434 1000 8 16 2215 = true :=
  boundedSieve_of_children class_17_2215 class_17_67751

private theorem class_15_2215 :
    boundedSieve 434 1000 9 15 2215 = true :=
  boundedSieve_of_children class_16_2215 class_16_34983

private theorem class_16_18599 :
    boundedSieve 434 1000 8 16 18599 = true :=
  boundedSieve_of_children class_17_18599 class_17_84135

private theorem class_16_51367 :
    boundedSieve 434 1000 8 16 51367 = true :=
  boundedSieve_of_children class_17_51367 class_17_116903

private theorem class_15_18599 :
    boundedSieve 434 1000 9 15 18599 = true :=
  boundedSieve_of_children class_16_18599 class_16_51367

private theorem class_14_2215 :
    boundedSieve 434 1000 10 14 2215 = true :=
  boundedSieve_of_children class_15_2215 class_15_18599

private theorem class_16_43175 :
    boundedSieve 434 1000 8 16 43175 = true :=
  boundedSieve_of_children class_17_43175 class_17_108711

private theorem class_15_10407 :
    boundedSieve 434 1000 9 15 10407 = true :=
  boundedSieve_of_children class_16_10407 class_16_43175

private theorem class_14_10407 :
    boundedSieve 434 1000 10 14 10407 = true :=
  boundedSieve_of_children class_15_10407 class_15_26791

private theorem class_13_2215 :
    boundedSieve 434 1000 11 13 2215 = true :=
  boundedSieve_of_children class_14_2215 class_14_10407

private theorem class_16_6311 :
    boundedSieve 434 1000 8 16 6311 = true :=
  boundedSieve_of_children class_17_6311 class_17_71847

private theorem class_15_6311 :
    boundedSieve 434 1000 9 15 6311 = true :=
  boundedSieve_of_children class_16_6311 class_16_39079

private theorem class_14_6311 :
    boundedSieve 434 1000 10 14 6311 = true :=
  boundedSieve_of_children class_15_6311 class_15_22695

private theorem class_13_6311 :
    boundedSieve 434 1000 11 13 6311 = true :=
  boundedSieve_of_children class_14_6311 class_14_14503

private theorem class_12_2215 :
    boundedSieve 434 1000 12 12 2215 = true :=
  boundedSieve_of_children class_13_2215 class_13_6311

private theorem class_11_167 :
    boundedSieve 434 1000 13 11 167 = true :=
  boundedSieve_of_children class_12_167 class_12_2215

private theorem class_16_38055 :
    boundedSieve 434 1000 8 16 38055 = true :=
  boundedSieve_of_children class_17_38055 class_17_103591

private theorem class_15_5287 :
    boundedSieve 434 1000 9 15 5287 = true :=
  boundedSieve_of_children class_16_5287 class_16_38055

private theorem class_14_5287 :
    boundedSieve 434 1000 10 14 5287 = true :=
  boundedSieve_of_children class_15_5287 class_15_21671

private theorem class_13_5287 :
    boundedSieve 434 1000 11 13 5287 = true :=
  boundedSieve_of_children class_14_5287 class_14_13479

private theorem class_12_1191 :
    boundedSieve 434 1000 12 12 1191 = true :=
  boundedSieve_of_children class_13_1191 class_13_5287

private theorem class_16_60583 :
    boundedSieve 434 1000 8 16 60583 = true :=
  boundedSieve_of_children class_17_60583 class_17_126119

private theorem class_15_27815 :
    boundedSieve 434 1000 9 15 27815 = true :=
  boundedSieve_of_children class_16_27815 class_16_60583

private theorem class_14_11431 :
    boundedSieve 434 1000 10 14 11431 = true :=
  boundedSieve_of_children class_15_11431 class_15_27815

private theorem class_13_3239 :
    boundedSieve 434 1000 11 13 3239 = true :=
  boundedSieve_of_children class_14_3239 class_14_11431

private theorem class_16_7335 :
    boundedSieve 434 1000 8 16 7335 = true :=
  boundedSieve_of_children class_17_7335 class_17_72871

private theorem class_16_40103 :
    boundedSieve 434 1000 8 16 40103 = true :=
  boundedSieve_of_children class_17_40103 class_17_105639

private theorem class_15_7335 :
    boundedSieve 434 1000 9 15 7335 = true :=
  boundedSieve_of_children class_16_7335 class_16_40103

private theorem class_16_56487 :
    boundedSieve 434 1000 8 16 56487 = true :=
  boundedSieve_of_children class_17_56487 class_17_122023

private theorem class_15_23719 :
    boundedSieve 434 1000 9 15 23719 = true :=
  boundedSieve_of_children class_16_23719 class_16_56487

private theorem class_14_7335 :
    boundedSieve 434 1000 10 14 7335 = true :=
  boundedSieve_of_children class_15_7335 class_15_23719

private theorem class_16_31911 :
    boundedSieve 434 1000 8 16 31911 = true :=
  boundedSieve_of_children class_17_31911 class_17_97447

private theorem class_15_31911 :
    boundedSieve 434 1000 9 15 31911 = true :=
  boundedSieve_of_children class_16_31911 class_16_64679

private theorem class_14_15527 :
    boundedSieve 434 1000 10 14 15527 = true :=
  boundedSieve_of_children class_15_15527 class_15_31911

private theorem class_13_7335 :
    boundedSieve 434 1000 11 13 7335 = true :=
  boundedSieve_of_children class_14_7335 class_14_15527

private theorem class_12_3239 :
    boundedSieve 434 1000 12 12 3239 = true :=
  boundedSieve_of_children class_13_3239 class_13_7335

private theorem class_11_1191 :
    boundedSieve 434 1000 13 11 1191 = true :=
  boundedSieve_of_children class_12_1191 class_12_3239

private theorem class_10_167 :
    boundedSieve 434 1000 14 10 167 = true :=
  boundedSieve_of_children class_11_167 class_11_1191

private theorem singleton_160 : kallFrom (boundedSieve 434 1000 14 10) 160 1 = true :=
  kallFrom_single class_10_160

private theorem singleton_161 : kallFrom (boundedSieve 434 1000 14 10) 161 1 = true :=
  kallFrom_single class_10_161

private theorem range_160_162 : kallFrom (boundedSieve 434 1000 14 10) 160 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_160 singleton_161

private theorem singleton_162 : kallFrom (boundedSieve 434 1000 14 10) 162 1 = true :=
  kallFrom_single class_10_162

private theorem singleton_163 : kallFrom (boundedSieve 434 1000 14 10) 163 1 = true :=
  kallFrom_single class_10_163

private theorem range_162_164 : kallFrom (boundedSieve 434 1000 14 10) 162 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_162 singleton_163

private theorem range_160_164 : kallFrom (boundedSieve 434 1000 14 10) 160 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_160_162 range_162_164

private theorem singleton_164 : kallFrom (boundedSieve 434 1000 14 10) 164 1 = true :=
  kallFrom_single class_10_164

private theorem singleton_165 : kallFrom (boundedSieve 434 1000 14 10) 165 1 = true :=
  kallFrom_single class_10_165

private theorem range_164_166 : kallFrom (boundedSieve 434 1000 14 10) 164 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_164 singleton_165

private theorem singleton_166 : kallFrom (boundedSieve 434 1000 14 10) 166 1 = true :=
  kallFrom_single class_10_166

private theorem singleton_167 : kallFrom (boundedSieve 434 1000 14 10) 167 1 = true :=
  kallFrom_single class_10_167

private theorem range_166_168 : kallFrom (boundedSieve 434 1000 14 10) 166 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_166 singleton_167

private theorem range_164_168 : kallFrom (boundedSieve 434 1000 14 10) 164 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_164_166 range_166_168

private theorem range_160_168 : kallFrom (boundedSieve 434 1000 14 10) 160 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_160_164 range_164_168

private theorem singleton_168 : kallFrom (boundedSieve 434 1000 14 10) 168 1 = true :=
  kallFrom_single class_10_168

private theorem singleton_169 : kallFrom (boundedSieve 434 1000 14 10) 169 1 = true :=
  kallFrom_single class_10_169

private theorem range_168_170 : kallFrom (boundedSieve 434 1000 14 10) 168 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_168 singleton_169

private theorem singleton_170 : kallFrom (boundedSieve 434 1000 14 10) 170 1 = true :=
  kallFrom_single class_10_170

private theorem singleton_171 : kallFrom (boundedSieve 434 1000 14 10) 171 1 = true :=
  kallFrom_single class_10_171

private theorem range_170_172 : kallFrom (boundedSieve 434 1000 14 10) 170 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_170 singleton_171

private theorem range_168_172 : kallFrom (boundedSieve 434 1000 14 10) 168 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_168_170 range_170_172

private theorem singleton_172 : kallFrom (boundedSieve 434 1000 14 10) 172 1 = true :=
  kallFrom_single class_10_172

private theorem singleton_173 : kallFrom (boundedSieve 434 1000 14 10) 173 1 = true :=
  kallFrom_single class_10_173

private theorem range_172_174 : kallFrom (boundedSieve 434 1000 14 10) 172 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_172 singleton_173

private theorem singleton_174 : kallFrom (boundedSieve 434 1000 14 10) 174 1 = true :=
  kallFrom_single class_10_174

private theorem singleton_175 : kallFrom (boundedSieve 434 1000 14 10) 175 1 = true :=
  kallFrom_single class_10_175

private theorem range_174_176 : kallFrom (boundedSieve 434 1000 14 10) 174 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_174 singleton_175

private theorem range_172_176 : kallFrom (boundedSieve 434 1000 14 10) 172 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_172_174 range_174_176

private theorem range_168_176 : kallFrom (boundedSieve 434 1000 14 10) 168 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_168_172 range_172_176

private theorem range_160_176 : kallFrom (boundedSieve 434 1000 14 10) 160 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_160_168 range_168_176

theorem block_160_176 : kallFrom (boundedSieve 434 1000 14 10) 160 16 = true := range_160_176

end Collatz.Certificate
