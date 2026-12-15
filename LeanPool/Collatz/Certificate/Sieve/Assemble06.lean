/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay0195
public import LeanPool.Collatz.Certificate.Sieve.Replay0196
public import LeanPool.Collatz.Certificate.Sieve.Replay0197
public import LeanPool.Collatz.Certificate.Sieve.Replay0198
public import LeanPool.Collatz.Certificate.Sieve.Replay0199
public import LeanPool.Collatz.Certificate.Sieve.Replay0200
public import LeanPool.Collatz.Certificate.Sieve.Replay0201
public import LeanPool.Collatz.Certificate.Sieve.Replay0202
public import LeanPool.Collatz.Certificate.Sieve.Replay0203
public import LeanPool.Collatz.Certificate.Sieve.Replay0204
public import LeanPool.Collatz.Certificate.Sieve.Replay0205
public import LeanPool.Collatz.Certificate.Sieve.Replay0206
public import LeanPool.Collatz.Certificate.Sieve.Replay0207
public import LeanPool.Collatz.Certificate.Sieve.Replay0208
public import LeanPool.Collatz.Certificate.Sieve.Replay0209
public import LeanPool.Collatz.Certificate.Sieve.Replay0210
public import LeanPool.Collatz.Certificate.Sieve.Replay0211
public import LeanPool.Collatz.Certificate.Sieve.Replay0212
public import LeanPool.Collatz.Certificate.Sieve.Replay0213
public import LeanPool.Collatz.Certificate.Sieve.Replay0214
public import LeanPool.Collatz.Certificate.Sieve.Replay0215
public import LeanPool.Collatz.Certificate.Sieve.Replay0216
public import LeanPool.Collatz.Certificate.Sieve.Replay0217
public import LeanPool.Collatz.Certificate.Sieve.Replay0218
public import LeanPool.Collatz.Certificate.Sieve.Replay0219
public import LeanPool.Collatz.Certificate.Sieve.Replay0220
public import LeanPool.Collatz.Certificate.Sieve.Replay0221
public import LeanPool.Collatz.Certificate.Sieve.Replay0222
public import LeanPool.Collatz.Certificate.Sieve.Replay0223
public import LeanPool.Collatz.Certificate.Sieve.Replay0224
public import LeanPool.Collatz.Certificate.Sieve.Replay0225
public import LeanPool.Collatz.Certificate.Sieve.Replay0226
public import LeanPool.Collatz.Certificate.Sieve.Replay0227
public import LeanPool.Collatz.Certificate.Sieve.Replay0228
public import LeanPool.Collatz.Certificate.Sieve.Replay0229
public import LeanPool.Collatz.Certificate.Sieve.Replay0230
public import LeanPool.Collatz.Certificate.Sieve.Replay0231
public import LeanPool.Collatz.Certificate.Sieve.Replay0232
public import LeanPool.Collatz.Certificate.Sieve.Replay0233
public import LeanPool.Collatz.Certificate.Sieve.Replay0234
public import LeanPool.Collatz.Certificate.Sieve.Replay0235
public import LeanPool.Collatz.Certificate.Sieve.Replay0236
public import LeanPool.Collatz.Certificate.Sieve.Replay0237
public import LeanPool.Collatz.Certificate.Sieve.Replay0238
public import LeanPool.Collatz.Certificate.Sieve.Replay0239
public import LeanPool.Collatz.Certificate.Sieve.Replay0240
public import LeanPool.Collatz.Certificate.Sieve.Replay0241
public import LeanPool.Collatz.Certificate.Sieve.Replay0242
public import LeanPool.Collatz.Certificate.Sieve.Replay0243
public import LeanPool.Collatz.Certificate.Sieve.Replay0244
public import LeanPool.Collatz.Certificate.Sieve.Replay0245
public import LeanPool.Collatz.Certificate.Sieve.Replay0246
public import LeanPool.Collatz.Certificate.Sieve.Replay0247
public import LeanPool.Collatz.Certificate.Sieve.Replay0248
public import LeanPool.Collatz.Certificate.Sieve.Replay0249
public import LeanPool.Collatz.Certificate.Sieve.Replay0250
public import LeanPool.Collatz.Certificate.Sieve.Replay0251
public import LeanPool.Collatz.Certificate.Sieve.Replay0252
public import LeanPool.Collatz.Certificate.Sieve.Replay0253
public import LeanPool.Collatz.Certificate.Sieve.Replay0254
public import LeanPool.Collatz.Certificate.Sieve.Replay0255
public import LeanPool.Collatz.Certificate.Sieve.Replay0256
public import LeanPool.Collatz.Certificate.Sieve.Replay0257
public import LeanPool.Collatz.Certificate.Sieve.Replay0258
public import LeanPool.Collatz.Certificate.Sieve.Replay0259
public import LeanPool.Collatz.Certificate.Sieve.Replay0260
public import LeanPool.Collatz.Certificate.Sieve.Replay0261
public import LeanPool.Collatz.Certificate.Sieve.Replay0262
public import LeanPool.Collatz.Certificate.Sieve.Replay0263
public import LeanPool.Collatz.Certificate.Sieve.Replay0264
public import LeanPool.Collatz.Certificate.Sieve.Replay0265
public import LeanPool.Collatz.Certificate.Sieve.Replay0266
public import LeanPool.Collatz.Certificate.Sieve.Replay0267
public import LeanPool.Collatz.Certificate.Sieve.Replay0268
public import LeanPool.Collatz.Certificate.Sieve.Replay0269
public import LeanPool.Collatz.Certificate.Sieve.Replay0270
public import LeanPool.Collatz.Certificate.Sieve.Replay0271
public import LeanPool.Collatz.Certificate.Sieve.Replay0272
public import LeanPool.Collatz.Certificate.Sieve.Replay0273
public import LeanPool.Collatz.Certificate.Sieve.Replay0274
public import LeanPool.Collatz.Certificate.Sieve.Replay0275
public import LeanPool.Collatz.Certificate.Sieve.Replay0276
public import LeanPool.Collatz.Certificate.Sieve.Replay0277
public import LeanPool.Collatz.Certificate.Sieve.Replay0278
public import LeanPool.Collatz.Certificate.Sieve.Replay0279
public import LeanPool.Collatz.Certificate.Sieve.Replay0280
public import LeanPool.Collatz.Certificate.Sieve.Replay0281
public import LeanPool.Collatz.Certificate.Sieve.Replay0282
public import LeanPool.Collatz.Certificate.Sieve.Replay0283
public import LeanPool.Collatz.Certificate.Sieve.Replay0284
public import LeanPool.Collatz.Certificate.Sieve.Replay0285
public import LeanPool.Collatz.Certificate.Sieve.Replay0286
public import LeanPool.Collatz.Certificate.Sieve.Replay0287

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_32871 :
    boundedSieve 434 1000 8 16 32871 = true :=
  boundedSieve_of_children class_17_32871 class_17_98407

private theorem class_15_103 :
    boundedSieve 434 1000 9 15 103 = true :=
  boundedSieve_of_children class_16_103 class_16_32871

private theorem class_14_103 :
    boundedSieve 434 1000 10 14 103 = true :=
  boundedSieve_of_children class_15_103 class_15_16487

private theorem class_13_103 :
    boundedSieve 434 1000 11 13 103 = true :=
  boundedSieve_of_children class_14_103 class_14_8295

private theorem class_12_103 :
    boundedSieve 434 1000 12 12 103 = true :=
  boundedSieve_of_children class_13_103 class_13_4199

private theorem class_16_2151 :
    boundedSieve 434 1000 8 16 2151 = true :=
  boundedSieve_of_children class_17_2151 class_17_67687

private theorem class_16_34919 :
    boundedSieve 434 1000 8 16 34919 = true :=
  boundedSieve_of_children class_17_34919 class_17_100455

private theorem class_15_2151 :
    boundedSieve 434 1000 9 15 2151 = true :=
  boundedSieve_of_children class_16_2151 class_16_34919

private theorem class_16_51303 :
    boundedSieve 434 1000 8 16 51303 = true :=
  boundedSieve_of_children class_17_51303 class_17_116839

private theorem class_15_18535 :
    boundedSieve 434 1000 9 15 18535 = true :=
  boundedSieve_of_children class_16_18535 class_16_51303

private theorem class_14_2151 :
    boundedSieve 434 1000 10 14 2151 = true :=
  boundedSieve_of_children class_15_2151 class_15_18535

private theorem class_16_26727 :
    boundedSieve 434 1000 8 16 26727 = true :=
  boundedSieve_of_children class_17_26727 class_17_92263

private theorem class_15_26727 :
    boundedSieve 434 1000 9 15 26727 = true :=
  boundedSieve_of_children class_16_26727 class_16_59495

private theorem class_14_10343 :
    boundedSieve 434 1000 10 14 10343 = true :=
  boundedSieve_of_children class_15_10343 class_15_26727

private theorem class_13_2151 :
    boundedSieve 434 1000 11 13 2151 = true :=
  boundedSieve_of_children class_14_2151 class_14_10343

private theorem class_16_55399 :
    boundedSieve 434 1000 8 16 55399 = true :=
  boundedSieve_of_children class_17_55399 class_17_120935

private theorem class_15_22631 :
    boundedSieve 434 1000 9 15 22631 = true :=
  boundedSieve_of_children class_16_22631 class_16_55399

private theorem class_14_6247 :
    boundedSieve 434 1000 10 14 6247 = true :=
  boundedSieve_of_children class_15_6247 class_15_22631

private theorem class_13_6247 :
    boundedSieve 434 1000 11 13 6247 = true :=
  boundedSieve_of_children class_14_6247 class_14_14439

private theorem class_12_2151 :
    boundedSieve 434 1000 12 12 2151 = true :=
  boundedSieve_of_children class_13_2151 class_13_6247

private theorem class_11_103 :
    boundedSieve 434 1000 13 11 103 = true :=
  boundedSieve_of_children class_12_103 class_12_2151

private theorem class_16_1127 :
    boundedSieve 434 1000 8 16 1127 = true :=
  boundedSieve_of_children class_17_1127 class_17_66663

private theorem class_15_1127 :
    boundedSieve 434 1000 9 15 1127 = true :=
  boundedSieve_of_children class_16_1127 class_16_33895

private theorem class_14_1127 :
    boundedSieve 434 1000 10 14 1127 = true :=
  boundedSieve_of_children class_15_1127 class_15_17511

private theorem class_13_1127 :
    boundedSieve 434 1000 11 13 1127 = true :=
  boundedSieve_of_children class_14_1127 class_14_9319

private theorem class_16_37991 :
    boundedSieve 434 1000 8 16 37991 = true :=
  boundedSieve_of_children class_17_37991 class_17_103527

private theorem class_15_5223 :
    boundedSieve 434 1000 9 15 5223 = true :=
  boundedSieve_of_children class_16_5223 class_16_37991

private theorem class_14_5223 :
    boundedSieve 434 1000 10 14 5223 = true :=
  boundedSieve_of_children class_15_5223 class_15_21607

private theorem class_16_13415 :
    boundedSieve 434 1000 8 16 13415 = true :=
  boundedSieve_of_children class_17_13415 class_17_78951

private theorem class_16_46183 :
    boundedSieve 434 1000 8 16 46183 = true :=
  boundedSieve_of_children class_17_46183 class_17_111719

private theorem class_15_13415 :
    boundedSieve 434 1000 9 15 13415 = true :=
  boundedSieve_of_children class_16_13415 class_16_46183

private theorem class_16_62567 :
    boundedSieve 434 1000 8 16 62567 = true :=
  boundedSieve_of_children class_17_62567 class_17_128103

private theorem class_15_29799 :
    boundedSieve 434 1000 9 15 29799 = true :=
  boundedSieve_of_children class_16_29799 class_16_62567

private theorem class_14_13415 :
    boundedSieve 434 1000 10 14 13415 = true :=
  boundedSieve_of_children class_15_13415 class_15_29799

private theorem class_13_5223 :
    boundedSieve 434 1000 11 13 5223 = true :=
  boundedSieve_of_children class_14_5223 class_14_13415

private theorem class_12_1127 :
    boundedSieve 434 1000 12 12 1127 = true :=
  boundedSieve_of_children class_13_1127 class_13_5223

private theorem class_16_3175 :
    boundedSieve 434 1000 8 16 3175 = true :=
  boundedSieve_of_children class_17_3175 class_17_68711

private theorem class_16_35943 :
    boundedSieve 434 1000 8 16 35943 = true :=
  boundedSieve_of_children class_17_35943 class_17_101479

private theorem class_15_3175 :
    boundedSieve 434 1000 9 15 3175 = true :=
  boundedSieve_of_children class_16_3175 class_16_35943

private theorem class_16_19559 :
    boundedSieve 434 1000 8 16 19559 = true :=
  boundedSieve_of_children class_17_19559 class_17_85095

private theorem class_16_52327 :
    boundedSieve 434 1000 8 16 52327 = true :=
  boundedSieve_of_children class_17_52327 class_17_117863

private theorem class_15_19559 :
    boundedSieve 434 1000 9 15 19559 = true :=
  boundedSieve_of_children class_16_19559 class_16_52327

private theorem class_14_3175 :
    boundedSieve 434 1000 10 14 3175 = true :=
  boundedSieve_of_children class_15_3175 class_15_19559

private theorem class_16_11367 :
    boundedSieve 434 1000 8 16 11367 = true :=
  boundedSieve_of_children class_17_11367 class_17_76903

private theorem class_16_44135 :
    boundedSieve 434 1000 8 16 44135 = true :=
  boundedSieve_of_children class_17_44135 class_17_109671

private theorem class_15_11367 :
    boundedSieve 434 1000 9 15 11367 = true :=
  boundedSieve_of_children class_16_11367 class_16_44135

private theorem class_16_60519 :
    boundedSieve 434 1000 8 16 60519 = true :=
  boundedSieve_of_children class_17_60519 class_17_126055

private theorem class_15_27751 :
    boundedSieve 434 1000 9 15 27751 = true :=
  boundedSieve_of_children class_16_27751 class_16_60519

private theorem class_14_11367 :
    boundedSieve 434 1000 10 14 11367 = true :=
  boundedSieve_of_children class_15_11367 class_15_27751

private theorem class_13_3175 :
    boundedSieve 434 1000 11 13 3175 = true :=
  boundedSieve_of_children class_14_3175 class_14_11367

private theorem class_16_23655 :
    boundedSieve 434 1000 8 16 23655 = true :=
  boundedSieve_of_children class_17_23655 class_17_89191

private theorem class_15_23655 :
    boundedSieve 434 1000 9 15 23655 = true :=
  boundedSieve_of_children class_16_23655 class_16_56423

private theorem class_14_7271 :
    boundedSieve 434 1000 10 14 7271 = true :=
  boundedSieve_of_children class_15_7271 class_15_23655

private theorem class_16_48231 :
    boundedSieve 434 1000 8 16 48231 = true :=
  boundedSieve_of_children class_17_48231 class_17_113767

private theorem class_15_15463 :
    boundedSieve 434 1000 9 15 15463 = true :=
  boundedSieve_of_children class_16_15463 class_16_48231

private theorem class_16_31847 :
    boundedSieve 434 1000 8 16 31847 = true :=
  boundedSieve_of_children class_17_31847 class_17_97383

private theorem class_16_64615 :
    boundedSieve 434 1000 8 16 64615 = true :=
  boundedSieve_of_children class_17_64615 class_17_130151

private theorem class_15_31847 :
    boundedSieve 434 1000 9 15 31847 = true :=
  boundedSieve_of_children class_16_31847 class_16_64615

private theorem class_14_15463 :
    boundedSieve 434 1000 10 14 15463 = true :=
  boundedSieve_of_children class_15_15463 class_15_31847

private theorem class_13_7271 :
    boundedSieve 434 1000 11 13 7271 = true :=
  boundedSieve_of_children class_14_7271 class_14_15463

private theorem class_12_3175 :
    boundedSieve 434 1000 12 12 3175 = true :=
  boundedSieve_of_children class_13_3175 class_13_7271

private theorem class_11_1127 :
    boundedSieve 434 1000 13 11 1127 = true :=
  boundedSieve_of_children class_12_1127 class_12_3175

private theorem class_10_103 :
    boundedSieve 434 1000 14 10 103 = true :=
  boundedSieve_of_children class_11_103 class_11_1127

private theorem class_16_111 :
    boundedSieve 434 1000 8 16 111 = true :=
  boundedSieve_of_children class_17_111 class_17_65647

private theorem class_16_32879 :
    boundedSieve 434 1000 8 16 32879 = true :=
  boundedSieve_of_children class_17_32879 class_17_98415

private theorem class_15_111 :
    boundedSieve 434 1000 9 15 111 = true :=
  boundedSieve_of_children class_16_111 class_16_32879

private theorem class_16_16495 :
    boundedSieve 434 1000 8 16 16495 = true :=
  boundedSieve_of_children class_17_16495 class_17_82031

private theorem class_16_49263 :
    boundedSieve 434 1000 8 16 49263 = true :=
  boundedSieve_of_children class_17_49263 class_17_114799

private theorem class_15_16495 :
    boundedSieve 434 1000 9 15 16495 = true :=
  boundedSieve_of_children class_16_16495 class_16_49263

private theorem class_14_111 :
    boundedSieve 434 1000 10 14 111 = true :=
  boundedSieve_of_children class_15_111 class_15_16495

private theorem class_16_41071 :
    boundedSieve 434 1000 8 16 41071 = true :=
  boundedSieve_of_children class_17_41071 class_17_106607

private theorem class_15_8303 :
    boundedSieve 434 1000 9 15 8303 = true :=
  boundedSieve_of_children class_16_8303 class_16_41071

private theorem class_16_24687 :
    boundedSieve 434 1000 8 16 24687 = true :=
  boundedSieve_of_children class_17_24687 class_17_90223

private theorem class_16_57455 :
    boundedSieve 434 1000 8 16 57455 = true :=
  boundedSieve_of_children class_17_57455 class_17_122991

private theorem class_15_24687 :
    boundedSieve 434 1000 9 15 24687 = true :=
  boundedSieve_of_children class_16_24687 class_16_57455

private theorem class_14_8303 :
    boundedSieve 434 1000 10 14 8303 = true :=
  boundedSieve_of_children class_15_8303 class_15_24687

private theorem class_13_111 :
    boundedSieve 434 1000 11 13 111 = true :=
  boundedSieve_of_children class_14_111 class_14_8303

private theorem class_16_4207 :
    boundedSieve 434 1000 8 16 4207 = true :=
  boundedSieve_of_children class_17_4207 class_17_69743

private theorem class_15_4207 :
    boundedSieve 434 1000 9 15 4207 = true :=
  boundedSieve_of_children class_16_4207 class_16_36975

private theorem class_14_4207 :
    boundedSieve 434 1000 10 14 4207 = true :=
  boundedSieve_of_children class_15_4207 class_15_20591

private theorem class_16_12399 :
    boundedSieve 434 1000 8 16 12399 = true :=
  boundedSieve_of_children class_17_12399 class_17_77935

private theorem class_16_45167 :
    boundedSieve 434 1000 8 16 45167 = true :=
  boundedSieve_of_children class_17_45167 class_17_110703

private theorem class_15_12399 :
    boundedSieve 434 1000 9 15 12399 = true :=
  boundedSieve_of_children class_16_12399 class_16_45167

private theorem class_16_28783 :
    boundedSieve 434 1000 8 16 28783 = true :=
  boundedSieve_of_children class_17_28783 class_17_94319

private theorem class_15_28783 :
    boundedSieve 434 1000 9 15 28783 = true :=
  boundedSieve_of_children class_16_28783 class_16_61551

private theorem class_14_12399 :
    boundedSieve 434 1000 10 14 12399 = true :=
  boundedSieve_of_children class_15_12399 class_15_28783

private theorem class_13_4207 :
    boundedSieve 434 1000 11 13 4207 = true :=
  boundedSieve_of_children class_14_4207 class_14_12399

private theorem class_12_111 :
    boundedSieve 434 1000 12 12 111 = true :=
  boundedSieve_of_children class_13_111 class_13_4207

private theorem class_16_18543 :
    boundedSieve 434 1000 8 16 18543 = true :=
  boundedSieve_of_children class_17_18543 class_17_84079

private theorem class_15_18543 :
    boundedSieve 434 1000 9 15 18543 = true :=
  boundedSieve_of_children class_16_18543 class_16_51311

private theorem class_14_2159 :
    boundedSieve 434 1000 10 14 2159 = true :=
  boundedSieve_of_children class_15_2159 class_15_18543

private theorem class_16_43119 :
    boundedSieve 434 1000 8 16 43119 = true :=
  boundedSieve_of_children class_17_43119 class_17_108655

private theorem class_15_10351 :
    boundedSieve 434 1000 9 15 10351 = true :=
  boundedSieve_of_children class_16_10351 class_16_43119

private theorem class_16_26735 :
    boundedSieve 434 1000 8 16 26735 = true :=
  boundedSieve_of_children class_17_26735 class_17_92271

private theorem class_16_59503 :
    boundedSieve 434 1000 8 16 59503 = true :=
  boundedSieve_of_children class_17_59503 class_17_125039

private theorem class_15_26735 :
    boundedSieve 434 1000 9 15 26735 = true :=
  boundedSieve_of_children class_16_26735 class_16_59503

private theorem class_14_10351 :
    boundedSieve 434 1000 10 14 10351 = true :=
  boundedSieve_of_children class_15_10351 class_15_26735

private theorem class_13_2159 :
    boundedSieve 434 1000 11 13 2159 = true :=
  boundedSieve_of_children class_14_2159 class_14_10351

private theorem class_16_47215 :
    boundedSieve 434 1000 8 16 47215 = true :=
  boundedSieve_of_children class_17_47215 class_17_112751

private theorem class_15_14447 :
    boundedSieve 434 1000 9 15 14447 = true :=
  boundedSieve_of_children class_16_14447 class_16_47215

private theorem class_14_14447 :
    boundedSieve 434 1000 10 14 14447 = true :=
  boundedSieve_of_children class_15_14447 class_15_30831

private theorem class_13_6255 :
    boundedSieve 434 1000 11 13 6255 = true :=
  boundedSieve_of_children class_14_6255 class_14_14447

private theorem class_12_2159 :
    boundedSieve 434 1000 12 12 2159 = true :=
  boundedSieve_of_children class_13_2159 class_13_6255

private theorem class_11_111 :
    boundedSieve 434 1000 13 11 111 = true :=
  boundedSieve_of_children class_12_111 class_12_2159

private theorem class_16_13423 :
    boundedSieve 434 1000 8 16 13423 = true :=
  boundedSieve_of_children class_17_13423 class_17_78959

private theorem class_15_13423 :
    boundedSieve 434 1000 9 15 13423 = true :=
  boundedSieve_of_children class_16_13423 class_16_46191

private theorem class_14_13423 :
    boundedSieve 434 1000 10 14 13423 = true :=
  boundedSieve_of_children class_15_13423 class_15_29807

private theorem class_13_5231 :
    boundedSieve 434 1000 11 13 5231 = true :=
  boundedSieve_of_children class_14_5231 class_14_13423

private theorem class_12_1135 :
    boundedSieve 434 1000 12 12 1135 = true :=
  boundedSieve_of_children class_13_1135 class_13_5231

private theorem class_16_35951 :
    boundedSieve 434 1000 8 16 35951 = true :=
  boundedSieve_of_children class_17_35951 class_17_101487

private theorem class_15_3183 :
    boundedSieve 434 1000 9 15 3183 = true :=
  boundedSieve_of_children class_16_3183 class_16_35951

private theorem class_14_3183 :
    boundedSieve 434 1000 10 14 3183 = true :=
  boundedSieve_of_children class_15_3183 class_15_19567

private theorem class_13_3183 :
    boundedSieve 434 1000 11 13 3183 = true :=
  boundedSieve_of_children class_14_3183 class_14_11375

private theorem class_16_7279 :
    boundedSieve 434 1000 8 16 7279 = true :=
  boundedSieve_of_children class_17_7279 class_17_72815

private theorem class_15_7279 :
    boundedSieve 434 1000 9 15 7279 = true :=
  boundedSieve_of_children class_16_7279 class_16_40047

private theorem class_14_7279 :
    boundedSieve 434 1000 10 14 7279 = true :=
  boundedSieve_of_children class_15_7279 class_15_23663

private theorem class_16_15471 :
    boundedSieve 434 1000 8 16 15471 = true :=
  boundedSieve_of_children class_17_15471 class_17_81007

private theorem class_16_48239 :
    boundedSieve 434 1000 8 16 48239 = true :=
  boundedSieve_of_children class_17_48239 class_17_113775

private theorem class_15_15471 :
    boundedSieve 434 1000 9 15 15471 = true :=
  boundedSieve_of_children class_16_15471 class_16_48239

private theorem class_16_31855 :
    boundedSieve 434 1000 8 16 31855 = true :=
  boundedSieve_of_children class_17_31855 class_17_97391

private theorem class_15_31855 :
    boundedSieve 434 1000 9 15 31855 = true :=
  boundedSieve_of_children class_16_31855 class_16_64623

private theorem class_14_15471 :
    boundedSieve 434 1000 10 14 15471 = true :=
  boundedSieve_of_children class_15_15471 class_15_31855

private theorem class_13_7279 :
    boundedSieve 434 1000 11 13 7279 = true :=
  boundedSieve_of_children class_14_7279 class_14_15471

private theorem class_12_3183 :
    boundedSieve 434 1000 12 12 3183 = true :=
  boundedSieve_of_children class_13_3183 class_13_7279

private theorem class_11_1135 :
    boundedSieve 434 1000 13 11 1135 = true :=
  boundedSieve_of_children class_12_1135 class_12_3183

private theorem class_10_111 :
    boundedSieve 434 1000 14 10 111 = true :=
  boundedSieve_of_children class_11_111 class_11_1135

private theorem singleton_96 : kallFrom (boundedSieve 434 1000 14 10) 96 1 = true :=
  kallFrom_single class_10_96

private theorem singleton_97 : kallFrom (boundedSieve 434 1000 14 10) 97 1 = true :=
  kallFrom_single class_10_97

private theorem range_96_98 : kallFrom (boundedSieve 434 1000 14 10) 96 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_96 singleton_97

private theorem singleton_98 : kallFrom (boundedSieve 434 1000 14 10) 98 1 = true :=
  kallFrom_single class_10_98

private theorem singleton_99 : kallFrom (boundedSieve 434 1000 14 10) 99 1 = true :=
  kallFrom_single class_10_99

private theorem range_98_100 : kallFrom (boundedSieve 434 1000 14 10) 98 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_98 singleton_99

private theorem range_96_100 : kallFrom (boundedSieve 434 1000 14 10) 96 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_96_98 range_98_100

private theorem singleton_100 : kallFrom (boundedSieve 434 1000 14 10) 100 1 = true :=
  kallFrom_single class_10_100

private theorem singleton_101 : kallFrom (boundedSieve 434 1000 14 10) 101 1 = true :=
  kallFrom_single class_10_101

private theorem range_100_102 : kallFrom (boundedSieve 434 1000 14 10) 100 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_100 singleton_101

private theorem singleton_102 : kallFrom (boundedSieve 434 1000 14 10) 102 1 = true :=
  kallFrom_single class_10_102

private theorem singleton_103 : kallFrom (boundedSieve 434 1000 14 10) 103 1 = true :=
  kallFrom_single class_10_103

private theorem range_102_104 : kallFrom (boundedSieve 434 1000 14 10) 102 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_102 singleton_103

private theorem range_100_104 : kallFrom (boundedSieve 434 1000 14 10) 100 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_100_102 range_102_104

private theorem range_96_104 : kallFrom (boundedSieve 434 1000 14 10) 96 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_96_100 range_100_104

private theorem singleton_104 : kallFrom (boundedSieve 434 1000 14 10) 104 1 = true :=
  kallFrom_single class_10_104

private theorem singleton_105 : kallFrom (boundedSieve 434 1000 14 10) 105 1 = true :=
  kallFrom_single class_10_105

private theorem range_104_106 : kallFrom (boundedSieve 434 1000 14 10) 104 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_104 singleton_105

private theorem singleton_106 : kallFrom (boundedSieve 434 1000 14 10) 106 1 = true :=
  kallFrom_single class_10_106

private theorem singleton_107 : kallFrom (boundedSieve 434 1000 14 10) 107 1 = true :=
  kallFrom_single class_10_107

private theorem range_106_108 : kallFrom (boundedSieve 434 1000 14 10) 106 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_106 singleton_107

private theorem range_104_108 : kallFrom (boundedSieve 434 1000 14 10) 104 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_104_106 range_106_108

private theorem singleton_108 : kallFrom (boundedSieve 434 1000 14 10) 108 1 = true :=
  kallFrom_single class_10_108

private theorem singleton_109 : kallFrom (boundedSieve 434 1000 14 10) 109 1 = true :=
  kallFrom_single class_10_109

private theorem range_108_110 : kallFrom (boundedSieve 434 1000 14 10) 108 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_108 singleton_109

private theorem singleton_110 : kallFrom (boundedSieve 434 1000 14 10) 110 1 = true :=
  kallFrom_single class_10_110

private theorem singleton_111 : kallFrom (boundedSieve 434 1000 14 10) 111 1 = true :=
  kallFrom_single class_10_111

private theorem range_110_112 : kallFrom (boundedSieve 434 1000 14 10) 110 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_110 singleton_111

private theorem range_108_112 : kallFrom (boundedSieve 434 1000 14 10) 108 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_108_110 range_110_112

private theorem range_104_112 : kallFrom (boundedSieve 434 1000 14 10) 104 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_104_108 range_108_112

private theorem range_96_112 : kallFrom (boundedSieve 434 1000 14 10) 96 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_96_104 range_104_112

theorem block_96_112 : kallFrom (boundedSieve 434 1000 14 10) 96 16 = true := range_96_112

end Collatz.Certificate
