/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2252
public import LeanPool.Collatz.Certificate.Sieve.Replay2253
public import LeanPool.Collatz.Certificate.Sieve.Replay2254
public import LeanPool.Collatz.Certificate.Sieve.Replay2255
public import LeanPool.Collatz.Certificate.Sieve.Replay2256
public import LeanPool.Collatz.Certificate.Sieve.Replay2257
public import LeanPool.Collatz.Certificate.Sieve.Replay2258
public import LeanPool.Collatz.Certificate.Sieve.Replay2259
public import LeanPool.Collatz.Certificate.Sieve.Replay2260
public import LeanPool.Collatz.Certificate.Sieve.Replay2261
public import LeanPool.Collatz.Certificate.Sieve.Replay2262
public import LeanPool.Collatz.Certificate.Sieve.Replay2263
public import LeanPool.Collatz.Certificate.Sieve.Replay2264
public import LeanPool.Collatz.Certificate.Sieve.Replay2265
public import LeanPool.Collatz.Certificate.Sieve.Replay2266
public import LeanPool.Collatz.Certificate.Sieve.Replay2267
public import LeanPool.Collatz.Certificate.Sieve.Replay2268
public import LeanPool.Collatz.Certificate.Sieve.Replay2269
public import LeanPool.Collatz.Certificate.Sieve.Replay2270
public import LeanPool.Collatz.Certificate.Sieve.Replay2271
public import LeanPool.Collatz.Certificate.Sieve.Replay2272
public import LeanPool.Collatz.Certificate.Sieve.Replay2273
public import LeanPool.Collatz.Certificate.Sieve.Replay2274
public import LeanPool.Collatz.Certificate.Sieve.Replay2275
public import LeanPool.Collatz.Certificate.Sieve.Replay2276
public import LeanPool.Collatz.Certificate.Sieve.Replay2277
public import LeanPool.Collatz.Certificate.Sieve.Replay2278
public import LeanPool.Collatz.Certificate.Sieve.Replay2279
public import LeanPool.Collatz.Certificate.Sieve.Replay2280
public import LeanPool.Collatz.Certificate.Sieve.Replay2281
public import LeanPool.Collatz.Certificate.Sieve.Replay2282
public import LeanPool.Collatz.Certificate.Sieve.Replay2283
public import LeanPool.Collatz.Certificate.Sieve.Replay2284
public import LeanPool.Collatz.Certificate.Sieve.Replay2285
public import LeanPool.Collatz.Certificate.Sieve.Replay2286
public import LeanPool.Collatz.Certificate.Sieve.Replay2287
public import LeanPool.Collatz.Certificate.Sieve.Replay2288
public import LeanPool.Collatz.Certificate.Sieve.Replay2289
public import LeanPool.Collatz.Certificate.Sieve.Replay2290
public import LeanPool.Collatz.Certificate.Sieve.Replay2291
public import LeanPool.Collatz.Certificate.Sieve.Replay2292
public import LeanPool.Collatz.Certificate.Sieve.Replay2293
public import LeanPool.Collatz.Certificate.Sieve.Replay2294
public import LeanPool.Collatz.Certificate.Sieve.Replay2295
public import LeanPool.Collatz.Certificate.Sieve.Replay2296
public import LeanPool.Collatz.Certificate.Sieve.Replay2297
public import LeanPool.Collatz.Certificate.Sieve.Replay2298
public import LeanPool.Collatz.Certificate.Sieve.Replay2299

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_959 :
    boundedSieve 434 1000 8 16 959 = true :=
  boundedSieve_of_children class_17_959 class_17_66495

private theorem class_16_33727 :
    boundedSieve 434 1000 8 16 33727 = true :=
  boundedSieve_of_children class_17_33727 class_17_99263

private theorem class_15_959 :
    boundedSieve 434 1000 9 15 959 = true :=
  boundedSieve_of_children class_16_959 class_16_33727

private theorem class_16_50111 :
    boundedSieve 434 1000 8 16 50111 = true :=
  boundedSieve_of_children class_17_50111 class_17_115647

private theorem class_15_17343 :
    boundedSieve 434 1000 9 15 17343 = true :=
  boundedSieve_of_children class_16_17343 class_16_50111

private theorem class_14_959 :
    boundedSieve 434 1000 10 14 959 = true :=
  boundedSieve_of_children class_15_959 class_15_17343

private theorem class_16_9151 :
    boundedSieve 434 1000 8 16 9151 = true :=
  boundedSieve_of_children class_17_9151 class_17_74687

private theorem class_16_41919 :
    boundedSieve 434 1000 8 16 41919 = true :=
  boundedSieve_of_children class_17_41919 class_17_107455

private theorem class_15_9151 :
    boundedSieve 434 1000 9 15 9151 = true :=
  boundedSieve_of_children class_16_9151 class_16_41919

private theorem class_16_25535 :
    boundedSieve 434 1000 8 16 25535 = true :=
  boundedSieve_of_children class_17_25535 class_17_91071

private theorem class_16_58303 :
    boundedSieve 434 1000 8 16 58303 = true :=
  boundedSieve_of_children class_17_58303 class_17_123839

private theorem class_15_25535 :
    boundedSieve 434 1000 9 15 25535 = true :=
  boundedSieve_of_children class_16_25535 class_16_58303

private theorem class_14_9151 :
    boundedSieve 434 1000 10 14 9151 = true :=
  boundedSieve_of_children class_15_9151 class_15_25535

private theorem class_13_959 :
    boundedSieve 434 1000 11 13 959 = true :=
  boundedSieve_of_children class_14_959 class_14_9151

private theorem class_16_37823 :
    boundedSieve 434 1000 8 16 37823 = true :=
  boundedSieve_of_children class_17_37823 class_17_103359

private theorem class_15_5055 :
    boundedSieve 434 1000 9 15 5055 = true :=
  boundedSieve_of_children class_16_5055 class_16_37823

private theorem class_16_21439 :
    boundedSieve 434 1000 8 16 21439 = true :=
  boundedSieve_of_children class_17_21439 class_17_86975

private theorem class_16_54207 :
    boundedSieve 434 1000 8 16 54207 = true :=
  boundedSieve_of_children class_17_54207 class_17_119743

private theorem class_15_21439 :
    boundedSieve 434 1000 9 15 21439 = true :=
  boundedSieve_of_children class_16_21439 class_16_54207

private theorem class_14_5055 :
    boundedSieve 434 1000 10 14 5055 = true :=
  boundedSieve_of_children class_15_5055 class_15_21439

private theorem class_16_13247 :
    boundedSieve 434 1000 8 16 13247 = true :=
  boundedSieve_of_children class_17_13247 class_17_78783

private theorem class_15_13247 :
    boundedSieve 434 1000 9 15 13247 = true :=
  boundedSieve_of_children class_16_13247 class_16_46015

private theorem class_14_13247 :
    boundedSieve 434 1000 10 14 13247 = true :=
  boundedSieve_of_children class_15_13247 class_15_29631

private theorem class_13_5055 :
    boundedSieve 434 1000 11 13 5055 = true :=
  boundedSieve_of_children class_14_5055 class_14_13247

private theorem class_12_959 :
    boundedSieve 434 1000 12 12 959 = true :=
  boundedSieve_of_children class_13_959 class_13_5055

private theorem class_16_3007 :
    boundedSieve 434 1000 8 16 3007 = true :=
  boundedSieve_of_children class_17_3007 class_17_68543

private theorem class_16_35775 :
    boundedSieve 434 1000 8 16 35775 = true :=
  boundedSieve_of_children class_17_35775 class_17_101311

private theorem class_15_3007 :
    boundedSieve 434 1000 9 15 3007 = true :=
  boundedSieve_of_children class_16_3007 class_16_35775

private theorem class_16_52159 :
    boundedSieve 434 1000 8 16 52159 = true :=
  boundedSieve_of_children class_17_52159 class_17_117695

private theorem class_15_19391 :
    boundedSieve 434 1000 9 15 19391 = true :=
  boundedSieve_of_children class_16_19391 class_16_52159

private theorem class_14_3007 :
    boundedSieve 434 1000 10 14 3007 = true :=
  boundedSieve_of_children class_15_3007 class_15_19391

private theorem class_16_27583 :
    boundedSieve 434 1000 8 16 27583 = true :=
  boundedSieve_of_children class_17_27583 class_17_93119

private theorem class_15_27583 :
    boundedSieve 434 1000 9 15 27583 = true :=
  boundedSieve_of_children class_16_27583 class_16_60351

private theorem class_14_11199 :
    boundedSieve 434 1000 10 14 11199 = true :=
  boundedSieve_of_children class_15_11199 class_15_27583

private theorem class_13_3007 :
    boundedSieve 434 1000 11 13 3007 = true :=
  boundedSieve_of_children class_14_3007 class_14_11199

private theorem class_16_56255 :
    boundedSieve 434 1000 8 16 56255 = true :=
  boundedSieve_of_children class_17_56255 class_17_121791

private theorem class_15_23487 :
    boundedSieve 434 1000 9 15 23487 = true :=
  boundedSieve_of_children class_16_23487 class_16_56255

private theorem class_14_7103 :
    boundedSieve 434 1000 10 14 7103 = true :=
  boundedSieve_of_children class_15_7103 class_15_23487

private theorem class_13_7103 :
    boundedSieve 434 1000 11 13 7103 = true :=
  boundedSieve_of_children class_14_7103 class_14_15295

private theorem class_12_3007 :
    boundedSieve 434 1000 12 12 3007 = true :=
  boundedSieve_of_children class_13_3007 class_13_7103

private theorem class_11_959 :
    boundedSieve 434 1000 13 11 959 = true :=
  boundedSieve_of_children class_12_959 class_12_3007

private theorem class_16_22463 :
    boundedSieve 434 1000 8 16 22463 = true :=
  boundedSieve_of_children class_17_22463 class_17_87999

private theorem class_15_22463 :
    boundedSieve 434 1000 9 15 22463 = true :=
  boundedSieve_of_children class_16_22463 class_16_55231

private theorem class_14_6079 :
    boundedSieve 434 1000 10 14 6079 = true :=
  boundedSieve_of_children class_15_6079 class_15_22463

private theorem class_13_6079 :
    boundedSieve 434 1000 11 13 6079 = true :=
  boundedSieve_of_children class_14_6079 class_14_14271

private theorem class_12_1983 :
    boundedSieve 434 1000 12 12 1983 = true :=
  boundedSieve_of_children class_13_1983 class_13_6079

private theorem class_16_44991 :
    boundedSieve 434 1000 8 16 44991 = true :=
  boundedSieve_of_children class_17_44991 class_17_110527

private theorem class_15_12223 :
    boundedSieve 434 1000 9 15 12223 = true :=
  boundedSieve_of_children class_16_12223 class_16_44991

private theorem class_14_12223 :
    boundedSieve 434 1000 10 14 12223 = true :=
  boundedSieve_of_children class_15_12223 class_15_28607

private theorem class_13_4031 :
    boundedSieve 434 1000 11 13 4031 = true :=
  boundedSieve_of_children class_14_4031 class_14_12223

private theorem class_16_40895 :
    boundedSieve 434 1000 8 16 40895 = true :=
  boundedSieve_of_children class_17_40895 class_17_106431

private theorem class_15_8127 :
    boundedSieve 434 1000 9 15 8127 = true :=
  boundedSieve_of_children class_16_8127 class_16_40895

private theorem class_16_24511 :
    boundedSieve 434 1000 8 16 24511 = true :=
  boundedSieve_of_children class_17_24511 class_17_90047

private theorem class_16_57279 :
    boundedSieve 434 1000 8 16 57279 = true :=
  boundedSieve_of_children class_17_57279 class_17_122815

private theorem class_15_24511 :
    boundedSieve 434 1000 9 15 24511 = true :=
  boundedSieve_of_children class_16_24511 class_16_57279

private theorem class_14_8127 :
    boundedSieve 434 1000 10 14 8127 = true :=
  boundedSieve_of_children class_15_8127 class_15_24511

private theorem class_16_16319 :
    boundedSieve 434 1000 8 16 16319 = true :=
  boundedSieve_of_children class_17_16319 class_17_81855

private theorem class_15_16319 :
    boundedSieve 434 1000 9 15 16319 = true :=
  boundedSieve_of_children class_16_16319 class_16_49087

private theorem class_14_16319 :
    boundedSieve 434 1000 10 14 16319 = true :=
  boundedSieve_of_children class_15_16319 class_15_32703

private theorem class_13_8127 :
    boundedSieve 434 1000 11 13 8127 = true :=
  boundedSieve_of_children class_14_8127 class_14_16319

private theorem class_12_4031 :
    boundedSieve 434 1000 12 12 4031 = true :=
  boundedSieve_of_children class_13_4031 class_13_8127

private theorem class_11_1983 :
    boundedSieve 434 1000 13 11 1983 = true :=
  boundedSieve_of_children class_12_1983 class_12_4031

private theorem class_10_959 :
    boundedSieve 434 1000 14 10 959 = true :=
  boundedSieve_of_children class_11_959 class_11_1983

private theorem singleton_944 : kallFrom (boundedSieve 434 1000 14 10) 944 1 = true :=
  kallFrom_single class_10_944

private theorem singleton_945 : kallFrom (boundedSieve 434 1000 14 10) 945 1 = true :=
  kallFrom_single class_10_945

private theorem range_944_946 : kallFrom (boundedSieve 434 1000 14 10) 944 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_944 singleton_945

private theorem singleton_946 : kallFrom (boundedSieve 434 1000 14 10) 946 1 = true :=
  kallFrom_single class_10_946

private theorem singleton_947 : kallFrom (boundedSieve 434 1000 14 10) 947 1 = true :=
  kallFrom_single class_10_947

private theorem range_946_948 : kallFrom (boundedSieve 434 1000 14 10) 946 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_946 singleton_947

private theorem range_944_948 : kallFrom (boundedSieve 434 1000 14 10) 944 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_944_946 range_946_948

private theorem singleton_948 : kallFrom (boundedSieve 434 1000 14 10) 948 1 = true :=
  kallFrom_single class_10_948

private theorem singleton_949 : kallFrom (boundedSieve 434 1000 14 10) 949 1 = true :=
  kallFrom_single class_10_949

private theorem range_948_950 : kallFrom (boundedSieve 434 1000 14 10) 948 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_948 singleton_949

private theorem singleton_950 : kallFrom (boundedSieve 434 1000 14 10) 950 1 = true :=
  kallFrom_single class_10_950

private theorem singleton_951 : kallFrom (boundedSieve 434 1000 14 10) 951 1 = true :=
  kallFrom_single class_10_951

private theorem range_950_952 : kallFrom (boundedSieve 434 1000 14 10) 950 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_950 singleton_951

private theorem range_948_952 : kallFrom (boundedSieve 434 1000 14 10) 948 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_948_950 range_950_952

private theorem range_944_952 : kallFrom (boundedSieve 434 1000 14 10) 944 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_944_948 range_948_952

private theorem singleton_952 : kallFrom (boundedSieve 434 1000 14 10) 952 1 = true :=
  kallFrom_single class_10_952

private theorem singleton_953 : kallFrom (boundedSieve 434 1000 14 10) 953 1 = true :=
  kallFrom_single class_10_953

private theorem range_952_954 : kallFrom (boundedSieve 434 1000 14 10) 952 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_952 singleton_953

private theorem singleton_954 : kallFrom (boundedSieve 434 1000 14 10) 954 1 = true :=
  kallFrom_single class_10_954

private theorem singleton_955 : kallFrom (boundedSieve 434 1000 14 10) 955 1 = true :=
  kallFrom_single class_10_955

private theorem range_954_956 : kallFrom (boundedSieve 434 1000 14 10) 954 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_954 singleton_955

private theorem range_952_956 : kallFrom (boundedSieve 434 1000 14 10) 952 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_952_954 range_954_956

private theorem singleton_956 : kallFrom (boundedSieve 434 1000 14 10) 956 1 = true :=
  kallFrom_single class_10_956

private theorem singleton_957 : kallFrom (boundedSieve 434 1000 14 10) 957 1 = true :=
  kallFrom_single class_10_957

private theorem range_956_958 : kallFrom (boundedSieve 434 1000 14 10) 956 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_956 singleton_957

private theorem singleton_958 : kallFrom (boundedSieve 434 1000 14 10) 958 1 = true :=
  kallFrom_single class_10_958

private theorem singleton_959 : kallFrom (boundedSieve 434 1000 14 10) 959 1 = true :=
  kallFrom_single class_10_959

private theorem range_958_960 : kallFrom (boundedSieve 434 1000 14 10) 958 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_958 singleton_959

private theorem range_956_960 : kallFrom (boundedSieve 434 1000 14 10) 956 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_956_958 range_958_960

private theorem range_952_960 : kallFrom (boundedSieve 434 1000 14 10) 952 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_952_956 range_956_960

private theorem range_944_960 : kallFrom (boundedSieve 434 1000 14 10) 944 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_944_952 range_952_960

theorem block_944_960 : kallFrom (boundedSieve 434 1000 14 10) 944 16 = true := range_944_960

end Collatz.Certificate
