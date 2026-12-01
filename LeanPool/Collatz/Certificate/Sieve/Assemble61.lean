/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.Interval
public import LeanPool.Collatz.Certificate.Sieve.Replay2299
public import LeanPool.Collatz.Certificate.Sieve.Replay2300
public import LeanPool.Collatz.Certificate.Sieve.Replay2301
public import LeanPool.Collatz.Certificate.Sieve.Replay2302
public import LeanPool.Collatz.Certificate.Sieve.Replay2303
public import LeanPool.Collatz.Certificate.Sieve.Replay2304
public import LeanPool.Collatz.Certificate.Sieve.Replay2305
public import LeanPool.Collatz.Certificate.Sieve.Replay2306
public import LeanPool.Collatz.Certificate.Sieve.Replay2307
public import LeanPool.Collatz.Certificate.Sieve.Replay2308
public import LeanPool.Collatz.Certificate.Sieve.Replay2309
public import LeanPool.Collatz.Certificate.Sieve.Replay2310
public import LeanPool.Collatz.Certificate.Sieve.Replay2311
public import LeanPool.Collatz.Certificate.Sieve.Replay2312
public import LeanPool.Collatz.Certificate.Sieve.Replay2313
public import LeanPool.Collatz.Certificate.Sieve.Replay2314
public import LeanPool.Collatz.Certificate.Sieve.Replay2315
public import LeanPool.Collatz.Certificate.Sieve.Replay2316
public import LeanPool.Collatz.Certificate.Sieve.Replay2317

/-! # Combine the checked residue classes in a block -/

public section

namespace Collatz.Certificate

private theorem class_16_33759 :
    boundedSieve 434 1000 8 16 33759 = true :=
  boundedSieve_of_children class_17_33759 class_17_99295

private theorem class_15_991 :
    boundedSieve 434 1000 9 15 991 = true :=
  boundedSieve_of_children class_16_991 class_16_33759

private theorem class_14_991 :
    boundedSieve 434 1000 10 14 991 = true :=
  boundedSieve_of_children class_15_991 class_15_17375

private theorem class_16_9183 :
    boundedSieve 434 1000 8 16 9183 = true :=
  boundedSieve_of_children class_17_9183 class_17_74719

private theorem class_16_41951 :
    boundedSieve 434 1000 8 16 41951 = true :=
  boundedSieve_of_children class_17_41951 class_17_107487

private theorem class_15_9183 :
    boundedSieve 434 1000 9 15 9183 = true :=
  boundedSieve_of_children class_16_9183 class_16_41951

private theorem class_16_58335 :
    boundedSieve 434 1000 8 16 58335 = true :=
  boundedSieve_of_children class_17_58335 class_17_123871

private theorem class_15_25567 :
    boundedSieve 434 1000 9 15 25567 = true :=
  boundedSieve_of_children class_16_25567 class_16_58335

private theorem class_14_9183 :
    boundedSieve 434 1000 10 14 9183 = true :=
  boundedSieve_of_children class_15_9183 class_15_25567

private theorem class_13_991 :
    boundedSieve 434 1000 11 13 991 = true :=
  boundedSieve_of_children class_14_991 class_14_9183

private theorem class_16_62431 :
    boundedSieve 434 1000 8 16 62431 = true :=
  boundedSieve_of_children class_17_62431 class_17_127967

private theorem class_15_29663 :
    boundedSieve 434 1000 9 15 29663 = true :=
  boundedSieve_of_children class_16_29663 class_16_62431

private theorem class_14_13279 :
    boundedSieve 434 1000 10 14 13279 = true :=
  boundedSieve_of_children class_15_13279 class_15_29663

private theorem class_13_5087 :
    boundedSieve 434 1000 11 13 5087 = true :=
  boundedSieve_of_children class_14_5087 class_14_13279

private theorem class_12_991 :
    boundedSieve 434 1000 12 12 991 = true :=
  boundedSieve_of_children class_13_991 class_13_5087

private theorem class_16_39903 :
    boundedSieve 434 1000 8 16 39903 = true :=
  boundedSieve_of_children class_17_39903 class_17_105439

private theorem class_15_7135 :
    boundedSieve 434 1000 9 15 7135 = true :=
  boundedSieve_of_children class_16_7135 class_16_39903

private theorem class_14_7135 :
    boundedSieve 434 1000 10 14 7135 = true :=
  boundedSieve_of_children class_15_7135 class_15_23519

private theorem class_13_7135 :
    boundedSieve 434 1000 11 13 7135 = true :=
  boundedSieve_of_children class_14_7135 class_14_15327

private theorem class_12_3039 :
    boundedSieve 434 1000 12 12 3039 = true :=
  boundedSieve_of_children class_13_3039 class_13_7135

private theorem class_11_991 :
    boundedSieve 434 1000 13 11 991 = true :=
  boundedSieve_of_children class_12_991 class_12_3039

private theorem class_16_6111 :
    boundedSieve 434 1000 8 16 6111 = true :=
  boundedSieve_of_children class_17_6111 class_17_71647

private theorem class_15_6111 :
    boundedSieve 434 1000 9 15 6111 = true :=
  boundedSieve_of_children class_16_6111 class_16_38879

private theorem class_14_6111 :
    boundedSieve 434 1000 10 14 6111 = true :=
  boundedSieve_of_children class_15_6111 class_15_22495

private theorem class_13_6111 :
    boundedSieve 434 1000 11 13 6111 = true :=
  boundedSieve_of_children class_14_6111 class_14_14303

private theorem class_12_2015 :
    boundedSieve 434 1000 12 12 2015 = true :=
  boundedSieve_of_children class_13_2015 class_13_6111

private theorem class_11_2015 :
    boundedSieve 434 1000 13 11 2015 = true :=
  boundedSieve_of_children class_12_2015 class_12_4063

private theorem class_10_991 :
    boundedSieve 434 1000 14 10 991 = true :=
  boundedSieve_of_children class_11_991 class_11_2015

private theorem singleton_976 : kallFrom (boundedSieve 434 1000 14 10) 976 1 = true :=
  kallFrom_single class_10_976

private theorem singleton_977 : kallFrom (boundedSieve 434 1000 14 10) 977 1 = true :=
  kallFrom_single class_10_977

private theorem range_976_978 : kallFrom (boundedSieve 434 1000 14 10) 976 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_976 singleton_977

private theorem singleton_978 : kallFrom (boundedSieve 434 1000 14 10) 978 1 = true :=
  kallFrom_single class_10_978

private theorem singleton_979 : kallFrom (boundedSieve 434 1000 14 10) 979 1 = true :=
  kallFrom_single class_10_979

private theorem range_978_980 : kallFrom (boundedSieve 434 1000 14 10) 978 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_978 singleton_979

private theorem range_976_980 : kallFrom (boundedSieve 434 1000 14 10) 976 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_976_978 range_978_980

private theorem singleton_980 : kallFrom (boundedSieve 434 1000 14 10) 980 1 = true :=
  kallFrom_single class_10_980

private theorem singleton_981 : kallFrom (boundedSieve 434 1000 14 10) 981 1 = true :=
  kallFrom_single class_10_981

private theorem range_980_982 : kallFrom (boundedSieve 434 1000 14 10) 980 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_980 singleton_981

private theorem singleton_982 : kallFrom (boundedSieve 434 1000 14 10) 982 1 = true :=
  kallFrom_single class_10_982

private theorem singleton_983 : kallFrom (boundedSieve 434 1000 14 10) 983 1 = true :=
  kallFrom_single class_10_983

private theorem range_982_984 : kallFrom (boundedSieve 434 1000 14 10) 982 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_982 singleton_983

private theorem range_980_984 : kallFrom (boundedSieve 434 1000 14 10) 980 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_980_982 range_982_984

private theorem range_976_984 : kallFrom (boundedSieve 434 1000 14 10) 976 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_976_980 range_980_984

private theorem singleton_984 : kallFrom (boundedSieve 434 1000 14 10) 984 1 = true :=
  kallFrom_single class_10_984

private theorem singleton_985 : kallFrom (boundedSieve 434 1000 14 10) 985 1 = true :=
  kallFrom_single class_10_985

private theorem range_984_986 : kallFrom (boundedSieve 434 1000 14 10) 984 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_984 singleton_985

private theorem singleton_986 : kallFrom (boundedSieve 434 1000 14 10) 986 1 = true :=
  kallFrom_single class_10_986

private theorem singleton_987 : kallFrom (boundedSieve 434 1000 14 10) 987 1 = true :=
  kallFrom_single class_10_987

private theorem range_986_988 : kallFrom (boundedSieve 434 1000 14 10) 986 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_986 singleton_987

private theorem range_984_988 : kallFrom (boundedSieve 434 1000 14 10) 984 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_984_986 range_986_988

private theorem singleton_988 : kallFrom (boundedSieve 434 1000 14 10) 988 1 = true :=
  kallFrom_single class_10_988

private theorem singleton_989 : kallFrom (boundedSieve 434 1000 14 10) 989 1 = true :=
  kallFrom_single class_10_989

private theorem range_988_990 : kallFrom (boundedSieve 434 1000 14 10) 988 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_988 singleton_989

private theorem singleton_990 : kallFrom (boundedSieve 434 1000 14 10) 990 1 = true :=
  kallFrom_single class_10_990

private theorem singleton_991 : kallFrom (boundedSieve 434 1000 14 10) 991 1 = true :=
  kallFrom_single class_10_991

private theorem range_990_992 : kallFrom (boundedSieve 434 1000 14 10) 990 2 = true :=
  kallFrom_append (l1 := 1) (l2 := 1) singleton_990 singleton_991

private theorem range_988_992 : kallFrom (boundedSieve 434 1000 14 10) 988 4 = true :=
  kallFrom_append (l1 := 2) (l2 := 2) range_988_990 range_990_992

private theorem range_984_992 : kallFrom (boundedSieve 434 1000 14 10) 984 8 = true :=
  kallFrom_append (l1 := 4) (l2 := 4) range_984_988 range_988_992

private theorem range_976_992 : kallFrom (boundedSieve 434 1000 14 10) 976 16 = true :=
  kallFrom_append (l1 := 8) (l2 := 8) range_976_984 range_984_992

theorem block_976_992 : kallFrom (boundedSieve 434 1000 14 10) 976 16 = true := range_976_992

end Collatz.Certificate
