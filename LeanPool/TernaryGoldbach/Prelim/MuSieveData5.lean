/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part016At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part016At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part016At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part016At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part016At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part017At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part017At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part017At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part017At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part017At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part018At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part018At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part018At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part018At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part018At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part019At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part019At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part019At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part019At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part019At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk16 : RangeCertificate 12184696 (-646) 12888117 (-1335) :=
  RangeCertificate.append (rangeCertificate_of_walk witness16Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness16Part8) <|
  rangeCertificate_of_walk witness16Part9

theorem chunk17 : RangeCertificate 12888117 (-1335) 13652680 (-261) :=
  RangeCertificate.append (rangeCertificate_of_walk witness17Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness17Part8) <|
  rangeCertificate_of_walk witness17Part9

theorem chunk18 : RangeCertificate 13652680 (-261) 14467293 256 :=
  RangeCertificate.append (rangeCertificate_of_walk witness18Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness18Part8) <|
  rangeCertificate_of_walk witness18Part9

theorem chunk19 : RangeCertificate 14467293 256 15286493 532 :=
  RangeCertificate.append (rangeCertificate_of_walk witness19Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness19Part8) <|
  rangeCertificate_of_walk witness19Part9

end TernaryGoldbach.Prelim.MuSieve
