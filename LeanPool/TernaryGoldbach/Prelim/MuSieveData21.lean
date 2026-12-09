/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part080At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part080At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part080At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part080At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part080At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part081At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part081At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part081At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part081At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part081At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part082At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part082At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part082At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part082At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part082At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part083At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part083At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part083At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part083At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part083At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk80 : RangeCertificate 64218436 904 65037636 1656 :=
  RangeCertificate.append (rangeCertificate_of_walk witness80Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness80Part8) <|
  rangeCertificate_of_walk witness80Part9

theorem chunk81 : RangeCertificate 65037636 1656 65856836 1866 :=
  RangeCertificate.append (rangeCertificate_of_walk witness81Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness81Part8) <|
  rangeCertificate_of_walk witness81Part9

theorem chunk82 : RangeCertificate 65856836 1866 66676036 90 :=
  RangeCertificate.append (rangeCertificate_of_walk witness82Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness82Part8) <|
  rangeCertificate_of_walk witness82Part9

theorem chunk83 : RangeCertificate 66676036 90 67495236 (-627) :=
  RangeCertificate.append (rangeCertificate_of_walk witness83Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness83Part8) <|
  rangeCertificate_of_walk witness83Part9

end TernaryGoldbach.Prelim.MuSieve
