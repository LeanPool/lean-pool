/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part052At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part052At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part052At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part052At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part052At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part053At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part053At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part053At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part053At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part053At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part054At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part054At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part054At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part054At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part054At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part055At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part055At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part055At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part055At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part055At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk52 : RangeCertificate 41280836 (-651) 42100036 19 :=
  RangeCertificate.append (rangeCertificate_of_walk witness52Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness52Part8) <|
  rangeCertificate_of_walk witness52Part9

theorem chunk53 : RangeCertificate 42100036 19 42919236 (-220) :=
  RangeCertificate.append (rangeCertificate_of_walk witness53Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness53Part8) <|
  rangeCertificate_of_walk witness53Part9

theorem chunk54 : RangeCertificate 42919236 (-220) 43738436 487 :=
  RangeCertificate.append (rangeCertificate_of_walk witness54Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness54Part8) <|
  rangeCertificate_of_walk witness54Part9

theorem chunk55 : RangeCertificate 43738436 487 44557636 421 :=
  RangeCertificate.append (rangeCertificate_of_walk witness55Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness55Part8) <|
  rangeCertificate_of_walk witness55Part9

end TernaryGoldbach.Prelim.MuSieve
