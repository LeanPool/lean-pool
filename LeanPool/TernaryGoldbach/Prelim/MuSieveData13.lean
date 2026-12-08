/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part048At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part048At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part048At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part048At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part048At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part049At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part049At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part049At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part049At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part049At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part050At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part050At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part050At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part050At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part050At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part051At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part051At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part051At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part051At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part051At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk48 : RangeCertificate 38004036 1867 38823236 1073 :=
  RangeCertificate.append (rangeCertificate_of_walk witness48Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness48Part8) <|
  rangeCertificate_of_walk witness48Part9

theorem chunk49 : RangeCertificate 38823236 1073 39642436 (-813) :=
  RangeCertificate.append (rangeCertificate_of_walk witness49Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness49Part8) <|
  rangeCertificate_of_walk witness49Part9

theorem chunk50 : RangeCertificate 39642436 (-813) 40461636 (-972) :=
  RangeCertificate.append (rangeCertificate_of_walk witness50Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness50Part8) <|
  rangeCertificate_of_walk witness50Part9

theorem chunk51 : RangeCertificate 40461636 (-972) 41280836 (-651) :=
  RangeCertificate.append (rangeCertificate_of_walk witness51Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness51Part8) <|
  rangeCertificate_of_walk witness51Part9

end TernaryGoldbach.Prelim.MuSieve
