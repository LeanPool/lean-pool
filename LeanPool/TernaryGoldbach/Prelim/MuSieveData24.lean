/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part092At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part092At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part092At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part092At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part092At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part093At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part093At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part093At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part093At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part093At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part094At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part094At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part094At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part094At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part094At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part095At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part095At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part095At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part095At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part095At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk92 : RangeCertificate 74048836 (-2360) 74868036 (-2084) :=
  RangeCertificate.append (rangeCertificate_of_walk witness92Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness92Part8) <|
  rangeCertificate_of_walk witness92Part9

theorem chunk93 : RangeCertificate 74868036 (-2084) 75687236 (-2532) :=
  RangeCertificate.append (rangeCertificate_of_walk witness93Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness93Part8) <|
  rangeCertificate_of_walk witness93Part9

theorem chunk94 : RangeCertificate 75687236 (-2532) 76506436 (-2311) :=
  RangeCertificate.append (rangeCertificate_of_walk witness94Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness94Part8) <|
  rangeCertificate_of_walk witness94Part9

theorem chunk95 : RangeCertificate 76506436 (-2311) 77325636 (-2201) :=
  RangeCertificate.append (rangeCertificate_of_walk witness95Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness95Part8) <|
  rangeCertificate_of_walk witness95Part9

end TernaryGoldbach.Prelim.MuSieve
