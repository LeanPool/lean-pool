/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part112At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part112At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part112At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part112At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part112At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part113At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part113At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part113At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part113At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part113At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part114At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part114At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part114At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part114At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part114At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part115At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part115At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part115At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part115At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part115At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk112 : RangeCertificate 90432836 1857 91252036 2762 :=
  RangeCertificate.append (rangeCertificate_of_walk witness112Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness112Part8) <|
  rangeCertificate_of_walk witness112Part9

theorem chunk113 : RangeCertificate 91252036 2762 92071236 3023 :=
  RangeCertificate.append (rangeCertificate_of_walk witness113Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness113Part8) <|
  rangeCertificate_of_walk witness113Part9

theorem chunk114 : RangeCertificate 92071236 3023 92890436 2600 :=
  RangeCertificate.append (rangeCertificate_of_walk witness114Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness114Part8) <|
  rangeCertificate_of_walk witness114Part9

theorem chunk115 : RangeCertificate 92890436 2600 93709636 2525 :=
  RangeCertificate.append (rangeCertificate_of_walk witness115Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness115Part8) <|
  rangeCertificate_of_walk witness115Part9

end TernaryGoldbach.Prelim.MuSieve
