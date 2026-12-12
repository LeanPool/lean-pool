/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveAssembly
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part100At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part100At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part100At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part100At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part100At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part101At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part101At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part101At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part101At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part101At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part102At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part102At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part102At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part102At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part102At08
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part103At00
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part103At02
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part103At04
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part103At06
public import LeanPool.TernaryGoldbach.Prelim.MuSieveChunks.Part103At08

/-! # Assembled Möbius sieve checkpoints -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

theorem chunk100 : RangeCertificate 80602436 745 81421636 550 :=
  RangeCertificate.append (rangeCertificate_of_walk witness100Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness100Part8) <|
  rangeCertificate_of_walk witness100Part9

theorem chunk101 : RangeCertificate 81421636 550 82240836 33 :=
  RangeCertificate.append (rangeCertificate_of_walk witness101Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness101Part8) <|
  rangeCertificate_of_walk witness101Part9

theorem chunk102 : RangeCertificate 82240836 33 83060036 (-554) :=
  RangeCertificate.append (rangeCertificate_of_walk witness102Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness102Part8) <|
  rangeCertificate_of_walk witness102Part9

theorem chunk103 : RangeCertificate 83060036 (-554) 83879236 63 :=
  RangeCertificate.append (rangeCertificate_of_walk witness103Part0) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part1) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part2) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part3) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part4) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part5) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part6) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part7) <|
  RangeCertificate.append (rangeCertificate_of_walk witness103Part8) <|
  rangeCertificate_of_walk witness103Part9

end TernaryGoldbach.Prelim.MuSieve
