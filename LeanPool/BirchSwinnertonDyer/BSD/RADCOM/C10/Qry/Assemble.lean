/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Steps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Theory
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Room
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Diamond
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Moment
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Recovery
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # QueryService wiring -/

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

private theorem both
{W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
    {a : ℕ} (r : Room W G a) [r.Good] [r.Φ.Optimal] :
    r.limit.Law ∧ r.Seq := by
  have rank := KernelService.rankLaw r.limit
  have pp := PPTheory.law r.limit
  have kern := KernelService.kernelLaw r.limit
  have rk := PPTheory.rank r.limit
  have ll := PPTheory.ll r.limit
  obtain ⟨_, _⟩ := Room.SignalStep.signal hG r
  obtain ⟨seq, star⟩ := Room.RecoveryStep.recovery hG r
  exact ⟨⟨inferInstance, rank, kern, pp, rk, ll, star⟩, seq⟩

public instance queryService
:
    QueryService where
  law hG _ r _ _ := (both hG r).1
  seq hG _ r _ _ := (both hG r).2

end OAI.NumberTheory.BSD.RADCOM.C10
