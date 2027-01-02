/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.OfSky
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.RankLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.KernelLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Proof

/-! # Kernel service class -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

theorem Kit.sweepLaw (s : Kit) [s.OfSky] :
    Sweep.Law s.bareVol s.a := by
  obtain ⟨_, S, _, h⟩ := Kit.OfSky.sky (s := s)
  rw [h.bareVol_eq]
  exact Sweep.Service.of_sky S

/-- The hypothesis that kits with sky-provided volume, atom law and calibration satisfy the rank law
and, with `PPLaw`, the kernel law. -/
class KernelService : Prop where
  rankLaw (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib] : s.RankLaw
  kernelLaw (s : Kit) [s.OfSky] [s.AtomLaw] [s.Calib] [s.PPLaw] : s.KernelLaw

end OAI.NumberTheory.BSD.RADCOM.C10
