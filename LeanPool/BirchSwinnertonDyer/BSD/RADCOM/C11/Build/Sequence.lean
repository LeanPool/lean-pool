/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.CatService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.GradeService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.RealService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Pad.SplitService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Services
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.Stage.Net
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Build.Stage.Real
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Reg
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.GradedProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Pad.Split
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.CatProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.GradeProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Power.RealProvider
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.BareProof.Polar
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.PackProof.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Slide.Padding
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.Slide.Service

/-! # Assembly of graded sequences -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet

public instance sequence :
    SequenceTask where
  grade := by
    intro G _ W T D _ _ _ _ _ _ Φ _ hpad F _ _ ι U _ L _ _ R u _ β S _ s hs _ hg
    have hr i := (hs.valid i).realize hpad (hg i)
    exact ⟨hs.world, hs.vanish, fun i => (hr i).1, fun i => (hr i).2⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build
