/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.LeafService
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Calib.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.LimitAtom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Calib.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Foliage.Service

/-! # Realization service from the geometry and numerical calibration -/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Room

public instance service : Service where
  exists_room hG _ R _ _ L _ S _ h := by
    obtain ⟨r, eq, rfl, actual⟩ := LeafService.actual hG R L S h
    obtain ⟨secants, calib⟩ := Calib.Service.finish r
    exact ⟨r, eq, {
      toQueryLaw := actual.toQueryLaw
      toTrialLaw := actual.toTrialLaw
      toSecants := secants
      skyLaw := inferInstance
      atomLaw := r.limit_atomLaw actual.stable actual.diag
      calib := calib
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Room
