/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Rounded
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Calib
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Matrix.MatrixLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Secant and calibration service class -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Calib

open Sheet

/-- The hypothesis that a rounded room with query and matrix laws satisfies the secant laws and its
limit is calibrated. -/
class Service : Prop where
  finish {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
      (r : Room W G a) [r.QueryLaw] [r.Rounded] [r.sky.MatrixLaw] :
    r.Secants ∧ r.limit.Calib

end OAI.NumberTheory.BSD.RADCOM.C10.Calib
