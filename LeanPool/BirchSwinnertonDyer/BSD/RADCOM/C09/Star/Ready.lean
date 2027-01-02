/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Star.Cloth
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.AlgebraTask.Consequences

/-! # Readiness conditions on weaver tapes -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver

variable {W : Coh} [W.Strict] {G : QGroup}

/-- A weaver whose tapes are basic, have pairwise diagonal algebras, and have clear diagonals. -/
class Ready (L : Weaver W G) : Prop where
  basic (c w) : (L.tape c w).Basic
  algebra (c w d v) : (L.tape c w).DiagAlgebra (L.tape d v)
  clear_diag (c w d v P) :
    W.Clear ((L.tape c w).obj * (L.tape d v).obj) ((L.tape c w).diag (L.tape d v) P)

export Ready (basic algebra clear_diag)

/-- Second generation tape assumptions:
clear kernels, exactly the same diagonals. -/
class Shaded (L : Weaver W G) : Prop where
  basic_shade (c w) : (L.shade c w).Basic
  clear_shade (c w P) : W.Clear (L.tape c w).obj ((L.shade c w).ker P)
  diag_shade (c w d v P) :
    (L.shade c w).diag (L.shade d v) P = (L.tape c w).diag (L.tape d v) P

export Shaded (basic_shade clear_shade diag_shade)

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
