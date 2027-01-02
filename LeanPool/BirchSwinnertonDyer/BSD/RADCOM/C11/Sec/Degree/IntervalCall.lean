/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Interval

/-! Interval calls for `d` and `dLat` agree. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {C : Sheet} [C.Length] [C.Complete]

theorem Deg.H_interval_Iic_cut (D : Deg C.Cut ℝ) {W : C.Cut} (X Y : Iic W) :
    ((D.comap Subtype.val).interval X Y).H = (D.interval X Y).H := by
  funext t
  unfold Deg.H
  refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z.val.val,z.property⟩,hz,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨⟨z.val, z.property.2.trans Y.property⟩, z.property⟩,hz,rfl⟩

namespace C11.Grid

variable [C.Linear KB] {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I]
variable (g : Grid V I Λ) (A : Atlas I Λ)

theorem H_dLat (X Y : Iic V.full) (p) :
    (((g.dLat A).test p).interval X Y).H = (((g.d A).test p).interval X Y).H :=
  Deg.H_interval_Iic_cut ((g.d A).test p) X Y

end C11.Grid
end OAI.NumberTheory.BSD.RADCOM
