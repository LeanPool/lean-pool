/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pressure.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.Defs

/-!
# Degree sliced along an interval
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet

variable {C : Sheet} {V : Type*} [Sub V]

/-- `E` on object `s.obj` is induced by `D` along `s`. -/
structure Sliced (D : Deg C.Cut V) (s : C.Slice) (E : Deg C.Cut V) : Prop where
  valid : s.Valid
  lo : D.Reg s.lo
  hi : D.Reg s.hi
  reg (x) : E.Reg x ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg {x} : E.Reg x → E.deg x = D.deg (s.pull x) - D.deg s.lo

/-- Degree data on the slice `s`: cuts below its object, with degree of the pullback relative to
`s.lo`. -/
@[expose] noncomputable def slice (D : Deg C.Cut V) (s : C.Slice) : Deg C.Cut V where
  Reg x := x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg x := D.deg (s.pull x) - D.deg s.lo

lemma sliced_slice {D : Deg C.Cut V} {s : C.Slice} (hs : s.Valid)
    (hlo : D.Reg s.lo) (hhi : D.Reg s.hi) :
    D.Sliced s (D.slice s) :=
  ⟨hs, hlo, hhi, fun _ => .rfl, fun _ => rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
