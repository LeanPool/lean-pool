/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Meets
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Clear.Defs

/-! # Kernel network definitions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- A system of profile constraints on `obj` (kernels) or on `center * obj`
(diagonals), for a center tape. Index `ι` finite. -/
structure KNet (W : Coh) (G : QGroup) (ι : Type*) where
  /-- The object on which the profile constraints are imposed. -/
  obj : W.C.Ob
  /-- The mask cut of the network. -/
  mask : W.G.Cut
  /-- The kernel tape for each index. -/
  tape : ι → Kernel W G
  /-- The side object for each index. -/
  side : ι → W.C.Ob
  /-- The arrow for each index. -/
  arrow : ι → W.G.Arr

namespace KNet
variable {W : Coh} {G : QGroup} {ι : Type*}
variable (N : KNet W G ι)

/-- Regular mask, basic tapes, integral pullback to opposite bundle.
For comparison we will need kernel theorem inputs on each tape separately. -/
structure Basic : Prop where
  mask : W.Reg N.obj N.mask
  tape (i) : (N.tape i).Basic
  side (i) : W.Bundle (N.side i)
  arrow (i) : W.Integral N.obj ((N.tape i).obj * N.side i) (N.arrow i)

/-- Additional assumption in the clear rule. -/
structure Clear : Prop where
  mask : W.Clear N.obj N.mask
  side (i) : W.Neutral (N.side i)

/-- Kernel constraints for right translates by `z`. -/
def kernel (P : ι → Profile G) (z : Z G) : W.G.Cut :=
  meets N.mask fun i =>
    (N.arrow i).comap ((N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full)

/-- Diagonal constraints; `L` is the center mask. -/
def diag (T : Kernel W G) (L : W.G.Cut) (P : ι → Profile G) : W.G.Cut :=
  meets (L * N.mask) fun i =>
    ((W.η.ob T.obj).id * N.arrow i).comap
      (T.diag (N.tape i) (P i) * (W.η.ob (N.side i)).full)

variable [W.Metric]

theorem le_kernel_iff {P z Y} :
    Y ≤ N.kernel P z ↔ Y ≤ N.mask ∧ ∀ i, Y ≤
      (N.arrow i).comap ((N.tape i).ker ((P i).rt z) * (W.η.ob (N.side i)).full) :=
  le_meets_iff

theorem kernel_le (P z) : N.kernel P z ≤ N.mask :=
  meets_le_self ..

theorem le_diag_iff {T L P X} :
    X ≤ N.diag T L P ↔ X ≤ L * N.mask ∧ ∀ i, X ≤
      ((W.η.ob T.obj).id * N.arrow i).comap
        (T.diag (N.tape i) (P i) * (W.η.ob (N.side i)).full) :=
  le_meets_iff

theorem diag_le (T L P) : N.diag T L P ≤ L * N.mask :=
  meets_le_self ..

end KNet
end OAI.NumberTheory.BSD.RADCOM
