/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.FrameBridge.Input
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.StackWidth
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Joint.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Cal.Pencil.Select

/-!
# Supplying joint input for the frame theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

open Energy FrameBridge

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace StageA
variable (A : StageA C) (β : Beta)

/-- Real coordinates for probes of h. -/
abbrev R := A.Coord × Fin 4

/-- The linear map sending a twin vector to the coordinates of its image under `A.T`. -/
def hVector : Twin A.r →ₗ[ℝ] (A.R → ℝ) := QMat.coord.comp A.T

/-- The square form of the vector `hVector z` under `β.sq`. -/
def hTest (z : Twin A.r) : β.Form A.R := β.sq (A.hVector z)

/-- The trace test: the sum of `hTest` over all standard basis vectors in both halves of the twin
space. -/
def hTrace : β.Form A.R :=
  (∑ i, A.hTest β (Pi.single i 1, 0)) + ∑ i, A.hTest β (0, Pi.single i 1)

end StageA

namespace CAL

namespace Mixed
variable {A : StageA C} (m : Mixed A) (β : Beta)

/-- The joint data of the raw stage evaluated on the paper letter and the atlas of the mixed data.
-/
abbrev joint := A.raw.joint β A.paper.letter m.p.atlas

/-- The goodness predicate of the joint data for the paper letter and the atlas of the mixed data.
-/
abbrev JointGood := A.raw.JointGood β A.paper.letter m.p.atlas

/-- The frame-bridge data assembled from a stage `A` and mixed data `m`, with two blocks, their
lanes and the vector maps. -/
@[implicit_reducible] def frame : FrameBridge.Data where
  L := A.W.Lat
  B := Two.blocks β
  v := Two.dims β A.R A.Coord
  d := m.joint β
  e := A.raw.jointEuler β A.paper.letter m.p.atlas
  r := A.r
  idx := id
  vec := Bool.rec A.hVector m.p.vector
  Λ := A.Λ
  lanes := A.P.X.blocks
  lane := A.lane
  n := A.n
  X := m.X

end Mixed

/-- The block constants `κ` of the two-block system for `β`. -/
def kappa (β : Beta) : Bool → ℝ := (Two.blocks β).κ

/-- Task class supplying, for a valid stage sequence, valid and jointly good mixed data whose frames
satisfy the input hypotheses. -/
class Supply : Prop where
  inputs {C : Sheet} [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
    {β} {l : Filter ℕ} {A : ℕ → StageA C} :
    StageA.ValidSeq β l A →
    ∃ m : ∀ n, Mixed (A n),
      (∀ n, (m n).Valid) ∧ (∀ n, (m n).JointGood β) ∧
      Input l (kappa β) (fun n => (m n).frame β)

end CAL

end OAI.NumberTheory.BSD.RADCOM.C11
