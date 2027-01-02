/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Block
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Press.Stencil
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Sort

/-! Circuit library instances for the planner types. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Circuit

-- choose the canonical Fin representation
/-- The `Bus` structure on `ZMod 2`, inherited from `Fin 2`. -/
scoped instance : Bus (ZMod 2) := inferInstanceAs (Bus (Fin 2))

scoped instance : Finite (Pin (ZMod 2)) := inferInstanceAs (Finite (Pin (Fin 2)))

lemma width_bit : width (ZMod 2) = 1 := by
  change width (Fin 2) = 1
  oom

variable (a : Alphabet)

/-- Bus when working with abstract alphabets as data (site, direction etc.). Not intended to
coincide with other buses that may exist on a concrete realization type. In particular
be careful about using gate bounds across alphabet instantiation; e.g. the socket
alphabet which is changed to an explicit product at a layer transition is used for
indexing, not encoded here. -/
instance : Bus a.ty := .equiv (Finite.equivFin a.ty)

instance : Finite (Pin a.ty) := inferInstanceAs (Finite (Pin (Fin (Nat.card a.ty))))

@[oom_hint] lemma width_alpha : width a.ty = Nat.clog 2 (Nat.card a.ty) := by
  change width (Fin (Nat.card a.ty)) = _
  oom

variable (g : Shape) (k : ℕ) (D D' B X H : Type)
  [Finite D] [Finite D'] [Bus D'] [Finite (Pin D')]
  [Finite B] [Bus B] [Finite (Pin B)]
  [Finite X] [Bus X] [Finite (Pin X)]
  [Bus H] [Finite (Pin H)]

derive_bus Frame D B X only finite
derive_bus Layout g k D only finite
derive_bus Routes g k D D' only finite

-- Shortcuts for the large composite `Finite` instances below.
instance finitePlacement : Finite (Pin ((g.R.ty → Layout g k D) × (Vec k → g.R.ty))) :=
  inferInstance

instance finiteLeft :
    Finite (Pin (Bool → g.L.ty → Port D' → H × g.L.ty)) := inferInstance

instance finiteCenter :
    Finite (Pin (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty)) := inferInstance

instance finiteRight : Finite (Pin (Bool → g.R.ty → Routes g k D D')) := inferInstance

derive_bus Local g k D D' H only finite
derive_bus Plan g k D D' B X only finite
derive_bus Pattern g k D D' B X only finite

end OAI.NumberTheory.HeckeWeil.Flats.Press.Circuit
