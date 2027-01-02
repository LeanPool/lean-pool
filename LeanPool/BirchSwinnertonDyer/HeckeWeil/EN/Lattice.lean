/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.Geometry

/-!
# Output interface: emitter lattice as BT

Proof of `EmAPI` in BuildEm; see Answers for scoped instances
(as for other API classes).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A : Reg s}

/-- Bridge used to install the emitter lattice instance. -/
structure Em.Built (G : Geo s) (A : Reg s) [BT (Em G A)] : Prop where
  dist (x y : Em G A) : dist x.val y.val = dist x y
  zero : (0 : Em G A).val = 0
  shift (x : Em G A) (t : ℝ) : (shift x t).val = shift x.val t
  rate : Axis.rate (Em G A) = A.rate
  len (x : Em G A) : len x.val = len x
  le (x y : Em G A) : Emit y.val (Value.id _) x.val ↔ x ≤ y
  dil [Conical G] (x : Em G A) (t : ℝ) :
    dil t x.val ∈ closure {z | IsEmitter z}
  dil_ord [Conical G] (t : ℝ) (x y : Em G A) (h : x ≤ y) :
    Emit (Cone.dil t y.val) (Value.id _) (Cone.dil t x.val)

/-- Interface asserting that each emitter type `Em G A` carries a `BT` structure built from the
geometry. -/
class EmAPI : Prop where
  built {s : Scale} (G : Geo s) [ProjLaw G] (A : Reg s) :
    ∃ _ : BT (Em G A), Em.Built G A

variable [ProjLaw G]

end OAI.NumberTheory.HeckeWeil.Ent
