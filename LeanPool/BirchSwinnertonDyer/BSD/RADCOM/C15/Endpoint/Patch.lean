/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C15.Endpoint.Desk

/-!
# Pencil split over a LR patch

Sub-service of Splitting: axis case. The substitution along the
relation will pull the axis patch over the desired rectangle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open LitMult Filter AG

/-- The matrix `depth a • diagId {0}`. -/
def center (a : ℕ) : HMat ℕ :=
  depth a • HMat.diagId {0}

/-- The tube predicate: the `z` coordinate of `E.projE 0 w` has vanishing power `4 * a * D ^ 2`. -/
def Tube (E : Curve) (a D : ℕ) {R : LR KB} (w : E.world R) : Prop :=
  (E.projE 0 w).z ^ (4*a*D^2) = 0

/-- On the patch `Ω`, each member of the pencil factors via a common
multiplier V, with the other factor bounded. -/
structure Patch (T : Tower) [T.CoreBridge] (L : HMat ℕ)
    (Ω : ℕ → {R : LR KB} → T.E.world R → Prop) (C : ℝ) where
  /-- The two tower elements forming the pencil. -/
  φ : Bool → T.A
  pen : T.Pencil (dbl L) (φ false) (φ true)
  /-- The literal multiplier for each of the two members. -/
  τ : Bool → LitMult T.E
  good (i) : Good L (τ i) C
  split : ∀ᶠ D in divFilter, ∃ V ∈ (T.E.dLine D L).sects,
    ∀ i {R : LR KB} (w : T.E.world R), Ω D w →
      rep T L (φ i) D w = τ i D w * V w

/-- Proposition class: for positive `a` there is a `Patch` over the center and tube with some
constant. -/
class AxisPatch : Prop where
  axis (T : Tower) [T.Laws] [T.Levels] [T.Bridge] {a : ℕ} :
    0 < a → ∃ C, Nonempty (Patch T (center a) (Tube T.E a) C)

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
