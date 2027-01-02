/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Bnd

/-! # Revaluation of bounded elements -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u

/-- Completion of a pooled lattice in the new valuation. -/
structure RevalKit {X : Type u} [ShiftLat X] (v : Val X) where
  /-- The type of the completed lattice carrying the new valuation. -/
  Y : Type u
  [bt : BT Y]
  /-- The map from `X` into `Y`, preserving zero and shifts. -/
  map : X → Y
  zero : map 0 = 0
  shift (x t) : map (AR.shift x t) = AR.shift (map x) t
  len (x) : AR.len (map x) = v x
  inf (x y) : map (x ⊓ y) = map x ⊓ map y
  sup (x y) : map (x ⊔ y) = map x ⊔ map y
  dense : DenseRange map

attribute [instance] RevalKit.bt

/-- Existence of completion kit for a shift-compatible revaluation. -/
class RevalAPI : Prop where
  exists_reval {X : Type u} [ShiftLat X] (cap : ∀ x : X, Capped x) (v : Val X)
      (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v)

export RevalAPI (exists_reval)

lemma reval_bnd [RevalAPI.{u}] {X : Type u} [ShiftLat X] (v : Val (Bnd X))
    (hv : v 0 = 0) (r : ℝ) (hs : ∀ x t, v (shift x t) = v x + r * t) :
    Nonempty (RevalKit v) :=
  exists_reval (fun x => Region.capped_val.mp (Bnd.capped x)) v hv r hs

end OAI.NumberTheory.HeckeWeil.AR
