/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Algebra.Group.Defs

/-! # Wave configurations: blank, vertical and horizontal -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A wave configuration: blank, vertical with a direction and translation, or horizontal with a
direction. -/
inductive WaveCfg (Z : Type*) (U : Type*)
  | blank
  | V (u : U) (z : Z)
  | H (u : U)

namespace WaveCfg

variable {Z U Z' U' : Type*}

instance : Zero (WaveCfg Z U) := ⟨blank⟩
instance : Inhabited (WaveCfg Z U) := ⟨0⟩

@[simp] theorem zero_eq : (0 : WaveCfg Z U) = blank := rfl

/-- The predicate that a configuration is blank or vertical. -/
@[simp] def IsV : WaveCfg Z U → Prop
  | blank | V .. => True
  | H .. => False

/-- The predicate that a configuration is blank or horizontal. -/
@[simp] def IsH : WaveCfg Z U → Prop
  | blank | H .. => True
  | V .. => False

/-- The direction of a configuration, with vertical ones transformed by `t` and blank giving zero.
-/
@[simp] def effect [Zero U] (t : U → Z → U) : WaveCfg Z U → U
  | blank => 0
  | V u z => t u z
  | H u => u

/-- The configuration with translations mapped by `f` and directions by `g`. -/
@[simp] def map (f : Z → Z') (g : U → U') : WaveCfg Z U → WaveCfg Z' U'
  | blank => blank
  | V u z => V (g u) (f z)
  | H u => H (g u)

theorem isV_map (f : Z → Z') (g : U → U') (x) :
    (map f g x).IsV ↔ x.IsV := by
  cases x <;> rfl

theorem isH_map (f : Z → Z') (g : U → U') (x) :
    (map f g x).IsH ↔ x.IsH := by
  cases x <;> rfl

theorem map_id (x : WaveCfg Z U) : map id id x = x := by
  cases x <;> rfl

theorem map_map {Z'' U'' : Type*}
    (f : Z → Z') (g : U → U') (f' : Z' → Z'') (g' : U' → U'') (x) :
    map f' g' (map f g x) = map (f' ∘ f) (g' ∘ g) x := by
  cases x <;> rfl

end WaveCfg

end OAI.NumberTheory.BSD.RADCOM
