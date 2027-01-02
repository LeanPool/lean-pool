/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Stage

/-! # References in a stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.G.Stage
open AR

variable {P : Type} {ν : P → ℝ}
variable (S : Stage ν) {A B : S.F}

/-- Reference family, without validity conditions. -/
abbrev Ref (A : S.F) := (v : P) → S.Y v A

/-- Valid (finitely supported and bounded) references. -/
structure Valid (z : S.Ref A) : Prop where
  finite : Set.Finite {v | z v ≠ 0}
  cap (v) : Capped (z v)

/-- Total volume. -/
def vol (z : S.Ref A) : ℝ :=
  ∑ᶠ v, ν v * len (z v)

/-- Local term in degree. -/
def prize (z : S.Ref A) (x : S.X A) : ℝ :=
  ∑ᶠ v, ν v * charge (S.R v) x (z v)

/-- The prize of `x` relative to the reference `z` minus its height, with infinite height read as
zero. -/
def val (z : S.Ref A) (x : S.X A) : ℝ :=
  S.prize z x - (S.h x).untopD 0

end OAI.NumberTheory.HeckeWeil.G.Stage
