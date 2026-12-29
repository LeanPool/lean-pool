/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Maps
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-!
# External tensor flags via rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- A product map satisfying the rectangle axioms. -/
structure IsRect (r : L → M → N) : Prop where
  top : r ⊤ ⊤ = ⊤
  inf (u v : L) (x y : M) : r (u ⊓ v) (x ⊓ y) = r u x ⊓ r v y
  len (u : L) (v : M) : len (r u v) = len u * len v

/-- Tensor two flags along a rectangle map. -/
def rectF (r : L → M → N) (x : F L) (y : F M) : F N :=
  cadd (pushF (r · ⊤) x) (pushF (r ⊤) y)

end OAI.NumberTheory.BSD.RADCOM
