/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.OfSky
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.Room
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Volume stamps for the kits of a room -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Room

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

lemma stamp_kit (x) : (r.kit x).Stamp r.sky := fun _ _ => rfl

instance [r.sky.MatrixLaw] (x) : (r.kit x).OfSky :=
  ⟨G, r.sky, (inferInstanceAs r.sky.MatrixLaw), r.stamp_kit x⟩

lemma stamp_limit : r.limit.Stamp r.sky := fun _ _ => rfl

instance [r.sky.MatrixLaw] : r.limit.OfSky :=
  ⟨G, r.sky, (inferInstanceAs r.sky.MatrixLaw), r.stamp_limit⟩

end Room

end OAI.NumberTheory.BSD.RADCOM.C10
