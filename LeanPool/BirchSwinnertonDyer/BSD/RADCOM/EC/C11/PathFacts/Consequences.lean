/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Probe
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Code
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.AG.Tensor
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathFacts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.PathProvider

/-! # Consequences of `PathFacts` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

namespace PathFacts
lemma pathRow_mem [Fintype I] {L : Line M} {q}
    (h : IsTwist L q) (hq : 0 < q) (a : I → Γ) (w : I → ℤ) (x : Γ) :
    pathRow a w L q x ∈ (pathVB a w L q).hom (torLine (pathT a w x)).bundle :=
  pathRow_mem_of_hasRel _ _ h (hasRel_path h hq a w) x

lemma surfRow_mem {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B) (x : Tor2) :
    surfRow L B x ∈ (surfVB L B).hom (torLine x).bundle :=
  surfRow_mem_of_hasRel h (hasRel_surf h hp) x

end PathFacts
end OAI.NumberTheory.BSD.RADCOM.C11EC
