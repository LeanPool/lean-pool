/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Clamp
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.ClampProof

/-! # Consequences of `Clamp` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

namespace C11
open Filter Topology

lemma Clamp.limit_full {C : Sheet} [C.Length]
    {d : Deg C.Cut ℝ} {V} (hd : d.FullOn V)
    {A B} (le : A ≤ B) (ha : d.Reg A) (hb : d.Reg B) (t : ℝ) :
    Tendsto (fun r ↦ (d.penalizeSeg A B r).H t - r * len A) atTop
      (𝓝 ((d.interval A B).H t + d.score t A)) :=
  Clamp.limit hd.toLaw hd (fun _ hy ↦ ⟨hy,rfl⟩) le ha hb t

end C11
end OAI.NumberTheory.BSD.RADCOM
