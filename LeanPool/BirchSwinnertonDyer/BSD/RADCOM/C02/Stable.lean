/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.UStage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Pin
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.TraStage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ScaleStage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.DupStage
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.RescaleCost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Transverse
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-!
# Closure interface for auxiliary conditions preserved by stage constructions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.Transcendence.Schanuel.CAT.UL

variable {P : Type} {ν : P → ℝ}
/-- Closure of a predicate on stages under trimming, focusing, scaling, ultraproducts and other
constructions. -/
structure Stable (ok : Stage ν → Prop) : Prop where
  trim {T} : ok T → ok T.trim
  focus {T} (h : ok T) (ht : T.Trimmed) :
    ok (T.universal.stage ht.pinned)
  scaled {T} (h : ok T) (c : ℝ) (hc : 0 < c) : ok (T.scaled c)
  ultra {ι : Type 1} (u : Ultrafilter ι) [Free u]
      (T : ι → Stage ν) (h : ∀ i, ok (T i)) :
    ok (Ultra.stage u T)
  dup {T} (h : ok T) [Dup.Rich T.F] : ok (Dup.stage T)
  reset {T} (h : ok T) : ok T.reset

/-- Condition for upgrading the terminal stage to a final property. -/
def Finishable (ok final : Stage ν → Prop) : Prop :=
  ∀ ⦃T⦄, ok T → ∀ [Dup.Rich T.F], final (Dup.stage T).reset.trim

end OAI.NumberTheory.BSD.RADCOM.C02
