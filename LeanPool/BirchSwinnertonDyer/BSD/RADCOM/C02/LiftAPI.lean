/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Builder
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stable
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.RescaleCost
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Transverse
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.ResetProof

/-!
# Main Gaussian-lift API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

open OAI.NumberTheory.Transcendence.Schanuel.CAT.UL Filter

variable {P : Type} {ν : P → ℝ}
/-- Closure hypothesis for cycle, allowing acceptance conditions varying
with a growing index. -/
def Loopable (ok : ℕ → Stage ν → Prop) (lim_ok : Stage ν → Prop) : Prop :=
  ∀ ⦃ι : Type 1⦄ (u : Ultrafilter ι) [Free u] (n : ι → ℕ), Tendsto n u atTop →
    ∀ T : ι → Stage ν, (∀ i, ok (n i) (T i)) → lim_ok (Ultra.stage u T)

/-- Interface providing the `Builder` and `Cycle` constructions for stable, finishable or loopable
stage properties. -/
class LiftAPI : Prop where
  builder {P : Type} {ν : P → ℝ} (s : Scale) {ok final : Stage ν → Prop} :
    Stable ok → Finishable ok final → Builder s ok final
  cycle {P : Type} {ν : P → ℝ} (s : Scale) {ok : ℕ → Stage ν → Prop}
      {lim_ok : Stage ν → Prop} :
    Loopable ok lim_ok → Cycle s ok lim_ok

end OAI.NumberTheory.BSD.RADCOM.C02
