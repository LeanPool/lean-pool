/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Bank.API
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Scene.Prices
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Bank.Earn
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Burn.Hot
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Aero.Result
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PF

/-! # Banks from modular prices of a scene -/

public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

variable {S : Scene}

open scoped Classical in
/-- Build costs with Bank arenas at every finite place. -/
theorem from_scene (K : Type) [Field K] [NumberField K] (h : S.ModularPrices) :
    ∃ C : Config.Costs S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  obtain ⟨F⟩ := PF.exists_formula h K
  let C := AeroCost.costs F
  refine ⟨C, fun p v => ?_⟩
  -- Aero.Inner.agree construction, retaining engine witness
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row S (Cp p)
  let O : Pool C v :=
    ⟨_,fun r => (fin v).engine r hd L,F.hot ⟨p,v⟩,
      fun _ hc => ⟨_,fun r => (fin v).engine_empty r hd L hc,
        ((fin v).stable_spot hc).bounded,rfl⟩⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
