/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Backend
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Brew
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.JetRowAPI
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAPI
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Stripping
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Hearing
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Fork.Crown
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Fork.Sensors
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Market.Fork.Arena
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Down.Trees
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.ExtendAPI
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Inner.Horizon
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.JetProviders
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Witt.JetRowAPI.Consequences

/-!
# Budget backend

Link upgraded-pressure components from fork, using actual Dusk
ledgers through stripping.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum

open OAI.NumberTheory.RankCircuits DeskTheory Proof Spectrum XKit Dusk

public theorem backend (h : BrewService)

:
    Backend := by
  intro K _ _ _ D B u T l hl
  obtain ⟨b⟩ := h T l hl
  let A : XArenas b.C := fun p v => (Virtual.poolX (b.engine ⟨p,v⟩)).some.arenaX
  obtain ⟨k,E,hE⟩ := exists_estateX A
  refine ⟨b.prizes, k.setup, @Laws.mk _ _ _ _ _ E.probing E.grading E.angular E.sensors,
    ⟨{ toPkg := fun x => b.pkg (st x)
       ok := fun x => b.ok (st x)
       e := fun x => (k.desk_e (st x).ready).symm
       h := fun x => (ht_eq x).symm
       paid := ?_ }⟩⟩
  intro α x v F _ _ _ σ m cone band f off onCone
  let y := st x
  have := y.finite
  let c (j : Clock) := (y.reel.shot (morning j)).cfg
  have k₁ (j) : (c j).Valid := y.ready.valid (morning_nonneg j)
  have k₂ (j) : (c j).Holds 0 y.reel.port := y.ready.ported (morning_nonneg j)
  have see : SeesWorst v.2 horizon (fun j => (c j).base) y.reel.port (x.world v) := by
    refine ⟨.of_forall (fun j => ⟨(k₁ j).base,k₂ j⟩),fun z => ?_⟩
    have hw := E.see x v
    rw [hE] at hw
    exact (hw.atWord z).comp morning_tendsto
  exact paid_of_seesWorst (x := fun j => b.render v (c j)) see (E.forward x v)
    (.of_forall fun j => b.legacy v _)
    (.of_free (.of_forall fun j => (b.holds v (k₁ j) ((k₂ j).comp f)).le)) off onCone

end OAI.NumberTheory.BSD.RADCOM.Rostrum
