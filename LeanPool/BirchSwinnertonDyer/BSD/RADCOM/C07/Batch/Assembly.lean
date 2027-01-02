/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Tasks
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Subset
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Realize
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Carry
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Motion
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Price
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Rates
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Signal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Display.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.Batch.Carry.Consequences

/-!
# Batch service via Kit laws
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Kit

private theorem done
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P] (k : Kit T W P) :
    k.engine.Furnished k.K k.Y := by
  have rates := RatesLaw.get k
  have motion := MotionLaw.get k
  have short : k.engine.Short k.ready :=
    ⟨rates.one, rates.two, (PriceLaw.get k).bound⟩
  have runs := short.rounds motion.ext motion.timed (DisplayLaw.get k).panel
  exact ⟨runs.laws motion.ext (NaturalLaw.get k), (SignalLaw.get k).read⟩

public instance batchService : BatchService where
  engine P _ K good Y hy tag := by
    let k : Kit _ _ P := ⟨K,good,Y,hy,tag⟩
    exact ⟨k.engine, done k⟩

end OAI.NumberTheory.BSD.RADCOM.Trials
