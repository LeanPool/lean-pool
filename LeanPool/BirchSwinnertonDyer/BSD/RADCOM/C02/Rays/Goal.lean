/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Compare.Path
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Radio.Concert
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.LongHold
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Repertoire

/-! # The local rays statement -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.CT
open C02 Enlarge

/-- The statement that every camp with a reading grammar and concert admits a buoy with long holds
and the required repertoire. -/
class LocalRays : Prop where
  play {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {C : ℝ}
    (c : Camp F M A) (G : Grammar (world F M A)) (g : G.Reads c.deck C)
    {τ : Type} {D : Stamp.Decor τ} (dir : D.dir = Fan.zen) (r : Concert (c.venue D)) :
    ∃ b : Buoy M.scale (r.U.signals G),
      (∀ a, LongHold b (r.U.meter G a) (c.rhythm.outer.rate a.i)) ∧
      Repertoire F M A C b Rhythm.Beat.v (c.rhythm.outer.zoom (r.U.room G))

end OAI.NumberTheory.BSD.RADCOM.CT
