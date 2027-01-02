/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.Hold
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.Setlist
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.Goal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.Material
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.MaterialProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rays.RecordsProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Displ
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.ProductProof
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Strike

/-!
# Local rays from physical material

Assembly of the calibrated crossing calculations with the ray palette
and anchor and model laws.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open CT C02 Enlarge
open OAI.NumberTheory.HeckeWeil.AR

private lemma hold {F : NF} {M : Tape.WeightPlan} {S : Finset Nat.Primes}
    {C : ℝ} {τ : Type} {Δ : Stamp.Decor τ}
    (q : Setlist F M S C Δ) (a : q.Beat) :
    LongHold q.buoy (q.concert.U.meter q.grammar a) (q.rhythm.rate a.i) := by
  change AnchorLaws (W := (q.bell a).finalMeter) (Mark.lift (tapeRecode M))
    (q.buoy.atRoom (q.room a)) _
  rw [q.buoy_room]
  exact (q.bell a).hold

public instance play : LocalRays where
  play c G g _ _ dir r :=
    let q : Setlist .. := ⟨c, G, g, dir, r⟩
    ⟨q.buoy, hold q, q.repertoire⟩

end OAI.NumberTheory.BSD.RADCOM.Rays
