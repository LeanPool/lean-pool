/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Overture
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Ready
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.LongHold

/-! # Start of the enlargement -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open C02 OAI.NumberTheory.HeckeWeil.G Tape

/-- With base data before enlargement, produce input to synchronization. -/
class Start : Prop where
  overture {C : ℝ} {D₀ : ℕ → ℕ} {K : NF} {M : WeightPlan} {A : Finset Nat.Primes}
    [Fintype (Local K A)] [Nonempty (Local K A)]
    (R : Rhythm (localWeight K A))
    {F : Frame} [Copies F] [Full F] {S : Signals F}
    {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)]
    {req : τ → Sep.Request} {r : R.Beat → Meter S τ}
    {pt : ∀ a, Paint (r a).W α}
    (h : Ready D₀ req r pt)
    (cmp : ∀ i v j, ComparesBoxes r pt (R.diff i v j) (R.rate i / R.mass))
    (graph : Graph.HasSample K (localNorm K A) Rhythm.Beat.v (R.zoom (fun a => (r a).room)))
    (b : Buoy M.scale S)
    (hold : ∀ a, LongHold b (r a) (R.rate a.i))
    (rep : Repertoire K M A C b Rhythm.Beat.v (R.zoom (fun a => (r a).room))) :
    Overture C D₀ K M A

end OAI.NumberTheory.BSD.RADCOM.Enlarge
