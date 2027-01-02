/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Festival
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.RoomSep
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Zoom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Repertoire

/-! # Overture -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open Tape

/-- Enlarged rooms at all scales with transfers and all attachments. -/
def Overture (C : ℝ) (D₀ : ℕ → ℕ) (K : NF) (M : WeightPlan) (A : Finset Nat.Primes)
    [Fintype (Local K A)] : Prop :=
  ∃ (R : Rhythm (localWeight K A)) (F : Frame) (_ : Copies F) (S : Signals F)
      (r : R.Beat → Room S),
    Clear r ∧ R.Transfers r ∧
    (∀ i, (r i).W.Windows) ∧
    (∀ i, TrivialCenter (r i).W) ∧
    RoomSep D₀ r ∧
    Graph.HasSample K (localNorm K A) Rhythm.Beat.v (R.zoom r) ∧
    ∃ b : Buoy M.scale S,
      (∀ i, b.Holds (R.zoom r i)) ∧
      Repertoire K M A C b Rhythm.Beat.v (R.zoom r)

end OAI.NumberTheory.BSD.RADCOM.C02
