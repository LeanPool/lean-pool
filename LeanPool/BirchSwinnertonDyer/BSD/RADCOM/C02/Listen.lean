/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Cue
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Solar

/-! # Pairing broadcasts with cues and comparing rooms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F]

/-- A listening room is a local sample web with specified signal rays
(actual "is-ray" property separately). -/
structure Room (S : Signals F) where
  /-- The local sample web of the room. -/
  W : Web F
  [lat : Lat W]
  [blocks : Blocks W]
  /-- The run interpreting the signals in the web. -/
  play : Run S W

attribute [instance] Room.lat Room.blocks

variable {S : Signals F} {A : F} {σ : Type*}

/-- Ray hypotheses, including uniform tightness at time one. -/
structure Clear (r : σ → Room S) : Prop where
  zero (a) {A : F} (x : S.Var A) : (r a).play x 0 = 0
  ray (a) {A : F} (x : S.Var A) : IsRay ((r a).play x)
  speed {A : F} (x : S.Var A) : ∃ C, ∀ a, size ((r a).play x 1) ≤ C
  len_eq (a b) {A : F} (x : S.Var A) : len ((r a).play x 1) = len ((r b).play x 1)
  tails {A : F} (x : S.Var A) (ε : ℝ) (_ : 0 < ε) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a, dist (clip ((r a).play x 1) (-C) C) ((r a).play x 1) ≤ ε

/-- The ray pairing of the broadcast `z` played in the room with the cue `m` run at time `t`. -/
def Room.pairing (r : Room S) (z : Broadcast S A) (m : Cue A) (t : ℝ) : ℝ :=
  rayPair (z.run r.play) (m.run r.W t)

/-- `Δ` of the pairings over all rooms is bounded by `c` times the broadcast cost, for every
positive time. -/
def Compares (r : σ → Room S) (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ {A : F} (z : Broadcast S A) (m : Cue A) (t : ℝ), 0 < t →
    Δ (fun a => (r a).pairing z m t) ≤ c * z.cost

end OAI.NumberTheory.BSD.RADCOM.C02
