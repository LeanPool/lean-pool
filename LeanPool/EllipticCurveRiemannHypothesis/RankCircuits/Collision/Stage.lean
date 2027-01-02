/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Game.Vote
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Move

/-! # Stages of flags with boards, turns and spin votes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Pas Prism Assembly ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

/-- Stage at one slot (or sector). Y and outputs in ε units;
P in unit scale; phase parameters (including packed) absolute.
No side conditions in syntax. -/
structure Stage (V : C.Obj) where
  /-- The board of the stage over `lane` and `V`. -/
  board : Board lane V
  /-- The flag `y` on `V`. -/
  y : V.Flag
  /-- The automorphism of `V` assigned to each paint of `lane`. -/
  turn : Paint lane → V.Aut
  /-- The flag `P` on `V`. -/
  P : V.Flag
  legalTurn : Legal turn

namespace Stage

/-- The law structure on stages, pulled back along the tuple of board, base point, turn and
parameter. -/
abbrev instLaw :=
  Law.pull (fun s : Stage V => (s.board,s.y,s.turn,s.P))
attribute [instance] instLaw

instance : AllLegal (Stage V) :=
  ⟨fun s I => ⟨legal_all s.board I, legal_all s.y I, s.legalTurn I, legal_all s.P I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C) := by
  legal_intro I V hV b hb y hy u hu p hp h hh
  exact ⟨hb,hy,hu,hp⟩

@[legal] theorem legal_board : Legal (@board G _ C) := by
  legal_intro I V hV s hs
  exact hs.1

@[legal] theorem legal_y : Legal (@y G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.1

@[legal] theorem legal_turn : Legal (@turn G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.2.1

@[legal] theorem legal_P : Legal (@P G _ C) := by
  legal_intro I V hV s hs
  exact hs.2.2.2

/-- The internal type of reindexings of the lane. -/
abbrev Reindex : NSA.Obj := lane ⟶ᵢ lane

variable (s : Stage V) (d : Recipe) (q : Strip) (j : ℕ) (ε : ℝˢ)

/-- The flag obtained by applying the turn of the stage at the paint `w` to its base point. -/
def run (w : Paint lane) : V.Flag := s.turn w • s.y

/-- The spin-vote prism flag of the stage for the reindexing `r`. -/
def spin (r : Reindex) : V.Flag :=
  Prism.spinVote d q ε s.board r s.y s.run

/-- The vote prism flag of the stage for the reindexing `r`. -/
def vote (r : Reindex) : V.Flag :=
  Prism.vote d q j ε s.board r s.y s.run s.P

lemma vote_eq (r) : s.vote d q j ε r = s.spin d q ε r + s.P.scale (std (rampAmt d q j)) := rfl

@[legal] theorem legal_run : Legal (@run G _ C) := by unfold run; legal

@[legal] theorem legal_spin :
    Legal (fun V (s : Stage (V : C.Obj)) => s.spin d q) := by unfold spin; legal

@[legal] theorem legal_vote :
    Legal (fun V (s : Stage (V : C.Obj)) => s.vote d q j) := by unfold vote; legal

end Stage
end OAI.NumberTheory.RankCircuits.Collision
