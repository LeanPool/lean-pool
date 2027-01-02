/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.EchoZone
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Diagonal

/-! # Tilts and couplings of duets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp Crystal.Deck

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Clocks differ by a diagonal step. -/
def Tilt (t : ℝˢ) (c d : Clocks) : Prop :=
  ifst d = ifst c + t ∧ isnd d = isnd c - t

namespace Tilt

variable {t} {c d : Clocks}

theorem same (c) : Tilt 0 c c := by simp [Tilt]

theorem rev (k : Tilt t c d) : Tilt (-t) d c := by obtain ⟨a,b⟩ := k; unfold Tilt; xrtrop

theorem iff_sum : (∃ t, Tilt t c d) ↔ ifst c + isnd c = ifst d + isnd d := by
  constructor
  · rintro ⟨t,a,b⟩; cash
  intro h; exact ⟨ifst d - ifst c,by unfold Tilt; xrtrop⟩

theorem fits (k : Tilt t c d) : Fits (via (tiltTurn t)) c 0 d 0 := by
  have e : d = ipair (ifst d) (isnd d) := by standardize; rfl
  rw [e,k.1,k.2]; exact fits_tilt ..

end Tilt

/-- The damping constant `1 / Q 135`. -/
abbrev deckDamp := 1 / Q 135

theorem deck_damp : Damp deckDamp := ⟨by unfold deckDamp; trop,by unfold deckDamp; trop⟩

theorem deck_tiny : ρ deckDamp ≺ₐ[rQ 120] 1 := by xrtrop unfold [rQ,deckDamp]

theorem deck_rev : Zoom.final.Reversible deckDamp (rQ 190) :=
  Zoom.final_good.reversible _ (by decide) (by trop) (by xrtrop unfold [rQ])

theorem deck_rev' : Zoom.final.Reversible deckDamp (rQ 199) :=
  Zoom.final_good.reversible _ (by decide) (by trop) (by xrtrop unfold [rQ])

/-- The condition on a history `h` and duets `d`, `e`: `h` is OK, `d` and `e` are adjacent, and both
are free in `h`. -/
structure Cross (h : Hist) (d e : Duet) : Prop where
  ok : h.OK
  adj : Adjacent d e
  left : h.Free d
  right : h.Free e

end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP

open Crystal.Deck

variable (S : V.Pt)

/-- The bid of the duet `both d c` for the damping `deckDamp` at the history `h`. -/
def quoteBid (h : Hist) (d : Duet) (c : Clocks) := D.bid S deckDamp h (both d c)
/-- The endpoint of the duet `both d c` for the damping `deckDamp` at the history `h`. -/
def quoteEnd (h : Hist) (d : Duet) (c : Clocks) := D.endpt S deckDamp h (both d c)
/-- The distance between the quote endpoints at the clocks `c` and `c'`. -/
def quoteD (h : Hist) (d : Duet) (c c' : Clocks) :=
  (D.quoteEnd S h d c).d (D.quoteEnd S h d c')
/-- The toll of the final zoom at the duet `both d c`, from the start `D.start S h` to `tip`. -/
def quoteFee (h : Hist) (d : Duet) (c : Clocks) :=
  D.toll Zoom.final deckDamp (both d c) (D.start S h) tip

@[legal] theorem legal_quoteBid : Legal (D.quoteBid S) := by unfold quoteBid; legal
@[legal] theorem legal_quoteD : Legal (D.quoteD S) := by unfold quoteD quoteEnd; legal

/-- The condition that two central clock pairs `c` and `b` are tilted by `t` and their quote bids at
`d` and `e` agree up to `rQ 190`. -/
structure MatchBid (h : Hist) (d e : Duet) (t : ℝˢ) (c b : Clocks) : Prop where
  left : Center c
  right : Center b
  tilt : Tilt t c b
  eq : D.quoteBid S h d c =ₐ[rQ 190] D.quoteBid S h e b

/-- Deck coupling, diagonal presentations. -/
structure Coupling : Prop extends D.Engine S where
  step_bid {h d e} : Cross h d e → ∀ {t c b}, Center c → Center b → Tilt t c b →
    D.quoteBid S h e b ≤ₐ[rQ 199] D.quoteBid S h d c
  step_d {h d e} : Cross h d e → ∀ {t c b c' b'},
    D.MatchBid S h d e t c b → D.MatchBid S h d e t c' b' →
    D.quoteD S h e b b' ≤ₐ[rQ 190] D.quoteD S h d c c'
  step_fee {h d e} : Cross h d e → ∀ {t c b},
    D.MatchBid S h d e t c b →
    D.quoteFee S h d c =ₐ[rQ 190] D.quoteFee S h e b

namespace Engine
variable {D S} (p : D.Engine S)
include p

variable {a : Bay} (o : a.root.OK) {d : Duet} (l : ifst d = a.level) (x : a.root.Free d)
include o l x

theorem qb_sample (c) : D.quoteBid S a.root a.sample c = D.quoteBid S a.root d c :=
  (p.duet o (l.trans a.sample_level.symm) x (Bay.sample_free o) deck_damp).1 c

theorem qd_sample (c c') : D.quoteD S a.root a.sample c c' = D.quoteD S a.root d c c' :=
  (p.duet o (l.trans a.sample_level.symm) x (Bay.sample_free o) deck_damp).2 c c'

end Engine
end OAI.NumberTheory.RankCircuits.Harp.Instrument
