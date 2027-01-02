/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Session
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Whirr
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Wave
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Phrases, their sizes and stage maps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

/-- One main-register passage. -/
structure Phrase where
  /-- The recipe of the passage. -/
  d : Recipe
  /-- The strip of the passage. -/
  q : Strip
  /-- A run of the recipe `d`. -/
  j : d.Run
  colors : Bandpass d q

namespace Phrase
variable (P : Phrase)
/-- The size `q.D d` of the phrase. -/
def D := P.q.D P.d
/-- The half width of the phrase for its recipe and strip. -/
def H := halfWidth P.d P.q
/-- The ramp amplitude of the phrase at position `j+1`. -/
def amp := rampAmt P.d P.q (P.j.val+1)
/-- The note of the phrase for its recipe and strip. -/
def tone := note P.d P.q

lemma amp_nn : 0 ≤ P.amp := rampAmt_nn ..
lemma amp_le : P.amp ≤ P.H := rampAmt_le _ _ P.j.isLt
lemma pos : 0 < P.D := P.q.D_pos _
lemma pos_std : 0 < std P.D := by standardize; exact P.pos

lemma limits :
    0 ≤ std P.amp ∧ std P.amp ≤ std P.H ∧
      3/2 * std P.H ≤ std P.D := by
  refine ⟨by standardize; exact P.amp_nn,
    by standardize; exact P.amp_le, ?_⟩
  unfold H D
  trop +ring only [width P.d P.q]

end Phrase

namespace Compass

/-- The cab stage at `ε` based at `y₀`. -/
abbrev stage (_R : Compass F ξ ε) := F.stage ε y₀

/-- The base point of the stage at slot `s`. -/
def y (s : Slot) := (R.stage s).y

/-- The spin of the stage at slot `s` for the recipe and strip of the phrase. -/
def spin (P : Phrase) (s : Slot) :=
  (R.stage s).spin P.d P.q ε

/-- The vote of the stage at slot `s` at position `j+1` for the recipe and strip of the phrase. -/
def vote (P : Phrase) (s : Slot) :=
  (R.stage s).vote P.d P.q (P.j.val+1) ε

@[legal] lemma legal_y : Legal R.y := by unfold y stage; legal
@[legal] lemma legal_spin (P) : Legal (R.spin P) := by unfold spin stage; legal
@[legal] lemma legal_vote (P) : Legal (R.vote P) := by unfold vote stage; legal

variable {s : Slot} (h : Sector ξ ε s) (P : Phrase)
include R

lemma eps : Eps ε := by trop [R.tangent]

lemma invMod : z.main.G.Mod ε⁻¹ := by trop [R.tangent]

lemma y_eq (s) : R.y s = (F.lamp s y₀).scale ε⁻¹ R.invMod :=
  F.base_eq R.eps _ _

include h

lemma spot : Spot ε y₀ s := ⟨R.eps, ns_std _, by trop [R.good h]⟩

lemma audible : (R.stage s).Sound gS := F.sound (R.spot h)
lemma venue : Venue gS (F.board s) := F.venue (R.spot h).good

lemma y_file : File gS (F.board s) (R.y s) := (R.audible h).ys

lemma spin_book : Book gS (F.board s) (R.spin P s) :=
  (R.audible h).spin _ _ R.eps.2.1

lemma vote_book : Book gS (F.board s) (R.vote P s) :=
  (R.audible h).vote _ _ _ R.eps.2.1

lemma spin_nudged (r) : (R.spin P s r).Nudged (R.y s) (std P.H) :=
  (R.audible h).spin_nudged ..

lemma vote_nudged (r) : (R.vote P s r).Nudged (R.y s) (std P.D) :=
  ((R.audible h).vote_nudged _ _ _ ε P.j.isLt r).mono P.limits.2.2

end Compass
end OAI.NumberTheory.RankCircuits.Collision
