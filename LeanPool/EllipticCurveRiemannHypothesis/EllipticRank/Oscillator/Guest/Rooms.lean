/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Body.Pair
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Leaf.Shunt

/-! # Lobby, annex and guest rooms of the source -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

/-- The feed type of the radio. -/
abbrev Feed := Radio.Feed
variable {E : EC.Env}

/-- A tuple of feeds, one for each room. -/
abbrev Rooms (E : EC.Env) := HFin Radio.rooms ⟶ᵢ Feed E

/-- The projection from the source to its first feed component. -/
@[internal] def lobby (E : EC.Env) : Source E ⟶ᵢ Feed E := ★(Prod.fst)

/-- The projection from the source to its tuple of room feeds. -/
@[internal] def annex (E : EC.Env) : Source E ⟶ᵢ Rooms E := ★(Prod.snd)

/-- The feed of room `i` if `i` is in range, and otherwise the lobby feed. -/
@[internal] def guest (E : EC.Env) (i : ℕˢ) : Source E ⟶ᵢ Feed E :=
  ★[n := Radio.rooms](fun x => if h : i < n then x.2 ⟨i,h⟩ else x.1)

variable {B C : Obj.{0}} {i : ℕˢ}

/-- An internal map from the feed to `B`. -/
abbrev Read (E : EC.Env) (B : Obj.{0}) := Feed E ⟶ᵢ B

/-- The read `X` applied to the lobby feed of the source. -/
@[internal] def primary (X : Read E B) : Source E ⟶ᵢ B :=
  opack fun x => X (lobby E x)

/-- The read `X` applied to the feed of guest `i`. -/
@[internal] def visit (i : ℕˢ) (X : Read E B) : Source E ⟶ᵢ B :=
  opack fun x => X (guest E i x)

theorem primary_ind (X : Read E B) : hIndep (primary X) (annex E) := by
  have fin : HFinite (Feed E) := inferInstance
  standardize with fin
  exact Indep.fst_snd.of (fun _ _ e => congrArg X e) (.refl _)

theorem primary_h (X : Read E B) : hH (primary X) = hH X := by
  standardize; exact Uniform.fst.H_comp X

theorem visit_annex (hi : i < Radio.rooms) (X : Read E B) :
    hFactors (visit i X) (annex E) := by
  standardize with hi
  intro x y h
  simp [h,hi]

theorem visit_h (hi : i < Radio.rooms) (X : Read E B) :
    hH (visit i X) = hH X := by
  standardize with hi
  simp only [hi,dite_eq_left]
  exact (Uniform.snd.comp (uniform_coordinate (T:=fun _ => _) (⟨i,hi⟩ : Fin _))).H_comp X

theorem broad_room (hi : i < Radio.rooms) : Broad i := by
  let f : HFin Radio.rooms ⟶ᵢ ℕˢ := ★(Fin.val)
  obtain ⟨x,rfl⟩ : ∃ x : HFin Radio.rooms, i = f x := by
    standardize with hi; exact ⟨⟨i,hi⟩,rfl⟩
  have u : Terse x := terse_card (by brief) (by rw [hcard_hFin]; trop) _
  brief

/-- The source permutation acting by `p` on the lobby feed and trivially on the rooms. -/
@[internal] def steerLobby (p : HPerm (Feed E)) : HPerm (Source E) :=
  ★(p.prodCongr (Equiv.refl _))

/-- A recoding fixing the first i guest rooms (may affect lobby). -/
@[internal] def ChecksIn (p : HPerm (Source E)) (i : ℕˢ) : Prop :=
  ∀ j < i, ∀ x, guest E j (p x) = guest E j x

theorem lobby_checks (p : HPerm (Feed E)) (h : i ≤ Radio.rooms) :
    ChecksIn (steerLobby p) i := by
  standardize with h
  intro j hj x
  simp only [dite_eq_left (hj.trans_le h)]; rfl

end OAI.NumberTheory.RankCircuits.Ramp
