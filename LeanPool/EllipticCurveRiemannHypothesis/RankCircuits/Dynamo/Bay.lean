/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Start
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Duet
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Crystal.Maneuver

/-! # Bays of histories and levels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp Crystal.Deck

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Fuel for a duet with given clocks. -/
@[internal] def both (d : Duet) (c : Clocks) : Fuel :=
  .pair (duetRow d 0) (ifst c) (duetRow d 1) (isnd c)

/-- The condition that both clocks have absolute value at most `horizon`. -/
@[internal] def Center (c : Clocks) : Prop := |ifst c| ≤ horizon ∧ |isnd c| ≤ horizon

/-- The condition that both rows of the duet `d` are fresh in the history `h`. -/
@[internal] def Hist.Free (h : Hist) (d : Duet) : Prop :=
  h.Fresh (duetRow d 0) ∧ h.Fresh (duetRow d 1)

theorem duet_ne (d : Duet) : duetRow d 0 ≠ duetRow d 1 :=
  fun e => (show (0 : Legs) ≠ 1 by standardize; decide) (duetRow_inj d e)

@[simp] theorem both_shift (d c t) :
    (both d c).shift t = both d (slide c t) := by
  simp [both,slide,add_comm]

@[simp] theorem centered_both (d c) : Centered (both d c) ↔ Center c := by
  simp [both,Center,duet_ne]

@[simp] theorem fresh_both (h : Hist) (d c) :
    h.permit.Fresh (both d c) ↔ h.Free d := by
  simp [both,Hist.Free]

theorem Hist.Free.of_prefix {h k : Hist} {d}
    (f : k.Free d) (p : h.Prefix k) : h.Free d :=
  ⟨p.fresh f.1,p.fresh f.2⟩

theorem Hist.OK.fits {h : Hist} (o : h.OK) (i : Level) :
    ∃ d : Duet, ifst d = i ∧ h.Free d := by
  obtain ⟨x,fx⟩ := o.fresh i (std true)
  obtain ⟨y,fy⟩ := o.fresh i (std false)
  exact ⟨duet i x y,by standardize; rfl, by simp [Hist.Free,fx,fy]⟩

/-- The type of bays: pairs of a history and a level. -/
abbrev Bay := (HistObj ×ᵢ Level).El

namespace Bay
/-- The bay with history `h` and level `i`. -/
@[internal] def mk (h : Hist) (i : Level) : Bay := ipair h i
/-- The history component of a bay. -/
@[internal] def root (b : Bay) : Hist := ifst b
/-- The level component of a bay. -/
@[internal] def level (b : Bay) : Level := isnd b

@[simp] theorem root_mk (h i) : (mk h i).root = h := by standardize; rfl
@[simp] theorem level_mk (h i) : (mk h i).level = i := by standardize; rfl
@[simp] theorem mk_eta (b : Bay) : mk b.root b.level = b := by standardize; rfl

/-- Radius for final outputs. -/
abbrev radius := QN 100

variable (b : Bay)

/-- Room for outputs. -/
@[internal] def Good : Prop := b.root.len + radius ≤ histCap

/-- The condition that the root of `b` is a prefix of `h` and `h` is at most `radius` longer than
the root. -/
@[internal] def Within (h : Hist) : Prop :=
  b.root.Prefix h ∧ h.len ≤ b.root.len + radius

/-- The condition that `h` is within the bay, the row `r` has the level of the bay, and `r` is fresh
in `h`. -/
@[internal] def HasRow (h : Hist) (r : Row) : Prop :=
  b.Within h ∧ rowLevel r = b.level ∧ h.Fresh r

/-- The condition that `h` is within the bay, the duet `d` has the level of the bay, and `d` is free
in `h`. -/
@[internal] def Has (h : Hist) (d : Duet) : Prop :=
  b.Within h ∧ ifst d = b.level ∧ h.Free d

theorem here : b.Within b.root :=
  ⟨Hist.refl _,by xrtrop +cash⟩

variable {b} {h : Hist} {r : Row} {d : Duet}

theorem Within.ok (w : b.Within h) (g : b.Good) : h.OK := w.2.trans g

theorem Within.exists (w : b.Within h) (g : b.Good) : ∃ d, b.Has h d := by
  obtain ⟨d,e,f⟩ := (w.ok g).fits b.level; exact ⟨d,w,e,f⟩

theorem Has.hor (t : b.Has h d) : b.HasRow h (duetRow d 0) :=
  ⟨t.1,by rw [duetRow_level,t.2.1],t.2.2.1⟩

theorem Has.ver (t : b.Has h d) : b.HasRow h (duetRow d 1) :=
  ⟨t.1,by rw [duetRow_level,t.2.1],t.2.2.2⟩

theorem HasRow.paired (t : b.HasRow h r) (g : b.Good) :
    ∃ d, b.Has h d ∧ (duetRow d 0 = r ∨ duetRow d 1 = r) := by
  obtain ⟨w,l,f⟩ := t
  have ok := w.ok g
  have e : rowBit r = std true ∨ rowBit r = std false := by standardize; grind
  have eq := row_eta r
  rcases e with e|e <;> rw [l,e] at eq
  · obtain ⟨y,fy⟩ := ok.fresh b.level (std false)
    exact ⟨duet b.level (rowCopy r) y,⟨w,by standardize; rfl,
      by simp [Hist.Free,eq,f,fy]⟩, Or.inl (by simpa)⟩
  · obtain ⟨x,fx⟩ := ok.fresh b.level (std true)
    exact ⟨duet b.level x (rowCopy r),⟨w,by standardize; rfl,
      by simp [Hist.Free,eq,f,fx]⟩, Or.inr (by simpa)⟩

end Bay
end OAI.NumberTheory.RankCircuits.Dynamo
