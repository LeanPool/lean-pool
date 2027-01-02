/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Seek
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Quench
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Up
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.VF.Forge.Sheen
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.VF.Close

/-! # Fired flags produce dawn data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

variable {z : Archive} {s : Slot}
variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

theorem Fired.chilled (h : Fired X Z) (hs : s.Good pin) (u) :
    Chilled (((extract Z).Y s).cut u) where
  good := hs
  hueFixed c t := by
    have m := t.stalk
    rw [hue_stem] at m
    rw [lance,hue_stem]
    exact (((h.kindled.portrait hs).cut u).paid.invariant (fine z hs)
      (by xtrop only [m])).weaken_eye (by xtrop only [])
  spun a := a.fixed h hs u

theorem Fired.dawn (h : Fired X Z) : Dawn (extract Z) := by
  have k := h.kindled
  exact {
    onY := k.onY
    onK := k.onK
    stable31 := k.stable31
    spectator := fun hs P m u => (h.chilled hs u).fixed m
    res := k.res
    length := fun hs ht u => (k.lengthY hs u).trans (k.lengthY ht u).symm
    budget := fun hs u => (k.budget_pair hs u).1
    junction := ⟨_,k.junction⟩
    vx := k.vx
    ev := k.ev
    lengthK := k.lengthK
    budgetK := k.budgetK
  }

theorem Fired.produced (h : Fired X Z) : Produced X (extract Z) where
  toDawn := h.dawn
  forecast l := h.forecast l (h.kindled.portrait (by xtrop only [l]))
  height := h.kindled.height

/-- VF production, from the square inputs. -/
instance solver : Producer := by
  apply producer_of_sleet
  intro z I _ X l
  obtain ⟨Z,zLegal,h⟩ := fire X l
  exact ⟨fun i => extract (Z i),by legal,fun i hi => (h i hi).produced⟩

end OAI.NumberTheory.RankCircuits.VF.Forge
