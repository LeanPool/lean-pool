/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Plots
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Covered

/-! # Stocks of bounded boxes in an arena -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
variable {g : Scale} {A : Arena g}

/-- An arena in which every legal family with a nonnegative bound has minted boxes. -/
class BoxStock (A : Arena g) : Prop where
  box {P : Probe} (v : P → A.Obj) (b : g.R) : Legal v → 0 ≤ b →
    Minted (fun i => {X : (v i).Pt // X.box b})

variable [A.BoxStock] {I : NSA.Obj}

/-- Minting boxes, in families. -/
theorem minted_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  obtain ⟨b,hb⟩ : ∃ b, ∀ i, a i ≤ b := by
    by_cases h : Nonempty I
    · obtain ⟨m,_,b⟩ := (Covered.internal I I h).max (fun _ i => a i) (by legal)
      exact ⟨_, b h.some⟩
    exact ⟨0,fun i => (h ⟨i⟩).elim⟩
  apply Minted.of_probe
  intro P r
  exact (BoxStock.box (fun i => v (r i)) (max b 0) (by legal)
    (le_max_right ..)).retract (fun i X => ⟨_, X.val.clip_box (p (r i))⟩)
    (fun i X => ⟨_,X.property.mono ((hb _).trans (le_max_left ..))⟩) (by rich) (by rich)
    (fun i X => Subtype.ext X.property.clip)

theorem minted_box_petit (v : I → A.Obj) (a : I → g.R)
    (hv : Petit v) (ha : Petit a) (p : ∀ i, 0 ≤ a i) :
    Minted (fun i => {X : (v i).Pt // X.box (a i)}) := by
  small_hoist v a with P r f
  exact (minted_box (fun i => v (r i)) (fun i => a (r i)) (by rich) (by rich)
    (fun _ => p _)).pull f

theorem stocked_box [Testable I] (v : I → A.Obj) (a : I → g.R)
    (lv : Legal v) (la : Legal a) (p : ∀ i, 0 ≤ a i) :
    Stocked (fun i => {X : (v i).Pt // X.box (a i)}) :=
  (minted_box v a lv la p).stocked

end OAI.NumberTheory.RankCircuits.Arena
