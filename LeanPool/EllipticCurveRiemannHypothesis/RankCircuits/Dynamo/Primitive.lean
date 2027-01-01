/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Dynamo.Maximum
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Step
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Extrema
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Residue

/-! # Primitives of legal functions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

variable {g : Scale}

theorem primitive {f : ℕˢ → g.R} (lf : Legal f) {n : ℕˢ} (m : g.Mod n) :
    ∃ F : ℕˢ → g.R, Legal F ∧ ∀ i < n, F (i+1) - F i = f i := by
  classical
  have := Scale.small_hFin m
  refine ⟨fun i => Scale.sum (fun j : HFin n => if hval j < i then f (hval j) else 0),by
      legal,fun i h => ?_⟩
  obtain ⟨x,rfl⟩ : ∃ x : HFin n, i = hval x := by standardize with h; exact ⟨⟨_,h⟩,rfl⟩
  rw [← Scale.sum_sub (by legal) (by legal)]
  refine Eq.trans ?_ (Scale.sum_spike x _)
  congr 1; funext j
  by_cases e : x = j
  · have : hval j < hval j + 1 := by standardize; omega
    simp [e,this]
  have : hval j < hval x + 1 ↔ hval j < hval x := by standardize with e; omega
  simp [this,e]

theorem on_interval {F : ℕˢ → g.R} (l : Legal F)
    {a b : ℕˢ} (e : a ≤ b) (m : g.Mod b)
    (step : ∀ i, a ≤ i → i < b → F i ≤ F (i + 1)) :
    F a ≤ F b := by
  have w := Legal.ascend (f:=fun i => F (a+i)) (by legal)
    (n:=b-a) (by xrtrop +cash)
  rw [add_zero,show a + (b - a) = b by xrtrop +cash] at w
  apply w
  intro i h
  rw [← add_assoc]
  exact step _ (by xrtrop +cash) (by xrtrop +cash)

theorem step_exists {F : ℕˢ → g.R} (l : Legal F)
    {n : ℕˢ} (p : 0 < n) (m : g.Mod n) :
    ∃ i, i < n ∧ g.res n * (F (i+1)-F i) ≤ F n - F 0 := by
  have := Scale.small_hFin m
  have : Nonempty (HFin n) := by standardize with p; exact ⟨⟨0,p⟩⟩
  obtain ⟨i,h⟩ := Legal.exists_min (f:=fun i : HFin n => F (hval i+1)-F (hval i)) (by legal)
  refine ⟨hval i,by standardize; exact i.isLt,?_⟩
  have eq := Scale.sum_const (I:=HFin n) (F (hval i+1)-F (hval i))
  rw [show hcard (HFin n) = n by standardize; simp] at eq
  rw [← eq,← l.sum_step]
  apply Scale.sum_mono
  · legal
  · legal
  exact h

end OAI.NumberTheory.RankCircuits.Dynamo
