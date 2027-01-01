/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Sample
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Range
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Reprise

/-! # Row-supported strokes and parallel actors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Square Igneous Harp
variable {E : EC.Env}

namespace Igneous

/-- The stroke `x` is supported on row `r`: it vanishes at every axis whose row differs from `r`. -/
@[internal] def OnRow (r : Row) (x : Stroke E) : Prop :=
  ∀ b i, ifst i ≠ r → x b i = 0

namespace Rack
variable {r : Rack} {j : EC.Job E}
/-- The stroke `x` is supported on row `a`: it vanishes at every index whose first component differs
from `a`. -/
def OnRow (a : r.Row) (x : r.Stroke j) : Prop :=
  ∀ b i, i.1 ≠ a → x b i = 0
/-- The permutation `p` of actors is parallel to row `a` when it commutes with every actor shift by
a stroke supported on `a`. -/
def Parallel (a : r.Row) (p : Equiv.Perm (r.Actor j)) : Prop :=
  ∀ x, OnRow a x → Commute p (actorShift x)
end Rack

/-- Parallel to row shifts. -/
@[internal] def Parallel (r : Row) (p : HPerm (Actor E)) : Prop :=
  ★(Rack.Parallel r p)

theorem parallel_iff (r : Row) (p : HPerm (Actor E)) :
    Parallel r p ↔ ∀ x, OnRow r x → Commute p (actorShift x) := by
  unfold Commute SemiconjBy; standardize; rfl

theorem onRow_strike (r : Row) (v : Cols) (z : GridM E) :
    OnRow r (strikeCord (insertCord r v) z) := by
  standardize
  intro b i h
  simp [Rack.strikeCord,Rack.insertCord,h]

end Igneous

namespace Harp

theorem play_pluck_shift (v : Cord) (f : GridM E ⟶ᵢ (field E).K) (a b)
    (h : play (pluck (recalled E v) f) a b ≠ 0) :
    ∃ z : GridM E, a = actorShift (strikeCord v z) b := by
  standardize with h
  classical
  rw [Rack.play_recall] at h
  obtain ⟨z,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at k
  · exact ⟨z,by assumption⟩
  · contradiction

theorem play_pluck_parallel (v : Cord) (f : GridM E ⟶ᵢ (field E).K) (p : HPerm (Actor E))
    (h : ∀ z : GridM E, ∀ a, p (actorShift (strikeCord v z) a) = actorShift (strikeCord v z) (p a))
        :
    (field E).pm p * play (pluck (recalled E v) f) = play (pluck (recalled E v) f) * (field E).pm
        p := by
  apply NF.pm_transport
  standardize with h
  classical
  intro a b
  rw [Rack.play_recall, Rack.play_recall]
  simp only [← h, Equiv.apply_eq_iff_eq]
  exact Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) fun _ => rfl

variable {r : Row} {i : Note E} {a b : Actor E}

theorem SingleRow.shift (h : SingleRow r i) (m : play (noteLine i) a b ≠ 0) :
    ∃ x, OnRow r x ∧ a = actorShift x b := by
  obtain ⟨v,e⟩ := h
  rw [noteLine,e,oneRow] at m
  obtain ⟨z,k⟩ := play_pluck_shift _ _ _ _ m
  exact ⟨_, onRow_strike r v z, k⟩

theorem SingleRow.parallel (h : SingleRow r i) {p : HPerm (Actor E)} (m : Parallel r p) :
    (field E).pm p * play (noteLine i) = play (noteLine i) * (field E).pm p := by
  obtain ⟨v,e⟩ := h
  rw [noteLine,e,oneRow]
  apply play_pluck_parallel
  intro z a
  rw [← HPerm.mul_apply, ← HPerm.mul_apply, ((parallel_iff ..).mp m _ (onRow_strike r v z)).eq]

end Harp
end OAI.NumberTheory.RankCircuits
