/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Gate.Lesson.DPI

/-! # Triangle inequality over disjoint sets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
variable {E : Env}

variable {A : Type} [AddCommGroup A] {s t : Finset E.Root}
  {x y z : E.Ω → A}

open scoped Classical in
lemma Over.triangle (h : Over s z) (d : Disjoint s t) (l : L₀ t x) (m : L₀ t y) :
    H₀ t (x+y) ≤ H₀ (s ∪ t) (z+x) + H₀ (s ∪ t) (z+ -y) - H₀ s z := by
  have p : Over s (fun u => (z u,z u)) :=
    h.map (fun _ _ => congrArg (fun a => (a,a))) (fun _ _ => congrArg Prod.fst)
  let f := AddMonoidHom.fst A A - AddMonoidHom.snd A A
  have n : L₀ t (-y) := Live.map m (- ·)
  have j := p.dpi (Live.pair l n) d f
  change H₀ _ ((z+x) - (z+ -y)) ≤
    H₀ _ (fun u => ((z+x) u,(z+ -y) u)) - _ + H₀ _ (z-z) at j
  have e : H₀ s (z-z) = 0 := by
    rw [sub_self]; exact (good_roots ..).H_zero fun _ _ => rfl
  have xy : L₀ t (x+y) := Live.map₂ l m (·+·)
  rw [e,add_zero,show (z+x) - (z+ -y) = x+y by abel,
    H₀_subset Finset.subset_union_right xy, p.entropy,← h.entropy] at j
  exact j.trans (sub_le_sub ((good_roots ..).H_pair
    (Live.map₂ (L₀_sub Finset.subset_union_left h.live) (L₀_sub Finset.subset_union_right l) (·+·))
    (Live.map₂ (L₀_sub (by simp) h.live) (L₀_sub (by simp) n) _)) le_rfl)

end OAI.NumberTheory.EllipticRank.Gate
