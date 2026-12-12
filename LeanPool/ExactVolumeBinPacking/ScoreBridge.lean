/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.TypeScore
public import LeanPool.ExactVolumeBinPacking.TripleLift
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-!
# Score Bridge
-/

@[expose] public section

open Finset
namespace TripleLift.Witness

variable {α : Type*} {B : ℕ} (w : TripleLift.Witness α B)

theorem score_lower (hp : ∀ i, 0 ≤ w.size i) (x : w.Target) :
    10 * (TypeScore.role x : ℚ) - 1 ≤ w.score 10 x := by
  rcases x with v | (v | ⟨(a | b), (_ | _)⟩)
  · have := w.prefix_nonneg hp v
    norm_num [TypeScore.role, score]
    linarith
  · have := w.prefix_le_one hp v
    norm_num [TypeScore.role, score]
    linarith
  all_goals norm_num [TypeScore.role, score, baseSize]
  linarith [hp a]

theorem clean_matching [Finite α] [DecidableEq w.Target]
    (hp : ∀ i, 0 ≤ w.size i) (d : ℕ) (P : Finset (Finset w.Target))
    (hc : ∀ T ∈ P, T.card = 3)
    (hd : (P : Set (Finset w.Target)).PairwiseDisjoint id)
    (hs : ∀ T ∈ P, ∑ x ∈ T, (w.score 10 x : ℝ) ≤ 0)
    (hn : Fintype.card w.Vertex ≤ P.card + d) :
    ∃ G : Finset (Finset w.Target),
      (∀ A ∈ G, ∀ C ∈ G, A ≠ C → Disjoint A C) ∧
      (∀ T ∈ G, ∃ (u v : w.Vertex) (j : w.Job),
        T = {Sum.inl u, Sum.inr (Sum.inl v), Sum.inr (Sum.inr j)}) ∧
      (∀ T ∈ G, ∑ x ∈ T, w.score 10 x ≤ 0) ∧
      Fintype.card w.Vertex ≤ G.card + 7*d := by
  let _ := Fintype.ofFinite α
  classical
  have hs' (T) (hT : T ∈ P) : ∑ x ∈ T, w.score 10 x ≤ 0 := by exact_mod_cast hs T hT
  obtain ⟨G, sub, hg, hb⟩ := TypeScore.extract TypeScore.role P (Fintype.card w.Vertex) d
    w.card_target (TypeScore.role_total w.card_job.symm) TypeScore.role_le hc hd
    (fun T hT => TypeScore.triple_role_nonpos (w.score_lower hp) (hc T hT) (hs' T hT)) hn
  refine ⟨G, fun A hA C hC hne => hd (sub hA) (sub hC) hne, ?_, fun T hT => hs' T (sub hT), hb⟩
  intro T hT
  classical
  obtain ⟨u,v,j,h⟩ := TypeScore.balanced (hc T (sub hT)) (hg T hT)
  refine ⟨u,v,j,?_⟩
  rw [h]
  ext a
  simp

end TripleLift.Witness
