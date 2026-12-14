/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Detours
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.RingArc
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkMeetsRing
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WalkCostTakeLe
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CappedSuffixStep

/-!
# Replacing a heavy bond far from the terminals by a perimeter arc

Source: Part V, Section 2. The steps of `proxy_surgery`. The paper's surgery (Part V, Section 2)
converts the capped minimizer to a
raw-priced word by replacing its heavy traversals one after the other. Here the bookkeeping is done
along the minimizer `γ`
(a walk from `0` to `z`) instead of on the current word, which avoids marking original traversals:
at index `j` the
walk `W₁ : 0 → γ(j)` is the already converted prefix, paid at raw weights, and the suffix `γ.drop j`
is still paid at the
capped weights `min(ω_e, M)`; the recorded price of the current word is `Φ_j(W₁) = walkCost ω W₁ +
walkCost (cap) (γ.drop j)`.
One step moves from `j` to some `j' > j`, produces `W₁' : 0 → γ(j')`, and satisfies `Φ_{j'}(W₁') ≤
Φ_j(W₁) + charge` and
`len W₁' ≤ len W₁ + (j' - j) + 520`, with charge `0` for a light bond (`ω_e ≤ M`), `(W_e - M)₊` for
a heavy bond replaced
by a detour route, and `(S_e - M)₊` for a heavy bond replaced by a perimeter arc (Part V, Section
2).

This step: the bond at `j` is heavy and its base `u` is not within `ℓ^∞` distance `65` of `0` or of
`z` (Part V, Section 2: "Otherwise take
the least costly of the 64 raw square perimeters with center `u` and integer radii from 2 through
65"). Take `r ∈ {2, …, 65}`
with `perimeterCost ω u r = minPerimeterCost ω u` (`exists_perimeterCost_eq_minPerimeterCost`); both
terminals are at
distance greater than `r` from `u` and both ends of the bond at distance at most one, hence inside.
`W₁` runs from `0`
(outside) to `γ(j)` (inside) so meets the ring at some index `i` (`walk_meets_ring`); `γ.drop (j+1)`
runs from inside to
`z` (outside) so meets it at some `γ(j')`, `j' ≥ j + 1`. Replace by `W₁.take i` followed by the arc
between the two ring
vertices (`ring_arc`: at most `8 r ≤ 520` steps, cost at most `S_e`); the prefix is no more costly
and no longer than `W₁`
(`walkCost_take_le`), and by `cappedSuffix_step` the discarded part of `γ` carries capped price at
least `M` (it contains the
heavy bond, of capped weight `M`), so the recorded price rises by at most `S_e - M ≤ (S_e - M)₊`.
Uses: `ring_arc`, `walk_meets_ring`, `walkCost_take_le`, `cappedSuffix_step`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Step of the surgery at a heavy bond far from the terminals: replace the intervening portion by a
perimeter arc; the recorded price rises by at most `(S_e - M)₊`.
-/
theorem surgery_step_far
    (ω : Config) (M : ℝ≥0) (z : ℤ × ℤ) (γ : grid.Walk 0 z) (j : ℕ) (hj : j < γ.length)
    (W₁ : grid.Walk 0 (γ.getVert j))
    (u : ℤ × ℤ) (o : Bool)
    (hbond : (γ.getVert j = u ∧ γ.getVert (j + 1) = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) ∨
      (γ.getVert j = u + (cond o (0, 1) (1, 0) : ℤ × ℤ) ∧ γ.getVert (j + 1) = u))
    (hheavy : M < ω (cond o (vEdge u) (hEdge u)))
    (hfar : ¬ ((|u.1| ≤ 65 ∧ |u.2| ≤ 65) ∨ (|u.1 - z.1| ≤ 65 ∧ |u.2 - z.2| ≤ 65))) :
    ∃ j' : ℕ, j < j' ∧ j' ≤ γ.length ∧ ∃ W₁' : grid.Walk 0 (γ.getVert j'),
      ((walkCost ω W₁' : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j') : ℝ≥0) : ℝ≥0∞) ≤
        ((walkCost ω W₁ : ℝ≥0) : ℝ≥0∞) +
          ((walkCost (fun e => min (ω e) M) (γ.drop j) : ℝ≥0) : ℝ≥0∞) +
          ((minPerimeterCost ω u - M : ℝ≥0) : ℝ≥0∞) ∧
      W₁'.length ≤ W₁.length + (j' - j) + 520 := by
  obtain ⟨r, hrmem, hrmin⟩ := exists_perimeterCost_eq_minPerimeterCost ω u
  have hr : 2 ≤ r ∧ r ≤ 65 := by
    simpa only [perimeterRadii, Finset.mem_Icc] using hrmem
  -- the ring `{v | ‖v - u‖_∞ = r}` separates the two terminals from the bond
  have hu0 : (r : ℤ) ≤ max |(0 : ℤ × ℤ).1 - u.1| |(0 : ℤ × ℤ).2 - u.2| := by
    simp only [abs_eq_max_neg, not_or, not_and_or, not_le] at hfar ⊢
    simp only [Prod.fst_zero, Prod.snd_zero]
    omega
  have huz : (r : ℤ) ≤ max |z.1 - u.1| |z.2 - u.2| := by
    simp only [abs_eq_max_neg, not_or, not_and_or, not_le] at hfar ⊢
    omega
  have hnear : ∀ v : ℤ × ℤ, (v = u ∨ v = u + (cond o (0, 1) (1, 0) : ℤ × ℤ)) →
      max |v.1 - u.1| |v.2 - u.2| ≤ (r : ℤ) := by
    rintro v (rfl | rfl) <;> cases o <;> simp <;> omega
  have hj0 : max |(γ.getVert j).1 - u.1| |(γ.getVert j).2 - u.2| ≤ (r : ℤ) :=
    hnear _ (by rcases hbond with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
  have hj1 : max |(γ.getVert (j + 1)).1 - u.1| |(γ.getVert (j + 1)).2 - u.2| ≤ (r : ℤ) :=
    hnear _ (by rcases hbond with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h])
  -- the prefix `W₁` meets the ring at index `i`, the suffix `γ.drop (j+1)` at index `k`
  obtain ⟨i, hi, hiring⟩ := walk_meets_ring u r W₁ (Or.inr ⟨hu0, hj0⟩)
  obtain ⟨k, hk, hkring⟩ := walk_meets_ring u r (γ.drop (j + 1)) (Or.inl ⟨hj1, huz⟩)
  rw [SimpleGraph.Walk.drop_getVert] at hkring
  rw [SimpleGraph.Walk.drop_length] at hk
  obtain ⟨A, hAlen, hAcost⟩ := ring_arc u r (W₁.getVert i) (γ.getVert (j + 1 + k)) hiring hkring
  obtain ⟨hcap, hanti⟩ := cappedSuffix_step ω M z γ j hj u o hbond
  obtain ⟨htake, htakelen⟩ := walkCost_take_le ω W₁ i
  have hjk : j + 1 + k ≤ γ.length := by omega
  refine ⟨j + 1 + k, by omega, hjk, (W₁.take i).append A, ?_, ?_⟩
  · have happ : walkCost ω ((W₁.take i).append A) = walkCost ω (W₁.take i) + walkCost ω A := by
      unfold AhlbergHoffman.walkCost
      rw [SimpleGraph.Walk.darts_append, List.map_append, List.sum_append]
    have hA : walkCost ω A ≤ minPerimeterCost ω u := hrmin ▸ hAcost ω
    have hdrop := hanti (j + 1 + k) (by omega) hjk
    have hmin : min (ω (cond o (vEdge u) (hEdge u))) M = M := min_eq_right hheavy.le
    have hS : minPerimeterCost ω u ≤ M + (minPerimeterCost ω u - M) := le_add_tsub
    have key : walkCost ω ((W₁.take i).append A) +
          walkCost (fun e => min (ω e) M) (γ.drop (j + 1 + k)) ≤
        walkCost ω W₁ + walkCost (fun e => min (ω e) M) (γ.drop j) +
          (minPerimeterCost ω u - M) := by
      rw [happ, hcap, hmin]
      calc walkCost ω (W₁.take i) + walkCost ω A +
            walkCost (fun e => min (ω e) M) (γ.drop (j + 1 + k))
          ≤ walkCost ω W₁ + minPerimeterCost ω u +
              walkCost (fun e => min (ω e) M) (γ.drop (j + 1)) := by gcongr
        _ ≤ walkCost ω W₁ + (M + (minPerimeterCost ω u - M)) +
              walkCost (fun e => min (ω e) M) (γ.drop (j + 1)) := by gcongr
        _ = walkCost ω W₁ + (M + walkCost (fun e => min (ω e) M) (γ.drop (j + 1))) +
              (minPerimeterCost ω u - M) := by ring
    exact_mod_cast key
  · rw [SimpleGraph.Walk.length_append]
    omega

end AhlbergHoffman.Strict.Improvement
