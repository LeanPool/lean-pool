/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Helpers for `boundedMinimizer_local`: the first minimizer is measurable in the weights of the ball

Source: Part V, Proposition 2.3 and Sections 2 and 3.3. A walk of at most `L` steps from `0` stays
in the `ℓ¹`-ball of radius `L`
(`norm_le_length_of_mem_support`), so its cost is a function of the weights of the edges `ballEdges
L` with both ends
in the ball (`walkCost_eq_costOn`), measurable in these weights (`measurable_costOn`). For a finite
set of walks, the
level sets of the first minimizer are measurable with respect to any family of measurable costs
(`measurableSet_firstMinimizer_eq`), and the first minimizer depends only on the costs on the set
(`firstMinimizer_eq_some_congr`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BoundedMinimizerLocalAux

/-! ### Walks stay within their length of the starting point -/

/-- Every vertex of a walk is within `ℓ¹` distance the length of the walk from its starting point.
-/
theorem norm_le_length_of_mem_support : ∀ {x y : ℤ × ℤ} (p : grid.Walk x y) {v : ℤ × ℤ},
    v ∈ p.support → (v.1 - x.1).natAbs + (v.2 - x.2).natAbs ≤ p.length
  | _, _, .nil, v, hv => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv
    simp
  | x, _, .cons (v := x') h p, v, hv => by
    have ih := norm_le_length_of_mem_support p (v := v)
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rw [SimpleGraph.Walk.length_cons]
    rcases hv with rfl | hv
    · omega
    · have h1 := ih hv
      rcases gridAdj_iff.1 h with rfl | rfl | rfl | rfl <;> simp at h1 ⊢ <;> omega

/-- A walk from `0` of at most `L` steps has all its vertices in the `ℓ¹`-ball of radius `L`. -/
theorem mem_support_norm_le {z : ℤ × ℤ} {L : ℕ} {p : grid.Walk 0 z} (hp : p.length ≤ L) {v : ℤ × ℤ}
    (hv : v ∈ p.support) : v.1.natAbs + v.2.natAbs ≤ L := by
  have h1 := norm_le_length_of_mem_support p hv
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
  omega

/-! ### The weights in the ball -/

/-- The edges with both ends in the `ℓ¹`-ball of radius `L`. -/
def ballEdges (L : ℕ) : Set Edge := {e | ∀ v ∈ e.val, v.1.natAbs + v.2.natAbs ≤ L}

open Classical in
/-- The cost of a walk computed from weights on the edges in the ball only (edges outside the ball
cost `0`).
-/
noncomputable def costOn (L : ℕ) (ξ : ballEdges L → ℝ≥0) {x y : ℤ × ℤ} (p : grid.Walk x y) : ℝ≥0 :=
  (p.darts.map fun t =>
    if h : (⟨t.edge, t.edge_mem⟩ : Edge) ∈ ballEdges L then ξ ⟨_, h⟩ else 0).sum

/-- The cost computed in the ball is a measurable function of the weights in the ball. -/
theorem measurable_costOn (L : ℕ) {x y : ℤ × ℤ} (p : grid.Walk x y) :
    Measurable fun ξ : ballEdges L → ℝ≥0 => costOn L ξ p := by
  classical
  unfold costOn
  generalize p.darts = l
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Measurable.add ?_ ih
    by_cases h : (⟨t.edge, t.edge_mem⟩ : Edge) ∈ ballEdges L
    · simp only [h, dite_true]
      exact measurable_pi_apply _
    · simp only [h, dite_false]
      exact measurable_const

/-- Both ends of every dart of a walk from `0` of at most `L` steps lie in the ball. -/
theorem dart_edge_mem_ballEdges {z : ℤ × ℤ} {L : ℕ} {p : grid.Walk 0 z} (hp : p.length ≤ L)
    {t : grid.Dart} (ht : t ∈ p.darts) : (⟨t.edge, t.edge_mem⟩ : Edge) ∈ ballEdges L := by
  intro v hv
  have hv' : v ∈ t.edge := hv
  have h1 : t.edge = s(t.fst, t.snd) := rfl
  rw [h1, Sym2.mem_iff] at hv'
  rcases hv' with rfl | rfl
  · exact mem_support_norm_le hp (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p ht)
  · exact mem_support_norm_le hp (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p ht)

/-- The cost of a walk from `0` of at most `L` steps is the cost computed from the weights in the
ball.
-/
theorem walkCost_eq_costOn {z : ℤ × ℤ} {L : ℕ} {p : grid.Walk 0 z} (hp : p.length ≤ L) (ω : Config)
  :
    walkCost ω p = costOn L (fun e : ballEdges L => ω e.val) p := by
  classical
  unfold walkCost costOn
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [dart_edge_mem_ballEdges hp ht, dite_true]

/-! ### Level sets of the first minimizer -/

/-- The first minimizer depends only on the costs of the walks in the set. -/
theorem firstMinimizer_eq_some_congr {x y : ℤ × ℤ} {S : Set (grid.Walk x y)}
    {cost cost' : grid.Walk x y → ℝ} (h : ∀ p ∈ S, cost p = cost' p) (w : grid.Walk x y) :
    firstMinimizer S cost = some w ↔ firstMinimizer S cost' = some w := by
  have key : ∀ {c c' : grid.Walk x y → ℝ}, (∀ p ∈ S, c p = c' p) →
      firstMinimizer S c = some w → firstMinimizer S c' = some w := by
    intro c c' h hc
    obtain ⟨⟨hw, hmin⟩, hleast⟩ := firstMinimizer_eq_some_iff.1 hc
    refine firstMinimizer_eq_some_iff.2 ⟨⟨hw, fun γ' hγ' => ?_⟩, fun γ' hγ' hmin' => ?_⟩
    · rw [← h w hw, ← h γ' hγ']
      exact hmin γ' hγ'
    · refine hleast γ' hγ' fun γ'' hγ'' => ?_
      rw [h γ' hγ', h γ'' hγ'']
      exact hmin' γ'' hγ''
  exact ⟨key h, key fun p hp => (h p hp).symm⟩

/-- The level sets of the first minimizer over a finite set of walks are measurable when the costs
are.
-/
theorem measurableSet_firstMinimizer_eq {α : Type*} [MeasurableSpace α] {x y : ℤ × ℤ}
    {S : Set (grid.Walk x y)} (hS : S.Finite) (c : α → grid.Walk x y → ℝ)
    (hc : ∀ p, Measurable fun a => c a p) (w : grid.Walk x y) :
    MeasurableSet {a | firstMinimizer S (c a) = some w} := by
  by_cases hw : w ∈ S
  · have hset : {a | firstMinimizer S (c a) = some w} =
        (⋂ γ' ∈ S, {a | c a w ≤ c a γ'}) ∩
          ⋂ γ' ∈ S, {a | (∀ γ'' ∈ S, c a γ' ≤ c a γ'') → walkCode w ≤ walkCode γ'} := by
      ext a
      simp only [firstMinimizer_eq_some_iff, hw, true_and, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter]
    rw [hset]
    refine MeasurableSet.inter (MeasurableSet.biInter hS.countable fun γ' _ => ?_)
      (MeasurableSet.biInter hS.countable fun γ' _ => ?_)
    · exact measurableSet_le (hc w) (hc γ')
    · by_cases hle : walkCode w ≤ walkCode γ'
      · simp only [hle, implies_true, Set.ofPred_true]
        exact MeasurableSet.univ
      · have h2 : {a | (∀ γ'' ∈ S, c a γ' ≤ c a γ'') → walkCode w ≤ walkCode γ'} =
            (⋂ γ'' ∈ S, {a | c a γ' ≤ c a γ''})ᶜ := by
          ext a
          simp [hle]
        rw [h2]
        exact (MeasurableSet.biInter hS.countable fun γ'' _ => measurableSet_le (hc γ') (hc
          γ'')).compl
  · have : {a | firstMinimizer S (c a) = some w} = ∅ := by
      ext a
      simp only [firstMinimizer_eq_some_iff, hw, false_and, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false]
    rw [this]
    exact MeasurableSet.empty

end AhlbergHoffman.Strict.Improvement.BoundedMinimizerLocalAux
