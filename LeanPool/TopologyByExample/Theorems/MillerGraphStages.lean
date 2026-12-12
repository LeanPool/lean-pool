/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerGraphPerturbations

/-!
# Recursive graph stages with retained avoidance radii

Each finite stage stores exact graph points in the prescribed dense set and
an avoidance margin for its newest forbidden point. Extensions preserve
all old graph points and all stored margins, while making a perturbation
small enough for every earlier geometric tail bound.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X]

/-- A finite graph approximation with exact pins and a new positive avoidance margin. -/
structure Stage (T : Set (X × ℝ)) (q : ℕ → X × ℝ) (n : ℕ) where
  /-- The actual continuous graph function. -/
  map : C(X, ℝ)
  /-- Finitely many exact points already required to remain on the graph. -/
  pins : Finset (X × ℝ)
  /-- Every retained point lies in the prescribed set. -/
  pins_mem : ∀ p ∈ pins, p ∈ T
  /-- The graph contains every retained point exactly. -/
  pins_eq : ∀ p ∈ pins, map p.1 = p.2
  /-- Positive radii retained for all earlier stages. -/
  radius : ℕ → ℝ
  /-- All stored radii are positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- The current forbidden point is separated by more than twice its stored radius. -/
  avoids : 2 * radius n < dist (map (q n).1) (q n).2

variable [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X]

/-- Start arbitrarily close to a supplied function, with enough spare room for the uniform tail. -/
theorem exists_initial_stage (T : Set (X × ℝ)) (q : ℕ → X × ℝ) (f : C(X, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Stage T q 0, dist P.map f + P.radius 0 < ε := by
  classical
  obtain ⟨g, hgf, hgq, _⟩ := exists_pinned_avoid f ∅ (by simp) (q 0) (by simp)
    (half_pos hε)
  let r : ℝ := min (ε / 4) (dist (g (q 0).1) (q 0).2 / 4)
  have hgap : 0 < dist (g (q 0).1) (q 0).2 := dist_pos.mpr hgq
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrg : r ≤ dist (g (q 0).1) (q 0).2 / 4 := min_le_right _ _
  have hrε : r ≤ ε / 4 := min_le_left _ _
  refine ⟨{ map := g
            pins := ∅
            pins_mem := by simp
            pins_eq := by simp
            radius := fun _ ↦ r
            radius_pos := fun _ ↦ hr
            avoids := by linarith }, ?_⟩
  dsimp
  linarith

/-- Extend by an exact dense-set hit and a forbidden-point avoidance, retaining old bounds. -/
theorem exists_next_stage (T : Set (X × ℝ)) (hT : Dense T) (q : ℕ → X × ℝ)
    (hq : ∀ n, q n ∉ T) (n : ℕ) (P : Stage T q n)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ Q : Stage T q (n + 1),
      (∀ i, i ≤ n → Q.radius i = P.radius i) ∧ P.pins ⊆ Q.pins ∧
      (∀ i, i ≤ n → dist P.map Q.map ≤ P.radius i / 2 / 2 ^ n) ∧
      ∃ p ∈ Q.pins, p.1 ∈ U := by
  classical
  let δ : Fin (n + 1) → ℝ := fun i ↦ P.radius i / 2 / 2 ^ n
  have hδ (i : Fin (n + 1)) : 0 < δ i := by
    have := P.radius_pos i
    dsimp [δ]
    positivity
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
  obtain ⟨g, p, hpT, hpU, hgp, hgdist, hgq, hgF⟩ := exists_pinned_hit_avoid T hT
    P.map P.pins P.pins_mem P.pins_eq hU hUne (q (n + 1)) (hq (n + 1)) hη
  let r : ℝ := dist (g (q (n + 1)).1) (q (n + 1)).2 / 4
  have hr : 0 < r := div_pos (dist_pos.mpr hgq) (by norm_num)
  let Q : Stage T q (n + 1) :=
    { map := g
      pins := insert p P.pins
      pins_mem := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hpT
        · exact P.pins_mem z hz
      pins_eq := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hgp
        · exact hgF z hz
      radius := Function.update P.radius (n + 1) r
      radius_pos := by
        intro i
        by_cases hi : i = n + 1
        · simp only [hi, Function.update_self]; exact hr
        · simpa only [Function.update_of_ne hi] using P.radius_pos i
      avoids := by
        simp only [Function.update_self]
        dsimp [r] at hr ⊢
        linarith }
  refine ⟨Q, (fun i hi ↦ Function.update_of_ne (by omega) _ _), ?_, ?_, ?_⟩
  · exact Finset.subset_insert _ _
  · intro i hi
    rw [dist_comm]
    exact hgdist.le.trans (Finset.inf'_le δ (Finset.mem_univ (⟨i, by omega⟩ : Fin (n + 1))))
  · exact ⟨p, Finset.mem_insert_self _ _, hpU⟩

end TopologyByExample.MillerGraphs
