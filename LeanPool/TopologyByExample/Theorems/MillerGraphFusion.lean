/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerGraphStages
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform fusion constructs a countably avoiding graph

Finite clopen perturbations are chosen with all earlier radii retained.
Their uniform limit avoids every enumerated forbidden point and contains
an exact prescribed-set point in each enumerated open horizontal region.
The limit can be required to approximate any initial continuous function.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Filter

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] [T1Space X]

/-- An actual uniform limit hits all chosen open regions and avoids all chosen forbidden points. -/
theorem exists_graph_of_sequences (T : Set (X × ℝ)) (hT : Dense T)
    (q : ℕ → X × ℝ) (hq : ∀ n, q n ∉ T) (U : ℕ → Set X)
    (hU : ∀ n, IsOpen (U n)) (hUne : ∀ n, (U n).Nonempty)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ n, g (q n).1 ≠ (q n).2) ∧
      ∀ n, ∃ x ∈ U n, (x, g x) ∈ T := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_initial_stage T q f hε
  choose next hradius hpins hstep hhit using fun n (P : Stage T q n) ↦
    exists_next_stage T hT q hq n P (hU n) (hUne n)
  let P : (n : ℕ) → Stage T q n := Nat.rec P₀ next
  let r : ℕ → ℝ := fun i ↦ (P i).radius i
  let u : ℕ → C(X, ℝ) := fun n ↦ (P n).map
  have rpos (i : ℕ) : 0 < r i := (P i).radius_pos i
  have radius_eq (i n : ℕ) (hin : i ≤ n) : (P n).radius i = r i := by
    induction n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        rfl
      · have hn : i ≤ n := by omega
        exact (hradius n (P n) i hn).trans (ih hn)
  have hbound (i n : ℕ) (hin : i ≤ n) : dist (u n) (u (n + 1)) ≤ r i / 2 / 2 ^ n := by
    have h := hstep n (P n) i hin
    rw [radius_eq i n hin] at h
    exact h
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric_two (C := r 0)
    (fun n ↦ hbound 0 n (Nat.zero_le n))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have herror (i : ℕ) : dist (u i) g ≤ r i := by
    let v : ℕ → C(X, ℝ) := fun n ↦ u (max i n)
    have hvs (n : ℕ) : dist (v n) (v (n + 1)) ≤ r i / 2 / 2 ^ n := by
      have hr := rpos i
      by_cases hin : i ≤ n
      · simpa only [v, max_eq_right hin, max_eq_right (show i ≤ n + 1 by omega)]
          using hbound i n hin
      · simp only [v, max_eq_left (show n ≤ i by omega),
          max_eq_left (show n + 1 ≤ i by omega), dist_self]
        positivity
    have heq : v =ᶠ[atTop] u := by
      filter_upwards [eventually_ge_atTop i] with n hn
      exact congrArg u (max_eq_right hn)
    have hv : Tendsto v atTop (𝓝 g) := hg.congr' heq.symm
    have hb := dist_le_of_le_geometric_two_of_tendsto₀ (C := r i) hvs hv
    simpa only [v, max_eq_left (Nat.zero_le i)] using hb
  have hretained {i j : ℕ} (hij : i ≤ j) : (P i).pins ⊆ (P j).pins := by
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ j hij ih => exact ih.trans (hpins j (P j))
  have hpersistent (i : ℕ) (p : X × ℝ) (hp : p ∈ (P i).pins) : g p.1 = p.2 := by
    have heq : (fun n ↦ u n p.1) =ᶠ[atTop] (fun _ ↦ p.2) := by
      filter_upwards [eventually_ge_atTop i] with n hn
      exact (P n).pins_eq p (hretained hn hp)
    have hlim : Tendsto (fun n ↦ u n p.1) atTop (𝓝 (g p.1)) :=
      (continuous_eval_const p.1).continuousAt.tendsto.comp hg
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  refine ⟨g, ?_, ?_, ?_⟩
  · have he := herror 0
    have ht := dist_triangle g (u 0) f
    rw [dist_comm g (u 0)] at ht
    change dist P₀.map f + r 0 < ε at hP₀
    change dist (u 0) f + r 0 < ε at hP₀
    linarith
  · intro n he
    have hsep := (P n).avoids
    have herr := (ContinuousMap.dist_apply_le_dist (q n).1).trans (herror n)
    rw [he] at herr
    change 2 * r n < dist (u n (q n).1) (q n).2 at hsep
    have hr := rpos n
    linarith
  · intro n
    obtain ⟨p, hp, hpU⟩ := hhit n (P n)
    refine ⟨p.1, hpU, ?_⟩
    have he : g p.1 = p.2 := hpersistent (n + 1) p hp
    rw [he]
    exact (P (n + 1)).pins_mem p hp

end TopologyByExample.MillerGraphs
