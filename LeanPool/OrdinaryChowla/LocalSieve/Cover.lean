/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalSieve.Budget
public import LeanPool.OrdinaryChowla.Progressions.Geometry.QuantitativeMetricPartition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative covers from a bounded chart

A Lipschitz surjection from a bounded coordinate box yields a single
code for all points. The code can be used on any trajectory.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped NNReal
namespace Chowla.LocalSieve

variable {X ι : Type*} {C r : ℝ}

/-- A code of prescribed cardinality and diameter. -/
def Code (d : X → X → ℝ) (C r : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : X → Fin n, ∀ x x', y x = y x' → d x x' ≤ r

theorem Code.cover {d : X → X → ℝ} (c : Code d C r) (N : ℕ) (traj : ℕ → X) :
    ∃ n : ℕ, (n : ℝ) ≤ C ∧ ∃ y : ℕ → Fin n, Cover N d traj y r := by
  obtain ⟨n, hn, y, hy⟩ := c
  exact ⟨n, hn, y ∘ traj, fun _ _ _ _ he => hy _ _ he⟩

theorem code_of_centers [PseudoMetricSpace X] [Fintype ι] (centers : ι → X)
    (h : ∀ x, ∃ i, dist x (centers i) ≤ r) (hc : (Fintype.card ι : ℝ) ≤ C) :
    Code (dist : X → X → ℝ) C (2 * r) := by
  choose idx hi using h
  refine ⟨Fintype.card ι, hc, Fintype.equivFin ι ∘ idx, ?_⟩
  intro x y he
  have hij : idx x = idx y := (Fintype.equivFin ι).injective he
  have hx := hi x
  rw [hij] at hx
  rw [two_mul]
  exact (dist_triangle_right x y (centers (idx y))).trans (add_le_add hx (hi y))

theorem code_of_box [PseudoMetricSpace X] [Fintype ι]
    (f : (ι → ℝ) → X) {K : ℝ≥0} {B u : ℝ}
    (hB : 0 < B) (hr : 0 < r) (hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B})
    (hc : ∀ x, ∃ v, (∀ i, |v i| ≤ B) ∧ f v = x) {D : ℕ} (hD : 2 ≤ D)
    (hu : 0 ≤ u) (hι : (Fintype.card ι : ℝ) ≤ u)
    (hb : B ≤ Real.exp ((u + D) ^ D)) (hk : (K : ℝ) ≤ Real.exp ((u + D) ^ D))
    (hi : 1 / r ≤ Real.exp ((u + D) ^ D)) :
    Code (dist : X → X → ℝ) (Real.exp ((u + (D + 5 : ℕ)) ^ (D + 5))) (2 * r) := by
  classical
  obtain ⟨centers, h⟩ := exists_finite_metric_cover_of_box f hB hr hf hc
  apply code_of_centers centers h
  rw [Fintype.card_fun, Fintype.card_fin]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    boxCoverCount_le_exp D _ hD K hB.le hr hu hι hb hk hi

theorem uniform_of_code {P H H₀ Q : ℕ} {T : ℝ} {d : X → X → ℝ}
    (hP : 200 ^ 4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hs : Room P H₀ Q C T)
    (c : Code d C (2 * (1 / (8 * (Q : ℝ) * T)))) (traj : ℕ → X) :
    Uniform P (P * H) Q T d traj := by
  rw [show 2 * (1 / (8 * (Q : ℝ) * T)) = 1 / (4 * (Q : ℝ) * T) by ring] at c
  obtain ⟨n, hn, y, hy⟩ := c.cover (P * H) traj
  rw [← Fintype.card_fin n] at hn
  exact uniform_of_cover hP h₀ hp hh hQ hT hn hs hy

end Chowla.LocalSieve
