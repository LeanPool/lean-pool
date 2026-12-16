/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame

/-! The row gaps and the support of the option core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- The gap's darts belong to both the relevant prefix and suffix. -/
theorem restore_gap_darts {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {i j : ℕ} (hij : i ≤ j) :
    ((p.drop i).take (j - i)).darts ⊆ (p.take j).darts ∧
      ((p.drop i).take (j - i)).darts ⊆ (p.drop i).darts := by
  constructor
  · intro x hx
    rw [Walk.darts_take, Walk.darts_drop] at hx
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    have hn' := hn
    simp only [List.length_take, List.length_drop] at hn'
    have hi : i + n < (p.darts.take j).length := by simp only [List.length_take]; omega
    rw [Walk.darts_take]
    simpa only [List.getElem_take, List.getElem_drop] using
      (List.getElem_mem hi : getElem (p.darts.take j) (i + n) hi ∈ p.darts.take j)
  · intro x hx
    rw [Walk.darts_take] at hx
    exact List.mem_of_mem_take hx

/-- Layers in the gap between two row segments inherit the lower bound from the first row and
the upper bound from the second. -/
theorem restore_gap_layered {L : ℕ} {a b c d : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {i j : ℕ} (hij : i ≤ j)
    (hpre : IsLayeredWalk L a d (p.take j)) (hpost : IsLayeredWalk L c b (p.drop i)) :
    IsLayeredWalk L c d ((p.drop i).take (j - i)) := by
  obtain ⟨hs₁, hs₂⟩ := restore_gap_darts p hij
  refine ⟨fun x hx => ⟨(hpost.1 x (hs₂ hx)).1, (hpost.1 x (hs₂ hx)).2.1,
    (hpre.1 x (hs₁ hx)).2.2⟩, ?_⟩
  rw [Walk.darts_take]
  exact hpost.2.sublist ((List.take_sublist _ _).map _)

/-- Support of the suffix of the option's ordinary prefix is covered by the indexed height
bound from the frame. -/
theorem restore_height_post_row {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {b : ℕ} (hb : b ≤ p.length)
    (Y : Vertex 1 → ℝ) (M : ℝ)
    (h : ∀ i : ℕ, b ≤ i → i ≤ p.length → |Y (p.getVert i)| ≤ M) :
    ∀ x ∈ (p.drop b).support, |Y x| ≤ M := by
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.drop_length] at hi
  rw [Walk.drop_getVert]
  exact h (b + i) (by omega) (by omega)

/-- Support of the prefix of the option's ordinary suffix is covered by the indexed height
bound from the frame. -/
theorem restore_height_pre_row {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (a : ℕ)
    (Y : Vertex 1 → ℝ) (M : ℝ)
    (h : ∀ i : ℕ, i ≤ a → |Y (p.getVert i)| ≤ M) :
    ∀ x ∈ (p.take a).support, |Y x| ≤ M := by
  intro x hx
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_length] at hi
  rw [Walk.take_getVert, min_eq_right (show i ≤ a by omega)]
  exact h i (by omega)

end FPPCurvature
