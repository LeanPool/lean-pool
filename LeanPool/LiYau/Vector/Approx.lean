/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Active

/-! # Local approximation with vanishing horizontal error -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r : ℝ} {a : ι → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → F}

open LiYau.Envelope
variable {K T : Set X} {L : ι → ℝ}

theorem branch_approx (c : CMDiff ∞ φ) (k : IsCompact K) (m : K.Nonempty)
    (t : IsCompact T) (s : T ⊆ interior K) (i : InjOn φ K)
    (l : ∀ x ∈ K, ∀ y ∈ K, ∀ j, ‖push φ (V j) x - push φ (V j) y‖ ≤ L j * ‖φ x - φ y‖)
    (b : Continuous f) (p : Contact V f) (pr : 0 < r) :
    ∃ (n : ℕ) (a : X → X), (∀ x, a x ∈ K) ∧ (∀ x, IsMaxOn (branch f (cost φ) n x) K (a x)) ∧
      (∀ x ∈ T, |branch f (cost φ) n x (a x) - f x| ≤ r) ∧
      ∀ x ∈ T, ∀ y ∈ K, IsMaxOn (branch f (cost φ) n x) K y →
        horizontalPair V (scaled φ f n (1+r) y) (scaled φ f n (1+r) y) x < 1 := by
  let C := ∑ j, 2 * L j
  have B := cost_cont c.continuous
  obtain ⟨a,u⟩ := selectors k m b B
  have z (x) (_ : x ∈ K) : cost φ x x = 0 := by simp [cost]
  have pos (x) (hx : x ∈ K) (y) (hy : y ∈ K) (d : x ≠ y) : 0 < cost φ x y :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => d (i hx hy e)))) _
  obtain ⟨n,h⟩ := (concentration_bound k t s b B z pos
    (show 0 < min r (r / (|C| + 1)) by positivity)).exists
  refine ⟨n,a n,fun x => (u n x).1,fun x => (u n x).2,?_,?_⟩
  · intro x hx
    exact ((h x hx _ (u n x).1 (u n x).2).2.2.trans_le (min_le_left _ _)).le
  intro x hx y hy d
  obtain ⟨e,j,_⟩ := h x hx y hy d
  apply scaled_bound c (l x (interior_subset (s hx)) y hy) p d e pr
  have g := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp (j.trans_le (min_le_right _ _))
  rw [mul_comm] at g
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show C ≤ |C| + 1 by linarith [le_abs_self C]) (by unfold cost; positivity)) g

end VectorForm
end
end LiYau
