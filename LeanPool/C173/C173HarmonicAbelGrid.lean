/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call27ScalarVariation
public import LeanPool.C173.C173StoppedRiemann

/-! # Right-sampled harmonic forcing kernels on the actual time mesh -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C173

/-- The exact finite Abel identity for the right-sampled exponential kernel.
This orientation uses left evaluations of the continuous forcing in the
ordinary integral correction. -/
theorem harmonic_right_grid_abel (rate t : ℝ) (b : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n,
      Call27.sourceKernel rate t (p (j + 1)) * (b (p (j + 1)) - b (p j))) =
      Call27.sourceKernel rate t (p n) * b (p n) -
        Call27.sourceKernel rate t (p 0) * b (p 0) -
      ∑ j ∈ Finset.range n, b (p j) *
        ∫ s in p j..p (j + 1), rate * Call27.sourceKernel rate t s := by
  let k := Call27.sourceKernel rate t
  have hcell (j : ℕ) : k (p (j + 1)) * (b (p (j + 1)) - b (p j)) =
      (k (p (j + 1)) * b (p (j + 1)) - k (p j) * b (p j)) -
      b (p j) * (k (p (j + 1)) - k (p j)) := by ring
  simp_rw [Call27.sourceKernel_change]
  change (∑ j ∈ Finset.range n, k (p (j + 1)) * (b (p (j + 1)) - b (p j))) = _
  simp only [hcell]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ k (p j) * b (p j))]

/-- On any refining mesh containing its terminal date, the exact right-sampled
increment sum converges on each continuous native forcing path. The driver
is used only through its values and an ordinary integral. -/
theorem harmonic_right_grid_tendsto {A : Type*} {l : Filter A}
    {rate t : ℝ} (ht : 0 ≤ t) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 t))
    (p : A → ℕ → ℝ) (n : A → ℕ) (δ : A → ℝ)
    (hp : ∀ a, Monotone (p a)) (h0 : ∀ a, p a 0 = 0)
    (hend : ∀ a, p a (n a) = t)
    (hmesh : ∀ a j, j < n a → p a (j + 1) - p a j ≤ δ a)
    (hδ0 : ∀ a, 0 ≤ δ a) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto
      (fun a ↦ ∑ j ∈ Finset.range (n a),
        Call27.sourceKernel rate t (p a (j + 1)) * (b (p a (j + 1)) - b (p a j))) l
      (𝓝 (b t - Real.exp (-rate * t) * b 0 -
        ∫ s in 0..t, rate * Call27.sourceKernel rate t s * b s)) := by
  have hk : Continuous (fun s ↦ rate * Call27.sourceKernel rate t s) := by
    unfold Call27.sourceKernel
    fun_prop
  have hR := stopped_left_integral_tendsto (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    hb hk.continuousOn p n δ hp h0 (fun a ↦ by simp [hend a])
    hmesh (fun a ↦ by simpa only [hend a, sub_self] using hδ0 a) hδ
  simp_rw [harmonic_right_grid_abel, h0, hend, Call27.sourceKernel, sub_self, mul_zero,
    Real.exp_zero, one_mul, sub_zero]
  have hl := (tendsto_const_nhds (x := b t - Real.exp (-rate * t) * b 0) (f := l)).sub hR
  simpa only [Call27.sourceKernel, sub_zero, mul_comm (b _)] using hl

end C173
