/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicAbelGrid

/-! # Harmonic Abel sums with a vanishing terminal overshoot -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace C173

/-- On a refining mesh ending within one cell of the requested date, the
right-sampled increment sum converges on each continuous forcing path. -/
theorem harmonic_right_grid_tendsto_near {A : Type*} {l : Filter A}
    {rate t H : ℝ} (ht : t ∈ Icc 0 H) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 H))
    (p : A → ℕ → ℝ) (n : A → ℕ) (δ : A → ℝ)
    (hp : ∀ a, Monotone (p a)) (h0 : ∀ a, p a 0 = 0)
    (hend : ∀ a, p a (n a) ∈ Icc t H)
    (hmesh : ∀ a j, j < n a → p a (j + 1) - p a j ≤ δ a)
    (hclose : ∀ a, p a (n a) - t ≤ δ a) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto
      (fun a ↦ ∑ j ∈ Finset.range (n a),
        Call27.sourceKernel rate t (p a (j + 1)) * (b (p a (j + 1)) - b (p a j))) l
      (𝓝 (b t - Real.exp (-rate * t) * b 0 -
        ∫ s in 0..t, rate * Call27.sourceKernel rate t s * b s)) := by
  have hk : Continuous (fun s ↦ rate * Call27.sourceKernel rate t s) := by
    unfold Call27.sourceKernel
    fun_prop
  have hR := stopped_left_integral_tendsto ht hb hk.continuousOn p n δ hp h0 hend
    hmesh hclose hδ
  have hpEnd : Tendsto (fun a ↦ p a (n a)) l (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ t)
      (h := fun a ↦ t + δ a) tendsto_const_nhds ?_ (fun a ↦ (hend a).1)
      (fun a ↦ by linarith only [hclose a])
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hδ
  have hbEnd := (hb t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun a ↦ p a (n a)) hpEnd (Eventually.of_forall fun a ↦ ⟨ht.1.trans (hend a).1, (hend a).2⟩))
  have hK : Continuous (Call27.sourceKernel rate t) := by unfold Call27.sourceKernel; fun_prop
  have hKEnd := (hK.tendsto t).comp hpEnd
  have hBoundary := (hKEnd.mul hbEnd).sub
    (tendsto_const_nhds (x := Call27.sourceKernel rate t 0 * b 0))
  simp_rw [harmonic_right_grid_abel, h0]
  simpa only [Function.comp_def, Call27.sourceKernel, sub_self, mul_zero, Real.exp_zero, one_mul,
    sub_zero, mul_comm (b _)] using hBoundary.sub hR

end C173
