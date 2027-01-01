/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Product

/-! # Dominated convergence for representatives of an L² sequence -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem dominated_L2 {v : ℕ → Lp ℝ 2 μ} {f g : X → ℝ}
    (i : MemLp g 2 μ) (b : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ g x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    ∃ w : Lp ℝ 2 μ, ⇑w =ᵐ[μ] f ∧ Tendsto v atTop (𝓝 w) := by
  have a : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [l,ae_all_iff.mpr b] with x hx he
    exact le_of_tendsto hx.norm (Eventually.of_forall he)
  have m := i.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Lp.memLp (v n)).aestronglyMeasurable) l) a
  let w := m.toLp _
  have e : ⇑w =ᵐ[μ] f := m.coeFn_toLp
  refine ⟨w,e,?_⟩
  let r := fun n x => ((v n - w) x)^2
  have j := i.const_mul 2
  have k : Tendsto (fun n => ∫ x, r n x ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * g x)^2)
      (fun n => (sq_L2 (v n-w) EventuallyEq.rfl).1.aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j) ?_ ?_
    · intro n
      filter_upwards [b n,a,e,Lp.coeFn_sub (v n) w] with x hx hy he hw
      unfold r
      rw [hw,Pi.sub_apply,he,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
    filter_upwards [l,e,ae_all_iff.mpr (fun n => Lp.coeFn_sub (v n) w)] with x hx he hw
    simp only [r,hw _,Pi.sub_apply,he]
    simpa using (hx.sub_const (f x)).pow 2
  rw [integral_zero] at k
  have q : Tendsto (fun n => ‖v n - w‖^2) atTop (𝓝 0) :=
    k.congr fun n => (sq_L2 (v n-w) EventuallyEq.rfl).2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using q.sqrt

end LiYau.FormData
