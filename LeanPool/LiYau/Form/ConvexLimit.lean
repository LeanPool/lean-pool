/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphLimit
public import LeanPool.LiYau.Form.Loss

/-! # Closed convex constraints survive bounded-energy L² limits -/

@[expose] public section

open DirichletForms
open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] (h : D.IsDirichlet)
  {u v : F} {a b : ℕ → F}


omit [CompleteSpace F] in
theorem energyEquiv_inner (x y : F) :
    inner ℝ (h.energyEquiv x) (h.energyEquiv y) = D.energy x y + inner ℝ (D.j x) (D.j y) := by
  rw [SymmetricForm.energySpace_inner]
  change h.transported.form (h.rangeEquiv x) (h.rangeEquiv y) +
    1 * inner ℝ (D.j x) (D.j y) = _
  rw [h.transported_energy,one_mul]

theorem energyEquiv_weak (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 (D.j u)))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (a n) (a n) ≤ C)
    (w : h.transported.EnergySpace) :
    Tendsto (fun n => inner ℝ w (h.energyEquiv (a n))) atTop (𝓝 (inner ℝ w (h.energyEquiv u))) := by
  obtain ⟨v,rfl⟩ := h.energyEquiv.surjective w
  simp only [h.energyEquiv_inner]
  exact (h.weak_energy_limit l e (tendsto_const_nhds (x := v))).add
    (tendsto_const_nhds.inner l)

include h
theorem closed_convex_limit {S : Set F} (c : Convex ℝ S) (s : IsClosed S)
    (m : ∀ n, a n ∈ S) (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 (D.j u)))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (a n) (a n) ≤ C) : u ∈ S := by
  let K := h.energyEquiv.symm ⁻¹' S
  have k : Convex ℝ K := c.linear_preimage h.energyEquiv.symm.toLinearEquiv.toLinearMap
  have i (n : ℕ) : h.energyEquiv (a n) ∈ K := by
    simpa [K] using m n
  have j : IsClosed K := s.preimage h.energyEquiv.symm.continuous
  have := h.energyEquiv.toIsometryEquiv.completeSpace_iff.mp inferInstance
  obtain ⟨v,hv,b⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_,i 0⟩ j.isComplete k (h.energyEquiv u)
  have r := (norm_eq_iInf_iff_real_inner_le_zero k hv).mp b
  let w := h.energyEquiv u - v
  have t := (h.energyEquiv_weak l e w).sub_const (inner ℝ w v)
  have z : inner ℝ w w ≤ 0 := by
    change inner ℝ w (h.energyEquiv u - v) ≤ 0
    rw [inner_sub_right]
    apply le_of_tendsto t
    filter_upwards with n
    rw [← inner_sub_right]
    exact r _ (i n)
  rw [real_inner_self_eq_norm_sq] at z
  have p : h.energyEquiv u = v :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w] : ‖w‖ = 0))
  rw [← p] at hv
  simpa [K] using hv

theorem bounded_energy_closed {f : Lp ℝ 2 μ}
    (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 f))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (a n) (a n) ≤ C) : f ∈ range D.j := by
  obtain ⟨C,p⟩ := e
  apply (h.loss_bounded_iff f).mp
  refine ⟨C,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have c : Continuous (h.loss t) :=
    (continuous_norm.pow 2).sub ((h.heatMap t).continuous.inner continuous_id)
  exact le_of_tendsto (((c.tendsto _).comp l).div_const t)
    (p.mono fun n hn => (h.loss_bound (a n) ht).trans hn)

end
end LiYau.FormData.IsDirichlet
