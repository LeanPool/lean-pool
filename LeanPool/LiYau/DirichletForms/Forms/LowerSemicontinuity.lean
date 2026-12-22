/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Forms.WeakConvergence

/-!
# Closed energy sublevels

Use weak compactness of energy balls. No separability, density of the form
or Markov property is needed. The approximation theorem has the same signature
as the earlier direct proof, so it can be used by Dirichlet.Approximation.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The diagonal energy sublevel, regarded as a subset of the ambient space. -/
def energySublevel (E : SymmetricForm H) (C : ℝ) : Set H :=
  {x | ∃ u : E.domain, (u : H) = x ∧ E.energy u ≤ C}

/-- A closed form has closed energy sublevels, in approximation form. -/
theorem exists_energy_le_of_approximable (E : SymmetricForm H)
    (hc : E.IsClosed) (x : H) (C : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ u : E.domain,
      ‖(u : H) - x‖ < ε ∧ E.energy u ≤ C) :
    ∃ v : E.domain, (v : H) = x ∧ E.energy v ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨u, _, hu⟩ := happrox 1 (by norm_num)
    exact (E.energy_nonneg u).trans hu
  -- Use a closed energy ball with a small slack in its squared radius.
  have hex (δ : ℝ) (hδ : 0 < δ) : ∃ v : E.EnergySpace,
      E.energyInclusion v = x ∧ ‖v‖ ^ 2 ≤ C + ‖x‖ ^ 2 + δ := by
    let R : ℝ := Real.sqrt (C + ‖x‖ ^ 2 + δ)
    have hR : 0 ≤ C + ‖x‖ ^ 2 + δ := by positivity
    have hR_sq : R ^ 2 = C + ‖x‖ ^ 2 + δ := Real.sq_sqrt hR
    let η : ℝ := min 1 (δ / (2 * ‖x‖ + 1))
    have hden : 0 < 2 * ‖x‖ + 1 := by positivity
    have hη : 0 < η := lt_min (by norm_num) (div_pos hδ hden)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηδ : η * (2 * ‖x‖ + 1) ≤ δ :=
      (le_div_iff₀ hden).1 (min_le_right _ _)
    have hηsq : η ^ 2 ≤ η := by
      nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
    let S : Set H := E.energyInclusion '' Metric.closedBall (0 : E.EnergySpace) R
    have hS : _root_.IsClosed S := E.isClosed_image_energyBall hc R
    have hx : x ∈ closure S := by
      apply Metric.mem_closure_iff.2
      intro ε hε
      obtain ⟨u, hu, he⟩ := happrox (min ε η) (lt_min hε hη)
      have huη : ‖(u : H) - x‖ ≤ η := hu.le.trans (min_le_right _ _)
      have hnu : ‖(u : H)‖ ≤ ‖x‖ + η := by
        calc
          ‖(u : H)‖ = ‖((u : H) - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖(u : H) - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + η := by linarith
      have hnusq : ‖(u : H)‖ ^ 2 ≤ (‖x‖ + η) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnu
      have he1 : ‖E.ofDomain u‖ ^ 2 ≤ R ^ 2 := by
        rw [E.energySpace_norm_sq, E.toDomain_ofDomain, energyOne, hR_sq]
        nlinarith only [he, hnusq, hηδ, hηsq]
      have hball : E.ofDomain u ∈ Metric.closedBall (0 : E.EnergySpace) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 he1
      refine ⟨(u : H), ⟨E.ofDomain u, hball, by simp⟩, ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact hu.trans_le (min_le_left _ _)
    obtain ⟨v, hv, hvx⟩ := (closure_minimal (fun _ h => h) hS) hx
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have hvsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hv
    exact ⟨v, hvx, hvsq.trans (le_of_eq hR_sq)⟩
  -- All lifts of x agree, because the inclusion is injective.
  obtain ⟨v, hvx, _⟩ := hex 1 (by norm_num)
  have hvbound : ‖v‖ ^ 2 ≤ C + ‖x‖ ^ 2 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨w, hwx, hw⟩ := hex δ hδ
    have hvw : v = w := E.energyInclusion_injective (hvx.trans hwx.symm)
    rw [hvw]
    exact hw
  have hxv : (E.toDomain v : H) = x := by
    simpa only [E.energyInclusion_apply] using hvx
  refine ⟨E.toDomain v, hxv, ?_⟩
  rw [E.energySpace_norm_sq, energyOne, hxv] at hvbound
  linarith only [hvbound]

/-- Each finite energy sublevel is closed in the ambient norm topology. -/
theorem isClosed_energySublevel (E : SymmetricForm H) (hc : E.IsClosed) (C : ℝ) :
    _root_.IsClosed (E.energySublevel C) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply E.exists_energy_le_of_approximable hc x C
  intro ε hε
  obtain ⟨y, ⟨u, huy, hu⟩, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
  refine ⟨u, ?_, hu⟩
  rw [huy, ← dist_eq_norm, dist_comm]
  exact hxy

end DirichletForms.SymmetricForm
