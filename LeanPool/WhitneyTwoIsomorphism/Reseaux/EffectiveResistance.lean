/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ReducedLaplacian
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DirichletPrinciple

/-! # Real Dirichlet solutions and effective resistance

Finite networks of unit resistances, with edge indices retained. Access to
both-pole boundary (not necessarily connectivity of the poles) ensures a
unique normalized harmonic potential. Real effective resistance is defined
with a separate hypothesis that the poles are connected.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
/-- Arbitrary real boundary values and interior divergences have a solution
    whenever every vertex reaches the boundary. -/
theorem Network.exists_real_dirichlet [Finite V] (G : Network V E)
    (B : Finset V) (q j : V → ℝ)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b) :
    ∃ u : V → ℝ, (∀ a ∈ B, u a = q a) ∧
      (∀ a : V, a ∉ B → G.divergence u a = j a) := by
  classical
  let := Fintype.ofFinite V
  let c : {v : V // v ∉ B} → ℝ := fun v => j v.val - (G.laplacian ℝ *ᵥ q) v.val
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (G.reducedLaplacian_isUnit B hreach)
  obtain ⟨z, hz⟩ := hsurj c
  refine ⟨q + zeroExtend B z, ?_, ?_⟩
  · intro a ha
    change q a + zeroExtend B z a = q a
    rw [zeroExtend_boundary B z ha, add_zero]
  · intro a ha
    let v : {v : V // v ∉ B} := ⟨a, ha⟩
    have he := congrFun hz v
    change (G.reducedLaplacian B ℝ *ᵥ z) v = j a - (G.laplacian ℝ *ᵥ q) a at he
    rw [G.reducedLaplacian_mulVec B z v] at he
    change (G.laplacian ℝ *ᵥ zeroExtend B z) a = _ at he
    rw [← G.laplacian_mulVec_divergence, Matrix.mulVec_add]
    change (G.laplacian ℝ *ᵥ q) a + (G.laplacian ℝ *ᵥ zeroExtend B z) a = j a
    rw [he]
    ring

/-- Boundary voltage one at a, zero at b, harmonic elsewhere. -/
def Network.IsUnitPotential (G : Network V E) (a b : V) (u : V → ℝ) : Prop :=
  u a = 1 ∧ u b = 0 ∧ ∀ v : V, v ≠ a → v ≠ b → G.divergence u v = 0

omit [Fintype V] in
/-- Existence of the normalized two-pole potential. -/
theorem Network.exists_unitPotential [Finite V] (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    ∃ u : V → ℝ, G.IsUnitPotential a b u := by
  classical
  let := Fintype.ofFinite V
  let B : Finset V := {a, b}
  let q : V → ℝ := fun v => if v = a then 1 else 0
  have hr : ∀ v : V, ∃ w : V, w ∈ B ∧ G.Reaches v w := by
    intro v
    rcases hreach v with hv | hv
    · exact ⟨a, by simp [B], hv⟩
    · exact ⟨b, by simp [B], hv⟩
  obtain ⟨u, huB, huD⟩ := G.exists_real_dirichlet B q (fun _ => 0) hr
  refine ⟨u, ?_, ?_, ?_⟩
  · have h := huB a (by simp [B])
    simpa [q] using h
  · have h := huB b (by simp [B])
    simpa [q, Ne.symm hne] using h
  · intro v hva hvb
    exact huD v (by simp [B, hva, hvb])

omit [Fintype V] in
/-- Access to at least one of the poles gives uniqueness. -/
theorem Network.unitPotential_unique [Finite V] (G : Network V E) (a b : V)
    (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) (u w : V → ℝ)
    (hu : G.IsUnitPotential a b u) (hw : G.IsUnitPotential a b w) : u = w := by
  let := Fintype.ofFinite V
  apply G.dirichlet_unique ({a, b} : Set V) u w
  · intro v
    rcases hreach v with hv | hv
    · exact ⟨a, by simp, hv⟩
    · exact ⟨b, by simp, hv⟩
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h
    · subst v
      exact hu.1.trans hw.1.symm
    · subst v
      exact hu.2.1.trans hw.2.1.symm
  · intro v hv
    have ha : v ≠ a := by
      intro h
      apply hv
      simp [h]
    have hb : v ≠ b := by
      intro h
      apply hv
      simp [h]
    rw [hu.2.2 v ha hb, hw.2.2 v ha hb]

/-- The unique voltage-normalized potential for accessible distinct poles. -/
noncomputable def Network.unitPotential (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) : V → ℝ :=
  Classical.choose (G.exists_unitPotential a b hne hreach)

/-- The chosen potential satisfies the boundary and harmonicity equations. -/
theorem Network.unitPotential_spec (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.IsUnitPotential a b (G.unitPotential a b hne hreach) :=
  Classical.choose_spec (G.exists_unitPotential a b hne hreach)

omit [Fintype V] in
/-- Energy equals the current supplied at the pole with voltage one. -/
theorem Network.energy_eq_divergence_of_unitPotential [Finite V] (G : Network V E)
    (a b : V) (u : V → ℝ) (hu : G.IsUnitPotential a b u) :
    G.energy u = G.divergence u a := by
  classical
  let := Fintype.ofFinite V
  rw [G.energy_eq_sum_mul_divergence, Finset.sum_eq_single a]
  · rw [hu.1, one_mul]
  · intro v _ hva
    by_cases hvb : v = b
    · subst v
      rw [hu.2.1, zero_mul]
    · rw [hu.2.2 v hva hvb, mul_zero]
  · simp

/-- The total current supplied by a voltage-one pole. -/
noncomputable def Network.effectiveConductance (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) : ℝ :=
  G.divergence (G.unitPotential a b hne hreach) a

/-- Conductance can be computed using any potential satisfying the equations. -/
theorem Network.effectiveConductance_eq_of_unitPotential (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (u : V → ℝ) (hu : G.IsUnitPotential a b u) :
    G.effectiveConductance a b hne hreach = G.divergence u a := by
  unfold Network.effectiveConductance
  rw [G.unitPotential_unique a b hreach _ u (G.unitPotential_spec a b hne hreach) hu]

/-- The energy characterization of conductance. -/
theorem Network.effectiveConductance_eq_energy (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    G.effectiveConductance a b hne hreach = G.energy (G.unitPotential a b hne hreach) :=
  (G.energy_eq_divergence_of_unitPotential a b _ (G.unitPotential_spec a b hne hreach)).symm

/-- Conductance is the minimum energy among voltage-normalized potentials. -/
theorem Network.effectiveConductance_le_energy (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (w : V → ℝ) (ha : w a = 1) (hb : w b = 0) :
    G.effectiveConductance a b hne hreach ≤ G.energy w := by
  rw [G.effectiveConductance_eq_energy]
  let u := G.unitPotential a b hne hreach
  have hu : G.IsUnitPotential a b u := G.unitPotential_spec a b hne hreach
  apply G.energy_le_of_harmonic ({a, b} : Set V) u w
  · intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h | h
    · subst v
      exact ha.trans hu.1.symm
    · subst v
      exact hb.trans hu.2.1.symm
  · intro v hv
    have hva : v ≠ a := by
      intro h
      apply hv
      simp [h]
    have hvb : v ≠ b := by
      intro h
      apply hv
      simp [h]
    exact hu.2.2 v hva hvb

/-- Conductance is nonnegative, even if the poles are not connected. -/
theorem Network.effectiveConductance_nonneg (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b) :
    0 ≤ G.effectiveConductance a b hne hreach := by
  rw [G.effectiveConductance_eq_energy]
  exact G.energy_nonneg _

/-- Connection of the poles implies strictly positive conductance. -/
theorem Network.effectiveConductance_pos (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) : 0 < G.effectiveConductance a b hne hreach := by
  rw [G.effectiveConductance_eq_energy]
  let u := G.unitPotential a b hne hreach
  change 0 < G.energy u
  by_contra hn
  have hz : G.energy u = 0 := le_antisymm (le_of_not_gt hn) (G.energy_nonneg u)
  have he := G.potential_eq_of_reaches u ((G.energy_eq_zero_iff u).mp hz) hab
  have hu : G.IsUnitPotential a b u := G.unitPotential_spec a b hne hreach
  rw [hu.1, hu.2.1] at he
  norm_num at he

/-- Real effective resistance, restricted to connected distinct poles. -/
noncomputable def Network.effectiveResistance (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (_hab : G.Reaches a b) : ℝ := (G.effectiveConductance a b hne hreach)⁻¹

/-- The real effective resistance is strictly positive. -/
theorem Network.effectiveResistance_pos (G : Network V E) (a b : V)
    (hne : a ≠ b) (hreach : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) : 0 < G.effectiveResistance a b hne hreach hab :=
  inv_pos.mpr (G.effectiveConductance_pos a b hne hreach hab)

end Theorie.Reseaux
