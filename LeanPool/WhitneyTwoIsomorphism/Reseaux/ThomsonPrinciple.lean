/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EffectiveResistanceProperties

/-! # Thomson's principle for finite unit-resistance networks

Arbitrary signed flows are edge-indexed real vectors. Their divergence is
incidence times the vector. The orthogonality identity and minimization at
prescribed divergence do not require connectivity. The specialization to
unit flow uses the voltage-normalized potential and positive conductance.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Energy of an arbitrary signed edge flow, with unit resistances. -/
noncomputable def flowEnergy [Fintype E] (j : E → ℝ) : ℝ :=
  ∑ e : E, (j e)^2

theorem flowEnergy_nonneg [Fintype E] (j : E → ℝ) : 0 ≤ flowEnergy j := by
  unfold flowEnergy
  exact Finset.sum_nonneg (fun e _ => sq_nonneg (j e))

theorem flowEnergy_eq_zero_iff [Fintype E] (j : E → ℝ) :
    flowEnergy j = 0 ↔ j = 0 := by
  classical
  constructor
  · intro h
    funext e
    change j e = 0
    have hb : (j e)^2 ≤ flowEnergy j := by
      unfold flowEnergy
      exact Finset.single_le_sum (fun i _ => sq_nonneg (j i)) (Finset.mem_univ e)
    rw [h] at hb
    by_contra hn
    have hp : 0 < (j e)^2 := by positivity
    exact (not_lt_of_ge hb) hp
  · intro h
    rw [h]
    simp [flowEnergy]

/-- The incidence and its transpose are adjoint for the finite dot products. -/
theorem Network.sum_current_mul_flow [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) (j : E → ℝ) :
    (∑ e : E, G.current u e * j e) =
      ∑ v : V, u v * (G.incidence ℝ *ᵥ j) v := by
  rw [← G.transpose_incidence_current u]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Orthogonality to every divergence-free flow. -/
theorem Network.current_orthogonal_of_flow_divergence_zero [Finite V] [Fintype E]
    (G : Network V E) (u : V → ℝ) (k : E → ℝ)
    (hk : G.incidence ℝ *ᵥ k = 0) :
    (∑ e : E, G.current u e * k e) = 0 := by
  let := Fintype.ofFinite V
  rw [G.sum_current_mul_flow, hk]
  simp

/-- Thomson's energy decomposition for any prescribed divergence. -/
theorem Network.flowEnergy_eq_add_of_same_divergence [Finite V] [Fintype E]
    (G : Network V E) (u : V → ℝ) (j : E → ℝ)
    (hj : G.incidence ℝ *ᵥ j = G.divergence u) :
    flowEnergy j = G.energy u + flowEnergy (j - G.current u) := by
  let := Fintype.ofFinite V
  have hk : G.incidence ℝ *ᵥ (j - G.current u) = 0 := by
    rw [Matrix.mulVec_sub, hj, G.incidence_current_divergence, sub_self]
  have hcross := G.current_orthogonal_of_flow_divergence_zero u (j - G.current u) hk
  change (∑ e : E, G.current u e * (j e - G.current u e)) = 0 at hcross
  calc
    flowEnergy j = ∑ e : E, ((G.current u e)^2 + (j e - G.current u e)^2 +
        2 * (G.current u e * (j e - G.current u e))) := by
      unfold flowEnergy
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = G.energy u + flowEnergy (j - G.current u) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero,
        Network.energy, flowEnergy, Pi.sub_apply]

/-- A current derived from a potential minimizes energy at fixed divergence. -/
theorem Network.energy_le_flowEnergy_of_same_divergence [Finite V] [Fintype E]
    (G : Network V E) (u : V → ℝ) (j : E → ℝ)
    (hj : G.incidence ℝ *ᵥ j = G.divergence u) :
    G.energy u ≤ flowEnergy j := by
  let := Fintype.ofFinite V
  rw [G.flowEnergy_eq_add_of_same_divergence u j hj]
  linarith [flowEnergy_nonneg (j - G.current u)]

/-- Equality of energies at fixed divergence characterizes the electric current. -/
theorem Network.flowEnergy_eq_energy_iff [Finite V] [Fintype E]
    (G : Network V E) (u : V → ℝ) (j : E → ℝ)
    (hj : G.incidence ℝ *ᵥ j = G.divergence u) :
    flowEnergy j = G.energy u ↔ j = G.current u := by
  let := Fintype.ofFinite V
  constructor
  · intro h
    have hz : flowEnergy (j - G.current u) = 0 := by
      linarith [G.flowEnergy_eq_add_of_same_divergence u j hj]
    exact sub_eq_zero.mp ((flowEnergy_eq_zero_iff _).mp hz)
  · intro h
    exact congrArg flowEnergy h

/-- Scaling a potential by division scales energy by the squared divisor. -/
theorem Network.energy_div [Fintype E] (G : Network V E) (u : V → ℝ) (c : ℝ) :
    G.energy (fun v => u v / c) = G.energy u / c^2 := by
  unfold Network.energy
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Network.current, ← sub_div, div_pow]

variable [Fintype V] [Fintype E]

/-- A signed flow supplying one unit at a, removing one at b, and balanced elsewhere. -/
def Network.IsUnitFlow (G : Network V E) (a b : V) (j : E → ℝ) : Prop :=
  (G.incidence ℝ *ᵥ j) a = 1 ∧ (G.incidence ℝ *ᵥ j) b = -1 ∧
    ∀ v : V, v ≠ a → v ≠ b → (G.incidence ℝ *ᵥ j) v = 0

omit [Fintype V] in
/-- Any two unit flows between the same poles have equal divergence. -/
theorem Network.unitFlow_divergence_eq (G : Network V E) (a b : V) (j k : E → ℝ)
    (hj : G.IsUnitFlow a b j) (hk : G.IsUnitFlow a b k) :
    G.incidence ℝ *ᵥ j = G.incidence ℝ *ᵥ k := by
  classical
  funext v
  by_cases ha : v = a
  · subst v
    exact hj.1.trans hk.1.symm
  · by_cases hb : v = b
    · subst v
      exact hj.2.1.trans hk.2.1.symm
    · exact (hj.2.2 v ha hb).trans (hk.2.2 v ha hb).symm

/-- Current of the normalized harmonic potential divided by conductance.
    Connected distinct poles guarantee that the division is nonzero. -/
noncomputable def Network.unitFlow (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (_hab : G.Reaches a b) : E → ℝ :=
  G.current (fun v => G.unitPotential a b hne hr v / G.effectiveConductance a b hne hr)

/-- The chosen electric flow has unit supply and unit demand. -/
theorem Network.unitFlow_spec (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) : G.IsUnitFlow a b (G.unitFlow a b hne hr hab) := by
  let u := G.unitPotential a b hne hr
  let c := G.effectiveConductance a b hne hr
  have hu : G.IsUnitPotential a b u := G.unitPotential_spec a b hne hr
  have hc : c ≠ 0 := (G.effectiveConductance_pos a b hne hr hab).ne'
  have ha : G.divergence u a = c := rfl
  have hb : G.divergence u b = -c := by
    rw [G.divergence_poles_eq_neg a b hne u hu, ha]
  unfold Network.IsUnitFlow Network.unitFlow
  change (G.incidence ℝ *ᵥ G.current (fun v => u v / c)) a = 1 ∧
    (G.incidence ℝ *ᵥ G.current (fun v => u v / c)) b = -1 ∧
    ∀ v : V, v ≠ a → v ≠ b → (G.incidence ℝ *ᵥ G.current (fun v => u v / c)) v = 0
  simp only [G.incidence_current_divergence, G.divergence_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, div_self hc]
  · rw [hb, neg_div, div_self hc]
  · intro v hva hvb
    rw [hu.2.2 v hva hvb, zero_div]

/-- The electric unit flow has energy equal to effective resistance. -/
theorem Network.flowEnergy_unitFlow (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) :
    flowEnergy (G.unitFlow a b hne hr hab) = G.effectiveResistance a b hne hr hab := by
  let c := G.effectiveConductance a b hne hr
  have hc : c ≠ 0 := (G.effectiveConductance_pos a b hne hr hab).ne'
  change G.energy (fun v => G.unitPotential a b hne hr v / c) = c⁻¹
  rw [G.energy_div, ← G.effectiveConductance_eq_energy a b hne hr]
  change c / c^2 = c⁻¹
  field_simp [hc]

/-- Thomson's principle: the resistance is the minimum energy of a unit flow. -/
theorem Network.effectiveResistance_le_flowEnergy (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) (j : E → ℝ) (hj : G.IsUnitFlow a b j) :
    G.effectiveResistance a b hne hr hab ≤ flowEnergy j := by
  let p : V → ℝ := fun v => G.unitPotential a b hne hr v / G.effectiveConductance a b hne hr
  have hsame : G.incidence ℝ *ᵥ j = G.divergence p := by
    rw [← G.incidence_current_divergence p]
    exact G.unitFlow_divergence_eq a b j (G.unitFlow a b hne hr hab) hj
      (G.unitFlow_spec a b hne hr hab)
  rw [← G.flowEnergy_unitFlow a b hne hr hab]
  change G.energy p ≤ flowEnergy j
  exact G.energy_le_flowEnergy_of_same_divergence p j hsame

/-- Uniqueness of the minimizing unit flow. -/
theorem Network.flowEnergy_eq_effectiveResistance_iff (G : Network V E) (a b : V)
    (hne : a ≠ b) (hr : ∀ v : V, G.Reaches v a ∨ G.Reaches v b)
    (hab : G.Reaches a b) (j : E → ℝ) (hj : G.IsUnitFlow a b j) :
    flowEnergy j = G.effectiveResistance a b hne hr hab ↔ j = G.unitFlow a b hne hr hab := by
  let p : V → ℝ := fun v => G.unitPotential a b hne hr v / G.effectiveConductance a b hne hr
  have hsame : G.incidence ℝ *ᵥ j = G.divergence p := by
    rw [← G.incidence_current_divergence p]
    exact G.unitFlow_divergence_eq a b j (G.unitFlow a b hne hr hab) hj
      (G.unitFlow_spec a b hne hr hab)
  rw [← G.flowEnergy_unitFlow a b hne hr hab]
  change flowEnergy j = G.energy p ↔ j = G.current p
  exact G.flowEnergy_eq_energy_iff p j hsame

end Theorie.Reseaux
