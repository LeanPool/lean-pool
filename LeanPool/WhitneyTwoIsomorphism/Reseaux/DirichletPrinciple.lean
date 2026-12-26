/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-! # Dirichlet principle for unit-resistance networks

The energy splits orthogonally at a harmonic potential with prescribed
boundary values. No connectivity is required for the energy identity.
Accessibility of the boundary is needed here only for uniqueness of the
minimizing potential, not for uniqueness of its edge currents.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

variable {V E : Type*} [Finite V] [Fintype E]

/-- Orthogonal energy decomposition at a harmonic potential. -/
theorem Network.energy_eq_add_of_harmonic (G : Network V E)
    (B : Set V) (u v : V → ℝ)
    (hB : ∀ a ∈ B, v a = u a)
    (hu : ∀ a : V, a ∉ B → G.divergence u a = 0) :
    G.energy v = G.energy u + G.energy (fun a => v a - u a) := by
  let := Fintype.ofFinite V
  classical
  have hcross : (∑ e : E, G.current (fun a => v a - u a) e * G.current u e) = 0 := by
    rw [← G.sum_mul_divergence u (fun a => v a - u a)]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ∈ B
    · simp [hB a ha]
    · simp [hu a ha]
  calc
    G.energy v = ∑ e : E, ((G.current u e) ^ 2 +
        (G.current (fun a => v a - u a) e) ^ 2 +
        2 * (G.current (fun a => v a - u a) e * G.current u e)) := by
      unfold Network.energy
      apply Finset.sum_congr rfl
      intro e _
      rw [G.current_sub]
      ring
    _ = G.energy u + G.energy (fun a => v a - u a) := by
      simp only [Network.energy, Finset.sum_add_distrib, ← Finset.mul_sum,
        hcross, mul_zero, add_zero]

/-- A harmonic potential minimizes energy at fixed boundary values. -/
theorem Network.energy_le_of_harmonic (G : Network V E)
    (B : Set V) (u v : V → ℝ)
    (hB : ∀ a ∈ B, v a = u a)
    (hu : ∀ a : V, a ∉ B → G.divergence u a = 0) :
    G.energy u ≤ G.energy v := by
  rw [G.energy_eq_add_of_harmonic B u v hB hu]
  exact le_add_of_nonneg_right (G.energy_nonneg (fun a => v a - u a))

/-- All minimizing potentials have the same edge currents, even without
    accessibility of the boundary. -/
theorem Network.energy_eq_iff_current_eq_of_harmonic (G : Network V E)
    (B : Set V) (u v : V → ℝ)
    (hB : ∀ a ∈ B, v a = u a)
    (hu : ∀ a : V, a ∉ B → G.divergence u a = 0) :
    G.energy v = G.energy u ↔ ∀ e : E, G.current v e = G.current u e := by
  rw [G.energy_eq_add_of_harmonic B u v hB hu]
  constructor
  · intro h
    have hz : G.energy (fun a => v a - u a) = 0 := by linarith
    intro e
    have he := (G.energy_eq_zero_iff (fun a => v a - u a)).mp hz e
    rw [G.current_sub] at he
    exact sub_eq_zero.mp he
  · intro h
    have hz : G.energy (fun a => v a - u a) = 0 := by
      apply (G.energy_eq_zero_iff (fun a => v a - u a)).mpr
      intro e
      rw [G.current_sub, h e, sub_self]
    rw [hz, add_zero]

/-- If every vertex reaches the boundary, the harmonic potential is the
    unique minimizer at its boundary values. -/
theorem Network.eq_of_energy_eq_of_harmonic (G : Network V E)
    (B : Set V) (u v : V → ℝ)
    (hB : ∀ a ∈ B, v a = u a)
    (hu : ∀ a : V, a ∉ B → G.divergence u a = 0)
    (hreach : ∀ a : V, ∃ b : V, b ∈ B ∧ G.Reaches a b)
    (hE : G.energy v = G.energy u) : v = u := by
  have hc := (G.energy_eq_iff_current_eq_of_harmonic B u v hB hu).mp hE
  have hz : ∀ e : E, G.current (fun a => v a - u a) e = 0 := by
    intro e
    rw [G.current_sub, hc e, sub_self]
  funext a
  obtain ⟨b, hb, hab⟩ := hreach a
  have he := G.potential_eq_of_reaches (fun a => v a - u a) hz hab
  change v a - u a = v b - u b at he
  linarith [hB b hb]

end Theorie.Reseaux
