/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Data.Matrix.Mul
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Basic

/-! # Incidence matrices of directed networks

The difference of two endpoint indicators handles both parallel edges and loops.
The coefficient ring is arbitrary; the real-valued results connect to Basic.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Signed vertex-edge incidence matrix. -/
noncomputable def Network.incidence (G : Network V E) (R : Type*) [Ring R] :
    Matrix V E R := by
  classical
  exact Matrix.of (fun v e =>
    (if G.tail e = v then (1 : R) else 0) -
    (if G.head e = v then 1 else 0))

/-- The incidence column of a loop vanishes. -/
theorem Network.incidence_loop (G : Network V E) (R : Type*) [Ring R]
    (e : E) (h : G.tail e = G.head e) (v : V) :
    G.incidence R v e = 0 := by
  classical
  simp [Network.incidence, h]

/-- Incidence matrices commute with change of coefficient ring. -/
theorem Network.incidence_map {R S : Type*} [Ring R] [Ring S]
    (G : Network V E) (f : R →+* S) (v : V) (e : E) :
    f (G.incidence R v e) = G.incidence S v e := by
  classical
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [Network.incidence, ht, hh]

private theorem sum_endpoint_indicator {R : Type*} [Ring R]
    [Fintype V] [DecidableEq V] (a : V) (u : V → R) :
    (∑ v : V, (if a = v then (1 : R) else 0) * u v) = u a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-- The transpose maps a potential to its differences across edges. -/
theorem Network.transpose_incidence_mulVec [Fintype V]
    (G : Network V E) {R : Type*} [Ring R] (u : V → R) (e : E) :
    ((G.incidence R)ᵀ *ᵥ u) e = u (G.tail e) - u (G.head e) := by
  classical
  change (∑ v : V,
    ((if G.tail e = v then (1 : R) else 0) -
      (if G.head e = v then 1 else 0)) * u v) = _
  simp only [sub_mul, Finset.sum_sub_distrib, sum_endpoint_indicator]

/-- Every incidence column sums to zero. -/
theorem Network.incidence_column_sum [Fintype V] (G : Network V E)
    (R : Type*) [Ring R] (e : E) :
    (∑ v : V, G.incidence R v e) = 0 := by
  have h := G.transpose_incidence_mulVec (fun _ : V => (1 : R)) e
  simpa [Matrix.mulVec, dotProduct] using h

/-- Incidence maps edge flows to their outgoing minus incoming sums. -/
theorem Network.incidence_mulVec [Fintype E] (G : Network V E)
    {R : Type*} [Ring R] (j : E → R) (v : V) :
    ((G.incidence R) *ᵥ j) v = (by
      classical
      exact (∑ e : E, if G.tail e = v then j e else 0) -
        ∑ e : E, if G.head e = v then j e else 0) := by
  classical
  change (∑ e : E,
    ((if G.tail e = v then (1 : R) else 0) -
      (if G.head e = v then 1 else 0)) * j e) = _
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]

/-- Real-valued edge differences agree with the previously defined current. -/
theorem Network.transpose_incidence_current [Fintype V]
    (G : Network V E) (u : V → ℝ) :
    (G.incidence ℝ)ᵀ *ᵥ u = G.current u := by
  funext e
  exact G.transpose_incidence_mulVec u e

/-- Applying the incidence matrix to the current gives divergence. -/
theorem Network.incidence_current_divergence [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    G.incidence ℝ *ᵥ G.current u = G.divergence u := by
  funext v
  exact G.incidence_mulVec (G.current u) v

/- The two adjoint-flow identities below are from the upstream ThomsonPrinciple.lean. -/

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

end Theorie.Reseaux
