/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceDuality
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ThomsonPrinciple
public import Mathlib.Tactic.LinearCombination
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.PolarEdgeCompletion

/-! # Crossed polar incidence identities
The extra edge goes from t to b in G and from l to r in D.
Only orthogonality of the completions is used in this module. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix
namespace Theorie.Reseaux
variable {V U E : Type*}

@[simp] theorem Network.current_addPolarEdge_some (G : Network V E) (a b : V)
    (p : V → ℝ) (e : E) :
    (G.addPolarEdge a b).current p (some e) = G.current p e := rfl

@[simp] theorem Network.current_addPolarEdge_none (G : Network V E) (a b : V)
    (p : V → ℝ) :
    (G.addPolarEdge a b).current p none = p a - p b := rfl

/-- Separate the extra edge from the original indexed flow. -/
theorem Network.incidence_mulVec_addPolarEdge [Fintype E] (G : Network V E)
    (a b : V) {R : Type*} [Ring R] (j : Option E → R) (s : V) :
    ((G.addPolarEdge a b).incidence R *ᵥ j) s =
      (G.addPolarEdge a b).incidence R s none * j none +
      (G.incidence R *ᵥ (fun e => j (some e))) s := by
  change (∑ e : Option E, (G.addPolarEdge a b).incidence R s e * j e) =
    _ + ∑ e : E, G.incidence R s e * j (some e)
  rw [Fintype.sum_option]
  simp only [Network.incidence_addPolarEdge_some]

/-- The polar defect of the product of the uncompleted incidences. -/
theorem Network.polar_incidence_product [Fintype E] (G : Network V E) (D : Network U E)
    (t b : V) (r l : U)
    (h : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (R : Type*) [CommRing R] (s : V) (z : U) :
    (G.incidence R * (D.incidence R)ᵀ) s z = (by classical exact
      ((if t = s then (1 : R) else 0) - (if b = s then 1 else 0)) *
      ((if r = z then 1 else 0) - (if l = z then 1 else 0))) := by
  classical
  have hz : ((G.addPolarEdge t b).incidence R * ((D.addPolarEdge l r).incidence R)ᵀ) s z = 0 := by
    rw [h.mul_eq_zero R, Matrix.zero_apply]
  rw [Matrix.mul_apply, Fintype.sum_option] at hz
  simp only [Matrix.transpose_apply, Network.incidence_addPolarEdge_some,
    Network.incidence_addPolarEdge_none] at hz
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  linear_combination hz

/-- A potential of the opposite network produces a flow with polar divergence. -/
theorem Network.polar_incidence_mulVec_current [Finite U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (h : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (q : U → ℝ) (s : V) :
    (G.incidence ℝ *ᵥ D.current q) s = (by classical exact
      (q r - q l) * ((if t = s then (1 : ℝ) else 0) - (if b = s then 1 else 0))) := by
  classical
  let := Fintype.ofFinite U
  have hz : (G.addPolarEdge t b).incidence ℝ *ᵥ (D.addPolarEdge l r).current q = 0 := by
    rw [← (D.addPolarEdge l r).transpose_incidence_current q,
      Matrix.mulVec_mulVec, h.mul_eq_zero ℝ, Matrix.zero_mulVec]
  have hs := congrFun hz s
  change ((G.addPolarEdge t b).incidence ℝ *ᵥ (D.addPolarEdge l r).current q) s = 0 at hs
  rw [G.incidence_mulVec_addPolarEdge] at hs
  simp only [Network.incidence_addPolarEdge_none, Network.current_addPolarEdge_some,
    Network.current_addPolarEdge_none] at hs
  linear_combination hs

/-- Crossed discrete integration by parts; no connectivity or harmonicity. -/
theorem Network.polar_sum_current_mul_current [Finite V] [Finite U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (h : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) :
    (∑ e : E, G.current p e * D.current q e) = (p t - p b) * (q r - q l) := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  rw [G.sum_current_mul_flow]
  have hs (a : V) : (∑ s : V, if a = s then p s * (q r - q l) else 0) =
      p a * (q r - q l) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro s _ hsa
      simp [Ne.symm hsa]
    · simp
  calc
    _ = ∑ s : V, ((if t = s then p s * (q r - q l) else 0) -
        (if b = s then p s * (q r - q l) else 0)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [G.polar_incidence_mulVec_current D t b r l h q s]
      by_cases ht : t = s <;> by_cases hb : b = s <;> simp [ht, hb]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, hs t, hs b]
      ring

end Theorie.Reseaux
