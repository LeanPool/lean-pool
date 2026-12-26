/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image

/-! # Finite edge weights — IX.J.2 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

variable {E R S : Type*}

section Weights

variable [CommSemiring R]

/-- Multiplicative weight of a finite edge set. -/
def edgeSetWeight (c : E → R) (A : Finset E) : R :=
  ∏ e ∈ A, c e

@[simp] theorem edgeSetWeight_empty (c : E → R) :
    edgeSetWeight c ∅ = 1 := by
  simp [edgeSetWeight]

theorem edgeSetWeight_insert [DecidableEq E] (c : E → R)
    (A : Finset E) (e : E) (he : e ∉ A) :
    edgeSetWeight c (insert e A) = c e * edgeSetWeight c A := by
  simp [edgeSetWeight, he]

@[simp] theorem edgeSetWeight_one (A : Finset E) :
    edgeSetWeight (fun _ : E => (1 : R)) A = 1 := by
  simp [edgeSetWeight]

theorem edgeSetWeight_map [CommSemiring S] (f : R →+* S)
    (c : E → R) (A : Finset E) :
    f (edgeSetWeight c A) = edgeSetWeight (fun e => f (c e)) A := by
  simp [edgeSetWeight, map_prod]

theorem edgeSetWeight_map_embedding {E₂ : Type*} (i : E ↪ E₂)
    (c : E₂ → R) (A : Finset E) :
    edgeSetWeight c (A.map i) = edgeSetWeight (fun e => c (i e)) A := by
  simp [edgeSetWeight, Finset.prod_map]

end Weights

section FamilyTransport

variable [CommSemiring R]

/-- Transport of a weighted sum over a finite family along an edge embedding. -/
theorem sum_edgeSetWeight_map_family {F : Type*} (i : E ↪ F)
    (c : F → R) (T : Finset (Finset E)) :
    (∑ A ∈ T.map (Finset.mapEmbedding i).toEmbedding, edgeSetWeight c A) =
      ∑ A ∈ T, edgeSetWeight (fun e => c (i e)) A := by
  classical
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro A _
  exact edgeSetWeight_map_embedding i c A

end FamilyTransport

section Positivity

/-- A finite product of nonnegative real weights is nonnegative. -/
theorem edgeSetWeight_nonneg (c : E → ℝ) (A : Finset E)
    (hc : ∀ e ∈ A, 0 ≤ c e) : 0 ≤ edgeSetWeight c A := by
  exact Finset.prod_nonneg hc

/-- A finite product of positive real weights is positive. -/
theorem edgeSetWeight_pos (c : E → ℝ) (A : Finset E)
    (hc : ∀ e ∈ A, 0 < c e) : 0 < edgeSetWeight c A := by
  exact Finset.prod_pos hc

/-- Under nonnegativity, a product is positive exactly when every factor is positive. -/
theorem edgeSetWeight_pos_iff (c : E → ℝ) (A : Finset E)
    (hc : ∀ e ∈ A, 0 ≤ c e) :
    0 < edgeSetWeight c A ↔ ∀ e ∈ A, 0 < c e := by
  classical
  constructor
  · intro hp e he
    by_contra hn
    have hz : c e = 0 := le_antisymm (le_of_not_gt hn) (hc e he)
    have hA : insert e (A.erase e) = A := Finset.insert_erase he
    rw [← hA, edgeSetWeight_insert c _ e (by simp), hz, zero_mul] at hp
    exact (lt_irrefl 0) hp
  · exact edgeSetWeight_pos c A

end Positivity

end Theorie.Reseaux
