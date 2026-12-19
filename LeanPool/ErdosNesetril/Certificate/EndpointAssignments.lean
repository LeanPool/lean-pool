/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.EndpointPolynomial
public import LeanPool.ErdosNesetril.Certificate.AdjacencyPartition

/-! Express the endpoint polynomial by finite maps from labelled positions.
This permits partitioning the four endpoints and boundary vertices by their
induced adjacency masks. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

theorem sum_append {V M : Type*} [Fintype V] [AddCommMonoid M] {m n : ℕ}
    (g : (Fin (m + n) → V) → M) :
    (∑ π, g π) = ∑ π : Fin m → V, ∑ ρ : Fin n → V, g (Fin.append π ρ) := by
  let join : ((Fin m → V) × (Fin n → V)) ≃ (Fin (m + n) → V) :=
    (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) V).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl V))
  let term (p : (Fin m → V) × (Fin n → V)) := g (Fin.append p.1 p.2)
  change _ = ∑ π, ∑ ρ, term (π, ρ)
  rw [← Fintype.sum_prod_type term]
  refine (Fintype.sum_equiv join term g fun p => ?_).symm
  change g (Fin.append p.1 p.2) = g (join p)
  apply congrArg g
  funext i
  induction i using Fin.addCases with
  | left i => simp [join, finSumFinEquiv_symm_apply_castAdd]; rfl
  | right i => simp [join, finSumFinEquiv_symm_apply_natAdd]; rfl

section Endpoints

variable {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem edgeAdj_test (π : Fin 2 → V) :
    H.Adj (π 0) (π 1) ↔ RespectsAdjacency H Stability.edgeAdj π := by
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [Stability.edgeAdj] using h
    · simpa [Stability.edgeAdj] using h.symm
    · exact (hij rfl).elim
  · intro h
    exact (h 0 1 (by decide)).mp (by decide)

omit [DecidableEq V] in
/-- Sum a function of two oriented edges by summing over the four images,
with only the two marked-edge adjacencies required. -/
theorem sum_endpoint_assignments (g : (Fin 4 → V) → ℝ) :
    (∑ π : Fin 4 → V, if H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) then g π else 0) =
      ∑ e : H.Dart, ∑ f : H.Dart, g (endpointAssignment H e f) := by
  let g' (π : Fin 4 → V) := if H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) then g π else 0
  change (∑ π, g' π) = _
  rw [sum_append (m := 2) (n := 2) g']
  have h (π ρ : Fin 2 → V) :
      g' (Fin.append π ρ) =
        if RespectsAdjacency H Stability.edgeAdj π then
          if RespectsAdjacency H Stability.edgeAdj ρ then g (Fin.append π ρ) else 0
        else 0 := by
    have h₀ : Fin.append π ρ 0 = π 0 := Fin.append_left π ρ (0 : Fin 2)
    have h₁ : Fin.append π ρ 1 = π 1 := Fin.append_left π ρ (1 : Fin 2)
    have h₂ : Fin.append π ρ 2 = ρ 0 := Fin.append_right π ρ (0 : Fin 2)
    have h₃ : Fin.append π ρ 3 = ρ 1 := Fin.append_right π ρ (1 : Fin 2)
    simp only [g', h₀, h₁, h₂, h₃, edgeAdj_test, ite_and]
  simp only [h, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Stability.sum_markedMaps_over_darts]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Stability.sum_markedMaps_over_darts]
  rfl

/-- The unnormalized loss equals one quarter of the weighted endpoint polynomial. -/
theorem loss_eq_endpoint_assignments (D : ℕ) (w : Edge H → ℝ) :
    (∑ e, w e * loss H D w e) =
      (∑ π : Fin 4 → V,
        if H.Adj (π 0) (π 1) ∧ H.Adj (π 2) (π 3) then
          markWeight H w (0, 1) π * markWeight H w (2, 3) π * endpointPolynomial H D π
        else 0) / 4 := by
  rw [sum_endpoint_assignments H]
  have h (e f : H.Dart) :
      markWeight H w (0, 1) (endpointAssignment H e f) *
          markWeight H w (2, 3) (endpointAssignment H e f) =
        w (Stability.dartEdge H e) * w (Stability.dartEdge H f) := by
    change weightAt H w (endpointAssignment H e f 0) (endpointAssignment H e f 1) *
      weightAt H w (endpointAssignment H e f 2) (endpointAssignment H e f 3) = _
    obtain ⟨h₀, h₁, h₂, h₃⟩ := endpoint_values H e f
    rw [h₀, h₁, h₂, h₃, Stability.weightAt_dart, Stability.weightAt_dart]
  simp_rw [h]
  rw [sum_weighted_endpointPolynomial]
  ring

end Endpoints

end EN.Certificate
