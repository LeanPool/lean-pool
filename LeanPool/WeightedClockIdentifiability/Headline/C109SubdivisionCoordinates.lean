/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionGraph

/-! Read back the reindexed incidence and rate rows of both actual split
halves from the enlarged controlled generator. -/

@[expose] public section

open Matrix C109CycleReduction C109ControlledOrigin C109IsolatedIncidence
open C109MarkPositions C109SubdivisionGraph
open CXS61.PhysicalResponse CXS61.PositiveResponse
open scoped BigOperators

namespace C109SubdivisionCoordinates

noncomputable section

variable {n : ℕ}

/-- The full original and subdivided reduced rate rows in path coordinates. -/
def D (n : ℕ) (f r : Control n → ℝ) : Matrix (Control n) (Vertex n) ℝ :=
  hiddenCols (edgeRateTranspose (coreTail n) (coreHead n) f r)

/-- The incidence matrix on the hidden vertices, indexed by the original controls. -/
def U (n : ℕ) : Matrix (Vertex n) (Control n) ℝ :=
  hiddenRows (edgeIncidence (coreTail n) (coreHead n) (K := ℝ))

/-- Coordinate map including the sensor and the exact inserted vertex. -/
def rooted (i : Path n) : Unit ⊕ (Vertex n ⊕ Unit) ≃ Fin (n + 5) :=
  (Equiv.sumCongr (Equiv.refl Unit) (hidden i)).trans rootEquiv

theorem rooted_sensor (i : Path n) : rooted i (.inl ()) = 0 := rfl

theorem rooted_hidden (i : Path n) (v : Vertex n ⊕ Unit) :
    rooted i (.inr v) = (hidden i v).succ := rfl

theorem carry_injective (i : Path n) : Function.Injective (carryVertex i) := by
  intro u v
  refine Fin.cases ?_ (fun u ↦ ?_) u <;> refine Fin.cases ?_ (fun v ↦ ?_) v <;>
    intro h
  · rfl
  · exact (Fin.succ_ne_zero _ h.symm).elim
  · exact (Fin.succ_ne_zero _ h).elim
  · exact congrArg Fin.succ ((oldVertex i).injective (Fin.succ_inj.mp h))

private theorem carried_test (i : Path n) (s : Fin (n + 4)) (v : Vertex n ⊕ Unit) :
    ((hidden i v).succ = carryVertex i s) ↔
      ∃ w : Vertex n, v = .inl w ∧ w.succ = s := by
  rcases v with w | z
  · constructor
    · intro hs
      exact ⟨w,rfl,carry_injective i hs⟩
    · rintro ⟨u,hu,rfl⟩
      cases hu
      rfl
  · cases z
    constructor
    · intro h
      cases s using Fin.cases with
      | zero => exact (Fin.succ_ne_zero _ h).elim
      | succ s =>
        exact ((hidden i).injective (Fin.succ_inj.mp h) |> Sum.inr_ne_inl).elim
    · rintro ⟨w,h,_⟩
      cases h

/-- All unaffected original incidence columns keep their former coordinates,
and have zero component at the added vertex. -/
theorem incidence_unchanged (left : Bool) (i : Path n) (e : Control n) (he : e ≠ path i)
    (v : Vertex n ⊕ Unit) :
    U (n + 1) (hidden i v) (edgeMap left i e) =
      Sum.elim (fun w ↦ U n w e) (fun _ ↦ 0) v := by
  simp only [U, hiddenRows, Matrix.submatrix_apply, id_eq, edgeIncidence,
    head_carried left i e he, tail_carried left i e he,
    carried_test]
  rcases v with v | v <;> simp

/-- All unaffected original rate rows keep their former coordinates. -/
theorem rates_unchanged (left : Bool) (i : Path n) (e : Control n) (he : e ≠ path i)
    (f r : Control n → ℝ) (ε : ℝ) (v : Vertex n ⊕ Unit) :
    D (n + 1) (forward left i f ε) (reverse left i r ε) (edgeMap left i e) (hidden i v) =
      Sum.elim (D n f r e) (fun _ ↦ 0) v := by
  have hf : forward left i f ε (edgeMap left i e) = f e := by simp [he]
  have hr : reverse left i r ε (edgeMap left i e) = r e := by simp [he]
  simp only [D, hiddenCols, Matrix.submatrix_apply, id_eq, edgeRateTranspose,
    head_carried left i e he, tail_carried left i e he, carried_test, hf, hr]
  rcases v with v | v <;> simp [edgeRateTranspose]

private theorem equals_hidden (i : Path n) (v w : Vertex n ⊕ Unit) :
    (hidden i v).succ = (hidden i w).succ ↔ v = w := by
  rw [Fin.succ_inj, (hidden i).injective.eq_iff]

/-- Incidence columns of the two split halves, expressed in the local
orientation used by Appendix B.2. Reverse the signs together if carried left. -/
theorem incidence_split (left : Bool) (i : Path n) (v : Vertex n ⊕ Unit) :
    let σ : ℝ := if left then -1 else 1
    σ * U (n + 1) (hidden i v) (edgeMap left i (path i)) =
      Sum.elim (δ (endpointV left i)) (fun _ ↦ -1) v ∧
    σ * U (n + 1) (hidden i v) (path (extra left i)) =
      Sum.elim (fun w ↦ -δ (endpointU left i) w) (fun _ ↦ 1) v := by
  have h (w : Vertex n) : (oldVertex i w).succ = (hidden i (.inl w)).succ := rfl
  have hz : (middle i).succ = (hidden i (.inr ())).succ := rfl
  cases left
  · obtain ⟨⟨hS,hT⟩,⟨hS',hT'⟩⟩ := new_endpoints_right i
    simp only [Bool.false_eq_true, ite_false, one_mul, U, hiddenRows, Matrix.submatrix_apply, id_eq,
      edgeIncidence, hS,hT,hS',hT', h,hz,equals_hidden, endpointV,endpointU]
    rcases v with v | v <;> simp [δ,eq_comm]
  · obtain ⟨⟨hS,hT⟩,⟨hS',hT'⟩⟩ := new_endpoints_left i
    simp only [ite_true, neg_one_mul, U, hiddenRows, Matrix.submatrix_apply, id_eq,
      edgeIncidence, hS,hT,hS',hT', h,hz,equals_hidden, endpointV,endpointU]
    rcases v with v | v <;> simp [δ,eq_comm]

/-- The transformed rate rows of the two halves have exactly the coefficients
in (B5), including both singular rates on the short extra edge. -/
theorem rates_split (left : Bool) (i : Path n) (f r : Control n → ℝ)
    (ε : ℝ) (v : Vertex n ⊕ Unit) :
    let σ : ℝ := if left then -1 else 1
    let D' := D (n + 1) (forward left i f ε) (reverse left i r ε)
    σ * D' (edgeMap left i (path i)) (hidden i v) =
      Sum.elim (fun w ↦ localB left i f r * δ (endpointV left i) w)
        (fun _ ↦ -localA left i f r / ε) v ∧
    σ * D' (path (extra left i)) (hidden i v) =
      Sum.elim (fun w ↦ -δ (endpointU left i) w / ε) (fun _ ↦ ε⁻¹ ^ 2) v := by
  have h (w : Vertex n) : (oldVertex i w).succ = (hidden i (.inl w)).succ := rfl
  have hz : (middle i).succ = (hidden i (.inr ())).succ := rfl
  cases left
  · obtain ⟨⟨hS,hT⟩,⟨hS',hT'⟩⟩ := new_endpoints_right i
    simp only [Bool.false_eq_true, ite_false, one_mul, D, hiddenCols, Matrix.submatrix_apply, id_eq,
      edgeRateTranspose, hS,hT,hS',hT', h,hz,equals_hidden, forward_old, reverse_old,
      forward_new, reverse_new, or_self, false_and, ne_self_iff_false, endpointV, endpointU,
      localA, localB]
    rcases v with v | v <;> simp [δ,eq_comm,div_eq_mul_inv]
    split_ifs <;> ring
  · obtain ⟨⟨hS,hT⟩,⟨hS',hT'⟩⟩ := new_endpoints_left i
    simp only [ite_true, neg_one_mul, D, hiddenCols, Matrix.submatrix_apply, id_eq,
      edgeRateTranspose, hS,hT,hS',hT', h,hz,equals_hidden, forward_old, reverse_old,
      forward_new, reverse_new, true_or, true_and, eq_self, endpointV,endpointU, localA, localB]
    rcases v with v | v <;> simp [δ,eq_comm,div_eq_mul_inv]
    split_ifs <;> ring

end

end C109SubdivisionCoordinates

end
