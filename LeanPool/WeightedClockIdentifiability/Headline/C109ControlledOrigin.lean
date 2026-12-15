/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109MatchedForests
public import LeanPool.WeightedClockIdentifiability.ActualRankOneOrigin
public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse

/-! Connect the controlled path-and-chord equations to an arbitrary
positive connected bidirected generator with its full exterior intact. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109MatchedForests
open CXS61.PhysicalResponse CXS61.PositiveResponse
open CXS6106n.CellObservationUniqueness CXS6106n.ActualRankOneOrigin
open CXS6106n.ConnectedEdgeResponse

namespace C109ControlledOrigin

/-- Endpoints of the printed oriented controls, with zero the sensor. -/
def tail {n N : ℕ} (w : Vertex n ↪ Fin N) : Control n → Fin (N + 1)
  | .inl i => ![0, 0, (w 0).succ] i
  | .inr i => (w i.castSucc).succ

/-- Heads of the printed oriented controls. -/
def head {n N : ℕ} (w : Vertex n ↪ Fin N) : Control n → Fin (N + 1)
  | .inl i => ![(w 0).succ, (w (Fin.last (n + 2))).succ, (w (Fin.last (n + 2))).succ] i
  | .inr i => (w i.succ).succ

/-- An embedding of the resolved controlled channels into the full graph. -/
structure Layout {n N : ℕ} {E : Type*} (src dst : E → Fin (N + 1)) where
  /-- Injection from the controlled core vertices into the ambient nonsensor vertices. -/
  vertex : Vertex n ↪ Fin N
  /-- Injection from the controlled channel labels into the ambient edge labels. -/
  edge : Control n ↪ E
  source : ∀ e, src (edge e) = tail vertex e
  target : ∀ e, dst (edge e) = head vertex e

/-- Insert the retained coordinates by their labeled injection. -/
def insert {n N : ℕ} (w : Vertex n ↪ Fin N) : Matrix (Fin N) (Vertex n) ℝ :=
  Matrix.of fun i j ↦ δ (w j) i

private theorem insert_mul_apply {n N : ℕ} (w : Vertex n ↪ Fin N) (X : Matrix (Fin N) (Fin N) ℝ)
    (i j : Vertex n) :
    ((insert w)ᵀ * X * insert w) i j = X (w i) (w j) := by
  simp [Matrix.mul_apply, insert, δ, ite_mul, mul_ite]

variable {n N : ℕ} {E : Type*} {src dst : E → Fin (N + 1)}

theorem incidence_insert (p : Layout (n := n) src dst) :
    (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id p.edge =
      insert p.vertex * incidence n := by
  ext i e
  rcases e with e | e
  · fin_cases e <;>
      simp [Matrix.submatrix, hiddenRows, edgeIncidence, p.source, p.target, tail, head,
        Matrix.mul_apply, incidence, δ, insert, mul_sub, Finset.sum_sub_distrib, mul_ite,
        Fin.succ_ne_zero, eq_comm]
  · simp [Matrix.submatrix, hiddenRows, edgeIncidence, p.source, p.target, tail, head,
      Matrix.mul_apply, incidence, δ, insert, mul_sub, Finset.sum_sub_distrib, mul_ite,
      Fin.succ_inj, eq_comm]

theorem rows_insert (p : Layout (n := n) src dst) (f r : E → ℝ) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix p.edge id =
      controlledRows (r (p.edge a)) (r (p.edge b)) (f (p.edge c)) (r (p.edge c))
        (f ∘ p.edge ∘ path) (r ∘ p.edge ∘ path) * (insert p.vertex)ᵀ := by
  ext e i
  by_cases ex : ∃ j, p.vertex j = i
  · obtain ⟨j, rfl⟩ := ex
    have hz : (0 : Fin (N + 1)) ≠ (p.vertex j).succ := (Fin.succ_ne_zero _).symm
    rcases e with e | e
    · fin_cases e <;>
        simp [Matrix.submatrix, hiddenCols, edgeRateTranspose, p.source, p.target, tail, head,
          Matrix.mul_apply, controlledRows, δ, insert, a, b, c, eq_comm] <;> simp [hz]
    · simp [Matrix.submatrix, hiddenCols, edgeRateTranspose, p.source, p.target, tail, head,
        Matrix.mul_apply, controlledRows, δ, insert, Fin.succ_inj, path, eq_comm]
  · have hn : ∀ j, i ≠ p.vertex j := fun j h ↦ ex ⟨j,h.symm⟩
    rcases e with e | e
    · fin_cases e <;>
        simp [Matrix.submatrix, hiddenCols, edgeRateTranspose, p.source, p.target, tail, head,
          Matrix.mul_apply, controlledRows, δ, insert, Fin.succ_ne_zero, hn, eq_comm]
    · simp [Matrix.submatrix, hiddenCols, edgeRateTranspose, p.source, p.target, tail, head,
        Matrix.mul_apply, controlledRows, δ, insert, Fin.succ_inj, hn, eq_comm]

variable [Fintype E]

/-- The full stationary transfer uses the retained Green block and the
original rate rows of the printed controls. No effective edge rate is used. -/
theorem numerator_eq (p : Layout (n := n) src dst) (f r : E → ℝ) :
    (physicalB src dst f r).submatrix p.edge p.edge =
      controlledRows (r (p.edge a)) (r (p.edge b)) (f (p.edge c)) (r (p.edge c))
        (f ∘ p.edge ∘ path) (r ∘ p.edge ∘ path) *
      ((killed (rateGenerator src dst f r))⁻¹).submatrix p.vertex p.vertex * incidence n := by
  change ((hiddenCols (edgeRateTranspose src dst f r) *
    (killed (rateGenerator src dst f r))⁻¹) *
      hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix p.edge p.edge = _
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, rows_insert, incidence_insert]
  have h : (insert p.vertex)ᵀ * (killed (rateGenerator src dst f r))⁻¹ * insert p.vertex =
      ((killed (rateGenerator src dst f r))⁻¹).submatrix p.vertex p.vertex := by
    ext i j
    simpa only [Matrix.submatrix_apply] using
      insert_mul_apply p.vertex (killed (rateGenerator src dst f r))⁻¹ i j
  simp only [← h, Matrix.mul_assoc, Matrix.submatrix_id_id]

omit [Fintype E] in
/-- Both displayed cycles are actual generator incidence cycles after
inserting the retained vertices into any admissible exterior. -/
theorem cycles_zero (p : Layout (n := n) src dst) (s : Fin 2) :
    (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id p.edge *ᵥ cycle s = 0 := by
  rw [incidence_insert, ← Matrix.mulVec_mulVec, incidence_cycle_zero, Matrix.mulVec_zero]

/-- All injectively selected principal killed Green blocks are nonsingular
on a positive connected graph. -/
theorem green_unit {J : Type*} [Fintype J] [DecidableEq J]
    (f r : E → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedToSensor src dst) (w : J ↪ Fin N) :
    IsUnit (((killed (rateGenerator src dst f r))⁻¹).submatrix w w) := by
  let L := rateGenerator src dst f r
  have hcol := rateGenerator_column_sum src dst f r
  have hoff := rateGenerator_offdiag_nonpos src dst f r
    (fun e ↦ le_of_lt (hf e)) (fun e ↦ le_of_lt (hr e))
  have hs : ∀ i j : Fin N, i ≠ j → killed L i j ≤ 0 := by
    intro i j hij
    exact hoff i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h))
  have hsc : ∀ j : Fin N, 0 ≤ ∑ i, killed L i j := by
    intro j
    have hh := hcol j.succ
    rw [Fin.sum_univ_succ] at hh
    have hn := hoff 0 j.succ (Fin.succ_ne_zero j).symm
    change 0 ≤ ∑ i : Fin N, L i.succ j.succ
    linarith
  exact CXS61.PartialGreen.inverse_selected_isUnit (killed L) hs hsc
    (CXS61.PartialGreen.killed_reachesStrict L hcol
      (positive_paths src dst f r hf hr hc)) w w.injective

end C109ControlledOrigin

end
