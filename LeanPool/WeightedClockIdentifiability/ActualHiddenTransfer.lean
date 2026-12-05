/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ActualStarTransfer
public import LeanPool.WeightedClockIdentifiability.PhysicalInjection

/-! Actual global hidden-edge/root-star transfer entries in extracted physical
coordinates. Only selected edge rows/columns are restricted; the killed and
normalization inverses always retain the entire finite vertex set. -/

@[expose] public section

namespace CXS6106n.ActualHiddenTransfer
open Matrix StarGreenBlock ActualStarTransfer CellObservationUniqueness
open CXS61 PhysicalResponse PositiveResponse PhysicalRankOne PhysicalInjection
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E F : Type*} [Fintype E]

/-- A known simple labelled undirected edge set, with an arbitrary orientation.
No two distinct edge labels share their unordered endpoint pair. -/
def EndpointSimple (src dst : E → Fin (n + 1)) : Prop :=
  ∀ e e', ((src e = src e' ∧ dst e = dst e') ∨
    (src e = dst e' ∧ dst e = src e')) → e = e'

/-- Any selected family of actual hidden edges, in their actual orientations.
No exhaustiveness or duplication-free indexing of this selected family is
needed for the coordinate theorem. -/
structure HiddenEdges (src dst : E → Fin (n + 1)) (F : Type*) where
  /-- The full-network edge label of each selected hidden edge. -/
  edge : F → E
  /-- The source vertex in the indexing of the hidden block. -/
  tail : F → Fin n
  /-- The destination vertex in the indexing of the hidden block. -/
  head : F → Fin n
  src_hidden : ∀ e, src (edge e) = (tail e).succ
  dst_hidden : ∀ e, dst (edge e) = (head e).succ

omit [Fintype E] in
theorem HiddenEdges.distinct {src dst : E → Fin (n + 1)}
    (star : RootStar src dst) (hidden : HiddenEdges src dst F) (e : F) :
    hidden.tail e ≠ hidden.head e := by
  intro h
  apply star.loopless (hidden.edge e)
  rw [hidden.src_hidden, hidden.dst_hidden, h]

/-- The actual selected edge index includes root stars and selected hidden rows. -/
def selectedEdge {src dst : E → Fin (n + 1)}
    (star : RootStar src dst) (hidden : HiddenEdges src dst F) : Fin n ⊕ F → E :=
  Sum.elim star.edge hidden.edge

/-- Structural simplicity reduces the actual hidden-rate sum to the individual
forward and reverse rates on the actual selected edge. -/
theorem actual_hidden_directional_rates (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (hsimple : EndpointSimple src dst)
    (edge : E) (i j : Fin n) (hij : i ≠ j)
    (hs : src edge = i.succ) (hd : dst edge = j.succ) :
    hiddenRates (rateGenerator src dst f r) i j = f edge ∧
      hiddenRates (rateGenerator src dst f r) j i = r edge := by
  have hzero : ∀ e, e ≠ edge →
      ¬((src e = i.succ ∧ dst e = j.succ) ∨
        (src e = j.succ ∧ dst e = i.succ)) := by
    intro e hne he
    apply hne
    apply hsimple e edge
    rcases he with ⟨he1,he2⟩ | ⟨he1,he2⟩
    · exact Or.inl ⟨he1.trans hs.symm,he2.trans hd.symm⟩
    · exact Or.inr ⟨he1.trans hd.symm,he2.trans hs.symm⟩
  constructor
  · rw [actual_hidden_rates src dst f r i j hij, Finset.sum_eq_single edge]
    · simp [hs,hd,hij]
    · intro e he hne
      have hh := hzero e hne
      simp only [not_or] at hh
      simp [hh.1,hh.2]
    · simp
  · rw [actual_hidden_rates src dst f r j i hij.symm, Finset.sum_eq_single edge]
    · simp [hs,hd,hij,Ne.symm hij]
    · intro e he hne
      have hh := hzero e hne
      simp only [not_or] at hh
      simp [hh.1,hh.2]
    · simp

/-- Hidden rate rows in the full generator are the physical current rows. -/
theorem actual_hidden_current_rows (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix hidden.edge id =
      currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f r)
        i j) := by
  ext e i
  have hrate := actual_hidden_directional_rates src dst f r hsimple (hidden.edge e)
    (hidden.tail e) (hidden.head e) (hidden.distinct star e)
    (hidden.src_hidden e) (hidden.dst_hidden e)
  simp only [hiddenCols, Matrix.submatrix_apply, id_eq, edgeRateTranspose,
    currentRows, Matrix.of_apply, hidden.src_hidden, hidden.dst_hidden,
    Fin.succ_inj, hrate.1, hrate.2]

/-- The selected root-plus-hidden edge rate rows have the actual extracted
root injections, return diagonal, and current rows. -/
theorem actual_selected_rate_coordinates (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) :
    (edgeRateTranspose src dst f r).submatrix (selectedEdge star hidden) rootEquiv =
      fromCols (column (Sum.elim (fun i => -injections (rateGenerator src dst f r) i)
        (fun _ : F => 0)))
        (fromRows (diagonal (returns (rateGenerator src dst f r)))
          (currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst
            f r) i j))) := by
  rw [actual_returns src dst f r star, actual_injections src dst f r star]
  ext e i
  cases e with
  | inl e =>
    cases i with
    | inl i => cases i; simp [Matrix.submatrix,selectedEdge,rootEquiv,edgeRateTranspose,
        fromCols,column,star.src_root,star.dst_hidden,Sum.elim,Matrix.of_apply,eq_comm]
    | inr i => simp [Matrix.submatrix,selectedEdge,rootEquiv,edgeRateTranspose,
        fromCols, fromRows, Matrix.diagonal, star.src_root, star.dst_hidden, Sum.elim,
        Matrix.of_apply, eq_comm]
  | inr e =>
    cases i with
    | inl i => cases i; simp [Matrix.submatrix,selectedEdge,rootEquiv,edgeRateTranspose,
        fromCols,column,hidden.src_hidden,hidden.dst_hidden,
        (Fin.succ_ne_zero (hidden.tail e)).symm,(Fin.succ_ne_zero (hidden.head e)).symm,
        Sum.elim,Matrix.of_apply]
    | inr i =>
      have hh := congrArg (fun M => M e i)
        (actual_hidden_current_rows src dst f r star hsimple hidden)
      simpa [Matrix.submatrix, selectedEdge, rootEquiv, fromCols, fromRows, hiddenCols,
        Sum.elim, Matrix.of_apply] using hh

omit [Fintype E] in
/-- The actual selected incidence columns transport to identity stars plus
selected hidden incidence; no remote vertex is removed. -/
theorem actual_selected_incidence_coordinates (src dst : E → Fin (n + 1))
    (star : RootStar src dst) (hidden : HiddenEdges src dst F) :
    (zeroRootRow (edgeIncidence src dst (K := ℝ))).submatrix rootEquiv
      (selectedEdge star hidden) =
      fromRows (0 : Matrix Unit (Fin n ⊕ F) ℝ)
        (fromCols (1 : Matrix (Fin n) (Fin n) ℝ)
          (hiddenIncidence hidden.tail hidden.head)) := by
  ext i e
  cases i with
  | inl i => cases i; simp [Matrix.submatrix,rootEquiv,zeroRootRow,fromRows,
      Matrix.of_apply,Sum.elim]
  | inr i =>
    cases e with
    | inl e => simp [Matrix.submatrix,rootEquiv,selectedEdge,zeroRootRow,edgeIncidence,
        star.src_root,star.dst_hidden,fromRows,fromCols,Matrix.of_apply,Sum.elim,
        Matrix.one_apply]
    | inr e => simp [Matrix.submatrix,rootEquiv,selectedEdge,zeroRootRow,edgeIncidence,
        hidden.src_hidden,hidden.dst_hidden,fromRows,fromCols,hiddenIncidence,
        Matrix.of_apply,Sum.elim]

/-- Deleting the root coordinate from actual selected rate rows. -/
theorem actual_selected_hidden_rates (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix (selectedEdge star hidden) id =
      fromRows (diagonal (returns (rateGenerator src dst f r)))
        (currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f
          r) i j)) := by
  ext e i
  have hh := congrArg (fun M => M e (Sum.inr i))
    (actual_selected_rate_coordinates src dst f r star hsimple hidden)
  simpa [Matrix.submatrix,rootEquiv,hiddenCols,fromCols,Matrix.of_apply,Sum.elim] using hh

omit [Fintype E] in
/-- Deleting the zero root incidence row after actual coordinate transport. -/
theorem actual_selected_hidden_incidence (src dst : E → Fin (n + 1))
    (star : RootStar src dst) (hidden : HiddenEdges src dst F) :
    (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id (selectedEdge star hidden) =
      fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (hiddenIncidence hidden.tail hidden.head) := by
  ext i e
  have hh := congrArg (fun M => M (Sum.inr i) e)
    (actual_selected_incidence_coordinates src dst star hidden)
  simpa [Matrix.submatrix,rootEquiv,hiddenRows,zeroRootRow,fromRows,
    Matrix.of_apply,Sum.elim] using hh

/-- The full actual normalization matrix transports to the rank-one block
normalization with the full actual killed matrix. -/
theorem actual_normalization_coordinates (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (normalized (rateGenerator src dst f r)).submatrix rootEquiv rootEquiv =
      normalizationMatrix (killed (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) := by
  rw [normalized_coordinates _ (rateGenerator_column_sum src dst f r),
    killed_coordinates _ (rateGenerator_column_sum src dst f r)]
  ext i j
  cases i <;> cases j <;> rfl

/-- Exact selected actual denominator block in full physical coordinates. -/
theorem actual_selected_denominator (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) :
    (physicalA src dst f r).submatrix (selectedEdge star hidden) (selectedEdge star hidden) =
      transferA (killed (rateGenerator src dst f r)) (injections (rateGenerator src dst f r))
        (Sum.elim (fun i => -injections (rateGenerator src dst f r) i) (fun _ : F => 0))
        (fromRows (diagonal (returns (rateGenerator src dst f r)))
          (currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst
            f r) i j)))
        (fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (hiddenIncidence hidden.tail hidden.head)) := by
  unfold physicalA transferA
  rw [Matrix.submatrix_mul _ _ (selectedEdge star hidden) rootEquiv (selectedEdge star hidden)
      rootEquiv.bijective,
    Matrix.submatrix_mul _ _ (selectedEdge star hidden) rootEquiv rootEquiv rootEquiv.bijective,
    actual_selected_rate_coordinates src dst f r star hsimple hidden,
    actual_selected_incidence_coordinates src dst star hidden,
    ← Matrix.inv_submatrix_equiv]
  have hNi := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ => M⁻¹)
    (actual_normalization_coordinates src dst f r)
  congr 2

/-- Exact selected actual numerator block uses the full global killed inverse. -/
theorem actual_selected_numerator (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) :
    (physicalB src dst f r).submatrix (selectedEdge star hidden) (selectedEdge star hidden) =
      transferB (killed (rateGenerator src dst f r))
        (fromRows (diagonal (returns (rateGenerator src dst f r)))
          (currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst
            f r) i j)))
        (fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (hiddenIncidence hidden.tail hidden.head)) := by
  unfold physicalB transferB
  rw [Matrix.submatrix_mul _ _ (selectedEdge star hidden) (id : Fin n → Fin n)
      (selectedEdge star hidden) Function.bijective_id,
    Matrix.submatrix_mul _ _ (selectedEdge star hidden) (id : Fin n → Fin n)
      (id : Fin n → Fin n) Function.bijective_id,
    actual_selected_hidden_rates src dst f r star hsimple hidden,
    actual_selected_hidden_incidence src dst star hidden,Matrix.submatrix_id_id]
  rfl

/-- MAIN ACTUAL HIDDEN-ROW BRIDGE. The actual global transfer difference on
each selected hidden row and its arbitrary chosen root-star column is exactly
the physical injection signal in actual extracted coordinates. -/
theorem actual_row_anchored_hidden_signal (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) (anchor : F → Fin n) (e : F) :
    (physicalA src dst f r - physicalB src dst f r)
      (hidden.edge e) (star.edge (anchor e)) =
      hiddenSignal
        (PrincipalInverse.killedMatrix (returns (rateGenerator src dst f r))
          (hiddenRates (rateGenerator src dst f r)))
        (injections (rateGenerator src dst f r)) (returns (rateGenerator src dst f r))
        hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f r) i j)
        (hiddenIncidence hidden.tail hidden.head) (anchor e) e := by
  have hA := congrArg (fun M : Matrix (Fin n ⊕ F) (Fin n ⊕ F) ℝ =>
    M (Sum.inr e) (Sum.inl (anchor e)))
    (actual_selected_denominator src dst f r star hsimple hidden)
  have hB := congrArg (fun M : Matrix (Fin n ⊕ F) (Fin n ⊕ F) ℝ =>
    M (Sum.inr e) (Sum.inl (anchor e)))
    (actual_selected_numerator src dst f r star hsimple hidden)
  rw [killed_coordinates _ (rateGenerator_column_sum src dst f r)] at hA hB
  simp only [Matrix.submatrix_apply,selectedEdge,Sum.elim_inr,Sum.elim_inl] at hA hB
  change physicalA src dst f r (hidden.edge e) (star.edge (anchor e)) -
    physicalB src dst f r (hidden.edge e) (star.edge (anchor e)) = _
  rw [hA,hB]
  rfl

/-- Positive actual edge rates discharge the killed-unit, normalizer and
all anchor-return-time prerequisites for the actual physical coordinates. -/
theorem positive_extracted_prerequisites (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    let L := rateGenerator src dst f r
    let S := PrincipalInverse.killedMatrix (returns L) (hiddenRates L)
    IsUnit S ∧ normalizer S (injections L) ≠ 0 ∧ ∀ l, returnTime S l ≠ 0 := by
  classical
  dsimp only
  have hL := rateGenerator_positive_sensor src dst f r hf hr (fun i =>
    ⟨star.edge i,Or.inl ⟨star.src_root i,star.dst_hidden i⟩⟩)
  obtain ⟨hs,ha,hq⟩ := extracted_rate_signs _ hL
  refine ⟨PrincipalInverse.killedMatrix_isUnit _ _ hs hq, ?_, ?_⟩
  · exact ne_of_gt (PhysicalStationarity.occupationDenominator_pos _ _ _ hs hq
      (fun i => le_of_lt (ha i)))
  · intro l
    exact ne_of_gt (PositiveResponse.returnTime_pos _ _ hs hq l)

/-- Applying the actual normalization rank-one theorem derives DRE9's hidden
injection equation from each actual row-specific observed anchor. -/
theorem positive_actual_row_anchored_hidden_equation (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (star : RootStar src dst) (hsimple : EndpointSimple src dst)
    (hidden : HiddenEdges src dst F) (anchor : F → Fin n)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    let L := rateGenerator src dst f r
    let S := PrincipalInverse.killedMatrix (returns L) (hiddenRates L)
    let a := injections L
    ∀ e, (physicalA src dst f r - physicalB src dst f r)
        (hidden.edge e) (star.edge (anchor e)) / returnTime S (anchor e) =
      -((currentRows hidden.tail hidden.head (fun i j => hiddenRates L i j) * S⁻¹) *ᵥ
        ((normalizer S a)⁻¹ • a)) e := by
  dsimp only
  obtain ⟨hS,ht,hl⟩ := positive_extracted_prerequisites src dst f r star hf hr
  intro e
  rw [actual_row_anchored_hidden_signal src dst f r star hsimple hidden anchor e]
  exact congrFun (PhysicalRankOne.injection_system_from_star_column
    (PrincipalInverse.killedMatrix (returns (rateGenerator src dst f r))
      (hiddenRates (rateGenerator src dst f r)))
    (injections (rateGenerator src dst f r)) (returns (rateGenerator src dst f r))
    (currentRows hidden.tail hidden.head (fun i j => hiddenRates (rateGenerator src dst f r) i j))
    (hiddenIncidence hidden.tail hidden.head) (anchor e) hS ht (hl (anchor e))).2 e

end
end CXS6106n.ActualHiddenTransfer
