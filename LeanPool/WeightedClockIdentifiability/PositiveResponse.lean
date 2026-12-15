/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalResponse
public import LeanPool.WeightedClockIdentifiability.PhysicalStationarity
public import LeanPool.WeightedClockIdentifiability.PhysicalRankOne

/-! CTMC coordinate and sign bridge, plus physical return-time positivity.
Conclusions are derived from actual generator signs and zero column sums. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PositiveResponse

theorem returnTime_pos {H : Type*} [Fintype H] [DecidableEq H]
    (r : H → ℝ) (q : Matrix H H ℝ)
    (hr : ∀ i, 0 < r i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    ∀ j, 0 < PhysicalRankOne.returnTime (PrincipalInverse.killedMatrix r q) j := by
  have hn := PhysicalStationarity.killed_inverse_nonneg r q hr hq
  have hc := (PhysicalStationarity.killed_star_nonneg_column_stochastic r q hr hq).2
  intro j
  by_contra hj
  have hs : (∑ i, (PrincipalInverse.killedMatrix r q)⁻¹ i j) ≤ 0 := le_of_not_gt hj
  have hz : ∀ i, (PrincipalInverse.killedMatrix r q)⁻¹ i j = 0 := by
    intro i
    apply le_antisymm
    · exact le_trans (Finset.single_le_sum (fun k _ => hn k j) (Finset.mem_univ i)) hs
    · exact hn i j
  have hh := hc j
  simp only [Matrix.diagonal_mul, hz, mul_zero, Finset.sum_const_zero] at hh
  norm_num at hh

variable {n : ℕ}

/-- Sends the source's distinguished sensor to zero and each hidden label to succ. -/
def rootEquiv : (Unit ⊕ Fin n) ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by
    intro i
    cases i with
    | inl i => cases i; rfl
    | inr i => simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

/-- The root-to-hidden injection terms of the generator. -/
def injections (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i => -L i.succ 0

/-- The hidden-to-root return terms of the generator. -/
def returns (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i => -L 0 i.succ

/-- Hidden `i→j` rate, matching PrincipalInverse's source-row convention. -/
def hiddenRates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => -L j.succ i.succ

/-- Zero column sums, nonpositive off-diagonal entries, and positive two-way sensor rates. -/
def IsPositiveSensorGenerator (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ j, ∑ i, L i j = 0) ∧
  (∀ i j, i ≠ j → L i j ≤ 0) ∧
  (∀ i : Fin n, L 0 i.succ < 0 ∧ L i.succ 0 < 0)

lemma root_diagonal (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) : L 0 0 = ∑ i, injections L i := by
  have hh := hc 0
  rw [Fin.sum_univ_succ] at hh
  simp only [injections, Finset.sum_neg_distrib]
  linarith

lemma hidden_diagonal (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) (j : Fin n) :
    L j.succ j.succ = returns L j + ∑ k ∈ Finset.univ.erase j, hiddenRates L j k := by
  have hh := hc j.succ
  rw [Fin.sum_univ_succ,
    ← Finset.sum_erase_add Finset.univ (fun i => L i.succ j.succ) (Finset.mem_univ j)] at hh
  simp only [returns, hiddenRates, Matrix.of_apply, Finset.sum_neg_distrib]
  linarith

/-- Actual generator reconstruction after root+hidden reindexing, using only
zero column sums. No matrix equality or generator model is assumed. -/
theorem generator_coordinates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) :
    L.submatrix rootEquiv rootEquiv =
      PhysicalStationarity.physicalGenerator (returns L) (hiddenRates L) (injections L) := by
  ext i j
  cases i with
  | inl i =>
    cases i
    cases j with
    | inl j =>
      cases j
      exact root_diagonal L hc
    | inr j => simp [Matrix.submatrix, rootEquiv, PhysicalStationarity.physicalGenerator,
        Matrix.fromBlocks, returns]
  | inr i =>
    cases j with
    | inl j => simp [Matrix.submatrix, rootEquiv, PhysicalStationarity.physicalGenerator,
        Matrix.fromBlocks, injections]
    | inr j =>
      by_cases hij : i = j
      · subst j
        simpa [Matrix.submatrix, rootEquiv, PhysicalStationarity.physicalGenerator,
          Matrix.fromBlocks, PrincipalInverse.killedMatrix] using hidden_diagonal L hc i
      · simp [Matrix.submatrix, rootEquiv, PhysicalStationarity.physicalGenerator,
          Matrix.fromBlocks, PrincipalInverse.killedMatrix, hiddenRates, hij]

lemma extracted_rate_signs (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hL : IsPositiveSensorGenerator L) :
    (∀ i, 0 < returns L i) ∧ (∀ i, 0 < injections L i) ∧
      (∀ i j, i ≠ j → 0 ≤ hiddenRates L i j) := by
  refine ⟨fun i => neg_pos.mpr (hL.2.2 i).1,
    fun i => neg_pos.mpr (hL.2.2 i).2, ?_⟩
  intro i j hij
  exact neg_nonneg.mpr (hL.2.1 j.succ i.succ (fun h => hij (Fin.succ_inj.mp h).symm))

/-- The actual deleted-root block is the physical killed matrix. -/
theorem killed_coordinates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) :
    PhysicalResponse.killed L = PrincipalInverse.killedMatrix (returns L) (hiddenRates L) := by
  have hh := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ =>
    M.submatrix Sum.inr Sum.inr) (generator_coordinates L hc)
  rw [PhysicalStationarity.physicalGenerator_killed] at hh
  ext i j
  exact congrFun (congrFun hh i) j

/-- Actual normalization row replacement transports to the physical block model. -/
theorem normalized_coordinates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) :
    (PhysicalResponse.normalized L).submatrix rootEquiv rootEquiv =
      PhysicalStationarity.normalizationMatrix (returns L) (hiddenRates L) (injections L) := by
  rw [PhysicalStationarity.normalizationMatrix_eq_updateRow, ← generator_coordinates L hc]
  ext i j
  cases i with
  | inl i => cases i; simp [PhysicalResponse.normalized, rootEquiv]
  | inr i => simp [PhysicalResponse.normalized, rootEquiv]

/-- The stationary law formula transported to the original root-plus-hidden indexing. -/
noncomputable def positiveLaw (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Fin (n + 1) → ℝ :=
  PhysicalStationarity.stationaryLaw (returns L) (hiddenRates L) (injections L) ∘ rootEquiv.symm

/-- Every CTMC satisfying the actual sign/column-sum conditions has a unique
strictly positive normalized stationary law in the source's Fin coordinates. -/
theorem positiveLaw_stationary_unique
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : IsPositiveSensorGenerator L) :
    PhysicalResponse.IsNormalizedStationary L (positiveLaw L) ∧
      (∀ i, 0 < positiveLaw L i) ∧
      (∀ π, PhysicalResponse.IsNormalizedStationary L π → π = positiveLaw L) := by
  obtain ⟨hr, ha, hq⟩ := extracted_rate_signs L hL
  have hp := PhysicalStationarity.physical_stationary_unique
    (returns L) (hiddenRates L) (injections L) hr hq ha
  let ψ := PhysicalStationarity.stationaryLaw (returns L) (hiddenRates L) (injections L)
  have hs : L *ᵥ positiveLaw L = 0 := by
    have hh := Matrix.submatrix_mulVec_equiv L ψ rootEquiv rootEquiv
    rw [generator_coordinates L hL.1, hp.1.1] at hh
    ext i
    have hv := congrFun hh (rootEquiv.symm i)
    simpa [ψ, positiveLaw] using hv.symm
  have hn : ∑ i, positiveLaw L i = 1 := by
    have hh := rootEquiv.symm.sum_comp ψ
    simpa [positiveLaw, ψ] using hh.trans hp.1.2
  refine ⟨⟨hs, hn⟩, (fun i => hp.2.1 (rootEquiv.symm i)), ?_⟩
  intro π hπ
  have hsπ : PhysicalStationarity.IsNormalizedStationary
      (PhysicalStationarity.physicalGenerator (returns L) (hiddenRates L) (injections L))
      (π ∘ rootEquiv) := by
    constructor
    · rw [← generator_coordinates L hL.1,
        Matrix.submatrix_mulVec_equiv L (π ∘ rootEquiv) rootEquiv rootEquiv]
      have he : (π ∘ rootEquiv) ∘ rootEquiv.symm = π := by ext i; simp
      rw [he, hπ.1]
      rfl
    · exact (rootEquiv.sum_comp π).trans hπ.2
  have he := hp.2.2 (π ∘ rootEquiv) hsπ
  ext i
  have hh := congrFun he (rootEquiv.symm i)
  simpa [positiveLaw] using hh

/-- Both actual determinant prerequisites of the observation bridge follow
from generator signs and zero column sums. -/
theorem positive_generator_determinants
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : IsPositiveSensorGenerator L) :
    (PhysicalResponse.normalized L).det ≠ 0 ∧ (PhysicalResponse.killed L).det ≠ 0 := by
  obtain ⟨hr, ha, hq⟩ := extracted_rate_signs L hL
  constructor
  · rw [← Matrix.det_submatrix_equiv_self rootEquiv (PhysicalResponse.normalized L),
      normalized_coordinates L hL.1]
    exact PhysicalStationarity.normalizationMatrix_det_ne_zero _ _ _ hr hq
      (fun i => le_of_lt (ha i))
  · rw [killed_coordinates L hL.1]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (PrincipalInverse.killedMatrix_isUnit _ _ hr hq))

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The summand contributed by one edge to the generator expression. -/
noncomputable def edgeContribution (src dst : E → Fin (n + 1)) (forward reverse : E → ℝ)
    (i j : Fin (n + 1)) (e : E) : ℝ :=
  PhysicalResponse.edgeIncidence src dst i e *
    PhysicalResponse.edgeRateTranspose src dst forward reverse e j

omit [Fintype E] [DecidableEq E] in
lemma edgeContribution_nonpos (src dst : E → Fin (n + 1)) (forward reverse : E → ℝ)
    (hf : ∀ e, 0 ≤ forward e) (hr : ∀ e, 0 ≤ reverse e)
    (i j : Fin (n + 1)) (hij : i ≠ j) (e : E) :
    edgeContribution src dst forward reverse i j e ≤ 0 := by
  simp only [edgeContribution, PhysicalResponse.edgeIncidence,
    PhysicalResponse.edgeRateTranspose]
  split_ifs <;> simp_all

omit [Fintype E] [DecidableEq E] in
lemma edgeContribution_forward (src dst : E → Fin (n + 1)) (forward reverse : E → ℝ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (e : E)
    (hs : src e = j) (hd : dst e = i) :
    edgeContribution src dst forward reverse i j e = -forward e := by
  simp [edgeContribution, PhysicalResponse.edgeIncidence,
    PhysicalResponse.edgeRateTranspose, hs, hd, hij, Ne.symm hij]

omit [Fintype E] [DecidableEq E] in
lemma edgeContribution_reverse (src dst : E → Fin (n + 1)) (forward reverse : E → ℝ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (e : E)
    (hs : src e = i) (hd : dst e = j) :
    edgeContribution src dst forward reverse i j e = -reverse e := by
  simp [edgeContribution, PhysicalResponse.edgeIncidence,
    PhysicalResponse.edgeRateTranspose, hs, hd, hij, Ne.symm hij]

omit [DecidableEq E] in
lemma rateGenerator_entry (src dst : E → Fin (n + 1)) (forward reverse : E → ℝ)
    (i j : Fin (n + 1)) :
    PhysicalResponse.rateGenerator src dst forward reverse i j =
      ∑ e, edgeContribution src dst forward reverse i j e := by
  rfl

omit [DecidableEq E] in
lemma rateGenerator_offdiag_nonpos (src dst : E → Fin (n + 1))
    (forward reverse : E → ℝ) (hf : ∀ e, 0 ≤ forward e) (hr : ∀ e, 0 ≤ reverse e) :
    ∀ i j, i ≠ j → PhysicalResponse.rateGenerator src dst forward reverse i j ≤ 0 := by
  intro i j hij
  rw [rateGenerator_entry]
  exact Finset.sum_nonpos (fun e _ => edgeContribution_nonpos src dst forward reverse hf hr i
    j hij e)

omit [DecidableEq E] in
lemma rateGenerator_offdiag_neg_of_edge (src dst : E → Fin (n + 1))
    (forward reverse : E → ℝ) (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (hedge : ∃ e, (src e = j ∧ dst e = i) ∨ (src e = i ∧ dst e = j)) :
    PhysicalResponse.rateGenerator src dst forward reverse i j < 0 := by
  classical
  obtain ⟨e, he⟩ := hedge
  have hn := edgeContribution_nonpos src dst forward reverse
    (fun e => le_of_lt (hf e)) (fun e => le_of_lt (hr e)) i j hij
  have he' : edgeContribution src dst forward reverse i j e < 0 := by
    rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [edgeContribution_forward src dst forward reverse i j hij e hs hd]
      exact neg_neg_of_pos (hf e)
    · rw [edgeContribution_reverse src dst forward reverse i j hij e hs hd]
      exact neg_neg_of_pos (hr e)
  rw [rateGenerator_entry, ← Finset.sum_erase_add Finset.univ
    (edgeContribution src dst forward reverse i j) (Finset.mem_univ e)]
  have hh : (∑ k ∈ Finset.univ.erase e, edgeContribution src dst forward reverse i j k) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => hn k)
  linarith

omit [DecidableEq E] in
/-- The source's universal sensor assumption is an explicit edge-support
condition. Positive rates then supply every required physical sign. -/
theorem rateGenerator_positive_sensor (src dst : E → Fin (n + 1))
    (forward reverse : E → ℝ) (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    IsPositiveSensorGenerator (PhysicalResponse.rateGenerator src dst forward reverse) := by
  refine ⟨PhysicalResponse.rateGenerator_column_sum src dst forward reverse,
    rateGenerator_offdiag_nonpos src dst forward reverse
      (fun e => le_of_lt (hf e)) (fun e => le_of_lt (hr e)), ?_⟩
  intro i
  constructor
  · apply rateGenerator_offdiag_neg_of_edge src dst forward reverse hf hr 0 i.succ
    · exact Fin.succ_ne_zero i |>.symm
    · obtain ⟨e, he⟩ := hsupport i
      exact ⟨e, he.symm⟩
  · apply rateGenerator_offdiag_neg_of_edge src dst forward reverse hf hr i.succ 0
    · exact Fin.succ_ne_zero i
    · exact hsupport i

/-- The rank-one module's killed inverse, scalar normalizer, and anchor
nonzero requirements are consequences of actual physical generator signs. -/
theorem positive_generator_rankone_prerequisites
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : IsPositiveSensorGenerator L) :
    IsUnit (PhysicalResponse.killed L) ∧
      0 < PhysicalRankOne.normalizer (PhysicalResponse.killed L) (injections L) ∧
      (∀ j, 0 < PhysicalRankOne.returnTime (PhysicalResponse.killed L) j) := by
  obtain ⟨hr, ha, hq⟩ := extracted_rate_signs L hL
  rw [killed_coordinates L hL.1]
  exact ⟨PrincipalInverse.killedMatrix_isUnit _ _ hr hq,
    PhysicalStationarity.occupationDenominator_pos _ _ _ hr hq (fun i => le_of_lt (ha i)),
    returnTime_pos _ _ hr hq⟩

/-- Fully discharged physical determinant response for positive symmetric edge
barriers on a network with explicitly supported universal sensor edges.
The occupations are the actual unique positive normalized stationary laws;
stationarity and determinant invertibility are conclusions, not premises. -/
theorem positive_edge_response (src dst : E → Fin (n + 1))
    (forward reverse b : E → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) (hb : ∀ e, 0 < b e)
    (hθ : 0 < θ)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    (θ * positiveLaw
      (PhysicalResponse.rateGenerator src dst (fun e => b e * forward e) (fun e => b e *
        reverse e)) 0) /
      (θ * positiveLaw (PhysicalResponse.rateGenerator src dst forward reverse) 0) =
      (1 + diagonal (fun e => b e - 1) *
        (PhysicalResponse.hiddenCols (PhysicalResponse.edgeRateTranspose src dst forward reverse) *
          (PhysicalResponse.killed (PhysicalResponse.rateGenerator src dst forward reverse))⁻¹ *
          PhysicalResponse.hiddenRows (PhysicalResponse.edgeIncidence src dst))).det /
      (1 + diagonal (fun e => b e - 1) *
        (PhysicalResponse.edgeRateTranspose src dst forward reverse *
          (PhysicalResponse.normalized (PhysicalResponse.rateGenerator src dst forward reverse))⁻¹ *
          PhysicalResponse.zeroRootRow (PhysicalResponse.edgeIncidence src dst))).det := by
  have hL₁ := rateGenerator_positive_sensor src dst forward reverse hf hr hsupport
  have hLb := rateGenerator_positive_sensor src dst
    (fun e => b e * forward e) (fun e => b e * reverse e)
    (fun e => mul_pos (hb e) (hf e)) (fun e => mul_pos (hb e) (hr e)) hsupport
  have hp₁ := (positiveLaw_stationary_unique _ hL₁).1
  have hpb := (positiveLaw_stationary_unique _ hLb).1
  have hd₁ := positive_generator_determinants _ hL₁
  have hdb := positive_generator_determinants _ hLb
  exact PhysicalResponse.edge_rate_response_determinants src dst forward reverse b
    _ _ θ hp₁ hpb hd₁.1 hdb.1 hd₁.2 (ne_of_gt hθ)

end CXS61.PositiveResponse
