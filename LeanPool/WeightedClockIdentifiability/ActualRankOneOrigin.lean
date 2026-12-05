/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ActualHiddenTransfer
public import LeanPool.WeightedClockIdentifiability.SharedRankOneCycles

/-! Full physical origin of the shared rank-one determinant pair. All hidden
vertices remain in the killed and normalized inverse. The first theorem only
requires the actual killed block and its normalization Schur scalar to be
invertible; no global root star or desired transfer difference is assumed. -/

@[expose] public section

namespace CXS6106n.ActualRankOneOrigin
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open CellObservationUniqueness
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The root-coordinate entry of the transposed edge rate matrix. -/
def rootRate (src dst : E → Fin (n + 1)) (f r : E → ℝ) : E → ℝ :=
  fun e => edgeRateTranspose src dst f r e 0

/-- The signed stationary current in the physical rate model. -/
noncomputable def physicalCurrent (src dst : E → Fin (n + 1)) (f r : E → ℝ) : E → ℝ :=
  -(normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)))⁻¹ •
    (rootRate src dst f r +
      (hiddenCols (edgeRateTranspose src dst f r) *
        (killed (rateGenerator src dst f r))⁻¹) *ᵥ
        injections (rateGenerator src dst f r))

/-- The edge potential obtained by applying the return-time row to the hidden incidence. -/
noncomputable def physicalPotential (src dst : E → Fin (n + 1)) (f r : E → ℝ) : E → ℝ :=
  returnTime (killed (rateGenerator src dst f r)) ᵥ*
    hiddenRows (edgeIncidence src dst (K := ℝ))

omit [Fintype E] [DecidableEq E] in
lemma all_rate_coordinates (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    (edgeRateTranspose src dst f r).submatrix id rootEquiv =
      fromCols (column (rootRate src dst f r))
        (hiddenCols (edgeRateTranspose src dst f r)) := by
  ext e i
  cases i with
  | inl i => cases i; rfl
  | inr i => rfl

omit [Fintype E] [DecidableEq E] in
lemma all_incidence_coordinates (src dst : E → Fin (n + 1)) :
    (zeroRootRow (edgeIncidence src dst (K := ℝ))).submatrix rootEquiv id =
      fromRows (0 : Matrix Unit E ℝ) (hiddenRows (edgeIncidence src dst (K := ℝ))) := by
  ext i e
  cases i with
  | inl i => cases i; simp [Matrix.submatrix, rootEquiv, zeroRootRow, Matrix.fromRows_apply_inl]
  | inr i => simp [Matrix.submatrix, rootEquiv, zeroRootRow, hiddenRows, Matrix.fromRows_apply_inr,
      Fin.succ_ne_zero]

omit [DecidableEq E] in
/-- The actual full denominator transfer transports through the actual full
normalization inverse. Every edge and every exterior vertex are retained. -/
theorem actual_denominator (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    physicalA src dst f r =
      transferA (killed (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) (rootRate src dst f r)
        (hiddenCols (edgeRateTranspose src dst f r))
        (hiddenRows (edgeIncidence src dst (K := ℝ))) := by
  unfold physicalA transferA
  change edgeRateTranspose src dst f r * (normalized (rateGenerator src dst f r))⁻¹ *
    zeroRootRow (edgeIncidence src dst (K := ℝ)) = _
  have hsub := Matrix.submatrix_mul
    (edgeRateTranspose src dst f r * (normalized (rateGenerator src dst f r))⁻¹)
    (zeroRootRow (edgeIncidence src dst (K := ℝ)))
    (id : E → E) rootEquiv (id : E → E) rootEquiv.bijective
  rw [Matrix.submatrix_id_id] at hsub
  rw [hsub, Matrix.submatrix_mul _ _ (id : E → E) rootEquiv rootEquiv rootEquiv.bijective,
    all_rate_coordinates, all_incidence_coordinates, ← Matrix.inv_submatrix_equiv]
  have hn := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ => M⁻¹)
    (ActualHiddenTransfer.actual_normalization_coordinates src dst f r)
  rw [hn]

omit [DecidableEq E] in
/-- The numerator uses the same actual rate rows and incidence columns as the
denominator; only the full killed inverse replaces the normalized inverse. -/
theorem actual_numerator (src dst : E → Fin (n + 1)) (f r : E → ℝ) :
    physicalB src dst f r =
      transferB (killed (rateGenerator src dst f r))
        (hiddenCols (edgeRateTranspose src dst f r))
        (hiddenRows (edgeIncidence src dst (K := ℝ))) := rfl

omit [DecidableEq E] in
/-- Actual `A-B=j hᵀ` derived from one common physical generator, its full
normalization inverse and its full killed inverse. Arbitrary exterior size is
preserved. The rank-one result itself is not an assumption. -/
theorem physical_difference_rank_one (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hS : IsUnit (killed (rateGenerator src dst f r)))
    (ht : normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) ≠ 0) :
    physicalA src dst f r - physicalB src dst f r =
      vecMulVec (physicalCurrent src dst f r) (physicalPotential src dst f r) := by
  rw [actual_denominator, actual_numerator]
  unfold transferA transferB
  rw [transfer_difference_rank_one _ _ _ _ _ hS ht, Matrix.vecMulVec_mul]
  rw [← Matrix.smul_vecMulVec]
  rfl

omit [DecidableEq E] in
theorem physical_pair_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hS : IsUnit (killed (rateGenerator src dst f r)))
    (ht : normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) ≠ 0) :
    physicalA src dst f r = physicalB src dst f r +
      vecMulVec (physicalCurrent src dst f r) (physicalPotential src dst f r) := by
  have h := physical_difference_rank_one src dst f r hS ht
  calc
    physicalA src dst f r =
      (physicalA src dst f r - physicalB src dst f r) + physicalB src dst f r := by abel
    _ = physicalB src dst f r +
      vecMulVec (physicalCurrent src dst f r) (physicalPotential src dst f r) := by rw [h]; abel

variable {F : Type*} [Fintype F] [DecidableEq F]

omit [DecidableEq E] [Fintype F] [DecidableEq F] in
/-- Restrict only controlled edge labels. The full hidden solve and full
exterior remain untouched in the common left factor. -/
theorem controlled_numerator_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : F → E) :
    (physicalB src dst f r).submatrix cell cell =
      (hiddenCols (edgeRateTranspose src dst f r) *
        (killed (rateGenerator src dst f r))⁻¹).submatrix cell id *
      (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell := by
  unfold physicalB
  exact Matrix.submatrix_mul _ _ cell (id : Fin n → Fin n) cell Function.bijective_id

omit [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem controlled_potential_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : F → E) :
    physicalPotential src dst f r ∘ cell =
      returnTime (killed (rateGenerator src dst f r)) ᵥ*
      (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell := by
  rfl

omit [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem controlled_pair_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : F → E) (hS : IsUnit (killed (rateGenerator src dst f r)))
    (ht : normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) ≠ 0) :
    (physicalA src dst f r).submatrix cell cell =
      (physicalB src dst f r).submatrix cell cell +
      vecMulVec (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell) := by
  rw [physical_pair_origin src dst f r hS ht]
  rfl

omit [DecidableEq E] in
/-- The actual controlled pair admits DRE13's shared canonical normalization
on its nonzero singleton signal chart. No transfer equality premise remains. -/
theorem controlled_canonical_response (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : F → E) (δ : F → ℝ) (hS : IsUnit (killed (rateGenerator src dst f r)))
    (ht : normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) ≠ 0)
    (hg : ∀ i, CXS61.SharedRankOneCycles.signal
      (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell) i ≠ 0) :
    (1 + diagonal δ * (physicalB src dst f r).submatrix cell cell).det /
      (1 + diagonal δ * (physicalA src dst f r).submatrix cell cell).det =
    (1 + diagonal δ * CXS61.SharedRankOneCycles.canonicalB
      ((physicalB src dst f r).submatrix cell cell)
      (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell)).det /
    (1 + diagonal δ * CXS61.SharedRankOneCycles.canonicalA
      ((physicalB src dst f r).submatrix cell cell)
      (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell)).det := by
  exact CXS61.SharedRankOneCycles.canonical_response _ _ _ _ δ
    (controlled_pair_origin src dst f r cell hS ht) hg

omit [DecidableEq E] [DecidableEq F] in
/-- Each known controlled incidence cycle places the actual physical
potential in the DRE13 homogeneous kernel, with no exterior-size premise. -/
theorem controlled_cycle_kernel {C : Type*}
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (cell : F → E) (ν : C → F → ℝ)
    (hg : ∀ i, CXS61.SharedRankOneCycles.signal
      (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell) i ≠ 0)
    (hcycles : ∀ c, (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell *ᵥ ν c = 0) :
    CXS61.SharedRankOneCycles.cycleStack
      (CXS61.SharedRankOneCycles.normalizedEntries ((physicalB src dst f r).submatrix cell cell)
        (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell)) ν *ᵥ
      (physicalPotential src dst f r ∘ cell) = 0 := by
  classical
  obtain ⟨hj,hh⟩ := CXS61.SharedRankOneCycles.signal_factors_nonzero _ _ hg
  exact CXS61.SharedRankOneCycles.physical_cycle_kernel
    ((hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell)
    ((hiddenCols (edgeRateTranspose src dst f r) *
      (killed (rateGenerator src dst f r))⁻¹).submatrix cell id)
    (returnTime (killed (rateGenerator src dst f r)))
    _ _ _ ν (controlled_numerator_origin src dst f r cell)
    (controlled_potential_origin src dst f r cell) hj hh hcycles

omit [DecidableEq E] in
/-- A nonzero full-column minor excludes any actual positive finite physical
competitor once its common physical origin and nonzero signal chart apply.
This does not certify the concrete 32767 DRE13 seed minors. -/
theorem controlled_cycle_full_minor_zero {C : Type*}
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (cell : F → E) (ν : C → F → ℝ)
    (hg : ∀ i, CXS61.SharedRankOneCycles.signal
      (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell) i ≠ 0)
    (hcycles : ∀ c, (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell *ᵥ ν c = 0)
    (anchor : F) (rows : F → C × (Unit ⊕ F)) :
    ((CXS61.SharedRankOneCycles.cycleStack
      (CXS61.SharedRankOneCycles.normalizedEntries ((physicalB src dst f r).submatrix cell cell)
        (physicalCurrent src dst f r ∘ cell) (physicalPotential src dst f r ∘ cell)) ν).submatrix
        rows id).det = 0 := by
  have hh := (CXS61.SharedRankOneCycles.signal_factors_nonzero _ _ hg).2
  have hne : physicalPotential src dst f r ∘ cell ≠ 0 := by
    intro hz
    exact hh anchor (congrFun hz anchor)
  exact CXS61.SharedRankOneCycles.nonzero_kernel_minor_zero _ _ hne
    (controlled_cycle_kernel src dst f r cell ν hg hcycles) rows

end
end CXS6106n.ActualRankOneOrigin
