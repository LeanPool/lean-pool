/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ActualRankOneOrigin
public import LeanPool.WeightedClockIdentifiability.PartialStationarity
public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse

/-! Discharged rank-one physical origin on arbitrary finite networks whose
positive-rate paths reach the sensor. The rank-one column is identified with
the actual baseline stationary edge current, rather than an abstract factor. -/

@[expose] public section

namespace CXS6106n.ActualConnectedRankOne
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PhysicalRankOne
open CXS61.PartialStationarity ActualRankOneOrigin CellObservationUniqueness
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The difference of the stationary forward and reverse fluxes on an edge. -/
def stationaryEdgeCurrent (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (π : Fin (n + 1) → ℝ) : E → ℝ :=
  fun e => f e * π (src e) - r e * π (dst e)

omit [Fintype E] [DecidableEq E] in
lemma rate_mulVec (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (π : Fin (n + 1) → ℝ) :
    edgeRateTranspose src dst f r *ᵥ π = -stationaryEdgeCurrent src dst f r π := by
  ext e
  simp [edgeRateTranspose, stationaryEdgeCurrent, Matrix.mulVec, dotProduct,
    add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq E] in
/-- The Schur-derived factor is exactly the physical stationary current.
Both sensor and hidden occupation coordinates follow from the actual full
stationary equations and connected killed-system solve. -/
theorem physicalCurrent_eq_stationary (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hoff : ∀ i j, i ≠ j → rateGenerator src dst f r i j ≤ 0)
    (hp : ∀ i : Fin n, Relation.ReflTransGen
      (fun i j => rateGenerator src dst f r j i < 0) i.succ 0)
    (π : Fin (n + 1) → ℝ) (hπ : IsNormalizedStationary (rateGenerator src dst f r) π) :
    physicalCurrent src dst f r = stationaryEdgeCurrent src dst f r π := by
  have hcoords := stationary_coordinates (rateGenerator src dst f r)
    (rateGenerator_column_sum src dst f r) hoff hp π hπ
  have hV : edgeRateTranspose src dst f r *ᵥ π =
      (total (rateGenerator src dst f r))⁻¹ •
        (rootRate src dst f r +
          (hiddenCols (edgeRateTranspose src dst f r) *
            (killed (rateGenerator src dst f r))⁻¹) *ᵥ
            injections (rateGenerator src dst f r)) := by
    ext e
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, ← Matrix.mulVec_mulVec]
    change edgeRateTranspose src dst f r e 0 * π 0 +
      (∑ i : Fin n, edgeRateTranspose src dst f r e i.succ * π i.succ) =
      (total (rateGenerator src dst f r))⁻¹ *
        (rootRate src dst f r e +
          (∑ i : Fin n, edgeRateTranspose src dst f r e i.succ *
            hiddenSolve (rateGenerator src dst f r) i))
    simp_rw [hcoords.2.1, hcoords.1]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · dsimp [rootRate]; ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [rate_mulVec] at hV
  have hneg := congrArg Neg.neg hV
  simpa only [neg_neg, physicalCurrent, total, hiddenSolve, normalizer, injectionSolve,
    neg_smul] using hneg.symm

omit [DecidableEq E] in
/-- Invertibility and the nonzero normalizer now follow from the actual
connected generator signs; no unit, root-star or transfer premise remains. -/
theorem connected_rank_one (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hoff : ∀ i j, i ≠ j → rateGenerator src dst f r i j ≤ 0)
    (hp : ∀ i : Fin n, Relation.ReflTransGen
      (fun i j => rateGenerator src dst f r j i < 0) i.succ 0) :
    physicalA src dst f r = physicalB src dst f r +
      vecMulVec (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)))
        (physicalPotential src dst f r) := by
  classical
  have hcol := rateGenerator_column_sum src dst f r
  have hd := connected_determinants (rateGenerator src dst f r) hcol hoff hp
  have hS := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.2.1)
  have ht : normalizer (killed (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) ≠ 0 := ne_of_gt hd.2.2
  rw [← physicalCurrent_eq_stationary src dst f r hoff hp _
    (law_stationary_unique _ hcol hoff hp).1]
  exact physical_pair_origin src dst f r hS ht

omit [DecidableEq E] in
/-- Source-level common physical pair for arbitrary connected positive finite
bidirectional networks. The baseline stationary current is constructed by the
actual unique normalized law; no global root star is required. -/
theorem positive_connected_pair_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) :
    physicalA src dst f r = physicalB src dst f r +
      vecMulVec (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)))
        (physicalPotential src dst f r) := by
  classical
  exact connected_rank_one src dst f r
    (rateGenerator_offdiag_nonpos src dst f r (fun e => le_of_lt (hf e))
      (fun e => le_of_lt (hr e)))
    (ConnectedEdgeResponse.positive_paths src dst f r hf hr hc)

variable {F : Type*} [Fintype F] [DecidableEq F]

omit [DecidableEq E] [Fintype F] [DecidableEq F] in
theorem positive_connected_controlled_origin (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (cell : F → E) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst) :
    (physicalA src dst f r).submatrix cell cell =
      (physicalB src dst f r).submatrix cell cell +
      vecMulVec
        (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)) ∘ cell)
        (physicalPotential src dst f r ∘ cell) := by
  rw [positive_connected_pair_origin src dst f r hf hr hc]
  rfl

omit [DecidableEq E] [DecidableEq F] in
/-- Actual controlled-edge physical competitors satisfy the normalized known
cycle system in every finite exterior dimension. The nonzero signal chart
and known incidence cycles remain explicit scientific hypotheses. -/
theorem positive_connected_cycle_kernel {C : Type*}
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (cell : F → E) (ν : C → F → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hg : ∀ i, CXS61.SharedRankOneCycles.signal
      (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)) ∘ cell)
      (physicalPotential src dst f r ∘ cell) i ≠ 0)
    (hcycles : ∀ c, (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id cell *ᵥ ν c = 0) :
    CXS61.SharedRankOneCycles.cycleStack
      (CXS61.SharedRankOneCycles.normalizedEntries ((physicalB src dst f r).submatrix cell cell)
        (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)) ∘ cell)
        (physicalPotential src dst f r ∘ cell)) ν *ᵥ
      (physicalPotential src dst f r ∘ cell) = 0 := by
  classical
  have hj := physicalCurrent_eq_stationary src dst f r
    (rateGenerator_offdiag_nonpos src dst f r (fun e => le_of_lt (hf e))
      (fun e => le_of_lt (hr e)))
    (ConnectedEdgeResponse.positive_paths src dst f r hf hr hc)
    _ (ConnectedEdgeResponse.physical_prerequisites src dst f r hf hr hc).2.2.1
  rw [← hj] at hg ⊢
  exact controlled_cycle_kernel src dst f r cell ν hg hcycles

/-- DRE13's canonical pair describes the complete actual physical reading
response on its nonzero signal chart, with positive-barrier denominators
discharged by connectivity. This is not a concrete generic 43-reading or
finite orientation certificate. -/
theorem positive_connected_canonical_reading (src dst : E → Fin (n + 1)) (f r c : E → ℝ)
    (θ : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < 1 + c e)
    (hθ : 0 < θ) (hc : ConnectedEdgeResponse.ConnectedToSensor src dst)
    (hg : ∀ e, CXS61.SharedRankOneCycles.signal
      (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)))
      (physicalPotential src dst f r) e ≠ 0) :
    ConnectedEdgeResponse.reading src dst f r θ c /
      ConnectedEdgeResponse.reading src dst f r θ 0 =
    (1 + diagonal c * CXS61.SharedRankOneCycles.canonicalB
      (physicalB src dst f r)
      (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)))
      (physicalPotential src dst f r)).det /
    (1 + diagonal c * CXS61.SharedRankOneCycles.canonicalA
      (physicalB src dst f r)
      (stationaryEdgeCurrent src dst f r (law (rateGenerator src dst f r)))
      (physicalPotential src dst f r)).det := by
  rw [ConnectedEdgeResponse.reading_response src dst f r c θ hf hr hb hθ hc]
  exact CXS61.SharedRankOneCycles.canonical_response _ _ _ _ c
    (positive_connected_pair_origin src dst f r hf hr hc) hg

end
end CXS6106n.ActualConnectedRankOne
