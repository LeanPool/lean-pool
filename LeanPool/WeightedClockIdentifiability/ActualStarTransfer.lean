/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.StarGreenBlock
public import LeanPool.WeightedClockIdentifiability.PhysicalClocks

/-! Transport of the actual global root-star A block to physical coordinates.
This supplies actual data to the normalized physical clock theorem. -/

@[expose] public section

namespace CXS6106n.ActualStarTransfer
open Matrix StarGreenBlock CellObservationUniqueness
open CXS61 PhysicalResponse PositiveResponse PhysicalRankOne
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem root_injection_contribution (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (i : Fin n) (e : E) (hne : e ≠ star.edge i) :
    edgeContribution src dst f r i.succ 0 e = 0 := by
  by_cases hs : src e = 0
  · obtain ⟨j,hj⟩ := star.exhaustive e (Or.inl hs)
    have hd : dst e = j.succ := by rw [←hj]; exact star.dst_hidden j
    have hij : i ≠ j := by intro h; subst j; exact hne hj.symm
    simp [edgeContribution,edgeIncidence,edgeRateTranspose,hs,hd,hij]
  · by_cases hd : dst e = 0
    · obtain ⟨j,hj⟩ := star.exhaustive e (Or.inr hd)
      have he : src e = 0 := by rw [←hj]; exact star.src_root j
      exact (hs he).elim
    · simp [edgeContribution,edgeRateTranspose,hs,hd,eq_comm]

omit [DecidableEq E] in
theorem actual_injections (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    injections (rateGenerator src dst f r) = fun i => f (star.edge i) := by
  funext i
  unfold injections
  rw [rateGenerator_entry,Finset.sum_eq_single (star.edge i)]
  · rw [edgeContribution_forward src dst f r i.succ 0 (Fin.succ_ne_zero i)
      (star.edge i) (star.src_root i) (star.dst_hidden i)]
    simp
  · intro e he hne
    exact root_injection_contribution src dst f r star i e hne
  · simp

omit [Fintype E] [DecidableEq E] in
theorem star_rate_coordinates (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (edgeRateTranspose src dst f r).submatrix star.edge rootEquiv =
      fromCols (column (fun i => -f (star.edge i)))
        (diagonal (fun i => r (star.edge i))) := by
  ext i j
  cases j with
  | inl j => cases j; simp [edgeRateTranspose,Matrix.submatrix,rootEquiv,fromCols,
      column,star.src_root,star.dst_hidden,eq_comm]
  | inr j => simp [edgeRateTranspose,Matrix.submatrix,rootEquiv,fromCols,
      star.src_root,star.dst_hidden,Matrix.diagonal,eq_comm]

omit [Fintype E] [DecidableEq E] in
theorem star_incidence_coordinates (src dst : E → Fin (n + 1)) (star : RootStar src dst) :
    (zeroRootRow (edgeIncidence src dst (K := ℝ))).submatrix rootEquiv star.edge =
      fromRows (0 : Matrix Unit (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  cases i with
  | inl i =>
    cases i
    simp [zeroRootRow, Matrix.submatrix, rootEquiv, Matrix.fromRows, Matrix.of_apply, Sum.elim]
  | inr i =>
    simp [zeroRootRow, edgeIncidence, Matrix.submatrix, rootEquiv, Matrix.fromRows,
      Matrix.of_apply, Sum.elim, star.src_root, star.dst_hidden, Matrix.one_apply, eq_comm]

omit [DecidableEq E] in
theorem actual_star_denominator (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (physicalA src dst f r).submatrix star.edge star.edge =
      PhysicalClocks.starA (returns (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)) := by
  have hN := normalized_coordinates (rateGenerator src dst f r)
    (rateGenerator_column_sum src dst f r)
  have hn : PhysicalStationarity.normalizationMatrix
      (returns (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r))
      (injections (rateGenerator src dst f r)) =
      PhysicalRankOne.normalizationMatrix (PrincipalInverse.killedMatrix
        (returns (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r)))
        (injections (rateGenerator src dst f r)) := by
    ext i j
    cases i <;> cases j <;> rfl
  unfold physicalA
  rw [Matrix.submatrix_mul _ _ star.edge rootEquiv star.edge rootEquiv.bijective,
    Matrix.submatrix_mul _ _ star.edge rootEquiv rootEquiv rootEquiv.bijective,
    star_rate_coordinates,star_incidence_coordinates,← Matrix.inv_submatrix_equiv]
  have hNi := congrArg (fun M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ => M⁻¹)
    (hN.trans hn)
  rw [PhysicalClocks.starA,actual_returns,actual_injections]
  congr 2
  rw [actual_returns,actual_injections] at hNi
  simpa only [rateGenerator] using hNi

omit [DecidableEq E] in
theorem actual_star_delta (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (physicalA src dst f r - physicalB src dst f r).submatrix star.edge star.edge =
      PhysicalClocks.delta (returns (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r)) := by
  change (physicalA src dst f r).submatrix star.edge star.edge -
    (physicalB src dst f r).submatrix star.edge star.edge = _
  rw [actual_star_denominator,actual_star_green]
  rfl

end
end CXS6106n.ActualStarTransfer
