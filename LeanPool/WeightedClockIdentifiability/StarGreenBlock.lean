/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PositiveResponse
public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness
public import LeanPool.WeightedClockIdentifiability.PhysicalAffinity
public import LeanPool.WeightedClockIdentifiability.TargetLocality

/-! The actual global numerator's root-star block is the physical hidden Green
matrix. Source edge orientation and root-edge uniqueness are explicit. -/

@[expose] public section

namespace CXS6106n.StarGreenBlock
open Matrix CXS61.PhysicalResponse CXS61.PositiveResponse
open CellObservationUniqueness
open scoped BigOperators
noncomputable section

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The actual oriented root-star edges, exhausting all edges incident to root.
Hidden parallel edges are allowed. Root parallel edges and root loops are not. -/
structure RootStar (src dst : E → Fin (n + 1)) where
  /-- The root edge indexed by its hidden endpoint. -/
  edge : Fin n → E
  src_root : ∀ i, src (edge i) = 0
  dst_hidden : ∀ i, dst (edge i) = i.succ
  exhaustive : ∀ e, src e = 0 ∨ dst e = 0 → ∃ i, edge i = e
  loopless : ∀ e, src e ≠ dst e

omit [Fintype E] [DecidableEq E] in
/-- The prescribed endpoint data already force injectivity. -/
theorem RootStar.injective {src dst : E → Fin (n + 1)} (star : RootStar src dst) :
    Function.Injective star.edge := by
  intro i j h
  have hh := congrArg dst h
  rw [star.dst_hidden, star.dst_hidden] at hh
  exact Fin.succ_inj.mp hh

omit [Fintype E] [DecidableEq E] in
/-- No edge other than the specified root-star edge contributes to this return
coordinate, even when arbitrary hidden parallel edges exist. -/
theorem root_return_contribution (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (i : Fin n) (e : E) (hne : e ≠ star.edge i) :
    edgeContribution src dst f r 0 i.succ e = 0 := by
  by_cases hs : src e = 0
  · obtain ⟨j, hj⟩ := star.exhaustive e (Or.inl hs)
    have hd : dst e = j.succ := by rw [← hj]; exact star.dst_hidden j
    have hij : i ≠ j := by intro h; subst j; exact hne hj.symm
    simp [edgeContribution, edgeIncidence, edgeRateTranspose, hs, hd, hij]
  · by_cases hd : dst e = 0
    · obtain ⟨j, hj⟩ := star.exhaustive e (Or.inr hd)
      have hsj : src e = 0 := by rw [← hj]; exact star.src_root j
      exact (hs hsj).elim
    · simp [edgeContribution, edgeIncidence, hs, hd, eq_comm]

omit [DecidableEq E] in
/-- Extracted return rates are the actual reverse root-star rates. -/
theorem actual_returns (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    returns (rateGenerator src dst f r) = fun i => r (star.edge i) := by
  funext i
  unfold returns
  rw [rateGenerator_entry]
  rw [Finset.sum_eq_single (star.edge i)]
  · rw [edgeContribution_reverse src dst f r 0 i.succ (Fin.succ_ne_zero i).symm
      (star.edge i) (star.src_root i) (star.dst_hidden i)]
    simp
  · intro e he hne
    exact root_return_contribution src dst f r star i e hne
  · simp

omit [Fintype E] [DecidableEq E] in
/-- The hidden incidence columns of the root star are the identity matrix. -/
theorem hidden_star_incidence (src dst : E → Fin (n + 1)) (star : RootStar src dst) :
    (hiddenRows (edgeIncidence src dst (K := ℝ))).submatrix id star.edge = 1 := by
  ext i j
  simp [hiddenRows, edgeIncidence, star.src_root, star.dst_hidden,
    Matrix.submatrix, Matrix.one_apply, Fin.succ_inj]

omit [Fintype E] [DecidableEq E] in
/-- The hidden root-star rate rows are exactly the return diagonal. -/
theorem hidden_star_rates (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (hiddenCols (edgeRateTranspose src dst f r)).submatrix star.edge id =
      diagonal (fun i => r (star.edge i)) := by
  ext i j
  simp [hiddenCols, edgeRateTranspose, star.src_root, star.dst_hidden,
    Matrix.submatrix, Matrix.diagonal, eq_comm]

omit [DecidableEq E] in
/-- The actual global numerator root-star block is the hidden killed inverse
scaled by the actual reverse root-star rates. No isolated cell inverse appears. -/
theorem actual_star_numerator (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (physicalB src dst f r).submatrix star.edge star.edge =
      diagonal (fun i => r (star.edge i)) * (killed (rateGenerator src dst f r))⁻¹ := by
  unfold physicalB
  rw [Matrix.submatrix_mul _ _ star.edge (id : Fin n → Fin n) star.edge Function.bijective_id,
    Matrix.submatrix_mul _ _ star.edge (id : Fin n → Fin n) id Function.bijective_id,
    hidden_star_incidence, hidden_star_rates, Matrix.submatrix_id_id, Matrix.mul_one]
  rfl

omit [DecidableEq E] in
/-- MAIN ACTUAL GLOBAL GREEN BRIDGE. Column conservation identifies the actual
killed block with its physical rate coordinates, and root-edge exhaustiveness
identifies the extracted returns with the star reverse rates. -/
theorem actual_star_green (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) :
    (physicalB src dst f r).submatrix star.edge star.edge =
      PhysicalAffinity.green (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)) := by
  rw [actual_star_numerator, PhysicalAffinity.green,
    killed_coordinates _ (rateGenerator_column_sum src dst f r), actual_returns]


omit [Fintype E] [DecidableEq E] in
/-- Actual hidden rates sum all oriented edge contributions, including parallel
hidden edges. There is no unique-edge assumption away from the root. -/
theorem hidden_edge_contribution (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (i j : Fin n) (hij : i ≠ j) (e : E) :
    -edgeContribution src dst f r j.succ i.succ e =
      (if src e = i.succ ∧ dst e = j.succ then f e else 0) +
      (if src e = j.succ ∧ dst e = i.succ then r e else 0) := by
  have hs : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
  unfold edgeContribution edgeIncidence edgeRateTranspose
  simp only [show (j.succ = dst e) ↔ dst e = j.succ from eq_comm,
    show (j.succ = src e) ↔ src e = j.succ from eq_comm,
    show (i.succ = src e) ↔ src e = i.succ from eq_comm,
    show (i.succ = dst e) ↔ dst e = i.succ from eq_comm]
  by_cases hsi : src e = i.succ <;> by_cases hsj : src e = j.succ <;>
    by_cases hdi : dst e = i.succ <;> by_cases hdj : dst e = j.succ <;>
    simp_all

omit [DecidableEq E] in
/-- Explicit off-diagonal hidden rate coordinates of the actual global generator. -/
theorem actual_hidden_rates (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (i j : Fin n) (hij : i ≠ j) :
    hiddenRates (rateGenerator src dst f r) i j =
      ∑ e, ((if src e = i.succ ∧ dst e = j.succ then f e else 0) +
        (if src e = j.succ ∧ dst e = i.succ then r e else 0)) := by
  simp only [hiddenRates, Matrix.of_apply, rateGenerator_entry, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  exact hidden_edge_contribution src dst f r i j hij e

omit [DecidableEq E] in
/-- Universal root-star support and positive directional rates derive the
physical generator signs, determinant nonvanishing, and full Green bridge. -/
theorem positive_actual_star_green (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (star : RootStar src dst) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) :
    (∀ i, 0 < returns (rateGenerator src dst f r) i) ∧
    (∀ i j, i ≠ j → 0 ≤ hiddenRates (rateGenerator src dst f r) i j) ∧
    (killed (rateGenerator src dst f r)).det ≠ 0 ∧
    (physicalB src dst f r).submatrix star.edge star.edge =
      PhysicalAffinity.green (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)) := by
  classical
  have hL := rateGenerator_positive_sensor src dst f r hf hr (fun i =>
    ⟨star.edge i, Or.inl ⟨star.src_root i, star.dst_hidden i⟩⟩)
  have hsign := extracted_rate_signs _ hL
  exact ⟨hsign.1, hsign.2.2, (positive_generator_determinants _ hL).2,
    actual_star_green src dst f r star⟩

omit [DecidableEq E] in
/-- Entrywise covering by actual numerator cells gives local Green agreement.
No cell inverse or disconnected/projected model is introduced. -/
theorem actual_cells_imply_green_agree {C m : Type*}
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (star : RootStar src dst)
    (cells : C → m → E) (D : Finset (Fin n))
    (hcover : ∀ i ∈ D, ∀ j ∈ D, ∃ c x y, cells c x = star.edge i ∧ cells c y = star.edge j)
    (hcell : ∀ c, (physicalB src dst f r).submatrix (cells c) (cells c) =
      (physicalB src dst f' r').submatrix (cells c) (cells c)) :
    TargetLocality.AgreeOn
      (PhysicalAffinity.green (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)))
      (PhysicalAffinity.green (returns (rateGenerator src dst f' r'))
        (hiddenRates (rateGenerator src dst f' r'))) D := by
  intro i hi j hj
  obtain ⟨c, x, y, hx, hy⟩ := hcover i hi j hj
  have hxy := congrArg (fun M => M x y) (hcell c)
  have hs := actual_star_green src dst f r star
  have hs' := actual_star_green src dst f' r' star
  have hentry := congrArg (fun M => M i j) hs
  have hentry' := congrArg (fun M => M i j) hs'
  have hstar : physicalB src dst f r (star.edge i) (star.edge j) =
      physicalB src dst f' r' (star.edge i) (star.edge j) := by
    simpa only [Matrix.submatrix_apply, hx, hy] using hxy
  exact hentry.symm.trans (hstar.trans hentry')


omit [DecidableEq E] in
/-- A single actual numerator cell covering the selected root-star indices
already determines the corresponding physical Green principal block. -/
theorem actual_cell_implies_green_agree {m : Type*}
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (star : RootStar src dst)
    (cell : m → E) (D : Finset (Fin n))
    (hcover : ∀ i ∈ D, ∃ x, cell x = star.edge i)
    (hcell : (physicalB src dst f r).submatrix cell cell =
      (physicalB src dst f' r').submatrix cell cell) :
    TargetLocality.AgreeOn
      (PhysicalAffinity.green (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)))
      (PhysicalAffinity.green (returns (rateGenerator src dst f' r'))
        (hiddenRates (rateGenerator src dst f' r'))) D := by
  apply actual_cells_imply_green_agree src dst f r f' r' star (fun _ : Unit => cell) D
  · intro i hi j hj
    obtain ⟨x, hx⟩ := hcover i hi
    obtain ⟨y, hy⟩ := hcover j hj
    exact ⟨(), x, y, hx, hy⟩
  · intro c
    exact hcell


omit [DecidableEq E] in
/-- Known hidden-edge support gives the forbidden extracted-rate zeros needed
by sparse inverse completion. Both directions of each hidden edge are retained. -/
theorem actual_hidden_rates_supported (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (R : Fin n → Fin n → Prop) (hdiag : ∀ i, R i i)
    (hedge : ∀ e i j, src e = i.succ → dst e = j.succ → R i j ∧ R j i) :
    ∀ i j, ¬R i j → hiddenRates (rateGenerator src dst f r) j i = 0 := by
  intro i j hij
  have hne : j ≠ i := by intro h; subst j; exact hij (hdiag i)
  rw [actual_hidden_rates src dst f r j i hne]
  apply Finset.sum_eq_zero
  intro e he
  have hji : ¬(src e = j.succ ∧ dst e = i.succ) := by
    rintro ⟨hs, hd⟩
    exact hij (hedge e j i hs hd).2
  have hij' : ¬(src e = i.succ ∧ dst e = j.succ) := by
    rintro ⟨hs, hd⟩
    exact hij (hedge e i j hs hd).1
  simp only [ite_eq_right hji, ite_eq_right hij', zero_add]


end
end CXS6106n.StarGreenBlock
