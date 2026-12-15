/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CellFactorization
public import LeanPool.WeightedClockIdentifiability.LocalMatrixObservations

/-! Local observation-to-matrix uniqueness on the source's explicit exhausting
K4 charts, against arbitrary real global competitors. The physical incidence
factorization is derived. Rational observation denominators are explicit in
this module; the positive physical response theorem supplies their source
application. Generic nonemptiness is not asserted. -/

@[expose] public section

namespace CXS6106n.CellObservationUniqueness
open Matrix K4BranchCompleteness CellFactorization LocalMatrixObservations
open MatrixObservations ObservationSeparation SparseDeterminants CXS61.PhysicalResponse
noncomputable section

/-- The diagonal, product, and determinant data retained by the response. -/
def invariants (X : EdgeMatrix) : Invariants where
  diagonal e := X e e
  product e f := X e f * X f e

/-- Roots and a certified surviving branch for reconstructing the K4 edge matrix. -/
structure Chart (X : EdgeMatrix) where
  /-- The possible roots of the entry polynomial derived from the invariant data. -/
  roots : Chord → Bool → ℝ
  /-- The entries retained from the observation data for reconstruction. -/
  retained : Branch
  nonzero : NonzeroProducts (invariants X)
  rootCertificate : RootCertificate (invariants X) roots
  rejection : RejectionCertificate (invariants X) roots retained

theorem chart_unique (X X' : EdgeMatrix) (chart : Chart X)
    (hfactor : ∃ C : Rows, X = C * U4) (hfactor' : ∃ C : Rows, X' = C * U4)
    (hd : ∀ e, X' e e = X e e)
    (hp : ∀ e f, e ≠ f → X' e f * X' f e = X e f * X f e) : X' = X := by
  apply certificate_unique_matrices (invariants X) X X'
    ⟨fun _ => rfl, fun _ _ _ => rfl⟩ ⟨hd,hp⟩ hfactor hfactor'
    chart.nonzero chart.roots chart.rootCertificate chart.retained chart.rejection

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem selected_cell_unique (cell : Fin 6 → E) (hc : Function.Injective cell)
    (A B A' B' : Matrix E E ℝ)
    (hd : SelectedDenominators (fun i j : Fin 6 => i ≠ j) A cell)
    (hd' : SelectedDenominators (fun i j : Fin 6 => i ≠ j) A' cell)
    (hs1 : ∀ i, response A' B' (singletonIncrement (cell i) 1)
      = response A B (singletonIncrement (cell i) 1))
    (hs2 : ∀ i, response A' B' (singletonIncrement (cell i) 2)
      = response A B (singletonIncrement (cell i) 2))
    (hp1 : ∀ i j, i ≠ j → response A' B' (pairIncrement (cell i) (cell j) 1)
      = response A B (pairIncrement (cell i) (cell j) 1))
    (hp2 : ∀ i j, i ≠ j → response A' B' (pairIncrement (cell i) (cell j) 2)
      = response A B (pairIncrement (cell i) (cell j) 2))
    (hflat : NonflatTable (fun i j
      : Fin 6 => i ≠ j) (table (A.submatrix cell cell) (B.submatrix cell cell)))
    (chartA : Chart (A.submatrix cell cell)) (chartB : Chart (B.submatrix cell cell))
    (hfA : ∃ C : Rows, A.submatrix cell cell = C * U4)
    (hfB : ∃ C : Rows, B.submatrix cell cell = C * U4)
    (hfA' : ∃ C : Rows, A'.submatrix cell cell = C * U4)
    (hfB' : ∃ C : Rows, B'.submatrix cell cell = C * U4) :
    A'.submatrix cell cell = A.submatrix cell cell ∧
    B'.submatrix cell cell = B.submatrix cell cell := by
  obtain ⟨hdi,hpr⟩ := selected_observations_determine_invariants
    (fun i j : Fin 6 => i ≠ j) (fun _ _ h => h) cell hc A B A' B'
    hd hd' hs1 hs2 hp1 hp2 hflat
  constructor
  · exact chart_unique _ _ chartA hfA hfA' (fun e => (hdi e).1)
      (fun e f hef => (hpr e f hef).2.2.1)
  · exact chart_unique _ _ chartB hfB hfB' (fun e => (hdi e).2)
      (fun e f hef => (hpr e f hef).2.2.2)

/-- The response matrix `A` formed from the physical rate parameters. -/
def physicalA {n : ℕ} (src dst : E → Fin (n + 1)) (f r : E → ℝ) : Matrix E E ℝ :=
  let U := edgeIncidence src dst (K := ℝ)
  let Vt := edgeRateTranspose src dst f r
  Vt * (normalized (U * Vt))⁻¹ * zeroRootRow U

/-- The response matrix `B` formed from the physical rate parameters. -/
def physicalB {n : ℕ} (src dst : E → Fin (n + 1)) (f r : E → ℝ) : Matrix E E ℝ :=
  let U := edgeIncidence src dst (K := ℝ)
  let Vt := edgeRateTranspose src dst f r
  hiddenCols Vt * (killed (U * Vt))⁻¹ * hiddenRows U

/-- Actual global models: local determinants at increments 1 and 2 identify
the two local transfer matrices on a reference chart. The competitor has no
independent nonflat, branch, root or nonzero-product assumption. -/
theorem physical_cell_determinant_observations_unique {n : ℕ}
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ)
    (cell : Fin 6 → E) (hc : Function.Injective cell) (v : Fin 4 → Fin (n + 1))
    (hsrc : ∀ e, src (cell e) = v (cellTail e))
    (hdst : ∀ e, dst (cell e) = v (cellHead e))
    (hd : SelectedDenominators (fun i j : Fin 6 => i ≠ j) (physicalA src dst f r) cell)
    (hd' : SelectedDenominators (fun i j : Fin 6 => i ≠ j) (physicalA src dst f' r') cell)
    (hs1 : ∀ i, response (physicalA src dst f' r') (physicalB src dst f' r')
      (singletonIncrement (cell i) 1)
        = response (physicalA src dst f r) (physicalB src dst f r) (singletonIncrement (cell i) 1))
    (hs2 : ∀ i, response (physicalA src dst f' r') (physicalB src dst f' r')
      (singletonIncrement (cell i) 2)
        = response (physicalA src dst f r) (physicalB src dst f r) (singletonIncrement (cell i) 2))
    (hp1 : ∀ i j, i ≠ j → response (physicalA src dst f' r') (physicalB src dst f' r')
      (pairIncrement (cell i) (cell j) 1)
        = response (physicalA src dst f r) (physicalB src dst f r) (pairIncrement (cell i)
          (cell j) 1))
    (hp2 : ∀ i j, i ≠ j → response (physicalA src dst f' r') (physicalB src dst f' r')
      (pairIncrement (cell i) (cell j) 2)
        = response (physicalA src dst f r) (physicalB src dst f r) (pairIncrement (cell i)
          (cell j) 2))
    (hflat : NonflatTable (fun i j
      : Fin 6 => i ≠ j) (table ((physicalA src dst f r).submatrix cell cell) ((physicalB src
        dst f r).submatrix cell cell)))
    (chartA : Chart ((physicalA src dst f r).submatrix cell cell))
    (chartB : Chart ((physicalB src dst f r).submatrix cell cell)) :
    (physicalA src dst f' r').submatrix cell cell = (physicalA src dst f r).submatrix cell cell ∧
    (physicalB src dst f' r').submatrix cell cell
      = (physicalB src dst f r).submatrix cell cell := by
  obtain ⟨hfA,hfB⟩ := physical_cell_factors src dst f r cell v hsrc hdst
  obtain ⟨hfA',hfB'⟩ := physical_cell_factors src dst f' r' cell v hsrc hdst
  exact selected_cell_unique cell hc _ _ _ _ hd hd' hs1 hs2 hp1 hp2 hflat
    chartA chartB hfA hfB hfA' hfB'

end
end CXS6106n.CellObservationUniqueness
