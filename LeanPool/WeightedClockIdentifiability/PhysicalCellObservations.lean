/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CellObservationUniqueness
public import LeanPool.WeightedClockIdentifiability.PositiveResponse

/-!
# Actual positive sensor observations identify a selected K4 cell

The network and its competitors have arbitrary real positive directional
rates. Only the baseline and the selected cell's singleton/pair controls are
observed. The physical denominator and incidence premises of the algebraic
cell theorem are derived from these actual global models.
-/

@[expose] public section

namespace CXS6106n.PhysicalCellObservations

open Matrix CellObservationUniqueness CellFactorization LocalMatrixObservations
open MatrixObservations ObservationSeparation SparseDeterminants

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- Symmetric edge barrier multipliers, with baseline multiplier one. -/
def barrier (c : E → ℝ) : E → ℝ := fun e => 1 + c e

/-- Raw diluted sensor reading of the actual unique positive stationary law. -/
def reading (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ) (c : E → ℝ) : ℝ :=
  θ * CXS61.PositiveResponse.positiveLaw
    (CXS61.PhysicalResponse.rateGenerator src dst
      (fun e => barrier c e * f e) (fun e => barrier c e * r e)) 0

omit [DecidableEq E] in
theorem baseline_reading (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ) :
    reading src dst f r θ 0 =
      θ * CXS61.PositiveResponse.positiveLaw
        (CXS61.PhysicalResponse.rateGenerator src dst f r) 0 := by
  simp [reading, barrier]

theorem positive_barrier_denominator
    (src dst : E → Fin (n + 1)) (f r b : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hb : ∀ e, 0 < b e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    (1 + diagonal (fun e => b e - 1) * physicalA src dst f r).det ≠ 0 := by
  have hbase := CXS61.PositiveResponse.rateGenerator_positive_sensor src dst f r
    hf hr hsupport
  have hcontrolled := CXS61.PositiveResponse.rateGenerator_positive_sensor src dst
    (fun e => b e * f e) (fun e => b e * r e)
    (fun e => mul_pos (hb e) (hf e)) (fun e => mul_pos (hb e) (hr e)) hsupport
  have hbaseDet := (CXS61.PositiveResponse.positive_generator_determinants _ hbase).1
  have hcontrolledDet := (CXS61.PositiveResponse.positive_generator_determinants _ hcontrolled).1
  have hupdate :
      (CXS61.PhysicalResponse.normalized (CXS61.PhysicalResponse.rateGenerator src dst
        (fun e => b e * f e) (fun e => b e * r e))).det =
      (CXS61.PhysicalResponse.normalized
        (CXS61.PhysicalResponse.rateGenerator src dst f r)).det *
        (1 + diagonal (fun e => b e - 1) * physicalA src dst f r).det := by
    rw [← CXS61.PhysicalResponse.symmetric_rate_barrier,
      CXS61.PhysicalResponse.generatorAt_update, CXS61.PhysicalResponse.normalized_update]
    exact CXS61.PhysicalResponse.det_barrier_update _ _ _ _ hbaseDet
  intro hz
  apply hcontrolledDet
  rw [hupdate, hz, mul_zero]

omit [Fintype E] in
theorem singleton_barrier_positive (e : E) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, 0 < barrier (singletonIncrement e d) i := by
  intro i
  unfold barrier singletonIncrement
  split_ifs <;> linarith

omit [Fintype E] in
theorem pair_barrier_positive (e f : E) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, 0 < barrier (pairIncrement e f d) i := by
  intro i
  unfold barrier pairIncrement
  split_ifs <;> linarith

/-- Selected denominators follow from positive global normalization
determinants; the selected cell need not be an isolated system. -/
theorem positive_selected_denominators {I : Type*}
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (cell : I → E)
    (allowed : I → I → Prop) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    SelectedDenominators allowed (physicalA src dst f r) cell := by
  constructor
  · intro i d hd
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    have h := positive_barrier_denominator src dst f r
      (barrier (singletonIncrement (cell i) d)) hf hr
      (singleton_barrier_positive (cell i) d hd') hsupport
    simpa only [barrier, add_sub_cancel_left] using h
  · intro i j _hij d hd
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    have h := positive_barrier_denominator src dst f r
      (barrier (pairIncrement (cell i) (cell j) d)) hf hr
      (pair_barrier_positive (cell i) (cell j) d hd') hsupport
    simpa only [barrier, add_sub_cancel_left] using h

/-- Normalizing actual raw sensor readings produces the determinant response. -/
theorem reading_response (src dst : E → Fin (n + 1)) (f r c : E → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hc : ∀ e, 0 < barrier c e) (hθ : 0 < θ)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    reading src dst f r θ c / reading src dst f r θ 0 =
      response (physicalA src dst f r) (physicalB src dst f r) c := by
  have h := CXS61.PositiveResponse.positive_edge_response src dst f r
    (barrier c) θ hf hr hc hθ hsupport
  rw [baseline_reading]
  simp only [barrier, add_sub_cancel_left] at h
  convert h using 1 <;> rfl

omit [DecidableEq E] in
theorem baseline_reading_positive (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hθ : 0 < θ)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0)) :
    0 < reading src dst f r θ 0 := by
  classical
  rw [baseline_reading]
  apply mul_pos hθ
  exact (CXS61.PositiveResponse.positiveLaw_stationary_unique _
    (CXS61.PositiveResponse.rateGenerator_positive_sensor src dst f r hf hr hsupport)).2.1 0

/-- The dilutions may differ between models. Baseline and controlled raw
agreement implies agreement of the actual determinant responses. -/
theorem raw_agreement_response (src dst : E → Fin (n + 1))
    (f r f' r' c : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hc : ∀ e, 0 < barrier c e) (hθ : 0 < θ) (hθ' : 0 < θ')
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (hbase : reading src dst f' r' θ' 0 = reading src dst f r θ 0)
    (hcontrol : reading src dst f' r' θ' c = reading src dst f r θ c) :
    response (physicalA src dst f' r') (physicalB src dst f' r') c =
      response (physicalA src dst f r) (physicalB src dst f r) c := by
  rw [← reading_response src dst f' r' c θ' hf' hr' hc hθ' hsupport,
    ← reading_response src dst f r c θ hf hr hc hθ hsupport, hcontrol, hbase]

/-- The selected two-amplitude observations before baseline division. -/
def rawTable (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ)
    (cell : Fin 6 → E) : ObservationTable (Fin 6) where
  singleton1 i := reading src dst f r θ (singletonIncrement (cell i) 1)
  singleton2 i := reading src dst f r θ (singletonIncrement (cell i) 2)
  pair1 i j := reading src dst f r θ (pairIncrement (cell i) (cell j) 1)
  pair2 i j := reading src dst f r θ (pairIncrement (cell i) (cell j) 2)

/-- True local raw-reading nonflatness gives exactly the nonflatness needed
by the scalar coefficient extraction. The positive baseline is derived. -/
theorem raw_nonflat_table (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hθ : 0 < θ)
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (hc : Function.Injective cell)
    (hraw : NonflatTable (fun i j : Fin 6 => i ≠ j) (rawTable src dst f r θ cell)) :
    NonflatTable (fun i j : Fin 6 => i ≠ j)
      (table ((physicalA src dst f r).submatrix cell cell)
        ((physicalB src dst f r).submatrix cell cell)) := by
  have hb := ne_of_gt (baseline_reading_positive src dst f r θ hf hr hθ hsupport)
  constructor
  · intro i heq
    apply hraw.singleton i
    change reading src dst f r θ (singletonIncrement (cell i) 1) =
      reading src dst f r θ (singletonIncrement (cell i) 2)
    apply (div_left_inj₀ hb).mp
    rw [reading_response src dst f r _ θ hf hr
        (singleton_barrier_positive (cell i) 1 (by norm_num)) hθ hsupport,
      reading_response src dst f r _ θ hf hr
        (singleton_barrier_positive (cell i) 2 (by norm_num)) hθ hsupport]
    simpa only [table, selected_singleton] using heq
  · intro i j hij heq
    apply hraw.pair i j hij
    change reading src dst f r θ (pairIncrement (cell i) (cell j) 1) =
      reading src dst f r θ (pairIncrement (cell i) (cell j) 2)
    apply (div_left_inj₀ hb).mp
    rw [reading_response src dst f r _ θ hf hr
        (pair_barrier_positive (cell i) (cell j) 1 (by norm_num)) hθ hsupport,
      reading_response src dst f r _ θ hf hr
        (pair_barrier_positive (cell i) (cell j) 2 (by norm_num)) hθ hsupport]
    simpa only [table, selected_pair _ _ cell hc i j hij] using heq

/-- Actual positive-law observations on a selected oriented K4 identify its
two local transfer matrices on an explicit reference chart. No competitor
chart, remote measurements, or remote nonflatness is assumed. -/
theorem positive_cell_observations_unique
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (hc : Function.Injective cell) (v : Fin 4 → Fin (n+1))
    (hsrc : ∀ e, src (cell e) = v (cellTail e))
    (hdst : ∀ e, dst (cell e) = v (cellHead e))
    (hbase : reading src dst f' r' θ' 0 = reading src dst f r θ 0)
    (hs : ∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (singletonIncrement (cell i) d) =
        reading src dst f r θ (singletonIncrement (cell i) d))
    (hp : ∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (pairIncrement (cell i) (cell j) d) =
        reading src dst f r θ (pairIncrement (cell i) (cell j) d))
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j)
      (table ((physicalA src dst f r).submatrix cell cell)
        ((physicalB src dst f r).submatrix cell cell)))
    (chartA : Chart ((physicalA src dst f r).submatrix cell cell))
    (chartB : Chart ((physicalB src dst f r).submatrix cell cell)) :
    (physicalA src dst f' r').submatrix cell cell = (physicalA src dst f r).submatrix cell cell ∧
    (physicalB src dst f' r').submatrix cell cell
      = (physicalB src dst f r).submatrix cell cell := by
  apply physical_cell_determinant_observations_unique src dst f r f' r' cell hc v hsrc hdst
    (positive_selected_denominators src dst f r cell _ hf hr hsupport)
    (positive_selected_denominators src dst f' r' cell _ hf' hr' hsupport)
  · intro i
    exact raw_agreement_response src dst f r f' r' _ θ θ' hf hr hf' hr'
      (singleton_barrier_positive (cell i) 1 (by norm_num)) hθ hθ' hsupport hbase
      (hs i 1 (by simp))
  · intro i
    exact raw_agreement_response src dst f r f' r' _ θ θ' hf hr hf' hr'
      (singleton_barrier_positive (cell i) 2 (by norm_num)) hθ hθ' hsupport hbase
      (hs i 2 (by simp))
  · intro i j hij
    exact raw_agreement_response src dst f r f' r' _ θ θ' hf hr hf' hr'
      (pair_barrier_positive (cell i) (cell j) 1 (by norm_num)) hθ hθ' hsupport hbase
      (hp i j hij 1 (by simp))
  · intro i j hij
    exact raw_agreement_response src dst f r f' r' _ θ θ' hf hr hf' hr'
      (pair_barrier_positive (cell i) (cell j) 2 (by norm_num)) hθ hθ' hsupport hbase
      (hp i j hij 2 (by simp))
  · exact hflat
  · exact chartA
  · exact chartB

/-- A selected correctly oriented K4 in an arbitrary global positive model.
Baseline and the 42 selected raw readings, local reference raw nonflatness,
and reference charts identify its actual transfer matrices against every
positive real competitor with an independent positive dilution.

The vertex map need not be injective for this algebraic implication. In the
usual physical K4 application it is an embedding; accepting more maps here
does not replace any rate, data, or chart hypothesis by a desired conclusion.
-/
theorem positive_raw_cell_observations_unique
    (src dst : E → Fin (n + 1)) (f r f' r' : E → ℝ) (θ θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (hsupport : ∀ i : Fin n, ∃ e,
      (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0))
    (cell : Fin 6 → E) (hc : Function.Injective cell) (v : Fin 4 → Fin (n+1))
    (hsrc : ∀ e, src (cell e) = v (cellTail e))
    (hdst : ∀ e, dst (cell e) = v (cellHead e))
    (hbase : reading src dst f' r' θ' 0 = reading src dst f r θ 0)
    (hs : ∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (singletonIncrement (cell i) d) =
        reading src dst f r θ (singletonIncrement (cell i) d))
    (hp : ∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
      reading src dst f' r' θ' (pairIncrement (cell i) (cell j) d) =
        reading src dst f r θ (pairIncrement (cell i) (cell j) d))
    (hraw : NonflatTable (fun i j : Fin 6 => i ≠ j) (rawTable src dst f r θ cell))
    (chartA : Chart ((physicalA src dst f r).submatrix cell cell))
    (chartB : Chart ((physicalB src dst f r).submatrix cell cell)) :
    (physicalA src dst f' r').submatrix cell cell = (physicalA src dst f r).submatrix cell cell ∧
    (physicalB src dst f' r').submatrix cell cell
      = (physicalB src dst f r).submatrix cell cell := by
  exact positive_cell_observations_unique src dst f r f' r' θ θ' hf hr hf' hr' hθ hθ'
    hsupport cell hc v hsrc hdst hbase hs hp
    (raw_nonflat_table src dst f r θ hf hr hθ hsupport cell hc hraw) chartA chartB


end
end CXS6106n.PhysicalCellObservations
