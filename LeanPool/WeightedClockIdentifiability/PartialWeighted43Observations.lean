/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PartialWeightedObservations
public import LeanPool.WeightedClockIdentifiability.Partial43Observations

/-! Weighted actual43 identification of the ORIGINAL six normalized directed
rates and triangle affinity. Fixed positive weights and positive gain may be
unrelated between models; the finite exterior dimensions and edge types may
also differ. The sufficient chart/nonflatness is imposed only on the effective
reference model. No topology-by-topology genericity assertion is proved here.
The PhysicalCell field θ is used as the original weighted gain R below. -/

@[expose] public section

namespace CXS6106n.PartialWeighted43Observations
open Matrix CXS61.PhysicalResponse
open PartialWeightedObservations Partial43Observations
open ConnectedEdgeResponse PartialLocalFactors CellFactorization
open K4BranchCompleteness MatrixObservations CellObservationUniqueness
open SparseDeterminants ObservationSeparation
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Actual connected effective model after source-state division. Its gain is
R/W₀ and its topology and controlled edge labels are unchanged. -/
noncomputable def effective (m : PhysicalCell n E) (W : Fin (n + 1) → ℝ)
    (hW : ∀ i, 0 < W i) : PhysicalCell n E :=
  { m with
    f := fun e => m.f e / W (m.src e)
    r := fun e => m.r e / W (m.dst e)
    θ := m.θ / W 0
    fpos := fun e => div_pos (m.fpos e) (hW _)
    rpos := fun e => div_pos (m.rpos e) (hW _)
    θpos := div_pos m.θpos (hW 0) }

/-- The scalar observation with the prescribed sensor weights. -/
noncomputable def weightedReading (m : PhysicalCell n E) (W : Fin (n + 1) → ℝ)
    (c : E → ℝ) : ℝ :=
  PartialWeightedObservations.reading m.src m.dst m.f m.r W m.θ c

theorem weightedReading_eq_effective (m : PhysicalCell n E) (W : Fin (n + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (c : E → ℝ) (hb : ∀ e, 0 < 1 + c e) :
    weightedReading m W c = (effective m W hW).reading c := by
  exact reading_eq_effective m.src m.dst m.f m.r c W m.θ
    m.fpos m.rpos hW hb m.connected

/-- Each outgoing chord and its sensor return spoke share the same source
state, so the weight cancels exactly in the ORIGINAL local normalization. -/
theorem effective_normalizedRates (m : PhysicalCell n E) (W : Fin (n + 1) → ℝ)
    (hW : ∀ i, 0 < W i) :
    (effective m W hW).NormalizedRates = m.NormalizedRates := by
  have h30 : m.src (m.cell 3) = m.dst (m.cell 0) := by
    rw [m.tails,m.heads]; rfl
  have h31 : m.dst (m.cell 3) = m.dst (m.cell 1) := by
    rw [m.heads,m.heads]; rfl
  have h40 : m.src (m.cell 4) = m.dst (m.cell 0) := by
    rw [m.tails,m.heads]; rfl
  have h42 : m.dst (m.cell 4) = m.dst (m.cell 2) := by
    rw [m.heads,m.heads]; rfl
  have h51 : m.src (m.cell 5) = m.dst (m.cell 1) := by
    rw [m.tails,m.heads]; rfl
  have h52 : m.dst (m.cell 5) = m.dst (m.cell 2) := by
    rw [m.heads,m.heads]; rfl
  ext i
  fin_cases i <;>
    simp only [PhysicalCell.NormalizedRates, effective,
      h30, h31, h40, h42, h51, h52] <;>
    exact div_div_div_cancel_right₀ (ne_of_gt (hW _)) _ _

/-- The same cancellation preserves the complete original directed cycle
product and its logarithmic affinity. -/
theorem effective_cycle (m : PhysicalCell n E) (W : Fin (n + 1) → ℝ)
    (hW : ∀ i, 0 < W i) :
    (effective m W hW).cycleExponential = m.cycleExponential ∧
      (effective m W hW).cycleAffinity = m.cycleAffinity := by
  have he : (effective m W hW).cycleExponential = m.cycleExponential := by
    rw [← PhysicalCell.cycle_from_normalized_rates, ← PhysicalCell.cycle_from_normalized_rates m,
      effective_normalizedRates]
  exact ⟨he, congrArg Real.log he⟩

/-- Weighted baseline, six single settings at both increments, and pairs at
both increments. Pair controls are symmetric in their two labels. -/
def Matches43 {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (W : Fin (n + 1) → ℝ) (W' : Fin (n' + 1) → ℝ) : Prop :=
  weightedReading m' W' 0 = weightedReading m W 0 ∧
  (∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
    weightedReading m' W' (singletonIncrement (m'.cell i) d) =
      weightedReading m W (singletonIncrement (m.cell i) d)) ∧
  (∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
    weightedReading m' W' (pairIncrement (m'.cell i) (m'.cell j) d) =
      weightedReading m W (pairIncrement (m.cell i) (m.cell j) d))

theorem matches43_effective {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (W : Fin (n + 1) → ℝ) (W' : Fin (n' + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (hW' : ∀ i, 0 < W' i) (hobs : Matches43 m m' W W') :
    PhysicalCell.Matches43 (effective m W hW) (effective m' W' hW') := by
  refine ⟨?_,?_,?_⟩
  · rw [← weightedReading_eq_effective m W hW 0 (by intro e; norm_num),
      ← weightedReading_eq_effective m' W' hW' 0 (by intro e; norm_num)]
    exact hobs.1
  · intro i d hd
    have hdpos : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    change (effective m' W' hW').reading (singletonIncrement (m'.cell i) d) =
      (effective m W hW).reading (singletonIncrement (m.cell i) d)
    rw [← weightedReading_eq_effective m W hW _
      (PhysicalCellObservations.singleton_barrier_positive _ _ hdpos),
      ← weightedReading_eq_effective m' W' hW' _
      (PhysicalCellObservations.singleton_barrier_positive _ _ hdpos)]
    exact hobs.2.1 i d hd
  · intro i j hij d hd
    have hdpos : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    change (effective m' W' hW').reading (pairIncrement (m'.cell i) (m'.cell j) d) =
      (effective m W hW).reading (pairIncrement (m.cell i) (m.cell j) d)
    rw [← weightedReading_eq_effective m W hW _
      (PhysicalCellObservations.pair_barrier_positive _ _ _ hdpos),
      ← weightedReading_eq_effective m' W' hW' _
      (PhysicalCellObservations.pair_barrier_positive _ _ _ hdpos)]
    exact hobs.2.2 i j hij d hd

/-- Weighted actual43 identifies the ORIGINAL local normalized rates and
triangle affinity against independently weighted, differently sized positive
connected competitors. Only the effective reference chart is required. -/
theorem actual43_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E')
    (W : Fin (n + 1) → ℝ) (W' : Fin (n' + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (hW' : ∀ i, 0 < W' i)
    (hobs : Matches43 m m' W W')
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j)
      (table (effective m W hW).A (effective m W hW).B))
    (chartB : Chart (effective m W hW).B) :
    m'.NormalizedRates = m.NormalizedRates ∧
      m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity := by
  have hj := PhysicalCell.actual43_identifies_original_affinity
    (effective m W hW) (effective m' W' hW')
    (matches43_effective m m' W W' hW hW' hobs) hflat chartB
  rw [effective_normalizedRates, effective_normalizedRates,
    (effective_cycle m' W' hW').1, (effective_cycle m W hW).1,
    (effective_cycle m' W' hW').2, (effective_cycle m W hW).2] at hj
  exact hj

end
end CXS6106n.PartialWeighted43Observations
