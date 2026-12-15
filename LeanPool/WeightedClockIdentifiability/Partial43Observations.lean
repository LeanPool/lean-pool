/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse
public import LeanPool.WeightedClockIdentifiability.PartialLocalFactors
public import LeanPool.WeightedClockIdentifiability.PhysicalCellObservations

/-! DRE10 actual43 observations-to-original-local-rates implication. The two
networks may have unrelated finite exterior dimensions and edge types. Only
the reference numerator branch chart and measured reference nonflatness are
required; no competitor chart, common Green matrix or global RootStar. This
module does not prove topology-by-topology nonempty/open genericity. -/

@[expose] public section

namespace CXS6106n.Partial43Observations
open Matrix CXS61.PhysicalResponse CXS61.PartialGreen
open K4BranchCompleteness CellFactorization CellObservationUniqueness
open MatrixObservations LocalMatrixObservations ObservationSeparation SparseDeterminants
open PartialLocalFactors ConnectedEdgeResponse
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
lemma selected_denominators_of_connected
    (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hconn : ConnectedToSensor src dst) (cell : Fin 6 → E)
    (hinj : Function.Injective cell) :
    Denominators (fun i j : Fin 6 => i ≠ j)
      ((physicalA src dst f r).submatrix cell cell) := by
  classical
  apply selected_denominators (fun i j : Fin 6 => i ≠ j) (fun _ _ h => h)
    _ cell hinj
  constructor
  · intro i d hd
    apply positive_denominator src dst f r _ hf hr _ hconn
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    exact PhysicalCellObservations.singleton_barrier_positive (cell i) d hd'
  · intro i j _ d hd
    apply positive_denominator src dst f r _ hf hr _ hconn
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    exact PhysicalCellObservations.pair_barrier_positive (cell i) (cell j) d hd'

/-- Actual finite connected networks, with every arbitrary positive compatible
competitor independently supplying its own stationary law and dilution. -/
theorem actual43_identifies_numerator
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (src dst : E → Fin (n + 1)) (f r : E → ℝ) (θ : ℝ)
    (src' dst' : E' → Fin (n' + 1)) (f' r' : E' → ℝ) (θ' : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hf' : ∀ e, 0 < f' e) (hr' : ∀ e, 0 < r' e)
    (hθ : 0 < θ) (hθ' : 0 < θ')
    (hconn : ConnectedToSensor src dst) (hconn' : ConnectedToSensor src' dst')
    (cell : Fin 6 → E) (cell' : Fin 6 → E')
    (hinj : Function.Injective cell) (hinj' : Function.Injective cell')
    (w : Fin 3 → Fin n) (w' : Fin 3 → Fin n')
    (hs : ∀ e, src (cell e) = vertexMap w (cellTail e))
    (hd : ∀ e, dst (cell e) = vertexMap w (cellHead e))
    (hs' : ∀ e, src' (cell' e) = vertexMap w' (cellTail e))
    (hd' : ∀ e, dst' (cell' e) = vertexMap w' (cellHead e))
    (hbase : ConnectedEdgeResponse.reading src' dst' f' r' θ' 0 =
      ConnectedEdgeResponse.reading src dst f r θ 0)
    (hobsS : ∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
      ConnectedEdgeResponse.reading src' dst' f' r' θ' (singletonIncrement (cell' i) d) =
      ConnectedEdgeResponse.reading src dst f r θ (singletonIncrement (cell i) d))
    (hobsP : ∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
      ConnectedEdgeResponse.reading src' dst' f' r' θ' (pairIncrement (cell' i) (cell' j) d) =
      ConnectedEdgeResponse.reading src dst f r θ (pairIncrement (cell i) (cell j) d))
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j)
      (table ((physicalA src dst f r).submatrix cell cell)
        ((physicalB src dst f r).submatrix cell cell)))
    (chartB : Chart ((physicalB src dst f r).submatrix cell cell)) :
    (physicalB src' dst' f' r').submatrix cell' cell' =
      (physicalB src dst f r).submatrix cell cell := by
  have hsresp : ∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
      response ((physicalA src' dst' f' r').submatrix cell' cell')
        ((physicalB src' dst' f' r').submatrix cell' cell') (singletonIncrement i d) =
      response ((physicalA src dst f r).submatrix cell cell)
        ((physicalB src dst f r).submatrix cell cell) (singletonIncrement i d) := by
    intro i d hdmem
    have hdpos : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
      rcases hdmem with rfl | rfl <;> norm_num
    have h := raw_agreement_response src dst f r (singletonIncrement (cell i) d) θ
      src' dst' f' r' (singletonIncrement (cell' i) d) θ' hf hr hf' hr'
      (PhysicalCellObservations.singleton_barrier_positive _ _ hdpos)
      (PhysicalCellObservations.singleton_barrier_positive _ _ hdpos)
      hθ hθ' hconn hconn' hbase (hobsS i d hdmem)
    simpa only [selected_singleton] using h
  have hpresp : ∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
      response ((physicalA src' dst' f' r').submatrix cell' cell')
        ((physicalB src' dst' f' r').submatrix cell' cell') (pairIncrement i j d) =
      response ((physicalA src dst f r).submatrix cell cell)
        ((physicalB src dst f r).submatrix cell cell) (pairIncrement i j d) := by
    intro i j hij d hdmem
    have hdpos : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdmem
      rcases hdmem with rfl | rfl <;> norm_num
    have h := raw_agreement_response src dst f r (pairIncrement (cell i) (cell j) d) θ
      src' dst' f' r' (pairIncrement (cell' i) (cell' j) d) θ' hf hr hf' hr'
      (PhysicalCellObservations.pair_barrier_positive _ _ _ hdpos)
      (PhysicalCellObservations.pair_barrier_positive _ _ _ hdpos)
      hθ hθ' hconn hconn' hbase (hobsP i j hij d hdmem)
    simpa only [selected_pair _ _ cell hinj i j hij,
      selected_pair _ _ cell' hinj' i j hij] using h
  obtain ⟨hdi,hprod⟩ := observations_determine_invariants
    (fun i j : Fin 6 => i ≠ j) (fun _ _ h => h)
    _ _ _ _ (selected_denominators_of_connected src dst f r hf hr hconn cell hinj)
    (selected_denominators_of_connected src' dst' f' r' hf' hr' hconn' cell' hinj')
    (fun i => hsresp i 1 (by simp)) (fun i => hsresp i 2 (by simp))
    (fun i j hij => hpresp i j hij 1 (by simp))
    (fun i j hij => hpresp i j hij 2 (by simp)) hflat
  exact chart_unique _ _ chartB
    (physical_cell_factors src dst f r cell (vertexMap w) hs hd).2
    (physical_cell_factors src' dst' f' r' cell' (vertexMap w') hs' hd').2
    (fun i => (hdi i).2) (fun i j hij => (hprod i j hij).2.2.2)

/-- A lean source-faithful data object: only positive rates/dilution, ordinary
finite connectivity and the embedded controlled cell are stored. -/
structure PhysicalCell (n : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
  /-- The source vertex of each oriented edge. -/
  src : E → Fin (n+1)
  /-- The destination vertex of each oriented edge. -/
  dst : E → Fin (n+1)
  /-- The forward rate attached to each oriented edge. -/
  f : E → ℝ
  /-- The reverse rate attached to each oriented edge. -/
  r : E → ℝ
  /-- The positive dilution factor multiplying the root occupation. -/
  θ : ℝ
  /-- The embedding of the six controlled edges into the physical network. -/
  cell : Fin 6 → E
  /-- The embedding of the three controlled non-root vertices. -/
  w : Fin 3 → Fin n
  fpos : ∀ e, 0 < f e
  rpos : ∀ e, 0 < r e
  θpos : 0 < θ
  connected : ConnectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ e, src (cell e) = vertexMap w (cellTail e)
  heads : ∀ e, dst (cell e) = vertexMap w (cellHead e)

namespace PhysicalCell
/-- The response coefficient matrix denoted by `A` in this model. -/
noncomputable def A (m : PhysicalCell n E) : EdgeMatrix :=
  (physicalA m.src m.dst m.f m.r).submatrix m.cell m.cell
/-- The response coefficient matrix denoted by `B` in this model. -/
noncomputable def B (m : PhysicalCell n E) : EdgeMatrix :=
  (physicalB m.src m.dst m.f m.r).submatrix m.cell m.cell
/-- The scalar observation produced by the model for the given intervention. -/
noncomputable def reading (m : PhysicalCell n E) (c : E → ℝ) :=
  ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ c

/-- The rate coordinates after normalization by the specified reference rates. -/
def NormalizedRates (m : PhysicalCell n E) : Fin 6 → ℝ :=
  ![m.f (m.cell 3) / m.r (m.cell 0), m.r (m.cell 3) / m.r (m.cell 1),
    m.f (m.cell 4) / m.r (m.cell 0), m.r (m.cell 4) / m.r (m.cell 2),
    m.f (m.cell 5) / m.r (m.cell 1), m.r (m.cell 5) / m.r (m.cell 2)]
/-- The product of oriented rate ratios around the cycle. -/
def cycleExponential (m : PhysicalCell n E) : ℝ :=
  m.f (m.cell 3) * m.f (m.cell 5) * m.r (m.cell 4) /
    (m.r (m.cell 3) * m.r (m.cell 5) * m.f (m.cell 4))
/-- The logarithmic affinity of the oriented cycle. -/
def cycleAffinity (m : PhysicalCell n E) : ℝ := Real.log (cycleExponential m)

/-- Equality with the reference values on the 43-reading observation family. -/
def Matches43 {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E') : Prop :=
  m'.reading 0 = m.reading 0 ∧
  (∀ i, ∀ d ∈ ({1,2} : Finset ℝ),
    m'.reading (singletonIncrement (m'.cell i) d) =
    m.reading (singletonIncrement (m.cell i) d)) ∧
  (∀ i j, i ≠ j → ∀ d ∈ ({1,2} : Finset ℝ),
    m'.reading (pairIncrement (m'.cell i) (m'.cell j) d) =
    m.reading (pairIncrement (m.cell i) (m.cell j) d))

theorem matches43_numerator {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E') (hobs : Matches43 m m')
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j) (table m.A m.B))
    (chartB : Chart m.B) : m'.B = m.B := by
  exact actual43_identifies_numerator m.src m.dst m.f m.r m.θ
    m'.src m'.dst m'.f m'.r m'.θ m.fpos m.rpos m'.fpos m'.rpos m.θpos m'.θpos
    m.connected m'.connected m.cell m'.cell m.cell_injective m'.cell_injective
    m.w m'.w m.tails m.heads m'.tails m'.heads hobs.1 hobs.2.1 hobs.2.2 hflat chartB

/-- All six normalized ORIGINAL directed rates follow from the actual table.
The competitor has no genericity/branch-chart assumption and an independent
finite exterior dimension. -/
theorem matches43_rates {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E') (hobs : Matches43 m m')
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j) (table m.A m.B))
    (chartB : Chart m.B) : m'.NormalizedRates = m.NormalizedRates := by
  have hB := matches43_numerator m m' hobs hflat chartB
  have ht := selected_green_unit m.src m.dst m.f m.r m.fpos m.rpos
    m.connected m.w m.w_injective
  have ht' := selected_green_unit m'.src m'.dst m'.f m'.r m'.fpos m'.rpos
    m'.connected m'.w m'.w_injective
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := actual_numerator_identifies_rates
    m.src m.dst m.f m.r m.cell m.w m'.src m'.dst m'.f m'.r m'.cell m'.w
    m.tails m.heads m'.tails m'.heads
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ht))
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ht'))
    (fun i => ne_of_gt (m.rpos _)) (fun i => ne_of_gt (m'.rpos _)) hB
  ext i
  fin_cases i <;> simp [NormalizedRates, h0, h1, h2, h3, h4, h5]

lemma cycle_from_normalized_rates (m : PhysicalCell n E) :
    (m.NormalizedRates 0 * m.NormalizedRates 4 * m.NormalizedRates 3) /
      (m.NormalizedRates 1 * m.NormalizedRates 5 * m.NormalizedRates 2) =
      m.cycleExponential := by
  simpa [NormalizedRates, cycleExponential, chord, K4BranchCompleteness.star,
    Function.comp_def] using
    LocalRowCancellation.triangle_product_cancellation
      (m.f ∘ m.cell ∘ chord) (m.r ∘ m.cell ∘ chord)
      (fun i => m.r (m.cell (star i))) (fun i => ne_of_gt (m.rpos _))

/-- The product-log definition is exactly the usual original directed
triangle affinity, using 1→2→3→1 and the specified control orientation. -/
lemma cycleAffinity_sum_logs (m : PhysicalCell n E) :
    m.cycleAffinity = Real.log (m.f (m.cell 3) / m.r (m.cell 3)) +
      Real.log (m.f (m.cell 5) / m.r (m.cell 5)) +
      Real.log (m.r (m.cell 4) / m.f (m.cell 4)) := by
  have hp : m.cycleExponential =
      (m.f (m.cell 3) / m.r (m.cell 3)) *
      (m.f (m.cell 5) / m.r (m.cell 5)) *
      (m.r (m.cell 4) / m.f (m.cell 4)) := by
    simp only [cycleExponential, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have h0 := ne_of_gt (div_pos (m.fpos (m.cell 3)) (m.rpos (m.cell 3)))
  have h1 := ne_of_gt (div_pos (m.fpos (m.cell 5)) (m.rpos (m.cell 5)))
  have h2 := ne_of_gt (div_pos (m.rpos (m.cell 4)) (m.fpos (m.cell 4)))
  rw [cycleAffinity, hp, Real.log_mul (mul_ne_zero h0 h1) h2, Real.log_mul h0 h1]

/-- Joined actual43-to-original triangle affinity, at the literal sufficient
reference chart. This is independent of the exterior topology and size. -/
theorem actual43_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalCell n E) (m' : PhysicalCell n' E') (hobs : Matches43 m m')
    (hflat : NonflatTable (fun i j : Fin 6 => i ≠ j) (table m.A m.B))
    (chartB : Chart m.B) :
    m'.NormalizedRates = m.NormalizedRates ∧
      m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity := by
  have hr := matches43_rates m m' hobs hflat chartB
  have he : m'.cycleExponential = m.cycleExponential := by
    rw [← cycle_from_normalized_rates m', ← cycle_from_normalized_rates m, hr]
  exact ⟨hr, he, congrArg Real.log he⟩
end PhysicalCell

end
end CXS6106n.Partial43Observations
