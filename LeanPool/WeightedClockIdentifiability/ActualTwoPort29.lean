/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.TwoPortPhysical
public import LeanPool.WeightedClockIdentifiability.SelectedSupportDeterminants
public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse

/-! Actual DRE11 29 stationary readings identify the original 1→2→3→1
triangle affinity against every positive connected compatible finite exterior,
even when the competitor has a different hidden dimension or edge type.
The measured nonflat condition is imposed only on the reference data.
Weights have already been absorbed into effective rates; no claim here proves
that absorption, topology-by-topology chart nonemptiness, or noise bounds. -/

@[expose] public section

namespace CXS6106n.ActualTwoPort29
open Matrix CXS61.PhysicalResponse CXS61.PartialGreen
open CellObservationUniqueness PartialLocalFactors ConnectedEdgeResponse
open TwoPortForests TwoPortPhysical ForestObservations29 SupportSeparation
open SelectedSupportDeterminants
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The actual five controlled edges in source order 01,02,12,13,23.
No third spoke, exterior topology, root star, or response identity is a field. -/
structure PhysicalTwoPort (n : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
  /-- The source vertex of each oriented edge. -/
  src : E → Fin (n+1)
  /-- The destination vertex of each oriented edge. -/
  dst : E → Fin (n+1)
  /-- The forward rate attached to each oriented edge. -/
  f : E → ℝ
  /-- The reverse rate attached to each oriented edge. -/
  r : E → ℝ
  /-- The positive gain multiplying the sensor occupation in the observed reading. -/
  θ : ℝ
  /-- The ambient edge labels of the five selected two-port edges. -/
  cell : Fin 5 → E
  /-- The ambient hidden-vertex labels of the three selected hidden coordinates. -/
  w : Fin 3 → Fin n
  fpos : ∀ e, 0 < f e
  rpos : ∀ e, 0 < r e
  θpos : 0 < θ
  connected : ConnectedToSensor src dst
  cell_injective : Function.Injective cell
  w_injective : Function.Injective w
  tails : ∀ e, src (cell e) = vertexMap w (tail e)
  heads : ∀ e, dst (cell e) = vertexMap w (head e)

namespace PhysicalTwoPort

/-- The denominator transfer matrix restricted to the five selected edges. -/
def A (m : PhysicalTwoPort n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  (physicalA m.src m.dst m.f m.r).submatrix m.cell m.cell
/-- The numerator transfer matrix restricted to the five selected edges. -/
def B (m : PhysicalTwoPort n E) : Matrix (Fin 5) (Fin 5) ℝ :=
  (physicalB m.src m.dst m.f m.r).submatrix m.cell m.cell
/-- The restriction of the full killed inverse to the three selected hidden coordinates. -/
def T (m : PhysicalTwoPort n E) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((killed (rateGenerator m.src m.dst m.f m.r))⁻¹).submatrix m.w m.w
/-- The two spoke rates and the six oriented triangle rates on the selected graph. -/
def rates (m : PhysicalTwoPort n E) : Rates ℝ :=
  localRates (m.f ∘ m.cell) (m.r ∘ m.cell)
/-- The scalar observation produced by the model for the given intervention. -/
def reading (m : PhysicalTwoPort n E) (c : E → ℝ) : ℝ :=
  ConnectedEdgeResponse.reading m.src m.dst m.f m.r m.θ c

/-- The reading at a supported intervention divided by the baseline reading. -/
def normalizedSetting (m : PhysicalTwoPort n E) (F : Finset (Fin 5)) (d : ℝ) : ℝ :=
  m.reading (liftIncrement m.cell F d) / m.reading 0

/-- The nonflatness condition for the 29-reading observation family. -/
def Nonflat29 (m : PhysicalTwoPort n E) : Prop :=
  ∀ F ∈ family29, F ≠ ∅ → m.normalizedSetting F 1 ≠ m.normalizedSetting F 2

/-- Agreement between the two models on the prescribed 29 raw readings. -/
def Matches29 {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E') : Prop :=
  m'.reading 0 = m.reading 0 ∧
    ∀ F ∈ family29, F ≠ ∅ → ∀ d ∈ ({1,2} : Finset ℝ),
      m'.reading (liftIncrement m'.cell F d) = m.reading (liftIncrement m.cell F d)

/-- The product of oriented rate ratios around the cycle. -/
def cycleExponential (m : PhysicalTwoPort n E) : ℝ :=
  m.f (m.cell 2) * m.f (m.cell 4) * m.r (m.cell 3) /
    (m.r (m.cell 2) * m.r (m.cell 4) * m.f (m.cell 3))
/-- The logarithmic affinity of the oriented cycle. -/
def cycleAffinity (m : PhysicalTwoPort n E) : ℝ := Real.log m.cycleExponential

lemma numerator_factor (m : PhysicalTwoPort n E) : m.B = transfer m.rates m.T :=
  TwoPortPhysical.actual_numerator_factor m.src m.dst m.f m.r m.cell m.w m.tails m.heads

/-- Physical positivity is DERIVED from the positive connected full network,
not an assumed sign of the desired recovered ratio or a local physical chart. -/
lemma transfer_positive (m : PhysicalTwoPort n E) : Positive m.rates m.T := by
  let L := rateGenerator m.src m.dst m.f m.r
  have hcol := rateGenerator_column_sum m.src m.dst m.f m.r
  have hoff := CXS61.PositiveResponse.rateGenerator_offdiag_nonpos m.src m.dst m.f m.r
    (fun e => le_of_lt (m.fpos e)) (fun e => le_of_lt (m.rpos e))
  have hs : ∀ i j : Fin n, i ≠ j → killed L i j ≤ 0 := by
    intro i j hij
    exact hoff i.succ j.succ (fun he => hij (Fin.succ_inj.mp he))
  have hsc : ∀ j : Fin n, 0 ≤ ∑ i : Fin n, killed L i j := by
    intro j
    have hh := hcol j.succ
    rw [Fin.sum_univ_succ] at hh
    have hn := hoff 0 j.succ (Fin.succ_ne_zero j).symm
    change 0 ≤ ∑ i : Fin n, L i.succ j.succ
    linarith
  have hp := selected_green_pos (killed L) hs hsc
    (killed_reachesStrict L hcol
      (positive_paths m.src m.dst m.f m.r m.fpos m.rpos m.connected)) m.w m.w_injective
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hp.1,hp.2⟩ <;>
    first | exact m.rpos _ | exact m.fpos _

lemma valid_actual_table (m : PhysicalTwoPort n E) :
    ValidActualTable (fun F => m.normalizedSetting F 1)
      (fun F => m.normalizedSetting F 2) m.A m.B := by
  refine ⟨?_,?_,?_,?_⟩
  · intro F _ _
    rw [A, ← selected_det _ m.cell m.cell_injective F 1]
    exact positive_denominator m.src m.dst m.f m.r _ m.fpos m.rpos
      (liftIncrement_pos m.cell F 1 (by norm_num)) m.connected
  · intro F _ _
    rw [A, ← selected_det _ m.cell m.cell_injective F 2]
    exact positive_denominator m.src m.dst m.f m.r _ m.fpos m.rpos
      (liftIncrement_pos m.cell F 2 (by norm_num)) m.connected
  · intro F _ _
    rw [A,B, ← selected_det _ m.cell m.cell_injective F 1,
      ← selected_det _ m.cell m.cell_injective F 1]
    exact (reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
      (liftIncrement_pos m.cell F 1 (by norm_num)) m.θpos m.connected).symm
  · intro F _ _
    rw [A,B, ← selected_det _ m.cell m.cell_injective F 2,
      ← selected_det _ m.cell m.cell_injective F 2]
    exact (reading_response m.src m.dst m.f m.r _ m.θ m.fpos m.rpos
      (liftIncrement_pos m.cell F 2 (by norm_num)) m.θpos m.connected).symm

lemma matches_valid_table {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E') (hm : Matches29 m m') :
    ValidActualTable (fun F => m.normalizedSetting F 1)
      (fun F => m.normalizedSetting F 2) m'.A m'.B := by
  have hv := valid_actual_table m'
  refine ⟨hv.den1,hv.den2,?_,?_⟩
  · intro F hf hn
    rw [hv.obs1 F hf hn]
    unfold normalizedSetting
    rw [hm.1, hm.2 F hf hn 1 (by simp)]
  · intro F hf hn
    rw [hv.obs2 F hf hn]
    unfold normalizedSetting
    rw [hm.1, hm.2 F hf hn 2 (by simp)]

lemma rateRatio_original (m : PhysicalTwoPort n E) : rateRatio m.rates = m.cycleExponential := rfl

/-- Reference nonflat DATA alone identify the ORIGINAL triangle rate product.
No genericity premise is required on the different-exterior competitor. -/
theorem actual29_identifies_original_ratio
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E')
    (hm : Matches29 m m') (hgap : Nonflat29 m) :
    m'.cycleExponential = m.cycleExponential := by
  have hv := valid_actual_table m
  have hv' := matches_valid_table m m' hm
  rw [numerator_factor] at hv hv'
  exact actual29_identifies_direct_ratio _ _ hgap m.rates m'.rates m.T m'.T
    (transfer_positive m) (transfer_positive m') m.A m'.A hv hv'

/-- Joined actual29 conclusion for stationary raw readings and the original
log affinity, preserving independent finite exterior dimensions. -/
theorem actual29_identifies_original_affinity
    {n' : ℕ} {E' : Type*} [Fintype E'] [DecidableEq E']
    (m : PhysicalTwoPort n E) (m' : PhysicalTwoPort n' E')
    (hm : Matches29 m m') (hgap : Nonflat29 m) :
    m'.cycleExponential = m.cycleExponential ∧ m'.cycleAffinity = m.cycleAffinity := by
  have he := actual29_identifies_original_ratio m m' hm hgap
  exact ⟨he, congrArg Real.log he⟩

lemma cycleAffinity_sum_logs (m : PhysicalTwoPort n E) :
    m.cycleAffinity = Real.log (m.f (m.cell 2) / m.r (m.cell 2)) +
      Real.log (m.f (m.cell 4) / m.r (m.cell 4)) +
      Real.log (m.r (m.cell 3) / m.f (m.cell 3)) := by
  have hp := transfer_positive m
  have he := triangle_affinity_eq_log_forest m.rates m.T hp
  rw [forest_ratio_eq_direct m.rates m.T hp] at he
  exact he.symm

end PhysicalTwoPort
end
end CXS6106n.ActualTwoPort29
