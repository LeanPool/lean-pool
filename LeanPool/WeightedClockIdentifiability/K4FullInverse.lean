/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.K4ObservationBridge
public import LeanPool.WeightedClockIdentifiability.ActualStarTransfer
public import LeanPool.WeightedClockIdentifiability.ActualHiddenTransfer
public import LeanPool.WeightedClockIdentifiability.NormalizedInverse
public import LeanPool.WeightedClockIdentifiability.CommonClockObservations
public import LeanPool.WeightedClockIdentifiability.PhysicalClockCoordinates
public import LeanPool.WeightedClockIdentifiability.SparseGeneratorInverse

/-!
# The exact prime-rate K4 seed has a full 43-reading inverse

This file joins actual finite raw sensor observations to actual generator
and independent dilution uniqueness, up to one positive common clock.
The competitor rates range over arbitrary positive reals. All finite seed
branch/nonflat/signal/drive and simple-graph prerequisites are discharged.
-/

@[expose] public section

namespace CXS6106n.K4FullInverse

open Matrix K4ObservationBridge K4SeedUniqueness K4BranchCompleteness
open StarGreenBlock ActualStarTransfer ActualHiddenTransfer
open CXS61 PhysicalResponse PositiveResponse PhysicalInjection
open CellObservationUniqueness CommonClockObservations PhysicalClockCoordinates
open scoped BigOperators
noncomputable section

/-- The actual three root spokes, with exact exhaustiveness and no loops. -/
def rootStar : RootStar src dst where
  edge := K4BranchCompleteness.star
  src_root := by intro i; fin_cases i <;> norm_num [src, K4Witness.tail, K4BranchCompleteness.star]
  dst_hidden := by
    intro i
    fin_cases i <;> norm_num [dst, K4Witness.head, K4BranchCompleteness.star]
  exhaustive := by
    intro e h
    fin_cases e <;> norm_num [src, dst, K4Witness.tail, K4Witness.head] at h
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  loopless := by intro e; fin_cases e <;> norm_num [src, dst, K4Witness.tail, K4Witness.head]

/-- The three chords of the cell, oriented as edges 12, 13, and 23. -/
def hiddenEdges : HiddenEdges src dst (Fin 3) where
  edge := ![3,4,5]
  tail := ![0,0,1]
  head := ![1,2,2]
  src_hidden := by intro e; fin_cases e <;> rfl
  dst_hidden := by intro e; fin_cases e <;> rfl

/-- The complete graph on the three hidden vertices. -/
def hiddenGraph : SimpleGraph (Fin 3) := ⊤

theorem endpoint_simple : EndpointSimple src dst := by
  unfold EndpointSimple src dst
  decide

theorem hidden_cover : IsOrientedEdgeCover hiddenGraph hiddenEdges.tail hiddenEdges.head := by
  constructor
  · intro e
    fin_cases e <;> norm_num [hiddenGraph, hiddenEdges]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [hiddenGraph] at hij
    all_goals norm_num [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, hiddenEdges]

theorem hidden_connected (i j : Fin 3) : hiddenGraph.Reachable i j := by
  by_cases hij : i = j
  · subst j; exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable (by simpa [hiddenGraph] using hij)

/-- The permutation of the three hidden vertices following the cycle. -/
def cycle3 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (1 : Fin 3) 2).trans (Equiv.swap 0 1)

theorem hidden_cycle (i : Fin 3) : hiddenGraph.Adj i (cycle3 i) := by
  fin_cases i <;> norm_num [hiddenGraph, cycle3, Equiv.swap_apply_def]

/-- Physical transfer definitions coincide with the seed bridge definitions. -/
theorem physical_transfers (f r : Edge → ℝ) :
    physicalA src dst f r = transferA f r ∧ physicalB src dst f r = transferB f r :=
  ⟨rfl,rfl⟩

/-- A positive common clock preserves all 43 actual readings. -/
theorem observations_scaled (f r : Edge → ℝ) (θ c : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hc : 0 < c) (s : Fin 43) :
    physicalObservation (fun e => c*f e) (fun e => c*r e) θ s =
      physicalObservation f r θ s := by
  have hL := rateGenerator_positive_sensor src dst
    (fun e => multipliers s e*f e) (fun e => multipliers s e*r e)
    (fun e => mul_pos (multipliers_positive s e) (hf e))
    (fun e => mul_pos (multipliers_positive s e) (hr e)) k4_sensor_support
  change IsPositiveSensorGenerator
    (generator (fun e => multipliers s e*f e) (fun e => multipliers s e*r e)) at hL
  have hgen : generator (fun e => multipliers s e*(c*f e))
      (fun e => multipliers s e*(c*r e)) =
      c • generator (fun e => multipliers s e*f e) (fun e => multipliers s e*r e) := by
    convert rateGenerator_scaled src dst (fun e => multipliers s e*f e)
      (fun e => multipliers s e*r e) c using 1 <;>
      congr 1 <;> funext e <;> ring
  unfold physicalObservation
  rw [hgen, positiveLaw_scaled _ hL c hc]

/-- The prescribed clock normalization of the true prime seed. -/
def normalizedForward : Edge → ℝ := fun e => (1/3 : ℝ) * referenceForward e
/-- The reverse reference rates after dividing the common clock by three. -/
def normalizedReverse : Edge → ℝ := fun e => (1/3 : ℝ) * referenceReverse e

theorem normalized_rates_positive :
    (∀ e, 0 < normalizedForward e) ∧ (∀ e, 0 < normalizedReverse e) := by
  exact ⟨fun e => mul_pos (by norm_num) (reference_rates_positive.1 e),
    fun e => mul_pos (by norm_num) (reference_rates_positive.2 e)⟩

theorem normalized_seed_observations (s : Fin 43) :
    physicalObservation normalizedForward normalizedReverse 1 s =
      (K4Witness.observations s : ℝ) := by
  exact (observations_scaled referenceForward referenceReverse 1 (1/3)
    reference_rates_positive.1 reference_rates_positive.2 (by norm_num) s).trans
      (reference_sensor_observations s)

theorem normalized_seed_transfers :
    physicalA src dst normalizedForward normalizedReverse = seedA ∧
      physicalB src dst normalizedForward normalizedReverse = seedB := by
  exact positive_seed_observations_transfer_unique normalizedForward normalizedReverse 1
    normalized_rates_positive.1 normalized_rates_positive.2 (by norm_num)
    normalized_seed_observations

theorem normalized_return_anchor :
    returns (generator normalizedForward normalizedReverse) 0 = 1 := by
  change returns (rateGenerator src dst normalizedForward normalizedReverse) 0 = 1
  rw [actual_returns src dst normalizedForward normalizedReverse rootStar]
  norm_num [rootStar, normalizedReverse, referenceReverse, K4Witness.rates,
    K4BranchCompleteness.star]

theorem seed_star_signal_nonzero : ∀ i : Fin 3,
    (physicalA src dst normalizedForward normalizedReverse -
      physicalB src dst normalizedForward normalizedReverse)
      (rootStar.edge i) (rootStar.edge i) ≠ 0 := by
  rw [normalized_seed_transfers.1, normalized_seed_transfers.2]
  intro i
  fin_cases i <;>
    norm_num [rootStar, K4BranchCompleteness.star, seedA, seedB, Matrix.map,
      K4Witness.A, K4Witness.B]

/-- The actual incidence construction gives this exact baseline matrix. -/
theorem reference_generator : generator referenceForward referenceReverse =
    !![18,-3,-7,-13; -2,43,-19,-29; -5,-17,57,-37; -11,-23,-31,79] := by
  ext i j
  rw [generator, rateGenerator_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [edgeContribution, edgeIncidence, edgeRateTranspose, src, dst,
      K4Witness.tail, K4Witness.head, referenceForward, referenceReverse,
      K4Witness.rates, Fin.sum_univ_succ]

/-- The actual hidden prime triangle is driven after clock normalization. -/
theorem seed_hidden_drive :
    (∏ i : Fin 3, hiddenRates (generator normalizedForward normalizedReverse) i (cycle3 i) /
      hiddenRates (generator normalizedForward normalizedReverse) (cycle3 i) i) ≠ 1 := by
  have hL : generator normalizedForward normalizedReverse =
      (1/3 : ℝ) • generator referenceForward referenceReverse :=
    rateGenerator_scaled src dst referenceForward referenceReverse (1/3)
  rw [hL, hiddenRates_smul, cycle_ratio_smul _ _ (by norm_num)]
  rw [reference_generator]
  norm_num [hiddenRates, cycle3, Equiv.swap_apply_def, Fin.prod_univ_succ]

/-- Intermediate clock-normalized inverse. The actual pinned observations
discharge the reference's complete finite matrix certificates; the competitor
has no chart, nonflatness, drive, or rational-rate requirement. -/
theorem normalized_seed_full_unique (f r : Edge → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hθ : 0 < θ)
    (hn : returns (generator f r) 0 = 1)
    (hmatch : ∀ s, physicalObservation f r θ s = (K4Witness.observations s : ℝ)) :
    generator f r = generator normalizedForward normalizedReverse ∧ θ = 1 := by
  have hc := positive_seed_observations_transfer_unique f r θ hf hr hθ hmatch
  have hA : physicalA src dst normalizedForward normalizedReverse = physicalA src dst f r :=
    normalized_seed_transfers.1.trans hc.1.symm
  have hB : physicalB src dst normalizedForward normalizedReverse = physicalB src dst f r :=
    normalized_seed_transfers.2.trans hc.2.symm
  have hΔ : physicalA src dst normalizedForward normalizedReverse -
      physicalB src dst normalizedForward normalizedReverse =
      physicalA src dst f r - physicalB src dst f r := by rw [hA,hB]
  have hL := rateGenerator_positive_sensor src dst normalizedForward normalizedReverse
    normalized_rates_positive.1 normalized_rates_positive.2 k4_sensor_support
  have hL' := rateGenerator_positive_sensor src dst f r hf hr k4_sensor_support
  obtain ⟨hret,hinj,hq⟩ := extracted_rate_signs _ hL
  obtain ⟨hret',hinj',hq'⟩ := extracted_rate_signs _ hL'
  have hG : PhysicalAffinity.green
      (returns (rateGenerator src dst normalizedForward normalizedReverse))
      (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse)) =
      PhysicalAffinity.green (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)) := by
    rw [← actual_star_green src dst normalizedForward normalizedReverse rootStar,
      ← actual_star_green src dst f r rootStar]
    exact congrArg (fun M : Matrix Edge Edge ℝ => M.submatrix rootStar.edge rootStar.edge) hB
  have hδ : ∀ i j, PhysicalClocks.delta
      (returns (rateGenerator src dst normalizedForward normalizedReverse))
      (injections (rateGenerator src dst normalizedForward normalizedReverse))
      (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse)) i j =
      PhysicalClocks.delta (returns (rateGenerator src dst f r))
        (injections (rateGenerator src dst f r)) (hiddenRates (rateGenerator src dst f r)) i j := by
    intro i j
    exact (SparseGeneratorInverse.actual_delta_star_entry src dst normalizedForward
      normalizedReverse rootStar i j).symm.trans
      ((congrArg (fun M : Matrix Edge Edge ℝ => M (rootStar.edge i) (rootStar.edge j)) hΔ).trans
        (SparseGeneratorInverse.actual_delta_star_entry src dst f r rootStar i j))
  have hd : ∀ i, PhysicalClocks.delta
      (returns (rateGenerator src dst normalizedForward normalizedReverse))
      (injections (rateGenerator src dst normalizedForward normalizedReverse))
      (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse)) i i ≠ 0 := by
    intro i hz
    exact seed_star_signal_nonzero i
      ((SparseGeneratorInverse.actual_delta_star_entry src dst normalizedForward
        normalizedReverse rootStar i i).trans hz)
  let anchor : Fin 3 → Fin 3 := fun _ => 0
  have hsignal : ∀ e,
      hiddenSignal
        (PrincipalInverse.killedMatrix
          (returns (rateGenerator src dst normalizedForward normalizedReverse))
          (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse)))
        (injections (rateGenerator src dst normalizedForward normalizedReverse))
        (returns (rateGenerator src dst normalizedForward normalizedReverse))
        hiddenEdges.tail hiddenEdges.head
        (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse))
        (hiddenIncidence hiddenEdges.tail hiddenEdges.head) (anchor e) e =
      hiddenSignal
        (PrincipalInverse.killedMatrix (returns (rateGenerator src dst f r))
          (hiddenRates (rateGenerator src dst f r)))
        (injections (rateGenerator src dst f r)) (returns (rateGenerator src dst f r))
        hiddenEdges.tail hiddenEdges.head (hiddenRates (rateGenerator src dst f r))
        (hiddenIncidence hiddenEdges.tail hiddenEdges.head) (anchor e) e := by
    intro e
    exact (actual_row_anchored_hidden_signal src dst normalizedForward normalizedReverse
      rootStar endpoint_simple hiddenEdges anchor e).symm.trans
      ((congrArg (fun M : Matrix Edge Edge ℝ => M (hiddenEdges.edge e)
        (rootStar.edge (anchor e))) hΔ).trans
          (actual_row_anchored_hidden_signal src dst f r rootStar endpoint_simple
            hiddenEdges anchor e))
  have hzero : ∀ i j : Fin 3, i ≠ j → ¬hiddenGraph.Adj i j →
      hiddenRates (rateGenerator src dst normalizedForward normalizedReverse) i j = 0 := by
    intro i j hij hnot
    exact False.elim (hnot (by simpa [hiddenGraph] using hij))
  have hzero' : ∀ i j : Fin 3, i ≠ j → ¬hiddenGraph.Adj i j →
      hiddenRates (rateGenerator src dst f r) i j = 0 := by
    intro i j hij hnot
    exact False.elim (hnot (by simpa [hiddenGraph] using hij))
  have hb : (1 : ℝ) * PhysicalStationarity.stationaryLaw
      (returns (rateGenerator src dst normalizedForward normalizedReverse))
      (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse))
      (injections (rateGenerator src dst normalizedForward normalizedReverse)) (Sum.inl ()) =
      θ * PhysicalStationarity.stationaryLaw (returns (rateGenerator src dst f r))
        (hiddenRates (rateGenerator src dst f r)) (injections (rateGenerator src dst f r))
        (Sum.inl ()) := by
    change (1 : ℝ) * positiveLaw (generator normalizedForward normalizedReverse) 0 =
      θ * positiveLaw (generator f r) 0
    rw [← physical_baseline, ← physical_baseline]
    exact (normalized_seed_observations 0).trans (hmatch 0).symm
  obtain ⟨_,_,_,hgen,hθeq⟩ :=
    NormalizedInverse.partial_transfers_identify_normalized_physical_model
      hiddenGraph 0 hidden_connected hiddenEdges.tail hiddenEdges.head hidden_cover
      id cycle3 hidden_cycle
      (returns (rateGenerator src dst normalizedForward normalizedReverse))
      (returns (rateGenerator src dst f r))
      (injections (rateGenerator src dst normalizedForward normalizedReverse))
      (injections (rateGenerator src dst f r))
      (hiddenRates (rateGenerator src dst normalizedForward normalizedReverse))
      (hiddenRates (rateGenerator src dst f r)) hret hret' hinj hinj'
      (SparseGeneratorInverse.positive_hidden_rates_of_cover src dst normalizedForward
        normalizedReverse normalized_rates_positive.1 normalized_rates_positive.2
        hiddenEdges hiddenGraph hidden_cover)
      (SparseGeneratorInverse.positive_hidden_rates_of_cover src dst f r hf hr
        hiddenEdges hiddenGraph hidden_cover)
      hzero hzero' seed_hidden_drive hG normalized_return_anchor hn hd
      (fun i => hδ i i) (fun i j _ => hδ i j) anchor hsignal 1 θ hb
  have hg : (rateGenerator src dst f r).submatrix rootEquiv rootEquiv =
      (rateGenerator src dst normalizedForward normalizedReverse).submatrix rootEquiv rootEquiv :=
    (generator_coordinates _ (rateGenerator_column_sum src dst f r)).trans
      (hgen.trans (generator_coordinates _
        (rateGenerator_column_sum src dst normalizedForward normalizedReverse)).symm)
  refine ⟨?_,hθeq⟩
  ext i j
  have hh := congrArg (fun M : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ =>
    M (rootEquiv.symm i) (rootEquiv.symm j)) hg
  simpa only [generator,Matrix.submatrix_apply,Equiv.apply_symm_apply] using hh

/-- MAIN EXACT FINITE ALL-POSITIVE-COMPETITOR INVERSE. Matching only the
actual 43 raw seed readings forces the arbitrary positive real competitor
generator to be a positive common-clock multiple and forces its independent
positive dilution to equal the seed's dilution one. No reference or competitor
chart, nonflatness, drive, signal, Green, or rate-normalization premise remains. -/
theorem actual43_identifies_generator_and_dilution (f r : Edge → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e) (hθ : 0 < θ)
    (hmatch : ∀ s, physicalObservation f r θ s =
      physicalObservation referenceForward referenceReverse 1 s) :
    (∃ c : ℝ, 0 < c ∧ generator f r = c • generator referenceForward referenceReverse) ∧
      θ = 1 := by
  let c := (r 0)⁻¹
  let fn : Edge → ℝ := fun e => c*f e
  let rn : Edge → ℝ := fun e => c*r e
  have hc : 0 < c := inv_pos.mpr (hr 0)
  have hfn : ∀ e, 0 < fn e := fun e => mul_pos hc (hf e)
  have hrn : ∀ e, 0 < rn e := fun e => mul_pos hc (hr e)
  have hn : returns (generator fn rn) 0 = 1 := by
    change returns (rateGenerator src dst fn rn) 0 = 1
    rw [actual_returns src dst fn rn rootStar]
    change (r 0)⁻¹ * r 0 = 1
    exact inv_mul_cancel₀ (ne_of_gt (hr 0))
  have hm : ∀ s, physicalObservation fn rn θ s = (K4Witness.observations s : ℝ) := by
    intro s
    exact (observations_scaled f r θ c hf hr hc s).trans
      ((hmatch s).trans (reference_sensor_observations s))
  obtain ⟨hgen,hθeq⟩ := normalized_seed_full_unique fn rn θ hfn hrn hθ hn hm
  have hscaled : c • generator f r = (1/3 : ℝ) • generator referenceForward referenceReverse :=
    (rateGenerator_scaled src dst f r c).symm.trans
      (hgen.trans (rateGenerator_scaled src dst referenceForward referenceReverse (1/3)))
  exact ⟨equality_after_scaling (generator referenceForward referenceReverse)
    (generator f r) (1/3) c (by norm_num) hc hscaled, hθeq⟩


end
end CXS6106n.K4FullInverse
