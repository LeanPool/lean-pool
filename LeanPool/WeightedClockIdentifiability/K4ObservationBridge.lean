/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.MatrixObservations
public import LeanPool.WeightedClockIdentifiability.PositiveResponse
public import LeanPool.WeightedClockIdentifiability.K4SeedUniqueness

/-!
# Exact physical K4 observations identify the seed transfer matrices

The final theorem uses positive real directional rates, a fixed positive
dilution, and equality to the actual 43 pinned sensor occupations. Physical
stationarity, response denominator nonvanishing, and the known incidence
factorizations are derived rather than assumed as coefficient premises.
-/

@[expose] public section

namespace CXS6106n.K4ObservationBridge

open Matrix
open CXS6106n.K4BranchCompleteness
open CXS6106n.K4SeedUniqueness
open CXS6106n.SparseDeterminants
open CXS6106n.ObservationSeparation


noncomputable section

/-- The tails of the six edges in the pinned orientation. -/
def src : Edge → Fin 4 := K4Witness.tail
/-- The heads of the six edges in the pinned orientation. -/
def dst : Edge → Fin 4 := K4Witness.head

/-- The vertex-by-edge incidence matrix for the pinned cell. -/
def incidence : Matrix (Fin 4) Edge ℝ := CXS61.PhysicalResponse.edgeIncidence src dst
/-- The edge-by-vertex matrix of signed forward and reverse rates. -/
def rateRows (forward reverse : Edge → ℝ) : Matrix Edge (Fin 4) ℝ :=
  CXS61.PhysicalResponse.edgeRateTranspose src dst forward reverse
/-- The full vertex generator with the pinned edge orientation. -/
def generator (forward reverse : Edge → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  CXS61.PhysicalResponse.rateGenerator src dst forward reverse

/-- The edge response through the normalized full generator. -/
def transferA (forward reverse : Edge → ℝ) : EdgeMatrix :=
  rateRows forward reverse * (CXS61.PhysicalResponse.normalized (generator forward reverse))⁻¹ *
    CXS61.PhysicalResponse.zeroRootRow incidence

/-- The edge response through the killed hidden generator. -/
def transferB (forward reverse : Edge → ℝ) : EdgeMatrix :=
  CXS61.PhysicalResponse.hiddenCols (rateRows forward reverse) *
    (CXS61.PhysicalResponse.killed (generator forward reverse))⁻¹ *
    CXS61.PhysicalResponse.hiddenRows incidence

/-- The coordinate embedding of hidden vertices into the full vertex set. -/
def embedHidden : Matrix (Fin 4) Star ℝ := fun v i => if v = i.succ then 1 else 0

theorem k4_sensor_support : ∀ i : Fin 3, ∃ e : Edge,
    (src e = 0 ∧ dst e = i.succ) ∨ (src e = i.succ ∧ dst e = 0) := by
  intro i
  refine ⟨K4BranchCompleteness.star i, Or.inl ?_⟩
  fin_cases i <;> norm_num [src, dst, K4Witness.tail, K4Witness.head, K4BranchCompleteness.star]

theorem hidden_incidence : CXS61.PhysicalResponse.hiddenRows incidence = U4 := by
  ext i e
  fin_cases i <;> fin_cases e <;>
    norm_num [CXS61.PhysicalResponse.hiddenRows, incidence, CXS61.PhysicalResponse.edgeIncidence,
      Matrix.submatrix, src, dst, K4Witness.tail, K4Witness.head, U4]

theorem zero_root_incidence : CXS61.PhysicalResponse.zeroRootRow incidence = embedHidden * U4 := by
  ext v e
  fin_cases v <;> fin_cases e <;>
    norm_num [CXS61.PhysicalResponse.zeroRootRow, incidence, CXS61.PhysicalResponse.edgeIncidence,
      src, dst, K4Witness.tail, K4Witness.head, embedHidden, U4,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Both physical transfer matrices factor through the actual known K4
incidence; these are conclusions about the supplied rates. -/
theorem physical_transfer_factorizations (forward reverse : Edge → ℝ) :
    (∃ C : Rows, transferA forward reverse = C * U4) ∧
    (∃ C : Rows, transferB forward reverse = C * U4) := by
  constructor
  · refine ⟨rateRows forward reverse *
      (CXS61.PhysicalResponse.normalized (generator forward reverse))⁻¹ * embedHidden, ?_⟩
    simp only [transferA, zero_root_incidence, Matrix.mul_assoc]
  · refine ⟨CXS61.PhysicalResponse.hiddenCols (rateRows forward reverse) *
      (CXS61.PhysicalResponse.killed (generator forward reverse))⁻¹, ?_⟩
    rw [transferB, hidden_incidence]

/-- Positive barriers have nonzero actual denominator pencil determinants.
The proof uses the actual controlled normalization determinant and determinant
update identity; it does not assume valid scalar response coefficients. -/
theorem positive_barrier_denominator (forward reverse b : Edge → ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) (hb : ∀ e, 0 < b e) :
    (1 + diagonal (fun e => b e - 1) * transferA forward reverse).det ≠ 0 := by
  have hbase := CXS61.PositiveResponse.rateGenerator_positive_sensor src dst forward reverse
    hf hr k4_sensor_support
  have hcontrolled := CXS61.PositiveResponse.rateGenerator_positive_sensor src dst
    (fun e => b e * forward e) (fun e => b e * reverse e)
    (fun e => mul_pos (hb e) (hf e)) (fun e => mul_pos (hb e) (hr e)) k4_sensor_support
  have hbaseDet := (CXS61.PositiveResponse.positive_generator_determinants _ hbase).1
  have hcontrolledDet := (CXS61.PositiveResponse.positive_generator_determinants _ hcontrolled).1
  have hupdate :
      (CXS61.PhysicalResponse.normalized (CXS61.PhysicalResponse.rateGenerator src dst
        (fun e => b e * forward e) (fun e => b e * reverse e))).det =
      (CXS61.PhysicalResponse.normalized (generator forward reverse)).det *
        (1 + diagonal (fun e => b e - 1) * transferA forward reverse).det := by
    rw [← CXS61.PhysicalResponse.symmetric_rate_barrier,
      CXS61.PhysicalResponse.generatorAt_update, CXS61.PhysicalResponse.normalized_update]
    exact CXS61.PhysicalResponse.det_barrier_update _ _ _ _ hbaseDet
  intro hz
  apply hcontrolledDet
  rw [hupdate, hz, mul_zero]

theorem singleton_barrier_positive (e : Edge) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, 0 < 1 + singletonIncrement e d i := by
  intro i
  unfold singletonIncrement
  split_ifs <;> linarith

theorem pair_barrier_positive (e f : Edge) (d : ℝ) (hd : 0 ≤ d) :
    ∀ i, 0 < 1 + pairIncrement e f d i := by
  intro i
  unfold pairIncrement
  split_ifs <;> linarith

theorem physical_denominators (forward reverse : Edge → ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) :
    MatrixObservations.Denominators (fun e f : Edge => e ≠ f) (transferA forward reverse) := by
  constructor
  · intro e d hd
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    have h := positive_barrier_denominator forward reverse
      (fun i => 1 + singletonIncrement e d i) hf hr (singleton_barrier_positive e d hd')
    simpa only [add_sub_cancel_left] using h
  · intro e f _hef d hd
    have hd' : 0 ≤ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    have h := positive_barrier_denominator forward reverse
      (fun i => 1 + pairIncrement e f d i) hf hr (pair_barrier_positive e f d hd')
    simpa only [add_sub_cancel_left] using h


/-- The pinned increments over a coefficient ring, for exact rational verification. -/
def protocolIncrementTable (K : Type*) [CommRing K] : Fin 43 → Edge → K :=
  ![(fun _ => 0),
    (singletonIncrement 0 1),
    (singletonIncrement 0 2),
    (singletonIncrement 1 1),
    (singletonIncrement 1 2),
    (singletonIncrement 2 1),
    (singletonIncrement 2 2),
    (singletonIncrement 3 1),
    (singletonIncrement 3 2),
    (singletonIncrement 4 1),
    (singletonIncrement 4 2),
    (singletonIncrement 5 1),
    (singletonIncrement 5 2),
    (pairIncrement 0 1 1),
    (pairIncrement 0 1 2),
    (pairIncrement 0 2 1),
    (pairIncrement 0 2 2),
    (pairIncrement 0 3 1),
    (pairIncrement 0 3 2),
    (pairIncrement 0 4 1),
    (pairIncrement 0 4 2),
    (pairIncrement 0 5 1),
    (pairIncrement 0 5 2),
    (pairIncrement 1 2 1),
    (pairIncrement 1 2 2),
    (pairIncrement 1 3 1),
    (pairIncrement 1 3 2),
    (pairIncrement 1 4 1),
    (pairIncrement 1 4 2),
    (pairIncrement 1 5 1),
    (pairIncrement 1 5 2),
    (pairIncrement 2 3 1),
    (pairIncrement 2 3 2),
    (pairIncrement 2 4 1),
    (pairIncrement 2 4 2),
    (pairIncrement 2 5 1),
    (pairIncrement 2 5 2),
    (pairIncrement 3 4 1),
    (pairIncrement 3 4 2),
    (pairIncrement 3 5 1),
    (pairIncrement 3 5 2),
    (pairIncrement 4 5 1),
    (pairIncrement 4 5 2)]

/-- The pinned 43-setting experiment, expressed as actual barrier increments. -/
def protocolIncrement : Fin 43 → Edge → ℝ := protocolIncrementTable ℝ

/-- The pinned rate multipliers at a setting, cast to the reals. -/
def multipliers (s : Fin 43) (e : Edge) : ℝ := (K4Witness.controls s e : ℝ)
/-- The pinned reading at a setting divided by the pinned baseline reading. -/
def sourceRatio (s : Fin 43) : ℝ :=
  (K4Witness.observations s : ℝ) / (K4Witness.observations 0 : ℝ)

/-- The index of a singleton at multiplier 2 or 3, selected by the bit. -/
def singletonSetting (e : Edge) (b : Bool) : Fin 43 :=
  ⟨1 + 2 * e.val + (if b then 1 else 0),
    Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ e.isLt)) 1)
        (if h : b = true then (ite_eq_left h).trans_le (Nat.le_refl 1)
          else (ite_eq_right h).trans_le (Nat.zero_le 1)))
      (Nat.lt_succ_of_le (Nat.le_add_right 12 30))⟩

/-- The setting index for a pair and multiplier, with diagonal entries mapped to 0. -/
def pairSetting (e f : Edge) (b : Bool) : Fin 43 :=
  if b then
    ![![0, 14, 16, 18, 20, 22],
     ![14, 0, 24, 26, 28, 30],
     ![16, 24, 0, 32, 34, 36],
     ![18, 26, 32, 0, 38, 40],
     ![20, 28, 34, 38, 0, 42],
     ![22, 30, 36, 40, 42, 0]] e f
  else
    ![![0, 13, 15, 17, 19, 21],
     ![13, 0, 23, 25, 27, 29],
     ![15, 23, 0, 31, 33, 35],
     ![17, 25, 31, 0, 37, 39],
     ![19, 27, 33, 37, 0, 41],
     ![21, 29, 35, 39, 41, 0]] e f

theorem multipliers_positive : ∀ s e, 0 < multipliers s e := by
  intro s e
  change (0 : ℝ) < (K4Witness.controls s e : ℝ)
  exact_mod_cast K4Witness.controls_positive s e

theorem baseline_multipliers : multipliers 0 = fun _ => 1 := by
  ext e
  fin_cases e <;> norm_num [multipliers, K4Witness.controls]

private theorem cast_protocolIncrementTable (s : Fin 43) (e : Edge) :
    (protocolIncrementTable ℚ s e : ℝ) = protocolIncrement s e := by
  fin_cases s <;>
    simp [protocolIncrement, protocolIncrementTable, singletonIncrement, pairIncrement,
      apply_ite ((↑) : ℚ → ℝ)]

private theorem protocol_is_actual_rat :
    ∀ s e, K4Witness.controls s e - 1 = protocolIncrementTable ℚ s e := by
  decide +kernel

theorem protocol_is_actual (s : Fin 43) :
    (fun e => multipliers s e - 1) = protocolIncrement s := by
  funext e
  rw [← cast_protocolIncrementTable, ← protocol_is_actual_rat, Rat.cast_sub, Rat.cast_one]
  rfl

theorem protocol_singleton (e : Edge) (b : Bool) :
    protocolIncrement (singletonSetting e b) = singletonIncrement e (if b then 2 else 1) := by
  fin_cases e <;> cases b <;> rfl

private theorem protocol_pair_rat :
    ∀ e f b, e ≠ f → ∀ i,
      protocolIncrementTable ℚ (pairSetting e f b) i =
        pairIncrement e f (if b then (2 : ℚ) else 1) i := by
  decide +kernel

theorem protocol_pair (e f : Edge) (b : Bool) (hef : e ≠ f) :
    protocolIncrement (pairSetting e f b) = pairIncrement e f (if b then 2 else 1) := by
  funext i
  rw [← cast_protocolIncrementTable, protocol_pair_rat e f b hef]
  cases b <;> simp [pairIncrement, apply_ite ((↑) : ℚ → ℝ)]

theorem protocol_singleton1 (e : Edge) :
    protocolIncrement (singletonSetting e false) = singletonIncrement e 1 := by
  simpa using protocol_singleton e false

theorem protocol_singleton2 (e : Edge) :
    protocolIncrement (singletonSetting e true) = singletonIncrement e 2 := by
  simpa using protocol_singleton e true

theorem protocol_pair1 (e f : Edge) (hef : e ≠ f) :
    protocolIncrement (pairSetting e f false) = pairIncrement e f 1 := by
  simpa using protocol_pair e f false hef

theorem protocol_pair2 (e f : Edge) (hef : e ≠ f) :
    protocolIncrement (pairSetting e f true) = pairIncrement e f 2 := by
  simpa using protocol_pair e f true hef

/-- Both determinant pencils reproduce the actual pinned stationary sensor
ratios at every baseline/singleton/pair setting. Only sparse determinant
identities are used for the finite arithmetic, rather than unproved response
coefficient equality. -/
theorem seed_protocol_response (s : Fin 43) :
    MatrixObservations.response seedA seedB (protocolIncrement s) = sourceRatio s := by
  fin_cases s <;>
    norm_num [protocolIncrement, protocolIncrementTable,
      MatrixObservations.response, singleton_det, pair_det,
      seedA, seedB, Matrix.map, K4Witness.A, K4Witness.B,
      sourceRatio, K4Witness.observations]

theorem seed_denominators : MatrixObservations.Denominators
    (fun e f : Edge => e ≠ f) seedA := by
  constructor
  · intro e d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> fin_cases e <;>
      norm_num [singleton_det, seedA, Matrix.map, K4Witness.A]
  · intro e f hef d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> fin_cases e <;> fin_cases f
    all_goals try contradiction
    all_goals norm_num [pair_det, seedA, Matrix.map, K4Witness.A]

theorem seed_nonflat : NonflatTable (fun e f : Edge => e ≠ f)
    (MatrixObservations.table seedA seedB) := by
  constructor
  · intro e
    change MatrixObservations.response seedA seedB (singletonIncrement e 1) ≠
      MatrixObservations.response seedA seedB (singletonIncrement e 2)
    rw [← protocol_singleton1 e, ← protocol_singleton2 e,
      seed_protocol_response, seed_protocol_response]
    fin_cases e <;> norm_num [sourceRatio, singletonSetting, K4Witness.observations]
  · intro e f hef
    change MatrixObservations.response seedA seedB (pairIncrement e f 1) ≠
      MatrixObservations.response seedA seedB (pairIncrement e f 2)
    rw [← protocol_pair1 e f hef, ← protocol_pair2 e f hef,
      seed_protocol_response, seed_protocol_response]
    fin_cases e <;> fin_cases f
    all_goals try contradiction
    all_goals norm_num [sourceRatio, pairSetting, K4Witness.observations]

/-- A fixed positive dilution multiplies the actual unique stationary sensor
law of the controlled physical generator. It is not a determinant definition. -/
def physicalObservation (forward reverse : Edge → ℝ) (θ : ℝ) (s : Fin 43) : ℝ :=
  θ * CXS61.PositiveResponse.positiveLaw
    (generator (fun e => multipliers s e * forward e) (fun e => multipliers s e * reverse e)) 0

theorem physical_baseline (forward reverse : Edge → ℝ) (θ : ℝ) :
    physicalObservation forward reverse θ 0 =
      θ * CXS61.PositiveResponse.positiveLaw (generator forward reverse) 0 := by
  simp [physicalObservation, baseline_multipliers]

/-- Equality of all 43 actual occupations implies matching determinant
responses. Baseline normalization removes the independent dilution. -/
theorem physical_observations_match_responses (forward reverse : Edge → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) (hθ : 0 < θ)
    (hmatch : ∀ s, physicalObservation forward reverse θ s = (K4Witness.observations s : ℝ)) :
    ∀ s, MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
      (protocolIncrement s) = MatrixObservations.response seedA seedB (protocolIncrement s) := by
  intro s
  have hphysical := CXS61.PositiveResponse.positive_edge_response src dst forward reverse
    (multipliers s) θ hf hr (multipliers_positive s) hθ k4_sensor_support
  change physicalObservation forward reverse θ s /
    (θ * CXS61.PositiveResponse.positiveLaw (generator forward reverse) 0) =
      MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
        (fun e => multipliers s e - 1) at hphysical
  rw [← physical_baseline, hmatch s, hmatch 0, protocol_is_actual] at hphysical
  exact hphysical.symm.trans (seed_protocol_response s).symm

/-- Every positive real K4 competitor, with its own fixed positive dilution,
that matches all 43 actual pinned seed occupations has exactly the seed's two
physical transfer matrices. Invariant matching, denominator validity, and
cycle-kernel factorization are conclusions of this proof, not premises.
-/
theorem positive_seed_observations_transfer_unique
    (forward reverse : Edge → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) (hθ : 0 < θ)
    (hmatch : ∀ s, physicalObservation forward reverse θ s = (K4Witness.observations s : ℝ)) :
    transferA forward reverse = seedA ∧ transferB forward reverse = seedB := by
  have hprotocol := physical_observations_match_responses forward reverse θ hf hr hθ hmatch
  have hs1 : ∀ e,
      MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
        (singletonIncrement e 1) =
      MatrixObservations.response seedA seedB (singletonIncrement e 1) := by
    intro e
    simpa only [protocol_singleton1] using hprotocol (singletonSetting e false)
  have hs2 : ∀ e,
      MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
        (singletonIncrement e 2) =
      MatrixObservations.response seedA seedB (singletonIncrement e 2) := by
    intro e
    simpa only [protocol_singleton2] using hprotocol (singletonSetting e true)
  have hp1 : ∀ e f, e ≠ f →
      MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
        (pairIncrement e f 1) = MatrixObservations.response seedA seedB (pairIncrement e f 1) := by
    intro e f hef
    simpa only [protocol_pair1 e f hef] using hprotocol (pairSetting e f false)
  have hp2 : ∀ e f, e ≠ f →
      MatrixObservations.response (transferA forward reverse) (transferB forward reverse)
        (pairIncrement e f 2) = MatrixObservations.response seedA seedB (pairIncrement e f 2) := by
    intro e f hef
    simpa only [protocol_pair2 e f hef] using hprotocol (pairSetting e f true)
  have hinv := MatrixObservations.observations_determine_invariants
    (fun e f : Edge => e ≠ f) (fun _ _ hef => hef)
    seedA seedB (transferA forward reverse) (transferB forward reverse)
    seed_denominators (physical_denominators forward reverse hf hr) hs1 hs2 hp1 hp2 seed_nonflat
  have hmA : Matches dataA (transferA forward reverse) := by
    constructor
    · intro e
      exact (hinv.1 e).1
    · intro e f hef
      exact (hinv.2 e f hef).2.2.1
  have hmB : Matches dataB (transferB forward reverse) := by
    constructor
    · intro e
      exact (hinv.1 e).2
    · intro e f hef
      exact (hinv.2 e f hef).2.2.2
  obtain ⟨hfA, hfB⟩ := physical_transfer_factorizations forward reverse
  exact both_seed_matrices_unique _ _ hmA hmB hfA hfB

/-- The actual twelve pinned physical rates, embedded from ℚ into ℝ. -/
def referenceForward (e : Edge) : ℝ :=
  (K4Witness.rates ⟨2 * e.val,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ e.isLt))
      (Nat.lt_succ_of_le (Nat.le_succ 10))⟩ : ℝ)

/-- The reference reverse rate on each edge, cast from the pinned prime table. -/
def referenceReverse (e : Edge) : ℝ :=
  (K4Witness.rates ⟨2 * e.val + 1,
    Nat.lt_succ_of_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ e.isLt)) 1)⟩ : ℝ)

theorem reference_rates_positive :
    (∀ e, 0 < referenceForward e) ∧ (∀ e, 0 < referenceReverse e) := by
  constructor <;> intro e <;> fin_cases e <;>
    norm_num [referenceForward, referenceReverse, K4Witness.rates]

theorem reference_incidence_cast : incidence = K4Witness.Ufull.map (Rat.castHom ℝ) := by
  ext v e
  fin_cases v <;> fin_cases e <;>
    norm_num [incidence, CXS61.PhysicalResponse.edgeIncidence, src, dst,
      K4Witness.tail, K4Witness.head, K4Witness.Ufull, Matrix.map]

theorem reference_rate_rows_cast :
    rateRows referenceForward referenceReverse = K4Witness.Vt.map (Rat.castHom ℝ) := by
  ext e v
  fin_cases e <;> fin_cases v <;>
    norm_num [rateRows, CXS61.PhysicalResponse.edgeRateTranspose, src, dst,
      K4Witness.tail, K4Witness.head, referenceForward, referenceReverse,
      K4Witness.rates, K4Witness.Vt, Matrix.map]

/-- The actual controlled real seed generator is the field embedding of the
separately verified rational generator, with both directional rates controlled. -/
theorem reference_controlled_generator (s : Fin 43) :
    generator (fun e => multipliers s e * referenceForward e)
      (fun e => multipliers s e * referenceReverse e) =
    (K4Witness.L (K4Witness.controls s)).map (Rat.castHom ℝ) := by
  rw [generator, ← CXS61.PhysicalResponse.symmetric_rate_barrier]
  change incidence * diagonal (multipliers s) * rateRows referenceForward referenceReverse = _
  rw [reference_incidence_cast, reference_rate_rows_cast]
  ext i j
  simp [K4Witness.L, Matrix.mul_apply, Matrix.map, Matrix.diagonal, multipliers]

/-- The exact pinned occupations are the actual unique positive normalized
stationary sensor occupations of the real seed generator. Stationarity and
normalization are transported from the rational physical witness, and real
uniqueness is supplied by PositiveResponse.
-/
theorem reference_sensor_observations (s : Fin 43) :
    physicalObservation referenceForward referenceReverse 1 s =
      (K4Witness.observations s : ℝ) := by
  let π : Fin 4 → ℝ := fun i => (K4Witness.probabilities s i : ℝ)
  have hstationary : CXS61.PhysicalResponse.IsNormalizedStationary
      (generator (fun e => multipliers s e * referenceForward e)
        (fun e => multipliers s e * referenceReverse e)) π := by
    constructor
    · rw [reference_controlled_generator]
      ext i
      have hc := RingHom.map_mulVec (Rat.castHom ℝ) (K4Witness.L (K4Witness.controls s))
        (K4Witness.probabilities s) i
      rw [congrFun (K4Witness.stationarity s) i] at hc
      simpa [π, Function.comp_def] using hc.symm
    · change (∑ i, (K4Witness.probabilities s i : ℝ)) = 1
      exact_mod_cast K4Witness.probabilities_normalized s
  have hpositive := CXS61.PositiveResponse.rateGenerator_positive_sensor src dst
    (fun e => multipliers s e * referenceForward e)
    (fun e => multipliers s e * referenceReverse e)
    (fun e => mul_pos (multipliers_positive s e) (reference_rates_positive.1 e))
    (fun e => mul_pos (multipliers_positive s e) (reference_rates_positive.2 e)) k4_sensor_support
  have he : π = CXS61.PositiveResponse.positiveLaw
      (generator (fun e => multipliers s e * referenceForward e)
        (fun e => multipliers s e * referenceReverse e)) :=
    (CXS61.PositiveResponse.positiveLaw_stationary_unique _ hpositive).2.2 π hstationary
  unfold physicalObservation
  rw [one_mul, ← he]
  change (K4Witness.probabilities s 0 : ℝ) = (K4Witness.observations s : ℝ)
  exact_mod_cast K4Witness.observations_match s

/-- The physical-to-physical formulation: matching the real seed's actual
43 stationary sensor readings, with the competitor's independent positive
dilution, forces its two physical transfer matrices to equal the seed ones. -/
theorem positive_real_seed_sensor_transfer_unique
    (forward reverse : Edge → ℝ) (θ : ℝ)
    (hf : ∀ e, 0 < forward e) (hr : ∀ e, 0 < reverse e) (hθ : 0 < θ)
    (hmatch : ∀ s, physicalObservation forward reverse θ s =
      physicalObservation referenceForward referenceReverse 1 s) :
    transferA forward reverse = seedA ∧ transferB forward reverse = seedB := by
  apply positive_seed_observations_transfer_unique forward reverse θ hf hr hθ
  intro s
  exact (hmatch s).trans (reference_sensor_observations s)

/-- The real seed's own physical transfer matrices equal the certified seed
matrices; this follows without assuming a cast identity for matrix inverses. -/
theorem reference_physical_transfers :
    transferA referenceForward referenceReverse = seedA ∧
    transferB referenceForward referenceReverse = seedB := by
  exact positive_real_seed_sensor_transfer_unique referenceForward referenceReverse 1
    reference_rates_positive.1 reference_rates_positive.2 (by norm_num) (fun _ => rfl)


end
end CXS6106n.K4ObservationBridge
