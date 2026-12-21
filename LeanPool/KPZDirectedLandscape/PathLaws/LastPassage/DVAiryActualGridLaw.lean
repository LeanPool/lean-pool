/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualGridGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonLimitGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual Airy grid and slab laws for the fixed padded melon limit. -/

@[expose] public section

open MeasureTheory
open Filter Topology
open Set
open ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeGridMixture
open PathLaws.LastPassage.DVAiryActualGridGibbs
open PathLaws.DL

namespace PathLaws.LastPassage.DVAiryActualGridLaw

/-- The simultaneous strict order in `melon_limit_topBlock_gibbs` implies the
legal grid condition of `legalObservationLaw` at every mesh node. -/
theorem legal_grid_of_strict_order (k ℓ : ℕ) (t : ℝ) (L : LineEnsemble)
    (h : ∀ s : ℝ, StrictAnti (fun i : ℕ => L i s)) :
    observations (2 * k) ℓ t L ∈ legalGrids k ℓ := by
  intro r i j hij
  exact h (meshTime t ℓ r) hij

/-- The grid projection of any simultaneously strictly ordered law has full mass
on `legalGrids`, as required by `map_legalObservationLaw`. -/
theorem ae_legal_grid (k ℓ : ℕ) (t : ℝ) (μ : Measure LineEnsemble)
    (h : ∀ᵐ L ∂μ, ∀ s : ℝ, StrictAnti (fun i : ℕ => L i s)) :
    ∀ᵐ L ∂μ, observations (2 * k) ℓ t L ∈ legalGrids k ℓ := by
  filter_upwards [h] with L hL
  exact legal_grid_of_strict_order k ℓ t L hL

/-- The single order-preserving cast used to identify the `m = 2*k - 1`
top-block rows of `melon_limit_topBlock_gibbs` with the actual `2*k` grid rows. -/
def actualGridRowCast (k : ℕ) (hk : 0 < k) :
    Fin ((2 * k - 1) + 1) ≃ Fin (2 * k) :=
  finCongr (by omega)

/-- The actual Gibbs input is Corwin--Hammond Proposition 3.7. Reindexing its
independent variance-two endpoint bridges by `actualGridRowCast` is the Lean
derivation of the corresponding free-product identity. -/
theorem actualGrid_freeBridgeProduct_cast {k : ℕ} (hk : 0 < k)
    {a b : ℝ} (hab : a < b) (x y : Fin (2 * k) → ℝ) :
    (Measure.pi fun i : Fin ((2 * k - 1) + 1) =>
      (brownianBridgeLaw hab (x (actualGridRowCast k hk i))
        (y (actualGridRowCast k hk i))
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))).map
      (fun z i => z ((actualGridRowCast k hk).symm i)) =
      Measure.pi fun i : Fin (2 * k) =>
        (brownianBridgeLaw hab (x i) (y i)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ)) := by
  let e := actualGridRowCast k hk
  have h := Measure.pi_map_piCongrLeft e
    (fun i : Fin (2 * k) =>
      (brownianBridgeLaw hab (x i) (y i)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ)))
  have hfun : (fun z i => z (e.symm i)) =
      (MeasurableEquiv.piCongrLeft (fun _ => C(Icc a b, ℝ)) e) := by
    funext z i
    rfl
  rw [hfun]
  exact h

/-- The strict ordering and lower wall condition is unchanged when the top-block
rows are reindexed by `actualGridRowCast`. This supplies the preimage used in
the Lean transport of the actual Gibbs law (Corwin--Hammond Proposition 3.7). -/
theorem actualGrid_conditioning_event_preimage {k : ℕ} (hk : 0 < k)
    {T : Type*} (z : Fin ((2 * k - 1) + 1) → T → ℝ) (wall : T → ℝ) :
    (∀ u, StrictAnti (fun i : Fin ((2 * k - 1) + 1) => z i u) ∧
      ∀ i, wall u < z i u) ↔
    (∀ u, StrictAnti (fun i : Fin (2 * k) =>
        z ((actualGridRowCast k hk).symm i) u) ∧
      ∀ i, wall u < z ((actualGridRowCast k hk).symm i) u) := by
  constructor
  · intro h u
    constructor
    · intro i j hij
      apply h u |>.1
      change i.val < j.val at hij
      exact hij
    · intro i
      exact h u |>.2 ((actualGridRowCast k hk).symm i)
  · intro h u
    constructor
    · intro i j hij
      have hij' : (actualGridRowCast k hk) i < (actualGridRowCast k hk) j := by
        change i.val < j.val
        exact hij
      have horder := (h u).1 hij'
      simpa using horder
    · intro i
      have hi := h u |>.2 ((actualGridRowCast k hk) i)
      simpa using hi

/-- Conditioning the actual top-block bridge product on the physical strict
order and wall event, then applying the cast permutation, gives the normalized
physical product at the actual rows. This is the exact normalized pushforward
step used to identify one cell with `gridCellLaw` (Corwin--Hammond Proposition
3.7 and the conditional law preceding DV (64)). The cast and event transport
are Lean derivations. -/
theorem actualGrid_normalizedCellLaw_cast {k : ℕ} (hk : 0 < k)
    {a b : ℝ} (hab : a < b) (x y : Fin (2 * k) → ℝ) (wall : Icc a b → ℝ)
    (hB : MeasurableSet {z : Fin (2 * k) → C(Icc a b, ℝ) |
      ∀ u, StrictAnti (fun i => z i u) ∧ ∀ i, wall u < z i u}) :
    let e := actualGridRowCast k hk
    let G := Measure.pi fun i : Fin ((2 * k - 1) + 1) =>
      (brownianBridgeLaw hab (x (e i)) (y (e i))
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))
    let A := {z : Fin ((2 * k - 1) + 1) → C(Icc a b, ℝ) |
      ∀ u, StrictAnti (fun i => z i u) ∧ ∀ i, wall u < z i u}
    let B := {z : Fin (2 * k) → C(Icc a b, ℝ) |
      ∀ u, StrictAnti (fun i => z i u) ∧ ∀ i, wall u < z i u}
    (ProbabilityTheory.cond G A).map (fun z i => z (e.symm i)) =
      ProbabilityTheory.cond
        (Measure.pi fun i : Fin (2 * k) =>
          (brownianBridgeLaw hab (x i) (y i)
            (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))) B := by
  intro e G A B
  have hmap : G.map (fun z i => z (e.symm i)) =
      Measure.pi fun i : Fin (2 * k) =>
        (brownianBridgeLaw hab (x i) (y i)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ)) := by
    exact actualGrid_freeBridgeProduct_cast hk hab x y
  have hmeas : Measurable (fun z : Fin ((2 * k - 1) + 1) → C(Icc a b, ℝ) =>
      fun i => z (e.symm i)) := by
    exact (MeasurableEquiv.piCongrLeft (fun _ => C(Icc a b, ℝ)) e).measurable
  have hpre : (fun z : Fin ((2 * k - 1) + 1) → C(Icc a b, ℝ) =>
      fun i => z (e.symm i)) ⁻¹' B = A := by
    ext z
    change (∀ u, StrictAnti (fun i => z (e.symm i) u) ∧
      ∀ i, wall u < z (e.symm i) u) ↔ _
    exact (actualGrid_conditioning_event_preimage hk (fun i u => z i u) wall).symm
  rw [← hpre, map_cond_preimage G (fun z i => z (e.symm i)) hmeas B hB]
  rw [hmap]

/-- The cast normalized bridge law is the physical cell law at the actual
observation, using `measurableSet_gridCellEvent` for the conditional law
preceding DV (64). -/
theorem actualGrid_normalizedCellLaw_observation {k ℓ : ℕ} (hk : 0 < k)
    (hℓ : 0 < ℓ) (t : ℝ) (ht : 0 < t) (r : Fin ℓ) (L : LineEnsemble) :
    let hab : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
    let e := actualGridRowCast k hk
    let h := gridObservation k ℓ t L
    let G := Measure.pi fun i : Fin ((2 * k - 1) + 1) =>
      (brownianBridgeLaw hab (h.1 (e i) r.castSucc) (h.1 (e i) r.succ)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc
          (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    let A := {z : Fin ((2 * k - 1) + 1) → C(Icc
        (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) |
      ∀ u, StrictAnti (fun i => z i u) ∧
        ∀ i, h.2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u}
    (ProbabilityTheory.cond G A).map (fun z i => z (e.symm i)) =
      gridCellLaw t ht hℓ h r := by
  dsimp only
  let hab : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
  let h := gridObservation k ℓ t L
  -- The fixed-observation section of the compact strict-comparison event is measurable.
  have hB := (measurableSet_gridCellEvent (k := k) t ht hℓ r).preimage
    (measurable_const.prodMk measurable_id : Measurable (fun z => (h, z)))
  -- Transport the normalized law, then unfold the literal physical cell law.
  have hh := actualGrid_normalizedCellLaw_cast hk (a := meshTime t ℓ r.castSucc)
    (b := meshTime t ℓ r.succ) hab
    (fun i => h.1 i r.castSucc) (fun i => h.1 i r.succ)
    (fun u => h.2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val)
    (by simpa only [gridCellEvent, preimage_ofPred_eq] using hB)
  simpa only [gridCellLaw, gridCellRestrictedLaw, ProbabilityTheory.cond,
    Measure.restrict_apply_univ] using hh

variable (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ s : ℝ,
      StrictAnti (fun i : ℕ => L i s))

include hpad hQ hstrict in
/-- The transfer of the single-cell input in Corwin--Hammond Proposition 3.7
to the actual grid cell, using the exterior observation and the row-cast
transport proved above. -/
private theorem actualGrid_cell_condDistrib {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 0 < t) (r : Fin ℓ) :
    let E := exteriorObservation 0 (2 * k - 1) (meshTime t ℓ r.castSucc)
      (meshTime t ℓ r.succ)
    ∀ᵐ L ∂(P : Measure LineEnsemble), condDistrib (fun L => gridCells k ℓ t L r) E
      (P : Measure LineEnsemble) (E L) = gridCellLaw t ht hℓ (gridObservation k ℓ t L) r := by
  classical
  let μ := (P : Measure LineEnsemble)
  let a := meshTime t ℓ r.castSucc
  let b := meshTime t ℓ r.succ
  let m := 2 * k - 1
  let E := exteriorObservation 0 m a b
  let O := exteriorPathObservation 0 m a b
  let U := interiorRestriction 0 m a b
  let Y := fun L => gridCells k ℓ t L r
  let H := gridObservation k ℓ t
  let C := MeasurableEquiv.piCongrLeft (fun _ => C(Icc a b, ℝ)) (actualGridRowCast k hk)
  have hab : a < b := meshTime_lt t ht ℓ hℓ r
  have hE : Measurable E := measurable_iff_comap_le.mpr
    (lineEnsembleExterior_eq_comap 0 m a b ▸ lineEnsembleExterior_le 0 m a b)
  have hO : Measurable O := measurable_exteriorPathObservation 0 m a b
  have hU : Measurable U := measurable_interiorRestriction 0 m a b
  have hY : Measurable Y := (measurable_pi_apply r).comp (measurable_gridCells k ℓ t)
  have hYeq (L : LineEnsemble) : Y L = C (U L) := by
    funext i
    change (L i.val).restrict (Icc a b) = (L (0 + i.val)).restrict (Icc a b)
    rw [Nat.zero_add]
  -- The shared observation uses only data exterior to this cell.
  have hH : Measurable[lineEnsembleExterior 0 m a b, inferInstance] H :=
    measurable_gridObservation_exterior k ℓ t ht.le hk r
  rw [lineEnsembleExterior_eq_comap] at hH
  obtain ⟨f, hf, hfac⟩ := hH.exists_eq_measurable_comp
  let J := (gridCellKernel (k := k) t ht hℓ r).comap f hf
  obtain ⟨K, hK, hliteral, hjoint, _⟩ := melon_limit_topBlock_gibbs Q hpad P hQ hstrict m hab
  -- Identify the cell law by casting the literal bridge product and avoidance event.
  have hcast : ∀ᵐ L ∂μ, (K (O L)).map C = J (E L) := by
    filter_upwards [hliteral] with L hL
    rw [Kernel.comap_apply, ← show H L = f (E L) from congrFun hfac L,
      gridCellKernel_apply, hL.2]
    have hm : m + 1 = 2 * k := by dsimp [m]; omega
    have hwall (u : Icc a b) :
        (H L).2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val =
          L (m + 1) u.val := by
      rw [hm]
      rfl
    let G := Measure.pi fun i : Fin (m + 1) =>
      (brownianBridgeLaw hab (L i.val a) (L i.val b)
        (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc a b, ℝ))
    let A := {z : Fin (m + 1) → C(Icc a b, ℝ) |
      (∀ i u, L (m + 1) u.val < z i u) ∧ ∀ u, StrictAnti (fun i => z i u)}
    let B := {z : Fin (m + 1) → C(Icc a b, ℝ) |
      ∀ u, StrictAnti (fun i => z i u) ∧ ∀ i,
        (H L).2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u}
    have hBA : B = A := by
      ext z
      change (∀ u, StrictAnti (fun i => z i u) ∧ ∀ i,
        (H L).2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u) ↔
        (∀ i u, L (m + 1) u.val < z i u) ∧ ∀ u, StrictAnti (fun i => z i u)
      simp only [hwall]
      exact ⟨fun h => ⟨fun i u => (h u).2 i, fun u => (h u).1⟩,
        fun h u => ⟨h.2 u, fun i => h.1 i u⟩⟩
    have hp : (ProbabilityTheory.cond G B).map C = gridCellLaw t ht hℓ (H L) r :=
      actualGrid_normalizedCellLaw_observation hk hℓ t ht r L
    rw [hBA] at hp
    exact hp
  -- Test rectangles using the common exterior field and the cast preimage.
  have hJ : μ.map (fun L => (E L, Y L)) = μ.map E ⊗ₘ J := by
    apply Measure.ext_prod
    intro S T hS hT
    have hfield : MeasurableSet[lineEnsembleExterior 0 m a b] (E ⁻¹' S) := by
      rw [lineEnsembleExterior_eq_comap]
      exact ⟨S, hS, rfl⟩
    rw [lineEnsembleExterior_eq_comap_exteriorPathObservation] at hfield
    obtain ⟨A, hA, hAeq⟩ := MeasurableSpace.measurableSet_comap.mp hfield
    have hB := C.measurable hT
    -- The exterior event and the cast cell event have the same ensemble pullbacks.
    have hpre : (fun L => (E L, Y L)) ⁻¹' (S ×ˢ T) =
        (fun L => (O L, U L)) ⁻¹' (A ×ˢ (C ⁻¹' T)) := by
      ext L
      change (L ∈ E ⁻¹' S ∧ Y L ∈ T) ↔ (L ∈ O ⁻¹' A ∧ C (U L) ∈ T)
      rw [hAeq, hYeq]
    rw [Measure.map_apply (hE.prodMk hY) (hS.prod hT), hpre,
      ← Measure.map_apply (hO.prodMk hU) (hA.prod hB), hjoint,
      Measure.compProd_apply_prod hA hB, Measure.compProd_apply_prod hS hT,
      ← lintegral_indicator hA, ← lintegral_indicator hS,
      lintegral_map ((K.measurable_coe hB).indicator hA) hO,
      lintegral_map ((J.measurable_coe hT).indicator hS) hE]
    apply lintegral_congr_ae
    filter_upwards [hcast] with L hL
    have hevent : O L ∈ A ↔ E L ∈ S := Set.ext_iff.mp hAeq L
    have hmass : K (O L) (C ⁻¹' T) = J (E L) T := by
      rw [← Measure.map_apply C.measurable hT, hL]
    by_cases h : E L ∈ S
    · rw [indicator_of_mem (hevent.mpr h), indicator_of_mem h, hmass]
    · rw [indicator_of_notMem (hevent.not.mpr h), indicator_of_notMem h]
  -- Pull conditional-distribution uniqueness back to the original ensemble.
  filter_upwards [ae_of_ae_map hE.aemeasurable
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hE hY hJ)] with L hL
  rw [hL, Kernel.comap_apply, ← show H L = f (E L) from congrFun hfac L,
    gridCellKernel_apply]

include hpad hQ hstrict in
/-- The grid assertion is DV (62), lines 2134--2138. The proof derives it from
the transferred single-cell input `actualGrid_cell_condDistrib` by the cellwise
product argument `grid_gibbs_of_cell_condDistrib`. -/
theorem parabolicAiry_grid_joint {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 0 < t) :
    (P : Measure LineEnsemble).map (fun L => (gridObservation k ℓ t L, gridCells k ℓ t L)) =
        (P : Measure LineEnsemble).map (gridObservation k ℓ t) ⊗ₘ gridKernel (k := k) t ht hℓ ∧
      condDistrib (gridCells k ℓ t) (gridObservation k ℓ t) (P : Measure LineEnsemble)
        =ᵐ[(P : Measure LineEnsemble).map (gridObservation k ℓ t)] gridKernel (k := k) t ht hℓ := by
  -- Iterate the single-cell exterior laws on the same ensemble.
  exact grid_gibbs_of_cell_condDistrib hk hℓ t ht P
    (actualGrid_cell_condDistrib Q hpad P hQ hstrict hk hℓ t ht)

open AiryBridgeCellGluing AiryBridgeConcatenatedLaw

/-- The endpoint-compatible cell families on which `concatenateRows` glues the
physical cells (DOV Definition D:bridge-rep). -/
def matchingGridCells (k ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Set ((r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  {f | ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => f r i))}

private theorem measurableSet_matchingGridCells (k ℓ : ℕ) (t : ℝ)
    (ht : 0 < t) (hℓ : 0 < ℓ) : MeasurableSet (matchingGridCells k ℓ t ht hℓ) := by
  have heq : matchingGridCells k ℓ t ht hℓ = ⋂ i : Fin (2 * k),
      {f | PathLaws.Compatible (cell t ℓ) (physicalCells t ht ℓ hℓ (fun r => f r i))} := by
    ext f
    simp only [matchingGridCells, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => compatible_of_adjacentMatching t ht ℓ hℓ _ (h i),
      fun h i r s _ u hr hs _ => h i r s u hr hs⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  let (r : Fin ℓ) : CompactSpace (cell t ℓ r) :=
    isCompact_iff_compactSpace.mp (isClosed_cell t ℓ r).isCompact
  exact (PathLaws.isClosed_compatible (cell t ℓ)).measurableSet.preimage
    ((measurable_physicalCells t ht ℓ hℓ).comp
      (Measurable.of_eval fun r => (measurable_pi_apply i).comp (measurable_pi_apply r)))

private theorem gridCells_mem_matchingGridCells (k ℓ : ℕ) (t : ℝ)
    (ht : 0 < t) (hℓ : 0 < ℓ) (L : LineEnsemble) :
    gridCells k ℓ t L ∈ matchingGridCells k ℓ t ht hℓ := by
  intro i r s _ x hr hs _
  rfl

include hpad hQ hstrict in
/-- The top slab law preceding DV (64) is the pushforward of the joint grid law
by `concatenateRows` on adjacent-matching cells (DOV Definition D:bridge-rep). -/
theorem parabolicAiry_grid_slab {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 0 < t) :
    ∃ glue : ((r : Fin ℓ) → Fin (2 * k) →
        C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) →
        (Fin (2 * k) → C(Icc 0 t, ℝ)),
      Measurable glue ∧
      (∀ (f) (hf : f ∈ matchingGridCells k ℓ t ht hℓ),
        glue f = concatenateRows (2 * k) t ht ℓ hℓ ⟨fun i r => f r i, hf⟩) ∧
      let H := gridObservation k ℓ t
      let slab := fun (L : LineEnsemble) (i : Fin (2 * k)) => (L i.val).restrict (Icc 0 t)
      let J := (gridKernel (k := k) t ht hℓ).map glue
      (P : Measure LineEnsemble).map (fun L => (H L, slab L)) =
          (P : Measure LineEnsemble).map H ⊗ₘ J ∧
        condDistrib slab H (P : Measure LineEnsemble) =ᵐ[(P : Measure LineEnsemble).map H] J := by
  classical
  let M := matchingGridCells k ℓ t ht hℓ
  let g : M → Fin (2 * k) → C(Icc 0 t, ℝ) :=
    fun f => concatenateRows (2 * k) t ht ℓ hℓ ⟨fun i r => f.val r i, f.property⟩
  have htranspose : Measurable (fun (f : M) (i : Fin (2 * k)) (r : Fin ℓ) => f.val r i) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro r
    exact (measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_subtype_coe)
  have hg : Measurable g :=
    (measurable_concatenateRows (2 * k) t ht ℓ hℓ).comp htranspose.subtype_mk
  -- Extend the measurable concatenation from its matching subtype for kernel mapping.
  let glue := Function.extend (Subtype.val : M → _) g (fun _ => 0)
  have hglue : Measurable glue :=
    (MeasurableEmbedding.subtype_coe (measurableSet_matchingGridCells k ℓ t ht
      hℓ)).measurable_extend
      hg measurable_const
  have hrec (f) (hf : f ∈ M) :
      glue f = concatenateRows (2 * k) t ht ℓ hℓ ⟨fun i r => f r i, hf⟩ :=
    Subtype.val_injective.extend_apply g _ ⟨f, hf⟩
  refine ⟨glue, hglue, hrec, ?_⟩
  let H := gridObservation k ℓ t
  let Y := gridCells k ℓ t
  let slab := fun (L : LineEnsemble) (i : Fin (2 * k)) => (L i.val).restrict (Icc 0 t)
  have hH : Measurable H := measurable_gridObservation k ℓ t
  have hY : Measurable Y := measurable_gridCells k ℓ t
  -- On actual paths, all cell restrictions agree with the slab on their overlaps.
  have hslab : slab = glue ∘ Y := by
    funext L i
    rw [Function.comp_apply, hrec _ (gridCells_mem_matchingGridCells k ℓ t ht hℓ L)]
    ext x
    obtain ⟨r, hr⟩ := mem_iUnion.mp
      (show x ∈ ⋃ r, cell t ℓ r by rw [cell_cover t ℓ hℓ]; exact mem_univ x)
    symm
    exact concatenate_apply t ht ℓ hℓ _ r ⟨x, hr⟩
  have hjoint := (parabolicAiry_grid_joint Q hpad P hQ hstrict hk hℓ t ht).1
  -- Map the second coordinate and apply uniqueness once more on the slab.
  have hj : (P : Measure LineEnsemble).map (fun L => (H L, slab L)) =
      (P : Measure LineEnsemble).map H ⊗ₘ (gridKernel (k := k) t ht hℓ).map glue := by
    rw [hslab, Measure.compProd_map hglue, ← hjoint,
      Measure.map_map (measurable_id.prodMap hglue) (hH.prodMk hY)]
    rfl
  refine ⟨hj, condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hH ?_ hj⟩
  change Measurable slab
  rw [hslab]
  exact hglue.comp hY

/-- For the observation in DV (62), this set requires ordered mesh values and
bottom endpoints strictly above the observed lower row. -/
def legalGridObservations {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (t : ℝ) (ht : 0 < t) :
    Set ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc 0 t, ℝ)) :=
  {h | h.1 ∈ legalGrids k ℓ ∧ ∀ j,
    h.2 (meshNode t ht ℓ hℓ j) < h.1 ⟨2 * k - 1, by omega⟩ j}

private theorem measurableSet_legalGridObservations {k ℓ : ℕ} (hk : 0 < k)
    (hℓ : 0 < ℓ) (t : ℝ) (ht : 0 < t) :
    MeasurableSet (legalGridObservations hk hℓ t ht) := by
  change MeasurableSet (Prod.fst ⁻¹' legalGrids k ℓ ∩
    {h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc 0 t, ℝ) |
      ∀ j, h.2 (meshNode t ht ℓ hℓ j) < h.1 ⟨2 * k - 1, by omega⟩ j})
  apply (measurable_fst (measurableSet_legalGrids k ℓ)).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt
    ((ContinuousMap.measurable_eval (meshNode t ht ℓ hℓ j)).comp measurable_snd)
    ((measurable_pi_apply j).comp ((measurable_pi_apply _).comp measurable_fst))

include hstrict in
/-- Simultaneous strict order gives full mass to the DV (62) legal observations.
Projecting their subtype law to the endpoint grid gives `legalObservationLaw`
(DOV Definition D:bridge-rep). -/
theorem parabolicAiry_grid_legal {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 0 < t) :
    let S := legalGridObservations hk hℓ t ht
    let ν := (P : Measure LineEnsemble).map (gridObservation k ℓ t)
    ν S = 1 ∧
      (ν.comap (Subtype.val : S → _)).map
        (fun h : S => (⟨h.val.1, h.property.1⟩ : legalGrids k ℓ)) =
          legalObservationLaw k ℓ t (P : Measure LineEnsemble) := by
  let S := legalGridObservations hk hℓ t ht
  let H := gridObservation k ℓ t
  let ν := (P : Measure LineEnsemble).map H
  have hH : Measurable H := measurable_gridObservation k ℓ t
  have hS : MeasurableSet S := measurableSet_legalGridObservations hk hℓ t ht
  -- Strict order holds at every node for the pins and the lower row together.
  have hlegal : ∀ᵐ L ∂(P : Measure LineEnsemble), H L ∈ S := by
    filter_upwards [hstrict] with L hL
    exact ⟨legal_grid_of_strict_order k ℓ t L hL,
      fun j => hL (meshTime t ℓ j) (show 2 * k - 1 < 2 * k by omega)⟩
  have hν : ∀ᵐ h ∂ν, h ∈ S := (ae_map_iff hH.aemeasurable hS).mpr hlegal
  have hfull := Measure.restrict_eq_self_of_ae_mem hν
  refine ⟨?_, ?_⟩
  · rw [← Measure.restrict_apply_univ, hfull]
    exact (Measure.map_apply hH MeasurableSet.univ).trans measure_univ
  -- Compare the included grid marginals and use injectivity of subtype inclusion.
  let p : S → legalGrids k ℓ := fun h => ⟨h.val.1, h.property.1⟩
  have hp : Measurable p := (measurable_fst.comp measurable_subtype_coe).subtype_mk
  apply (MeasurableEmbedding.subtype_coe (measurableSet_legalGrids k ℓ)).map_injective
  rw [Measure.map_map measurable_subtype_coe hp,
    show Subtype.val ∘ p = Prod.fst ∘ Subtype.val from rfl,
    ← Measure.map_map measurable_fst measurable_subtype_coe,
    map_comap_subtype_coe hS, hfull,
    map_legalObservationLaw k ℓ t _ (ae_legal_grid k ℓ t _ hstrict),
    Measure.map_map measurable_fst hH]
  rfl

end PathLaws.LastPassage.DVAiryActualGridLaw
