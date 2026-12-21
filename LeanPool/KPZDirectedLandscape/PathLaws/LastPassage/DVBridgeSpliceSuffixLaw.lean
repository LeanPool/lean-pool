/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! # DV bridge splice suffix law -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open PathLaws.DL

namespace PathLaws.LastPassage.DVBridgeSpliceSuffixLaw

noncomputable section

/-- The retained prefix component restrictions at the observation's actual cut
(DV, conditioning paragraph before (64)). -/
def prefixEvent {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) :
    Set ({i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r x} →
      C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :=
  {z | ∀ u i j, i.val < j.val →
    AiryBridgeComponents.Walk δ x (i.val, r) (j.val, r) → z j u < z i u}

/-- The suffix order and lower-wall restrictions at the observation's actual cut
(DV, conditioning paragraph before (64)). -/
def suffixEvent {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    Set ({i : Fin (2 * k) // ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1} →
      C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :=
  {z | (∀ u i j, i.val < j.val → z j u < z i u) ∧
    (∀ u i, h.2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u)}

-- Strict comparison is the two-coordinate preimage of path ordering.
private theorem measurable_path_lt {a b : ℝ} :
    MeasurableSet {p : C(Icc a b, ℝ) × C(Icc a b, ℝ) | ∀ u, p.1 u < p.2 u} := by
  have hmap : Measurable (fun p : C(Icc a b, ℝ) × C(Icc a b, ℝ) =>
      ![p.1, p.2]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp [measurable_fst, measurable_snd]
  have hm := (PathLaws.measurableSet_ordered_paths (n := 2) (a := a) (b := b)).preimage hmap
  convert hm using 1
  ext p
  simp [Fin.strictMono_iff_lt_succ]

/-- The fixed-observation prefix event is Borel by compact path comparison
(DV, conditioning paragraph before (64)). -/
theorem measurableSet_prefixEvent {k ℓ : ℕ} (t : ℝ) (δ : ℝ) (hk : 0 < k)
    (r : Fin ℓ) (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) :
    MeasurableSet (prefixEvent t δ hk r x) := by
  classical
  have he : prefixEvent t δ hk r x = ⋂ i, ⋂ j,
      {z | i.val < j.val → AiryBridgeComponents.Walk δ x (i.val, r) (j.val, r) →
        ∀ u, z j u < z i u} := by
    ext z
    simp only [prefixEvent, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i j hij hw u
      exact h u i j hij hw
    · intro h u i j hij hw
      exact h i j hij hw u
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i.val < j.val
  · by_cases hw : AiryBridgeComponents.Walk δ x (i.val, r) (j.val, r)
    · exact (measurable_path_lt (a := AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (b := AiryBridgeGraph.meshTime t ℓ r.succ)).preimage
        ((measurable_pi_apply j).prodMk (measurable_pi_apply i)) |>.congr (by simp [hij, hw])
    · simp [hw]
  · simp [hij]

/-- The fixed-observation suffix event is Borel by compact path comparison
(DV, conditioning paragraph before (64)). -/
theorem measurableSet_suffixEvent {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    MeasurableSet (suffixEvent t ht hℓ δ hk r h) := by
  classical
  let wall : C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ) :=
    h.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val,
      continuous_subtype_val.comp (AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm.continuous⟩
  have he : suffixEvent t ht hℓ δ hk r h =
      (⋂ i, ⋂ j, {z | i.val < j.val → ∀ u, z j u < z i u}) ∩
      (⋂ i, {z | ∀ u, wall u < z i u}) := by
    ext z
    simp only [suffixEvent, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨ho, hw⟩
      exact ⟨fun i j hij u => ho u i j hij, fun i u => hw u i⟩
    · rintro ⟨ho, hw⟩
      exact ⟨fun u i j hij => ho i j hij u, fun u i => hw i u⟩
  rw [he]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i.val < j.val
    · exact (measurable_path_lt (a := AiryBridgeGraph.meshTime t ℓ r.castSucc)
        (b := AiryBridgeGraph.meshTime t ℓ r.succ)).preimage
        ((measurable_pi_apply j).prodMk (measurable_pi_apply i)) |>.congr (by simp [hij])
    · simp [hij]
  · apply MeasurableSet.iInter
    intro i
    exact (measurable_path_lt (a := AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (b := AiryBridgeGraph.meshTime t ℓ r.succ)).preimage
      (measurable_const.prodMk (measurable_pi_apply i))

/-- The literal whole-grid splice event is the product of the fixed-observation
prefix and suffix events, by `spliceAcceptance_split` (DV before (64)). -/
theorem spliceAcceptance_iff_events {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (z : (r : Fin ℓ) → Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :
    (h, z) ∈ DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk ↔
      ∀ r, (fun i => z r i.val) ∈ prefixEvent t δ hk r h.1 ∧
        (fun i => z r i.val) ∈ suffixEvent t ht hℓ δ hk r h := by
  rw [DVBridgeSpliceKernel.spliceAcceptance_split t ht hℓ δ hδ hk h z]
  constructor
  · rintro ⟨_, hp, hs, hw⟩ r
    exact ⟨fun u i j hij hc => hp r u i j hij hc,
      ⟨fun u i j hij => hs r u i j hij, fun u i => hw r u i⟩⟩
  · intro hsplit
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r i j
      exact DVBridgeSpliceEvents.spliceCut_no_crossing δ hδ hk r h.1 i.val j.val
        i.property (Nat.le_of_not_gt j.property)
    · intro r u i j hij hw
      exact (hsplit r).1 u i j hij hw
    · intro r u i j hij
      exact (hsplit r).2.1 u i j hij
    · intro r u i
      exact (hsplit r).2.2 u i

/-- The task plan's sentinel retains all original components, so its suffix
constraints are vacuous and the suffix event is the whole empty-row path space,
by `spliceCut_sentinel_suffix_empty`. -/
theorem suffixEvent_sentinel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hs : DVBridgeSpliceEvents.spliceCut δ hk r h.1 = 2 * k) :
    suffixEvent t ht hℓ δ hk r h = univ := by
  have hempty := DVBridgeSpliceKernel.spliceCut_sentinel_suffix_empty δ hk r h.1 hs
  ext z
  simp only [suffixEvent, mem_ofPred_eq, mem_univ, iff_true]
  exact ⟨fun _ i => (hempty.false i).elim, fun _ i => (hempty.false i).elim⟩

private noncomputable def cellSplit {k ℓ : ℕ} (t δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin (2 * k) => C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ))
    (fun i => i.val < DVBridgeSpliceEvents.spliceCut δ hk r x)

/-- The fixed-observation cell section of literal splice acceptance, using
`spliceAcceptance_iff_events` and the split in `gridCellFreeKernel_split`
(DV, conditioning paragraph before (64)). -/
def spliceCellSection {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    Set (Fin (2 * k) → C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ)) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin (2 * k) => C(Icc (AiryBridgeGraph.meshTime t ℓ r.castSucc)
      (AiryBridgeGraph.meshTime t ℓ r.succ), ℝ))
    (fun i => i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1) ⁻¹'
    (prefixEvent t δ hk r h.1 ×ˢ suffixEvent t ht hℓ δ hk r h)

private theorem spliceCellSection_pos {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    0 < DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
      (spliceCellSection t ht hℓ δ hk r h) := by
  -- Full physical acceptance implies both orders and the suffix wall.
  apply (DVBridgeSpliceKernel.gridCellEvent_pos t ht hℓ hk r h hlegal).trans_le
  apply measure_mono
  intro z hz
  change ∀ u, StrictAnti (fun i => z i u) ∧
    ∀ i, h.2 ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u at hz
  exact ⟨fun u _ _ hij _ => (hz u).1 hij,
    ⟨fun u _ _ hij => (hz u).1 hij, fun u i => (hz u).2 i.val⟩⟩

/-- At a fixed legal observation and cell, the suffix marginal of the free bridge
product conditioned on the cell splice section is the suffix bridge product
conditioned on its order and wall event (DV, conditioning paragraph before (64),
using `gridCellFreeKernel_split`). -/
theorem conditioned_cell_suffix_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    (cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
      (spliceCellSection t ht hℓ δ hk r h)).map (fun z i => z i.val) =
      cond (Measure.pi fun i : {i : Fin (2 * k) //
          ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1} =>
        (brownianBridgeLaw (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
          (h.1 i.val r.castSucc) (h.1 i.val r.succ)
          (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
        (suffixEvent t ht hℓ δ hk r h) := by
  let e := cellSplit t δ hk r h.1
  let A := prefixEvent t δ hk r h.1
  let B := suffixEvent t ht hℓ δ hk r h
  let μ := DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
  let bridge := fun i : Fin (2 * k) =>
    (brownianBridgeLaw (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
      (h.1 i r.castSucc) (h.1 i r.succ) (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
  let ν := Measure.pi fun i : {i : Fin (2 * k) //
    i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1} => bridge i.val
  let ρ := Measure.pi fun i : {i : Fin (2 * k) //
    ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1} => bridge i.val
  have : IsProbabilityMeasure ν := by dsimp [ν, bridge]; infer_instance
  have : IsProbabilityMeasure ρ := by dsimp [ρ, bridge]; infer_instance
  have hA : MeasurableSet A := measurableSet_prefixEvent t δ hk r h.1
  have hB : MeasurableSet B := measurableSet_suffixEvent t ht hℓ δ hk r h
  have hsplit : μ.map e = ν.prod ρ :=
    DVBridgeSpliceKernel.gridCellFreeKernel_split t ht hℓ δ hk r h
  -- Evaluate the positive physical splice section by the free product formula.
  have hmass : μ (e ⁻¹' (A ×ˢ B)) = ν A * ρ B := by
    rw [← e.map_apply (A ×ˢ B), hsplit, Measure.prod_prod]
  have hpos : 0 < ν A * ρ B := by
    rw [← hmass]
    exact spliceCellSection_pos t ht hℓ δ hk r h hlegal
  have hν : ν A ≠ 0 := fun hz => hpos.ne' (by rw [hz, zero_mul])
  have hρ : ρ B ≠ 0 := fun hz => hpos.ne' (by rw [hz, mul_zero])
  -- Transport conditioning to the product and distribute the normalizing scalar.
  have hcond : (cond μ (e ⁻¹' (A ×ˢ B))).map e = (cond ν A).prod (cond ρ B) := by
    rw [map_cond_preimage μ e e.measurable _ (hA.prod hB), hsplit]
    simp only [ProbabilityTheory.cond, Measure.prod_prod, ← Measure.prod_restrict,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rw [ENNReal.mul_inv (Or.inl hν) (Or.inr hρ), mul_comm (ν A)⁻¹ (ρ B)⁻¹]
  -- The normalized prefix contributes mass one to the second projection.
  have : IsProbabilityMeasure (cond ν A) := cond_isProbabilityMeasure hν
  change (cond μ (e ⁻¹' (A ×ˢ B))).map (Prod.snd ∘ e) = cond ρ B
  rw [← Measure.map_map measurable_snd e.measurable, hcond, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- At a legal observation the splice law factors into conditioned physical
cell laws, by `spliceAcceptance_iff_events` and `cond_pi_rectangle`
(DV, conditioning paragraph before (64)). -/
theorem spliceKernel_pi_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    let cellLaw := fun r => cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val)
      (spliceCellSection t ht hℓ δ hk r h.val)
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h = Measure.pi cellLaw ∧
      ∀ r, IsProbabilityMeasure (cellLaw r) := by
  intro cellLaw
  let μ := fun j => DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ j h.val
  let S := fun j => spliceCellSection t ht hℓ δ hk j h.val
  -- The literal whole-grid section is the rectangle of the cell sections.
  have hrect : (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk) =
      univ.pi S := by
    ext z
    change (h.val, z) ∈ DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk ↔ _
    rw [spliceAcceptance_iff_events t ht hℓ δ hδ hk h.val z]
    simp only [mem_pi, mem_univ, forall_true_left]
    rfl
  have hpos (j : Fin ℓ) : μ j (S j) ≠ 0 :=
    (spliceCellSection_pos t ht hℓ δ hk j h.val h.property).ne'
  -- Positive cell masses give normalized factors of the splice law.
  refine ⟨?_, fun j => cond_isProbabilityMeasure (hpos j)⟩
  change ProbabilityTheory.cond (Measure.pi μ)
    (Prod.mk h.val ⁻¹' DVBridgeSpliceEvents.spliceAcceptance t ht hℓ δ hk) =
      Measure.pi (fun j => cond (μ j) (S j))
  rw [hrect, ← DVBridgeSpliceKernel.cond_pi_rectangle μ S hpos]

/-- Evaluating `spliceKernel_pi_law` at one cell gives its conditioned
physical bridge law in the construction before DV (64). -/
theorem spliceKernel_cell_marginal {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) (r : Fin ℓ) :
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (Function.eval r) =
    cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val)
      (spliceCellSection t ht hℓ δ hk r h.val) := by
  obtain ⟨hlaw, hprob⟩ := spliceKernel_pi_law t ht hℓ δ hδ hk h
  let cellLaw := fun j => cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ j h.val)
    (spliceCellSection t ht hℓ δ hk j h.val)
  have (j : Fin ℓ) : IsProbabilityMeasure (cellLaw j) := hprob j
  exact (congrArg (Measure.map (Function.eval r)) hlaw).trans
    (measurePreserving_eval (μ := cellLaw) r).map_eq

/-- Projecting `spliceKernel_cell_marginal` with `conditioned_cell_suffix_law`
gives the conditioned suffix law in the construction before DV (64). -/
theorem spliceKernel_suffix_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (fun z i => z r i.val) =
      cond (Measure.pi fun i : {i : Fin (2 * k) //
          ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.val.1} =>
        (brownianBridgeLaw (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
          (h.val.1 i.val r.castSucc) (h.val.1 i.val r.succ)
          (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
        (suffixEvent t ht hℓ δ hk r h.val) := by
  let e := cellSplit t δ hk r h.val.1
  change (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
    ((Prod.snd ∘ e) ∘ Function.eval r) = _
  rw [← Measure.map_map (measurable_snd.comp e.measurable) (measurable_pi_apply r),
    spliceKernel_cell_marginal t ht hℓ δ hδ hk h r]
  exact conditioned_cell_suffix_law t ht hℓ δ hk r h.val h.property

/-- The task plan's sentinel retains all original components and makes the suffix
constraints vacuous; its suffix marginal is the free empty product, by
`spliceKernel_suffix_law` and `suffixEvent_sentinel`. -/
theorem spliceKernel_suffix_law_sentinel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk})
    (hs : DVBridgeSpliceEvents.spliceCut δ hk r h.val.1 = 2 * k) :
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (fun z i => z r i.val) =
      Measure.pi fun i : {i : Fin (2 * k) //
          ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.val.1} =>
        (brownianBridgeLaw (AiryBridgeGraph.meshTime_lt t ht ℓ hℓ r)
          (h.val.1 i.val r.castSucc) (h.val.1 i.val r.succ)
          (scaledPathLaw 2 standardWienerPathLaw)).toMeasure := by
  rw [spliceKernel_suffix_law t ht hℓ δ hδ hk r h,
    suffixEvent_sentinel t ht hℓ δ hk r h.val hs, cond_univ]

end
end PathLaws.LastPassage.DVBridgeSpliceSuffixLaw
