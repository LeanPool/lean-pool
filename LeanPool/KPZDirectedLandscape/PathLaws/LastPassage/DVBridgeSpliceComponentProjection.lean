/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceProjection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSlabConditioning

/-! # DV bridge splice component projection -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal
open PathLaws.BrownianBridgeGibbs PathLaws.DL
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.DVBridgeSpliceProjection
open PathLaws.LastPassage.DVBridgeSpliceSuffixLaw

namespace PathLaws.LastPassage.DVBridgeSpliceComponentProjection

noncomputable section

/-- Translate the entire component vector to its physical cell and condition
the physical bridge product on strict order, by
`AiryBridgeGridMixture.map_varianceTwoBridgeLaw_cell` and `componentEndpointPair`
(DOV Definition D:bridge-rep). -/
theorem map_componentLaw_physical_cell {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : ComponentLabel a) (r : Fin ℓ) (hr : v.val.2 = r) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    (varianceTwoBridgeLaw T hT
      (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2).map
        (fun X j => (X j).comp (meshCellClock t ℓ r)) =
    cond (Measure.pi fun j => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (x.val (componentRowEnumeration a v.val j) r.castSucc)
      (x.val (componentRowEnumeration a v.val j) r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
        {X | ∀ u, StrictMono (fun j => X j u)} := by
  intro T hT
  -- Evaluate each ordered pin vector in the component enumeration.
  have hleft (j : Fin (componentRows a v.val).card) :
      (componentEndpointPair a v.val x).1.val j =
        x.val (componentRowEnumeration a v.val j) r.castSucc := by
    subst r
    rfl
  have hright (j : Fin (componentRows a v.val).card) :
      (componentEndpointPair a v.val x).2.val j =
        x.val (componentRowEnumeration a v.val j) r.succ := by
    subst r
    rfl
  -- Translate the entire vector, then identify the mass of its restriction.
  have hmap := PathLaws.LastPassage.AiryBridgeGridMixture.map_varianceTwoBridgeLaw_cell
    t ht ℓ hℓ r (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  dsimp only at hmap
  simp only [hleft, hright, Measure.restrict_apply_univ] at hmap
  exact hmap

/-- The law of all retained component rows, conditioned on their separate
strict orders, becomes the conditioned physical prefix law after flattening
and inverse reindexing, by `prefix_free_product`,
`prefixEvent_preimage_componentOrder` and `cond_pi_rectangle`
(DV, conditioning paragraph before (64)). -/
theorem conditioned_component_prefix_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk)
    [Fintype {v : ComponentLabel (adjacency δ h.1) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}] :
    let grid := h.1
    let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let V := {v : ComponentLabel (adjacency δ grid) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let S := Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card
    let C := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
    let e := prefixIndexEquiv δ hδ hk r grid hlegal.1
    let component := fun j : S => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.castSucc)
      (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    let μ := fun v : V => Measure.pi (fun j => component ⟨v, j⟩)
    let A := fun v : V => {z : Fin (componentRows (adjacency δ grid) v.val.val).card → C |
      ∀ u, StrictMono (fun j => z j u)}
    let E := prefixEvent t δ hk r grid
    let flatten : ((v : V) → Fin (componentRows (adjacency δ grid) v.val.val).card → C) → S → C :=
      fun f j => f j.1 j.2
    let reindex : (S → C) → P → C := fun f i => f (e i)
    (Measure.pi (fun v : V => cond (μ v) (A v))).map (reindex ∘ flatten) =
      cond (Measure.pi (fun i : P => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (grid i.val r.castSucc) (grid i.val r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)) E := by
  classical
  let grid := h.1
  let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let V := {v : ComponentLabel (adjacency δ grid) //
    v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let S := Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card
  let C := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
  let e := prefixIndexEquiv δ hδ hk r grid hlegal.1
  let bridge := fun i : P => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
    (grid i.val r.castSucc) (grid i.val r.succ)
    (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
  let ν := Measure.pi bridge
  let component := fun j : S => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
    (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.castSucc)
    (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.succ)
    (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
  let μ := fun v : V => Measure.pi (fun j => component ⟨v, j⟩)
  let A := fun v : V => {z : Fin (componentRows (adjacency δ grid) v.val.val).card → C |
    ∀ u, StrictMono (fun j => z j u)}
  let E := prefixEvent t δ hk r grid
  let reindex : (S → C) → (P → C) := fun f i => f (e i)
  let flatten : ((v : V) → Fin (componentRows (adjacency δ grid) v.val.val).card → C) → S → C :=
    fun f j => f j.1 j.2
  -- Flatten and undo the physical-to-component reindexing.
  let q := MeasurableEquiv.piCongrLeft (fun _ : S => C) e
  have hf : Measurable flatten := Measurable.of_eval fun j =>
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  have hr : Measurable reindex := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hq : reindex = q.symm := by
    funext f
    apply q.symm_apply_eq.mpr
    funext j
    simp [q]
  have hmap : (Measure.pi μ).map (reindex ∘ flatten) = ν := by
    rw [← Measure.map_map hr hf, hq]
    have hp := prefix_free_product t ht hℓ δ hδ hk r grid hlegal.1
    change (Measure.pi μ).map flatten = ν.map q at hp
    rw [hp, Measure.map_map q.symm.measurable q.measurable]
    simp
  -- The physical event pulls back to the rectangle of component orders.
  have hpre : (reindex ∘ flatten) ⁻¹' E = univ.pi A := by
    have hp := prefixEvent_preimage_componentOrder t δ hδ hk r grid hlegal.1
    change reindex ⁻¹' E = _ at hp
    rw [Set.preimage_comp, hp]
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, flatten, A]
    rfl
  have hmass : (Measure.pi μ) (univ.pi A) = ν E := by
    rw [← hpre, ← Measure.map_apply (hr.comp hf)
      (measurableSet_prefixEvent t δ hk r grid), hmap]
  -- First normalize assuming only the physical prefix mass is nonzero.
  have hnormalized (hprefix : ν E ≠ 0) :
      (Measure.pi (fun v : V => cond (μ v) (A v))).map (reindex ∘ flatten) =
        cond ν E := by
    -- A zero component factor would make the positive rectangle mass zero.
    have hfactor : ∀ v : V, μ v (A v) ≠ 0 := by
      intro v hz
      have hzero : (Measure.pi μ) (univ.pi A) = 0 := by
        rw [Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ v) hz
      rw [hmass] at hzero
      exact hprefix hzero
    -- Normalize the rectangle and transport the conditional law.
    change (Measure.pi (fun v : V => cond (μ v) (A v))).map (reindex ∘ flatten) = cond ν E
    rw [DVBridgeSpliceKernel.cond_pi_rectangle μ A hfactor, ← hpre,
      map_cond_preimage (Measure.pi μ) (reindex ∘ flatten) (hr.comp hf) E
        (measurableSet_prefixEvent t δ hk r grid), hmap]
  -- Split physical acceptance into prefix and suffix events.
  have hprefix : 0 < ν E := by
    let e' := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin (2 * k) => C)
      (fun i => i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid)
    let B := suffixEvent t ht hℓ δ hk r h
    let m := DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
    let ρ := Measure.pi fun i : {i : Fin (2 * k) //
      ¬ i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid} =>
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (grid i.val r.castSucc) (grid i.val r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    have hpositive : 0 < m (e' ⁻¹' (E ×ˢ B)) := by
      apply (DVBridgeSpliceKernel.gridCellEvent_pos t ht hℓ hk r h hlegal).trans_le
      apply measure_mono
      intro z hz
      change ∀ u, StrictAnti (fun i => z i u) ∧
        ∀ i, h.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u at hz
      exact ⟨fun u _ _ hij _ => (hz u).1 hij,
        ⟨fun u _ _ hij => (hz u).1 hij, fun u i => (hz u).2 i.val⟩⟩
    have hmass : m (e' ⁻¹' (E ×ˢ B)) = ν E * ρ B := by
      rw [← e'.map_apply (E ×ˢ B),
        DVBridgeSpliceKernel.gridCellFreeKernel_split t ht hℓ δ hk r h,
        Measure.prod_prod]
    have hp : 0 < ν E * ρ B := hmass ▸ hpositive
    exact pos_iff_ne_zero.mpr (fun hz => hp.ne' (by rw [hz, zero_mul]))
  exact hnormalized hprefix.ne'

/-- The joint top rows of one conditioned physical cell have the retained
component prefix law, including the sentinel cut, by
`conditioned_cell_prefix_law`, `conditioned_component_prefix_law` and
`le_spliceCut` (DV, conditioning paragraph before (64)). -/
theorem conditioned_cell_top_component_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk)
    [Fintype {v : ComponentLabel (adjacency δ h.1) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}] :
    let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}
    let V := {v : ComponentLabel (adjacency δ h.1) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}
    let S := Σ v : V, Fin (componentRows (adjacency δ h.1) v.val.val).card
    let C := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
    let e := prefixIndexEquiv δ hδ hk r h.1 hlegal.1
    let top : Fin k → P := fun i => ⟨⟨i.val, by omega⟩,
      lt_of_lt_of_le i.isLt (DVBridgeSpliceEvents.le_spliceCut δ hk r h.1)⟩
    let component := fun j : S => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (h.1 (componentRowEnumeration (adjacency δ h.1) j.1.val.val j.2) r.castSucc)
      (h.1 (componentRowEnumeration (adjacency δ h.1) j.1.val.val j.2) r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    let μ := fun v : V => Measure.pi (fun j => component ⟨v, j⟩)
    let A := fun v : V => {z : Fin (componentRows (adjacency δ h.1) v.val.val).card → C |
      ∀ u, StrictMono (fun j => z j u)}
    (cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
      (spliceCellSection t ht hℓ δ hk r h)).map
        (fun z (i : Fin k) => z ⟨i.val, by omega⟩) =
      (Measure.pi (fun v : V => cond (μ v) (A v))).map
        (fun f i => f (e (top i)).1 (e (top i)).2) := by
  classical
  let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}
  let top : Fin k → P := fun i => ⟨⟨i.val, by omega⟩,
    lt_of_lt_of_le i.isLt (DVBridgeSpliceEvents.le_spliceCut δ hk r h.1)⟩
  let project := fun (z : P → C(Icc (meshTime t ℓ r.castSucc)
    (meshTime t ℓ r.succ), ℝ)) i => z (top i)
  have hp : Measurable project := Measurable.of_eval fun i => measurable_pi_apply (top i)
  have hr : Measurable (fun z : Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc)
      (meshTime t ℓ r.succ), ℝ) => fun i : P => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hc := conditioned_cell_prefix_law t ht hℓ δ hk r h hlegal
  have hcomponent := conditioned_component_prefix_law t ht hℓ δ hδ hk r h hlegal
  have hm := congrArg (Measure.map project) (hc.trans hcomponent.symm)
  rw [Measure.map_map hp hr] at hm
  have hf : Measurable (fun f : (v : {v : ComponentLabel (adjacency δ h.1) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1}) →
      Fin (componentRows (adjacency δ h.1) v.val.val).card →
        C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) =>
      fun i : P => f ((prefixIndexEquiv δ hδ hk r h.1 hlegal.1 i).1)
        ((prefixIndexEquiv δ hδ hk r h.1 hlegal.1 i).2)) :=
    Measurable.of_eval fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  simp only [Function.comp_def] at hm
  rw [Measure.map_map hp hf] at hm
  exact hm

-- Restrict a finite product to the image of the gathered labels and group by cell.
private theorem map_pi_gather {ι J : Type*} [Fintype ι] [Fintype J]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : (j : J) → Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (label : (Σ i, κ i) → J) (hinj : Function.Injective label) :
    (Measure.pi μ).map (fun f i j => f (label ⟨i, j⟩)) =
      Measure.pi (fun i => Measure.pi fun j => μ (label ⟨i, j⟩)) := by
  classical
  let p := fun j => j ∈ Set.range label
  let e := Equiv.ofInjective label hinj
  let split := MeasurableEquiv.piEquivPiSubtypeProd X p
  let restrict := fun (f : (j : J) → X j) (j : Subtype p) => f j.val
  have hrestrict : (Measure.pi μ).map restrict = Measure.pi fun j : Subtype p => μ j.val := by
    change (Measure.pi μ).map (Prod.fst ∘ split) = _
    rw [← Measure.map_map measurable_fst split.measurable,
      (measurePreserving_piEquivPiSubtypeProd μ p).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]
    congr 1
    exact Subsingleton.elim _ _
  let q := (MeasurableEquiv.piCongrLeft (fun j : Subtype p => X j.val) e).symm
  have hflat : (Measure.pi μ).map (fun f s => f (label s)) =
      Measure.pi (fun s => μ (label s)) := by
    change (Measure.pi μ).map (q ∘ restrict) = _
    rw [← Measure.map_map q.measurable (Measurable.of_eval fun j => measurable_pi_apply j.val),
      hrestrict]
    have he := Measure.pi_map_piCongrLeft e (fun j : Subtype p => μ j.val)
    have hm := congrArg (Measure.map q) he
    change Measure.map q (Measure.map q.symm _) = _ at hm
    rw [Measure.map_map q.measurable q.symm.measurable, q.self_comp_symm, Measure.map_id] at hm
    exact hm.symm
  let curry := MeasurableEquiv.piCurry (fun i j => X (label ⟨i, j⟩))
  have huncurry :
      (Measure.pi (fun i => Measure.pi fun j => μ (label ⟨i, j⟩))).map curry.symm =
        Measure.pi (fun s => μ (label s)) := by
    apply (Measure.pi_eq fun u hu => ?_).symm
    rw [Measure.map_apply curry.symm.measurable (MeasurableSet.univ_pi hu)]
    -- A rectangle over labels pulls back to nested rectangles.
    have hpre : curry.symm ⁻¹' univ.pi u = univ.pi (fun i => univ.pi fun j => u ⟨i, j⟩) := by
      ext f
      simp only [mem_preimage, mem_univ_pi]
      exact ⟨fun h i j => h ⟨i, j⟩, fun h s => h s.1 s.2⟩
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun s => μ (label s) (u s))).symm
  have hcurry : (Measure.pi (fun s => μ (label s))).map curry =
      Measure.pi (fun i => Measure.pi fun j => μ (label ⟨i, j⟩)) := by
    rw [← huncurry, Measure.map_map curry.measurable curry.symm.measurable,
      curry.self_comp_symm, Measure.map_id]
  change (Measure.pi μ).map (curry ∘ fun f s => f (label s)) = _
  rw [← Measure.map_map curry.measurable (Measurable.of_eval fun s => measurable_pi_apply _),
    hflat, hcurry]

/-- All top rows in all physical splice cells have the joint law of the literal
component assignments. This uses `spliceKernel_pi_law`, `conditioned_cell_top_component_law`,
`map_componentLaw_physical_cell` and `assignedPhysicalCells` (DV before (64),
DOV Definition D:bridge-rep). -/
theorem spliceKernel_joint_top_cells {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    let a := adjacency δ h.val.1
    let x : LegalFiber δ a := ⟨h.val.1, rfl, h.property.1⟩
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
        (fun z r (i : Fin k) => z r ⟨i.val, by omega⟩) =
      (componentProductLaw T hT a x).map
        (fun X r (i : Fin k) => assignedPhysicalCells t ht hℓ a x X ⟨i.val, by omega⟩ r) := by
  classical
  intro a x T hT
  let V (r : Fin ℓ) :=
    {v : ComponentLabel a // v.val.2 = r ∧ v.val.1.val <
        DVBridgeSpliceEvents.spliceCut δ hk r h.val.1}
  let label : (Σ r, V r) → ComponentLabel a := fun p => p.2.val
  have hinj : Function.Injective label := by
    rintro ⟨r, v⟩ ⟨s, w⟩ he
    have hs : v.val.val.2 = w.val.val.2 := congrArg (fun q : ComponentLabel a => q.val.2) he
    have hrs : r = s := v.property.1.symm.trans (hs.trans w.property.1)
    subst s
    exact congrArg (Sigma.mk r) (Subtype.ext (show v.val = w.val from he))
  let C (r : Fin ℓ) := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
  let e (r : Fin ℓ) (i : Fin k) := prefixIndexEquiv δ hδ hk r h.val.1 h.property.1
    ⟨⟨i.val, by omega⟩,
      lt_of_lt_of_le i.isLt (DVBridgeSpliceEvents.le_spliceCut δ hk r h.val.1)⟩
  let read (r : Fin ℓ) (Y : (v : V r) → Fin (componentRows a v.val.val).card → C r)
      (i : Fin k) : C r := Y (e r i).1 (e r i).2
  let μ (v : ComponentLabel a) := varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  have (v : ComponentLabel a) : IsProbabilityMeasure (μ v) :=
    varianceTwoBridgeLaw_isProbability T hT _ _
  let clock (r : Fin ℓ) (v : V r) (Y : Fin (componentRows a v.val.val).card →
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) (j : Fin (componentRows a v.val.val).card) :=
    (Y j).comp (meshCellClock t ℓ r)
  have hclock (r : Fin ℓ) (v : V r) : Measurable (clock r v) := Measurable.of_eval fun j =>
    (ContinuousMap.continuous_precomp (meshCellClock t ℓ r)).measurable.comp (measurable_pi_apply j)
  let translated r (Y : (v : V r) → Fin (componentRows a v.val.val).card →
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) := fun v => clock r v (Y v)
  have htranslated (r : Fin ℓ) : Measurable (translated r) := Measurable.of_eval fun v =>
    (hclock r v).comp (measurable_pi_apply v)
  have hread (r : Fin ℓ) : Measurable (read r) := Measurable.of_eval fun i =>
    (measurable_pi_apply (e r i).2).comp (measurable_pi_apply (e r i).1)
  let free r := DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val
  let A r := spliceCellSection t ht hℓ δ hk r h.val
  let top (r : Fin ℓ) (z : Fin (2 * k) → C r) (i : Fin k) := z ⟨i.val, by omega⟩
  have htop (r : Fin ℓ) : Measurable (top r) := Measurable.of_eval fun i => measurable_pi_apply _
  -- Translate every retained component as a vector, then read the original assignments.
  have hcell (r : Fin ℓ) : (cond (free r) (A r)).map (top r) =
      (Measure.pi fun v : V r => μ v.val).map (read r ∘ translated r) := by
    have (v : V r) : IsProbabilityMeasure ((μ v.val).map (clock r v)) :=
      inferInstance
    rw [← Measure.map_map (hread r) (htranslated r)]
    change _ = ((Measure.pi fun v : V r => μ v.val).map
      (fun Y v => clock r v (Y v))).map (read r)
    rw [Measure.pi_map_pi (fun v => (hclock r v).aemeasurable)]
    simp_rw [show ∀ v : V r, (μ v.val).map (clock r v) = _ from fun v =>
      map_componentLaw_physical_cell t ht hℓ a x v.val r v.property.1]
    exact conditioned_cell_top_component_law t ht hℓ δ hδ hk r h.val h.property
  obtain ⟨hsplice, hprob⟩ := spliceKernel_pi_law t ht hℓ δ hδ hk h
  have (r : Fin ℓ) : IsProbabilityMeasure (cond (free r) (A r)) := hprob r
  have (r : Fin ℓ) : IsProbabilityMeasure ((cond (free r) (A r)).map (top r)) :=
    inferInstance
  have (r : Fin ℓ) : IsProbabilityMeasure
      ((Measure.pi fun v : V r => μ v.val).map (read r ∘ translated r)) :=
    inferInstance
  -- Project the literal law onto the retained labels before applying the same readout.
  -- At the sentinel, every label in its cell meets the strict rank bound.
  let gather := fun (X : (v : ComponentLabel a) → Fin (componentRows a v.val).card →
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) r (v : V r) => X v.val
  let readAll := fun (Y : (r : Fin ℓ) → (v : V r) → Fin (componentRows a v.val.val).card →
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) r => read r (translated r (Y r))
  have hgather : Measurable gather := Measurable.of_eval fun r =>
    Measurable.of_eval fun v => measurable_pi_apply v.val
  have hreadAll : Measurable readAll := Measurable.of_eval fun r =>
    ((hread r).comp (htranslated r)).comp (measurable_pi_apply r)
  have hlabels : (componentProductLaw T hT a x).map gather =
      Measure.pi (fun r => Measure.pi fun v : V r => μ v.val) :=
    map_pi_gather μ label hinj
  change (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (fun z r => top r (z r)) =
    (componentProductLaw T hT a x).map (readAll ∘ gather)
  rw [hsplice, Measure.pi_map_pi (fun r => (htop r).aemeasurable),
    ← Measure.map_map hreadAll hgather, hlabels]
  change _ = (Measure.pi _).map (fun Y r => (read r ∘ translated r) (Y r))
  rw [Measure.pi_map_pi (fun r => ((hread r).comp (htranslated r)).aemeasurable)]
  exact congrArg Measure.pi (funext hcell)

/-- On each legal observation the glued splice has the joint top-row law of
`conditionalLaw`, and full acceptance conditions it to the glued actual
`gridKernel`, by `concatenatedLaw_joint_cells` and `slab_conditioning`
(DV before (64)). -/
theorem spliceKernel_slab_laws {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    let CSlab := (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
      (glueCellsTotal (2 * k) ℓ t ht hℓ)
    let A := Prod.mk h.val ⁻¹' DVBridgeSlabConditioning.slabEvent t
    let projectTop := fun (f : Fin (2 * k) → C(Icc (0 : ℝ) t, ℝ)) (i : Fin k) =>
      f ⟨i.val, by omega⟩
    CSlab.map projectTop =
        (AiryBridgeGridMixture.conditionalLaw t ht hℓ δ ⟨h.val.1, h.property.1⟩).map projectTop ∧
      0 < CSlab A ∧
        (DVAiryActualGridGibbs.gridKernel t ht hℓ h.val).map
          (glueCellsTotal (2 * k) ℓ t ht hℓ) = cond CSlab A := by
  intro CSlab A projectTop
  let μ := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h
  let glue := glueCellsTotal (2 * k) ℓ t ht hℓ
  let R (n : ℕ) (f : Fin n → C(Icc (0 : ℝ) t, ℝ)) (r : Fin ℓ) (i : Fin n) :=
    ((f i).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm, (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩
  have hR (n : ℕ) : Measurable (R n) := Measurable.of_eval fun r =>
    Measurable.of_eval fun i => by
      change Measurable (fun f : Fin n → C(Icc (0 : ℝ) t, ℝ) =>
        (f i).comp ((ContinuousMap.id _).restrict (cell t ℓ r) |>.comp
          ⟨(cellHomeomorph t ht ℓ hℓ r).symm, (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩))
      exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have hglue : Measurable glue := measurable_glueCellsTotal (2 * k) ℓ t ht hℓ
  -- Prescribed endpoints give matching cells almost surely, so gluing recovers them.
  have hconsistent : ∀ᵐ z ∂μ, R (2 * k) (glue z) = z := by
    filter_upwards [spliceKernel_matching_ae t ht hℓ δ hk h] with z hz
    rw [show glue z = glueCells (2 * k) ℓ t ht hℓ ⟨z, hz⟩ from
      glueCellsTotal_apply (2 * k) ℓ t ht hℓ ⟨z, hz⟩]
    funext r i
    exact glueCells_restrict (2 * k) ℓ t ht hℓ ⟨z, hz⟩ r i
  have htop : Measurable projectTop := Measurable.of_eval fun i => measurable_pi_apply _
  let B := AiryBridgeGridMixture.conditionalLaw t ht hℓ δ ⟨h.val.1, h.property.1⟩
  -- Read the entire literal B sample in physical cells and project to the top rows.
  let a := adjacency δ h.val.1
  let x : LegalFiber δ a := ⟨h.val.1, rfl, h.property.1⟩
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
  have hj := concatenatedLaw_joint_cells t ht hℓ a x
  let readTop := fun (z : Fin (2 * k) → (r : Fin ℓ) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) r (i : Fin k) =>
    z ⟨i.val, by omega⟩ r
  have hreadTop : Measurable readTop := Measurable.of_eval fun r =>
    Measurable.of_eval fun i => (measurable_pi_apply r).comp (measurable_pi_apply _)
  have hrowFirst : Measurable (fun f i r => R (2 * k) f r i) :=
    Measurable.of_eval fun i => Measurable.of_eval fun r =>
      (measurable_pi_apply i).comp ((measurable_pi_apply r).comp (hR (2 * k)))
  let assigned (X : (v : ComponentLabel a) → Fin (componentRows a v.val).card →
      C(Icc (0 : ℝ) (T : ℝ), ℝ)) := assignedPhysicalCells t ht hℓ a x X
  have hassigned : Measurable assigned := measurable_assignedPhysicalCells t ht hℓ a x
  have hB := congrArg (Measure.map readTop) hj
  change (B.map (fun f i r => R (2 * k) f r i)).map readTop =
    ((componentProductLaw T hT a x).map assigned).map readTop at hB
  rw [Measure.map_map hreadTop hrowFirst, Measure.map_map hreadTop hassigned] at hB
  have hcells : (CSlab.map projectTop).map (R k) = (B.map projectTop).map (R k) := by
    rw [Measure.map_map (hR k) htop, Measure.map_map (hR k) htop]
    rw [show CSlab = μ.map glue from rfl, Measure.map_map ((hR k).comp htop) hglue]
    have hae : ((R k ∘ projectTop) ∘ glue) =ᵐ[μ]
        (fun z r (i : Fin k) => z r ⟨i.val, by omega⟩) := by
      filter_upwards [hconsistent] with z hz
      change (fun r (i : Fin k) => R (2 * k) (glue z) r ⟨i.val, by omega⟩) = _
      rw [hz]
    rw [Measure.map_congr hae]
    exact (spliceKernel_joint_top_cells t ht hℓ δ hδ hk h).trans hB.symm
  -- Gluing the restrictions of any slab path recovers that path on the cell cover.
  have hrecover : glueCellsTotal k ℓ t ht hℓ ∘ R k = id := by
    funext f
    have hm : ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => R k f r i)) := by
      intro i r s _ u hr hs _
      change f i ((cellHomeomorph t ht ℓ hℓ r).symm (cellHomeomorph t ht ℓ hℓ r ⟨u, hr⟩)).val =
        f i ((cellHomeomorph t ht ℓ hℓ s).symm (cellHomeomorph t ht ℓ hℓ s ⟨u, hs⟩)).val
      simp only [Homeomorph.symm_apply_apply]
    rw [Function.comp_apply, glueCellsTotal_apply k ℓ t ht hℓ ⟨R k f, hm⟩]
    funext i
    ext u
    obtain ⟨r, hr⟩ := mem_iUnion.mp
      (show u ∈ ⋃ r, cell t ℓ r by rw [cell_cover t ℓ hℓ]; exact mem_univ u)
    change concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ (fun r => R k f r i), hm i⟩ u = f i u
    rw [concatenate_apply t ht ℓ hℓ _ r ⟨u, hr⟩]
    change f i ((cellHomeomorph t ht ℓ hℓ r).symm (cellHomeomorph t ht ℓ hℓ r ⟨u, hr⟩)).val = f i u
    rw [Homeomorph.symm_apply_apply]
  have hslab := congrArg (Measure.map (glueCellsTotal k ℓ t ht hℓ)) hcells
  rw [Measure.map_map (measurable_glueCellsTotal k ℓ t ht hℓ) (hR k),
    Measure.map_map (measurable_glueCellsTotal k ℓ t ht hℓ) (hR k),
    hrecover, Measure.map_id, Measure.map_id] at hslab
  -- Pull full acceptance back through the same almost-sure recovery map.
  exact ⟨hslab, DVBridgeSlabConditioning.slab_conditioning t ht hℓ δ hk h glue hglue hconsistent⟩

end
end PathLaws.LastPassage.DVBridgeSpliceComponentProjection
