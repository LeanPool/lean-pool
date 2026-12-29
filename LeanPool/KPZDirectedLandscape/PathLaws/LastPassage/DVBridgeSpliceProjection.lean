/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceSuffixLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeConcatenatedLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture

/-! # DV bridge splice projection -/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open PathLaws.BrownianBridgeGibbs PathLaws.DL
open scoped NNReal
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.DVBridgeSpliceSuffixLaw

namespace PathLaws.LastPassage.DVBridgeSpliceProjection

noncomputable section

/-- Equal component labels and rows have equal enumeration indices, by
`componentRowEnumeration_strictAnti` (DOV Definition D:bridge-rep). -/
theorem enumeration_index_heq {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) {v w : ComponentLabel a}
    (h : v = w) (i : Fin (componentRows a v.val).card)
    (j : Fin (componentRows a w.val).card)
    (hr : componentRowEnumeration a v.val i = componentRowEnumeration a w.val j) :
    HEq i j := by
  cases h
  exact heq_of_eq ((componentRowEnumeration_strictAnti a v.val).injective hr)

/-- Prefix rows are in bijection with the enumerated rows of whole retained
components, by `spliceCut_no_crossing` and `vertexIndex_row` (DV before (64)). -/
def prefixIndexEquiv {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s)) :
    {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid} ≃
      (Σ v : {v : ComponentLabel (adjacency δ grid) //
        v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid},
        Fin (componentRows (adjacency δ grid) v.val.val).card) := by
  classical
  let a := adjacency δ grid
  let x : LegalFiber δ a := ⟨grid, rfl, hgrid⟩
  -- A prefix row's least representative stays on the same side of the cut.
  let f : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid} →
      (Σ v : {v : ComponentLabel a // v.val.2 = r ∧
        v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid},
        Fin (componentRows a v.val.val).card) := fun i =>
    ⟨⟨vertexLabel a x (i.val, r), by
      constructor
      · rfl
      · change (leastComponentRow a x (i.val, r)).val < _
        by_contra hn
        exact DVBridgeSpliceEvents.spliceCut_no_crossing δ hδ hk r grid i.val
          (leastComponentRow a x (i.val, r)) i.property (Nat.le_of_not_gt hn)
          (leastComponentRow_walk a x (i.val, r))⟩,
      vertexIndex a x (i.val, r)⟩
  apply Equiv.ofBijective f
  constructor
  -- The enumeration recovers the row, so the forward map is injective.
  · intro i j hij
    have hv := congrArg (fun p => componentRowEnumeration a p.1.val p.2) hij
    apply Subtype.ext
    simpa only [f, vertexIndex_row] using hv
  · rintro ⟨v, j⟩
    -- No row enumerated by a retained representative crosses the cut.
    let row := componentRowEnumeration a v.val.val j
    have hm : row ∈ componentRows a v.val.val := by
      rw [← Finset.mem_coe, ← componentRowEnumeration_range]
      exact ⟨j, rfl⟩
    have hw := (mem_componentRows_iff_walk a v.val.val x row).1 hm
    have hc := v.property.1
    have he : v.val.val = (v.val.val.1, r) := Prod.ext rfl hc
    have hw' : AiryBridgeComponents.Walk δ grid (v.val.val.1, r) (row, r) := by
      rw [hc, he] at hw
      exact hw
    have hrow : row.val < DVBridgeSpliceEvents.spliceCut δ hk r grid := by
      by_contra hn
      exact DVBridgeSpliceEvents.spliceCut_no_crossing δ hδ hk r grid v.val.val.1 row
        v.property.2 (Nat.le_of_not_gt hn) hw'
    let i : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid} :=
      ⟨row, hrow⟩
    -- Uniqueness identifies the label; injectivity identifies the index.
    have hl : vertexLabel a x (row, r) = v.val := by
      apply Subtype.ext
      apply Prod.ext
      · have hu := representative_unique a x (row, r) v.val.val.1
          (walk_symm δ grid hw') (by rw [← he]; exact v.val.property)
        exact hu.symm
      · exact hc.symm
    have hv : (f i).1 = v := Subtype.ext hl
    have hi : f i = ⟨v, j⟩ := by
      apply Sigma.ext hv
      exact enumeration_index_heq a hl _ _ (vertexIndex_row a x (row, r))
    exact ⟨i, hi⟩

/-- The prefix equivalence recovers the physical row of each enumerated
component coordinate, by `vertexIndex_row` (DV before (64)). -/
theorem prefixIndexEquiv_row {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (r : Fin ℓ) (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s))
    (i : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}) :
    componentRowEnumeration (adjacency δ grid)
      ((prefixIndexEquiv δ hδ hk r grid hgrid i).1.val.val)
      ((prefixIndexEquiv δ hδ hk r grid hgrid i).2) = i.val := by
  exact vertexIndex_row (adjacency δ grid) ⟨grid, rfl, hgrid⟩ (i.val, r)

/-- Reindexing the retained free physical bridge family preserves the clock
and both mesh endpoints, by `prefixIndexEquiv_row` (DV before (64)). -/
theorem prefix_free_bridge_family {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s)) :
    (fun i : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid} =>
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r) (grid i.val r.castSucc)
        (grid i.val r.succ) (scaledPathLaw 2 standardWienerPathLaw)).toMeasure) =
    (fun i => let p := prefixIndexEquiv δ hδ hk r grid hgrid i
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (grid (componentRowEnumeration (adjacency δ grid) p.1.val.val p.2) r.castSucc)
        (grid (componentRowEnumeration (adjacency δ grid) p.1.val.val p.2) r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure) := by
  funext i
  dsimp only
  rw [prefixIndexEquiv_row]

/-- Flattening independent finite component products gives their Sigma-indexed
product, by `Measure.pi_eq` and `Fintype.prod_sigma` (DV before (64)). -/
theorem map_pi_sigma_product {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {α : Type*} [MeasurableSpace α]
    (μ : (i : ι) → κ i → Measure α) [∀ i j, SigmaFinite (μ i j)] :
    (Measure.pi fun i => Measure.pi (μ i)).map
      (fun f (p : Σ i, κ i) => f p.1 p.2) =
      Measure.pi (fun p : Σ i, κ i => μ p.1 p.2) := by
  classical
  apply (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable (fun (f : (i : ι) → κ i → α) (p : Σ i, κ i) =>
      f p.1 p.2) := Measurable.of_eval fun p =>
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (f : (i : ι) → κ i → α) (p : Σ i, κ i) => f p.1 p.2) ⁻¹'
      univ.pi s = univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext f
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩
  rw [he, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun p : Σ i, κ i => μ p.1 p.2 (s p))).symm

/-- The free bridge product on prefix rows is the nested product over retained
components, by `prefix_free_bridge_family` and `map_pi_sigma_product`
(DV before (64)). -/
theorem prefix_free_product {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s))
    [Fintype {v : ComponentLabel (adjacency δ grid) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}] :
    let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let V := {v : ComponentLabel (adjacency δ grid) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let e := prefixIndexEquiv δ hδ hk r grid hgrid
    let ν := fun i : P => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (grid i.val r.castSucc) (grid i.val r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    let μ := fun j : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card =>
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.castSucc)
        (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    (Measure.pi fun v : V => Measure.pi (fun j => μ ⟨v, j⟩)).map
      (fun f (j : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card) =>
        f j.1 j.2) =
    (Measure.pi ν).map
      (MeasurableEquiv.piCongrLeft (fun _ : Σ v : V,
        Fin (componentRows (adjacency δ grid) v.val.val).card =>
          C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) e) := by
  classical
  dsimp only
  let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let V := {v : ComponentLabel (adjacency δ grid) //
    v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let e := prefixIndexEquiv δ hδ hk r grid hgrid
  let ν := fun i : P => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
    (grid i.val r.castSucc) (grid i.val r.succ)
    (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
  let μ := fun j : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card =>
    (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.castSucc)
      (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
  -- Transport each coordinate family along the inverse prefix equivalence.
  have hfamily : (fun j : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card =>
      ν (e.symm j)) = μ := by
    funext j
    change (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (grid (e.symm j).val r.castSucc) (grid (e.symm j).val r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure =
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.castSucc)
        (grid (componentRowEnumeration (adjacency δ grid) j.1.val.val j.2) r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
    have he : e (e.symm j) = j := Equiv.apply_symm_apply e j
    let p := e (e.symm j)
    have hrow := prefixIndexEquiv_row δ hδ hk r grid hgrid (e.symm j)
    have heRow : componentRowEnumeration (adjacency δ grid) p.1.val.val p.2 =
        componentRowEnumeration (adjacency δ grid) j.1.val.val j.2 := by
      exact congrArg (fun q : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card =>
        componentRowEnumeration (adjacency δ grid) q.1.val.val q.2) he
    have hfree := congrFun
      (prefix_free_bridge_family t ht hℓ δ hδ hk r grid hgrid) (e.symm j)
    have hindex : (e.symm j).val = componentRowEnumeration
        (adjacency δ grid) j.1.val.val j.2 := hrow.symm.trans heRow
    simp only [hindex] at hfree ⊢
  have hfamily' : ν = fun i => μ (e i) := by
    funext i
    have hi := congrFun hfamily (e i)
    simpa only [Equiv.symm_apply_apply] using hi
  -- Reindex the product, then identify its coordinate measures.
  have hreindex : (Measure.pi ν).map
      (MeasurableEquiv.piCongrLeft (fun _ : Σ v : V, Fin (componentRows
        (adjacency δ grid) v.val.val).card => C(Icc (meshTime t ℓ r.castSucc)
        (meshTime t ℓ r.succ), ℝ)) e) = Measure.pi μ := by
    rw [hfamily']
    exact Measure.pi_map_piCongrLeft e μ
  -- Flatten the nested component products and use the coordinate identity.
  rw [map_pi_sigma_product (ι := V)
    (κ := fun v => Fin (componentRows (adjacency δ grid) v.val.val).card)
    (μ := fun v j => μ ⟨v, j⟩)]
  have hμ : (fun p : Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card =>
      μ ⟨p.1, p.2⟩) = μ := by
    funext p
    exact congrArg μ (Sigma.eta p)
  rw [hμ]
  exact hreindex.symm

/-- On one retained component, the prefix walk condition is exactly the
increasing-order condition on enumerated paths. The Lean proof connects
the two rows through their common component representative, using the
walk representation of the components in DOV Definition D:bridge-rep. -/
theorem prefix_component_order_iff {k ℓ : ℕ} (t : ℝ) (δ : ℝ)
    (hk : 0 < k) (r : Fin ℓ) (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s))
    (v : {v : ComponentLabel (adjacency δ grid) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid})
    (z : Fin (componentRows (adjacency δ grid) v.val.val).card →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :
    (∀ u i j, i.val < j.val →
      AiryBridgeComponents.Walk δ grid
        (componentRowEnumeration (adjacency δ grid) v.val.val j, r)
        (componentRowEnumeration (adjacency δ grid) v.val.val i, r) → z i u < z j u) ↔
    ∀ u, StrictMono (fun i => z i u) := by
  constructor
  · intro h u i j hij
    have hmi : componentRowEnumeration (adjacency δ grid) v.val.val i ∈
        componentRows (adjacency δ grid) v.val.val := by
      rw [← Finset.mem_coe, ← componentRowEnumeration_range]
      exact ⟨i, rfl⟩
    have hmj : componentRowEnumeration (adjacency δ grid) v.val.val j ∈
        componentRows (adjacency δ grid) v.val.val := by
      rw [← Finset.mem_coe, ← componentRowEnumeration_range]
      exact ⟨j, rfl⟩
    have wi := (mem_componentRows_iff_walk (adjacency δ grid) v.val.val
      ⟨grid, rfl, hgrid⟩ _).1 hmi
    have wj := (mem_componentRows_iff_walk (adjacency δ grid) v.val.val
      ⟨grid, rfl, hgrid⟩ _).1 hmj
    have hw : AiryBridgeComponents.Walk δ grid
        (componentRowEnumeration (adjacency δ grid) v.val.val j, r)
        (componentRowEnumeration (adjacency δ grid) v.val.val i, r) := by
      have hj' : AiryBridgeComponents.Walk δ grid
          (componentRowEnumeration (adjacency δ grid) v.val.val j, r) v.val.val := by
        simpa [v.property.1] using walk_symm δ grid wj
      have hi' : AiryBridgeComponents.Walk δ grid v.val.val
          (componentRowEnumeration (adjacency δ grid) v.val.val i, r) := by
        simpa [v.property.1] using wi
      exact hj'.trans hi'
    exact h u i j hij hw
  · intro h u i j hij hw
    exact (h u) hij

/-- Connected rows of the retained prefix have the same least-component
label, by `representative_unique` (DOV Definition D:bridge-rep). -/
theorem prefix_connected_label_eq {k ℓ : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (hk : 0 < k) (r : Fin ℓ) (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s))
    (i j : {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid})
    (hw : AiryBridgeComponents.Walk δ grid (i.val, r) (j.val, r)) :
    (prefixIndexEquiv δ hδ hk r grid hgrid i).1.val =
      (prefixIndexEquiv δ hδ hk r grid hgrid j).1.val := by
  let a := adjacency δ grid
  let x : LegalFiber δ a := ⟨grid, rfl, hgrid⟩
  have hrep : leastComponentRow a x (i.val, r) =
      leastComponentRow a x (j.val, r) := by
    apply (representative_unique a x (i.val, r)
      (leastComponentRow a x (j.val, r)) ?_ (leastComponentRow_representative a x (j.val, r))).symm
    exact hw.trans (leastComponentRow_walk a x (j.val, r))
  unfold prefixIndexEquiv
  dsimp only [Equiv.ofBijective]
  apply Subtype.ext
  change (vertexLabel a x (i.val, r)).val = (vertexLabel a x (j.val, r)).val
  unfold vertexLabel
  exact congrArg (fun q : Fin (2 * k) => (q, r)) hrep

/-- The prefix acceptance event pulls back to independent componentwise path
orders under the retained-row equivalence (DV, conditioning paragraph before
(64)). The Lean pullback uses `componentRowEnumeration_strictAnti` to reverse
indices between physical row order and component order. -/
theorem prefixEvent_preimage_componentOrder {k ℓ : ℕ} (t : ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (grid : Fin (2 * k) → Fin (ℓ + 1) → ℝ)
    (hgrid : ∀ s, StrictAnti (fun i => grid i s)) :
    let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let V := {v : ComponentLabel (adjacency δ grid) //
      v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
    let S := Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card
    let C := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
    let e := prefixIndexEquiv δ hδ hk r grid hgrid
    let reindex : (S → C) → (P → C) := fun f i => f (e i)
    reindex ⁻¹' prefixEvent t δ hk r grid =
      {f | ∀ v u, StrictMono (fun j => f ⟨v, j⟩ u)} := by
  classical
  let P := {i : Fin (2 * k) // i.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let V := {v : ComponentLabel (adjacency δ grid) //
    v.val.2 = r ∧ v.val.1.val < DVBridgeSpliceEvents.spliceCut δ hk r grid}
  let S := Σ v : V, Fin (componentRows (adjacency δ grid) v.val.val).card
  let C := C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
  let e := prefixIndexEquiv δ hδ hk r grid hgrid
  let reindex : (S → C) → (P → C) := fun f i => f (e i)
  -- The inverse equivalence recovers both physical rows in a component.
  have hforward (f : S → C) (hf : reindex f ∈ prefixEvent t δ hk r grid) :
      ∀ v u, StrictMono (fun j => f ⟨v, j⟩ u) := by
    intro v
    apply (prefix_component_order_iff t δ hk r grid hgrid v
      (fun j => f ⟨v, j⟩)).mp
    intro u a b hab hw
    let i := e.symm ⟨v, b⟩
    let j := e.symm ⟨v, a⟩
    have hi := prefixIndexEquiv_row δ hδ hk r grid hgrid i
    have hj := prefixIndexEquiv_row δ hδ hk r grid hgrid j
    have hei : e i = ⟨v, b⟩ := e.apply_symm_apply _
    have hej : e j = ⟨v, a⟩ := e.apply_symm_apply _
    rw [hei] at hi
    rw [hej] at hj
    have hphys : i.val < j.val := by
      rw [← hi, ← hj]
      exact componentRowEnumeration_strictAnti (adjacency δ grid) v.val.val hab
    have hw' : AiryBridgeComponents.Walk δ grid (i.val, r) (j.val, r) := by
      simpa only [← hi, ← hj] using hw
    simpa only [reindex, hei, hej] using hf u i j hphys hw'
  -- Connected physical rows share a label; antitonicity reverses their indices.
  have hreverse (f : S → C) (hf : ∀ v u, StrictMono (fun j => f ⟨v, j⟩ u)) :
      reindex f ∈ prefixEvent t δ hk r grid := by
    intro u i j hij hw
    have hlabels := prefix_connected_label_eq δ hδ hk r grid hgrid i j hw
    have hi := prefixIndexEquiv_row δ hδ hk r grid hgrid i
    have hj := prefixIndexEquiv_row δ hδ hk r grid hgrid j
    change f (e j) u < f (e i) u
    generalize hei : e i = pi at hlabels hi ⊢
    generalize hej : e j = pj at hlabels hj ⊢
    rcases pi with ⟨vi, ai⟩
    rcases pj with ⟨vj, bj⟩
    have hv : vi = vj := Subtype.ext hlabels
    cases hv
    have hrev : bj < ai := by
      by_contra hn
      have hle : ai ≤ bj := le_of_not_gt hn
      rcases hle.eq_or_lt with heq | hlt
      · subst bj
        exact (lt_irrefl _) (by simpa only [← hi, ← hj] using hij)
      · have hh := componentRowEnumeration_strictAnti (adjacency δ grid) vi.val.val hlt
        exact (lt_asymm hij) (by simpa only [hi, hj] using hh)
    exact hf vi u hrev
  change reindex ⁻¹' prefixEvent t δ hk r grid = _
  ext f
  exact ⟨hforward f, hreverse f⟩

/-- The prefix marginal of a conditioned cell is the free prefix product
conditioned on its original component order, by `gridCellFreeKernel_split`
and `spliceAcceptance_iff_events` (DV before (64)). -/
theorem conditioned_cell_prefix_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k) (r : Fin ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (hlegal : h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk) :
    (cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h)
      (spliceCellSection t ht hℓ δ hk r h)).map (fun z i => z i.val) =
      cond (Measure.pi fun i : {i : Fin (2 * k) //
          i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1} =>
        (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
          (h.1 i.val r.castSucc) (h.1 i.val r.succ)
          (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
        (prefixEvent t δ hk r h.1) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin (2 * k) => C(Icc (meshTime t ℓ r.castSucc)
      (meshTime t ℓ r.succ), ℝ))
    (fun i => i.val < DVBridgeSpliceEvents.spliceCut δ hk r h.1)
  let A := prefixEvent t δ hk r h.1
  let B := suffixEvent t ht hℓ δ hk r h
  let μ := DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h
  let bridge := fun i : Fin (2 * k) =>
    (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (h.1 i r.castSucc) (h.1 i r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure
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
  -- The full physical acceptance event is contained in the splice section.
  have hpositive : 0 < μ (e ⁻¹' (A ×ˢ B)) := by
    apply (DVBridgeSpliceKernel.gridCellEvent_pos t ht hℓ hk r h hlegal).trans_le
    apply measure_mono
    intro z hz
    change ∀ u, StrictAnti (fun i => z i u) ∧
      ∀ i, h.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < z i u at hz
    exact ⟨fun u _ _ hij _ => (hz u).1 hij,
      ⟨fun u _ _ hij => (hz u).1 hij, fun u i => (hz u).2 i.val⟩⟩
  have hmass : μ (e ⁻¹' (A ×ˢ B)) = ν A * ρ B := by
    rw [← e.map_apply (A ×ˢ B), hsplit, Measure.prod_prod]
  have hpos : 0 < ν A * ρ B := hmass ▸ hpositive
  have hν : ν A ≠ 0 := fun hz => hpos.ne' (by rw [hz, zero_mul])
  have hρ : ρ B ≠ 0 := fun hz => hpos.ne' (by rw [hz, mul_zero])
  -- Transport the conditioning and distribute its normalizing factor.
  have hcond : (cond μ (e ⁻¹' (A ×ˢ B))).map e = (cond ν A).prod (cond ρ B) := by
    rw [map_cond_preimage μ e e.measurable _ (hA.prod hB), hsplit]
    simp only [ProbabilityTheory.cond, Measure.prod_prod, ← Measure.prod_restrict,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rw [ENNReal.mul_inv (Or.inl hν) (Or.inr hρ), mul_comm (ν A)⁻¹ (ρ B)⁻¹]
  -- The conditioned suffix has mass one and disappears under first projection.
  have : IsProbabilityMeasure (cond ρ B) := cond_isProbabilityMeasure hρ
  change (cond μ (e ⁻¹' (A ×ˢ B))).map (Prod.fst ∘ e) = cond ν A
  rw [← Measure.map_map measurable_fst e.measurable, hcond, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- Cell families whose physical rows match at adjacent mesh nodes, as required
by `concatenateRows` in DOV Definition D:bridge-rep. -/
abbrev MatchingCells (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :=
  {z : (r : Fin ℓ) → Fin n → C(Icc (meshTime t ℓ r.castSucc)
    (meshTime t ℓ r.succ), ℝ) //
    ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => z r i))}

/-- Glue all matching physical cell rows using `concatenateRows`
(DOV Definition D:bridge-rep). -/
def glueCells (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (z : MatchingCells n ℓ t ht hℓ) : Fin n → C(Icc (0 : ℝ) t, ℝ) :=
  concatenateRows n t ht ℓ hℓ ⟨fun i r => z.val r i, z.property⟩

/-- The physical rowwise gluing map is measurable by
`measurable_concatenateRows` (DOV Definition D:bridge-rep). -/
theorem measurable_glueCells (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (glueCells n ℓ t ht hℓ) := by
  apply (measurable_concatenateRows n t ht ℓ hℓ).comp
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun i => Measurable.of_eval fun r =>
    (measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_subtypeVal)

/-- Restricting each glued row recovers every physical input cell, by
`concatenateRows_restrict` (DOV Definition D:bridge-rep). -/
theorem glueCells_restrict (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (z : MatchingCells n ℓ t ht hℓ) (r : Fin ℓ) (i : Fin n) :
    (((glueCells n ℓ t ht hℓ z i).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
        (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) = z.val r i := by
  exact concatenateRows_restrict n t ht ℓ hℓ _ i r

/-- The legal physical splice is supported on matching cells, by
`spliceKernel_endpoints_ae` and `adjacentMatching_of_gridEndpoints`
(DV conditioning paragraph before (64)). -/
theorem spliceKernel_matching_ae {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hk : 0 < k)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk}) :
    ∀ᵐ z ∂DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h,
      ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => z r i)) := by
  filter_upwards [DVBridgeSpliceKernel.spliceKernel_endpoints_ae t ht hℓ δ hk h] with z hz
  intro i
  exact adjacentMatching_of_gridEndpoints t ht ℓ hℓ (h.val.1 i) (fun r => z r i)
    (fun r => (hz r i).1) (fun r => (hz r i).2)

/-- All physical cell restrictions of the concatenated law are jointly the
assigned component paths, by `map_endpointSampleLaw` and
`concatenateRows_restrict` (DOV Definition D:bridge-rep). -/
theorem concatenatedLaw_joint_cells {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    (concatenatedLaw t ht hℓ a x).map (fun f i r =>
      ((f i).restrict (cell t ℓ r)).comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) =
    (componentProductLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a x).map
        (assignedPhysicalCells t ht hℓ a x) := by
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
  let R := fun (f : Fin n → C(Icc (0 : ℝ) t, ℝ)) i r =>
    ((f i).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
        (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro r
    change Measurable (fun f : Fin n → C(Icc (0 : ℝ) t, ℝ) =>
      (f i).comp ((ContinuousMap.id _).restrict (cell t ℓ r) |>.comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩))
    exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  -- Recover all coordinates at once before discarding the endpoint subtype.
  have he : (fun X => R (endpointConcatenation t ht hℓ a x X)) =
      (fun X => assignedPhysicalCells t ht hℓ a x X.val) := by
    funext X i r
    exact concatenateRows_restrict n t ht ℓ hℓ _ i r
  change Measure.map R ((endpointSampleLaw T hT a x).map
      (endpointConcatenation t ht hℓ a x)) =
    Measure.map (assignedPhysicalCells t ht hℓ a x) (componentProductLaw T hT a x)
  rw [Measure.map_map hR (measurable_endpointConcatenation t ht hℓ a x)]
  change Measure.map (fun X => R (endpointConcatenation t ht hℓ a x X)) _ = _
  rw [he]
  change Measure.map (assignedPhysicalCells t ht hℓ a x ∘ Subtype.val) _ = _
  calc
    _ = Measure.map (assignedPhysicalCells t ht hℓ a x)
        ((endpointSampleLaw T hT a x).map (fun X : endpointSamples T hT a x => X.val)) :=
      (Measure.map_map (measurable_assignedPhysicalCells t ht hℓ a x)
        measurable_subtypeVal).symm
    _ = _ := congrArg (Measure.map (assignedPhysicalCells t ht hℓ a x))
      (map_endpointSampleLaw T hT a x)

/-- The domain of `glueCells` is measurable by `PathLaws.isClosed_compatible`
and `compatible_of_adjacentMatching` (DOV Definition D:bridge-rep). -/
theorem measurableSet_matchingCells (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    MeasurableSet {z : (r : Fin ℓ) → Fin n →
        C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) |
      ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => z r i))} := by
  -- Adjacent endpoint agreement is equivalent to compatibility on all overlaps.
  rw [show {z : (r : Fin ℓ) → Fin n →
        C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) |
      ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (fun r => z r i))} =
      ⋂ i : Fin n, {z | PathLaws.Compatible (cell t ℓ)
        (physicalCells t ht ℓ hℓ (fun r => z r i))} by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i => compatible_of_adjacentMatching t ht ℓ hℓ _ (h i),
      fun h i r s _ u hr hs _ => h i r s u hr hs⟩]
  let (r : Fin ℓ) : CompactSpace (cell t ℓ r) :=
    isCompact_iff_compactSpace.mp (isClosed_cell t ℓ r).isCompact
  exact MeasurableSet.iInter fun i => (PathLaws.isClosed_compatible (cell t
    ℓ)).measurableSet.preimage
    ((measurable_physicalCells t ht ℓ hℓ).comp
      (Measurable.of_eval fun r => (measurable_pi_apply i).comp (measurable_pi_apply r)))

/-- Extend `glueCells` measurably for kernel pushforwards in DV before (64). -/
def glueCellsTotal (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    ((r : Fin ℓ) → Fin n → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) →
      Fin n → C(Icc (0 : ℝ) t, ℝ) :=
  Function.extend (Subtype.val : MatchingCells n ℓ t ht hℓ → _)
    (glueCells n ℓ t ht hℓ) (fun _ => 0)

/-- The extension of `glueCells` is measurable by `measurableSet_matchingCells`
(DV before (64)). -/
theorem measurable_glueCellsTotal (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (glueCellsTotal n ℓ t ht hℓ) :=
  (MeasurableEmbedding.subtypeVal (measurableSet_matchingCells n ℓ t ht hℓ)).measurable_extend
    (measurable_glueCells n ℓ t ht hℓ) measurable_const

/-- On its matching domain the extension equals `glueCells`
by `Function.Injective.extend_apply` (DV before (64)). -/
theorem glueCellsTotal_apply (n ℓ : ℕ) (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (z : MatchingCells n ℓ t ht hℓ) :
    glueCellsTotal n ℓ t ht hℓ z.val = glueCells n ℓ t ht hℓ z :=
  Subtype.val_injective.extend_apply _ _ z

end
end PathLaws.LastPassage.DVBridgeSpliceProjection
