/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CompactBoxPathGluing

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Assembly of the cell samples in DOV Definition D:bridge-rep. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeConcatenatedLaw

open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.AiryBridgeRepresentativeAssignment
open PathLaws.LastPassage.AiryBridgeCellGluing
open MeasureTheory Set
open scoped NNReal

noncomputable section

/-- On a fixed adjacency fiber, the component and coordinate selected for
each row are independent of the grid values, by `assignRows`
(DOV Definition D:bridge-rep). -/
theorem assignRows_eq_of_fiber {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a)
    (X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    assignRows T a x X = assignRows T a y X := by
  -- The finite component sets depend only on the fixed adjacency matrix;
  -- their nonemptiness and enumeration proofs do not affect the choices.
  rfl

/-- Translate a physical interval to an interval beginning at zero, as in
`physicalCells` (DOV Definition D:bridge-rep). -/
def intervalClock (a b : ℝ) :
    C(Set.Icc a b, Set.Icc (0 : ℝ) (b - a)) where
  toFun x := ⟨x.val - a, sub_nonneg.mpr x.property.1, sub_le_sub_right x.property.2 a⟩
  continuous_toFun := (continuous_subtypeVal.sub continuous_const).subtype_mk _

/-- Translation of a zero-based path to its physical interval is measurable,
by `ContinuousMap.continuous_precomp` (DOV Definition D:bridge-rep). -/
theorem measurable_intervalClock_paths (a b : ℝ) :
    Measurable (fun f : C(Set.Icc (0 : ℝ) (b - a), ℝ) =>
      f.comp (intervalClock a b)) := by
  -- Precomposition by the fixed continuous clock is continuous on path space.
  exact (ContinuousMap.continuous_precomp (intervalClock a b)).measurable

/-- Concatenate each row of an endpoint-compatible physical cell family,
using `concatenate` (DOV Definition D:bridge-rep). -/
def concatenateRows (n : ℕ) (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : Fin n → ∀ r : Fin ℓ,
      C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
        ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (f i))}) :
    Fin n → C(Set.Icc (0 : ℝ) t, ℝ) :=
  fun i => concatenate t ht ℓ hℓ ⟨physicalCells t ht ℓ hℓ (f.val i), f.property i⟩

/-- Rowwise concatenation is measurable on the endpoint-compatible subtype,
by `measurable_concatenate_physical` (DOV Definition D:bridge-rep). -/
theorem measurable_concatenateRows (n : ℕ) (t : ℝ) (ht : 0 < t)
    (ℓ : ℕ) (hℓ : 0 < ℓ) : Measurable (concatenateRows n t ht ℓ hℓ) := by
  -- Project one physical row into the matching subtype, then concatenate.
  apply Measurable.of_eval
  intro i
  have hrow : Measurable (fun f : {f : Fin n → ∀ r : Fin ℓ,
      C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
        ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (f i))} =>
      (⟨f.val i, f.property i⟩ : {g : ∀ r : Fin ℓ,
        C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
          AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ g)})) := by
    apply Measurable.subtype_mk
    exact (measurable_pi_apply i).comp measurable_subtypeVal
  exact (measurable_concatenate_physical t ht ℓ hℓ).comp hrow

/-- Physical cell paths with the same observed grid endpoints match on
adjacent cells, by `physicalCells` (DOV Definition D:bridge-rep). -/
theorem adjacentMatching_of_gridEndpoints (t : ℝ) (ht : 0 < t)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (z : Fin (ℓ + 1) → ℝ)
    (f : ∀ r : Fin ℓ,
      C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))
    (hl : ∀ r, f r ⟨meshTime t ℓ r.castSucc, le_rfl,
      le_of_lt (meshTime_lt t ht ℓ hℓ r)⟩ = z r.castSucc)
    (hr : ∀ r, f r ⟨meshTime t ℓ r.succ,
      le_of_lt (meshTime_lt t ht ℓ hℓ r), le_rfl⟩ = z r.succ) :
    AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ f) := by
  -- Both restrictions evaluate to the same observed value at the shared node.
  intro r s hrs x hxr hxs hx
  have hi : r.succ = s.castSucc := Fin.ext hrs.symm
  have hx' : x.val = meshTime t ℓ r.succ := by rw [hi]; exact hx
  change f r ⟨x.val, hxr⟩ = f s ⟨x.val, hxs⟩
  have er : (⟨x.val, hxr⟩ : Set.Icc (meshTime t ℓ r.castSucc)
      (meshTime t ℓ r.succ)) = ⟨meshTime t ℓ r.succ,
        le_of_lt (meshTime_lt t ht ℓ hℓ r), le_rfl⟩ := Subtype.ext hx'
  have es : (⟨x.val, hxs⟩ : Set.Icc (meshTime t ℓ s.castSucc)
      (meshTime t ℓ s.succ)) = ⟨meshTime t ℓ s.castSucc, le_rfl,
        le_of_lt (meshTime_lt t ht ℓ hℓ s)⟩ := Subtype.ext hx
  rw [er, es, hr, hl, hi]

/-- Every mesh cell has the duration prescribed in DOV Definition D:bridge-rep. -/
theorem meshTime_succ_sub_castSucc (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) :
    meshTime t ℓ r.succ - meshTime t ℓ r.castSucc = t / ℓ := by
  simp only [meshTime, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
  ring

/-- Translate each physical mesh cell to the common sampling interval. -/
def meshCellClock (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) :
    C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ),
      Set.Icc (0 : ℝ) (t / ℓ)) :=
  let e := Homeomorph.setCongr (congrArg (Set.Icc (0 : ℝ))
    (meshTime_succ_sub_castSucc t ℓ r))
  (⟨e, e.continuous⟩ : C(_, _)).comp
    (intervalClock (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ))

private theorem assignedRows_matching_of_endpoints {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : ∀ v : ComponentLabel a, Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (t / ℓ), ℝ))
    (hX : ∀ i r,
      assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r) ⟨0, le_rfl, (show (0 : ℝ) ≤ t / ℓ by
        positivity)⟩ = x.val i r.castSucc ∧
      assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r) ⟨t / ℓ, (show (0 : ℝ) ≤ t / ℓ by positivity),
        le_rfl⟩ = x.val i r.succ) :
    ∀ i : Fin n, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
      (fun r => (assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r)).comp
        (meshCellClock t ℓ r))) := by
  intro i
  apply adjacentMatching_of_gridEndpoints t ht ℓ hℓ (x.val i)
  -- Translate each physical cell endpoint to the corresponding bridge endpoint.
  · intro r
    let left : Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) := ⟨meshTime t ℓ r.castSucc,
      le_rfl, (meshTime_lt t ht ℓ hℓ r).le⟩
    have hleft : meshCellClock t ℓ r left = (⟨0, le_rfl, (by positivity)⟩ : Set.Icc (0 : ℝ) (t / ℓ))
      := by
      apply Subtype.ext
      exact sub_self _
    change assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r) (meshCellClock t ℓ r left) = x.val i
      r.castSucc
    rw [hleft]
    exact (hX i r).1
  · intro r
    let right : Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) := ⟨meshTime t ℓ r.succ,
      (meshTime_lt t ht ℓ hℓ r).le, le_rfl⟩
    have hright : meshCellClock t ℓ r right = (⟨t / ℓ, (by positivity), le_rfl⟩ : Set.Icc (0 : ℝ) (t
      / ℓ)) := by
      apply Subtype.ext
      exact meshTime_succ_sub_castSucc t ℓ r
    change assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r) (meshCellClock t ℓ r right) =
        x.val i r.succ
    rw [hright]
    exact (hX i r).2

/-- The translated component samples match at the observed grid values
almost surely, as required for rowwise concatenation in DOV D:bridge-rep. -/
theorem ae_assignRows_adjacentMatching {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    ∀ᵐ X ∂componentProductLaw T hT a x, ∀ i : Fin n,
      AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
        (fun r => (assignRows T a x X (i, r)).comp (meshCellClock t ℓ r))) := by
  intro T hT
  filter_upwards [ae_assignRows_endpoints T hT a x] with X hX
  -- The full-mass endpoint event supplies the shared endpoint-to-matching implication.
  exact assignedRows_matching_of_endpoints t ht hℓ a x X
    (fun i r => hX (i, r))

/-- Translate the assigned component paths onto their physical mesh cells,
using `assignRows` and `meshCellClock` (DOV Definition D:bridge-rep). -/
def assignedPhysicalCells {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (t / ℓ), ℝ)) :
    Fin n → ∀ r : Fin ℓ,
      C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
  fun i r => (assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r)).comp
    (meshCellClock t ℓ r)

/-- The physical cell assignment is measurable, by `measurable_assignRows`
and continuous precomposition (DOV Definition D:bridge-rep). -/
theorem measurable_assignedPhysicalCells {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measurable (assignedPhysicalCells t ht hℓ a x) := by
  -- Project each assigned row and precompose by the fixed cell clock.
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro r
  exact (ContinuousMap.continuous_precomp (meshCellClock t ℓ r)).measurable.comp
    ((measurable_pi_apply (i, r)).comp
      (measurable_assignRows ⟨t / ℓ, by positivity⟩ a x))

/-- Physical cell assignments depend only on the adjacency fiber, by
`assignRows_eq_of_fiber` (DOV Definition D:bridge-rep). -/
theorem assignedPhysicalCells_eq_of_fiber {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a)
    (X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (t / ℓ), ℝ)) :
    assignedPhysicalCells t ht hℓ a x X = assignedPhysicalCells t ht hℓ a y X := by
  -- The cell clocks are fixed, and row selection is constant on the fiber.
  funext i r
  change (assignRows ⟨t / ℓ, by positivity⟩ a x X (i, r)).comp _ =
    (assignRows ⟨t / ℓ, by positivity⟩ a y X (i, r)).comp _
  rw [assignRows_eq_of_fiber ⟨t / ℓ, by positivity⟩ a x y X]

/-- Concatenation of the common compatible samples on a fixed adjacency fiber,
using `concatenateRows` (DOV Definition D:bridge-rep). -/
def compatibleConcatenation {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : {X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (t / ℓ), ℝ) //
        ∀ i, AdjacentMatching t ℓ
          (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))}) :
    Fin n → C(Set.Icc (0 : ℝ) t, ℝ) :=
  concatenateRows n t ht ℓ hℓ ⟨assignedPhysicalCells t ht hℓ a x X.val, X.property⟩

/-- The common compatible-sample concatenation is measurable, by
`measurable_assignedPhysicalCells` and `measurable_concatenateRows`
(DOV Definition D:bridge-rep). -/
theorem measurable_compatibleConcatenation {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measurable (compatibleConcatenation t ht hℓ a x) := by
  -- Map the sample subtype into the compatible physical-cell subtype.
  apply (measurable_concatenateRows n t ht ℓ hℓ).comp
  apply Measurable.subtype_mk
  exact (measurable_assignedPhysicalCells t ht hℓ a x).comp measurable_subtypeVal

/-- The physical cell assignment is almost surely compatible, by
`ae_assignRows_adjacentMatching` (DOV Definition D:bridge-rep). -/
theorem ae_assignedPhysicalCells_matching {n ℓ : ℕ} {δ : ℝ}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    ∀ᵐ X ∂componentProductLaw ⟨t / ℓ, by positivity⟩ (by
        change 0 < t / (ℓ : ℝ); positivity) a x,
      ∀ i, AdjacentMatching t ℓ
        (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i)) := by
  -- The endpoint support theorem gives precisely this compatibility event.
  exact ae_assignRows_adjacentMatching t ht hℓ a x

/-- Restricting a concatenated row to a closed mesh cell recovers the
assigned component path on that cell, by `concatenate_physical_restrict`
(DOV Definition D:bridge-rep). -/
theorem concatenateRows_restrict (n : ℕ) (t : ℝ) (ht : 0 < t)
    (ℓ : ℕ) (hℓ : 0 < ℓ)
    (f : {f : Fin n → ∀ r : Fin ℓ,
      C(Set.Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) //
        ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ (f i))})
    (i : Fin n) (r : Fin ℓ) :
    (((concatenateRows n t ht ℓ hℓ f i).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
        (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) = f.val i r := by
  -- The physical gluing theorem recovers each row's original cell path.
  exact concatenate_physical_restrict t ht ℓ hℓ (f.val i) (f.property i) r


/-- Component samples with the observed endpoints on every assigned row
(DOV Definition D:bridge-rep). -/
def endpointSamples {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Set (∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  {X | ∀ v : Vertex n ℓ,
    (assignRows T a x X v) ⟨0, le_rfl, hT.le⟩ = x.val v.1 v.2.castSucc ∧
    (assignRows T a x X v) ⟨T, T.val_nonneg, le_rfl⟩ = x.val v.1 v.2.succ}

/-- The endpoint event is measurable, by `measurable_assignRows`
(DOV Definition D:bridge-rep). -/
theorem measurableSet_endpointSamples {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (a : Vertex n ℓ → Vertex n ℓ → Bool)
    (x : LegalFiber δ a) : MeasurableSet (endpointSamples T hT a x) := by
  -- The event is a finite intersection of measurable endpoint equalities.
  simp only [endpointSamples, Set.ofPred_forall, Set.ofPred_and]
  apply MeasurableSet.iInter
  intro v
  exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply v).comp (measurable_assignRows T a x))) measurable_const).inter
    (measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp
    ((measurable_pi_apply v).comp (measurable_assignRows T a x))) measurable_const)

/-- The full-mass endpoint-compatible component measure
(DOV Definition D:bridge-rep). -/
def endpointSampleLaw {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measure (endpointSamples T hT a x) :=
  Measure.comap Subtype.val (componentProductLaw T hT a x)

/-- Inclusion recovers the full component product law, by
`ae_assignRows_endpoints` (DOV Definition D:bridge-rep). -/
theorem map_endpointSampleLaw {n ℓ : ℕ} {δ : ℝ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    (endpointSampleLaw T hT a x).map Subtype.val = componentProductLaw T hT a x := by
  -- Restricting to the endpoint event loses no mass.
  rw [endpointSampleLaw, map_comap_subtypeVal (measurableSet_endpointSamples T hT a x)]
  exact Measure.restrict_eq_self_of_ae_mem (ae_assignRows_endpoints T hT a x)

/-- Endpoint-compatible samples give compatible physical rows, by
`adjacentMatching_of_gridEndpoints` (DOV Definition D:bridge-rep). -/
theorem endpointSamples_matching {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : endpointSamples ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a x) :
    ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
      (assignedPhysicalCells t ht hℓ a x X.val i)) := by
  -- Endpoint samples instantiate the shared implication on raw component paths.
  change ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
    (fun r => (assignRows ⟨t / ℓ, by positivity⟩ a x X.val (i, r)).comp
      (meshCellClock t ℓ r)))
  exact assignedRows_matching_of_endpoints t ht hℓ a x X.val
    (fun i r => ⟨(X.property (i, r)).1, (X.property (i, r)).2⟩)

/-- An endpoint-compatible sample for any observation in the fiber belongs to
the common compatibility event, by `endpointSamples_matching` and
`assignedPhysicalCells_eq_of_fiber` (DOV Definition D:bridge-rep). -/
theorem endpointSamples_common_matching {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool)
    (x y : LegalFiber δ a)
    (X : endpointSamples ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a y) :
    ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
      (assignedPhysicalCells t ht hℓ a x X.val i)) := by
  -- Endpoint support gives matching for y, and the assignment is shared.
  rw [assignedPhysicalCells_eq_of_fiber t ht hℓ a x y X.val]
  exact endpointSamples_matching t ht hℓ a y X

/-- Concatenate the endpoint-compatible component samples
(DOV Definition D:bridge-rep). -/
def endpointConcatenation {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (X : endpointSamples ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a x) : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) :=
  concatenateRows n t ht ℓ hℓ ⟨assignedPhysicalCells t ht hℓ a x X.val,
    endpointSamples_matching t ht hℓ a x X⟩

/-- Concatenation on the endpoint subtype is measurable, by
`measurable_concatenateRows` (DOV Definition D:bridge-rep). -/
theorem measurable_endpointConcatenation {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measurable (endpointConcatenation t ht hℓ a x) := by
  -- Form the compatible physical family and apply measurable concatenation.
  apply (measurable_concatenateRows n t ht ℓ hℓ).comp
  apply Measurable.subtype_mk
  exact (measurable_assignedPhysicalCells t ht hℓ a x).comp measurable_subtypeVal

/-- The conditional concatenated law on a fixed legal fiber
(DOV Definition D:bridge-rep). -/
def concatenatedLaw {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measure (Fin n → C(Set.Icc (0 : ℝ) t, ℝ)) :=
  (endpointSampleLaw ⟨t / ℓ, by positivity⟩ (by
    change 0 < t / (ℓ : ℝ); positivity) a x).map (endpointConcatenation t ht hℓ a x)


/-- The restriction of the concatenated law to one physical cell is the
corresponding coordinate of its variance-two component bridge law, by
`concatenateRows_restrict` and `componentProductLaw_marginal`
(DOV Definition D:bridge-rep). -/
theorem concatenatedLaw_cell_marginal {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (i : Fin n) (r : Fin ℓ) :
    (concatenatedLaw t ht hℓ a x).map (fun f =>
      ((f i).restrict (cell t ℓ r)).comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩) =
    (varianceTwoBridgeLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity)
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).1
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).2).map
      (fun Y => (Y (vertexIndex a x (i, r))).comp (meshCellClock t ℓ r)) := by
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
  let R := fun f : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) =>
    ((f i).restrict (cell t ℓ r)).comp
      ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
        (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩
  let P := fun Y : Fin (componentRows a (vertexLabel a x (i, r)).val).card →
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    (Y (vertexIndex a x (i, r))).comp (meshCellClock t ℓ r)
  have hR : Measurable R := by
    change Measurable (fun f : Fin n → C(Set.Icc (0 : ℝ) t, ℝ) =>
      (f i).comp ((ContinuousMap.id _).restrict (cell t ℓ r) |>.comp
        ⟨(cellHomeomorph t ht ℓ hℓ r).symm,
          (cellHomeomorph t ht ℓ hℓ r).continuous_invFun⟩))
    exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have hP : Measurable P := (ContinuousMap.continuous_precomp _).measurable.comp
    (measurable_pi_apply _)
  -- Restriction of each concatenation recovers the assigned component coordinate.
  have he : (fun X => R (endpointConcatenation t ht hℓ a x X)) =
      (fun X => P (X.val (vertexLabel a x (i, r)))) := by
    funext X
    exact concatenateRows_restrict n t ht ℓ hℓ _ i r
  -- Push forward the full-mass subtype and then the selected product coordinate.
  change Measure.map R ((endpointSampleLaw T hT a x).map
    (endpointConcatenation t ht hℓ a x)) = _
  rw [Measure.map_map hR (measurable_endpointConcatenation t ht hℓ a x)]
  change Measure.map (fun X => R (endpointConcatenation t ht hℓ a x X)) _ = _
  rw [he]
  change Measure.map ((P ∘ (fun X => X (vertexLabel a x (i, r)))) ∘ Subtype.val)
    (endpointSampleLaw T hT a x) = Measure.map P (varianceTwoBridgeLaw T hT
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).1
      (componentEndpointPair a (vertexLabel a x (i, r)).val x).2)
  rw [← Measure.map_map (hP.comp (measurable_pi_apply _)) measurable_subtypeVal,
    map_endpointSampleLaw]
  rw [← Measure.map_map hP (measurable_pi_apply _), componentProductLaw_marginal]

/-- The common compatibility event is measurable, by pulling back the closed
overlap-agreement set on each cell family (DOV Definition D:bridge-rep). -/
theorem measurableSet_compatibleSamples {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    MeasurableSet {X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) |
        ∀ i, AdjacentMatching t ℓ
          (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))} := by
  -- Adjacent matching implies compatibility on every pair of cells.
  have heq : {X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) |
        ∀ i, AdjacentMatching t ℓ
          (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))} =
      ⋂ i : Fin n, {X | PathLaws.Compatible (cell t ℓ)
        (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))} := by
    ext X
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hm i
      exact compatible_of_adjacentMatching t ht ℓ hℓ _ (hm i)
    · intro hm i r s _h u hr hs _hu
      -- Compatibility already gives the agreement on this adjacent overlap.
      exact hm i r s u hr hs
  -- Each row map pulls back the closed compatibility set measurably.
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  let rowMap := fun X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) =>
    physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i)
  have hrow : Measurable rowMap := by
    exact (measurable_physicalCells t ht ℓ hℓ).comp
      ((measurable_pi_apply i).comp (measurable_assignedPhysicalCells t ht hℓ a x))
  let (r : Fin ℓ) : CompactSpace (cell t ℓ r) := isCompact_iff_compactSpace.mp (isClosed_cell t ℓ
    r).isCompact
  exact ((PathLaws.isClosed_compatible (cell t ℓ)).measurableSet).preimage hrow

/-- The product law restricted to the common compatible sample space
(DOV Definition D:bridge-rep). -/
def compatibleSampleLaw {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a) :
    Measure {X : ∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) //
        ∀ i, AdjacentMatching t ℓ
          (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))} :=
  Measure.comap Subtype.val (componentProductLaw ⟨t / ℓ, by positivity⟩ (by
    change 0 < t / (ℓ : ℝ); positivity) a y)

/-- The compatible sample law varies measurably on a fixed fiber, by
`measurable_componentProductLaw` and `Kernel.comapRight`
(DOV Definition D:bridge-rep). -/
theorem measurable_compatibleSampleLaw {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measurable (compatibleSampleLaw t ht hℓ a x) := by
  -- Pull the component kernel back along the compatible-sample inclusion.
  let K : ProbabilityTheory.Kernel (LegalFiber δ a) _ :=
    ⟨_, measurable_componentProductLaw ⟨t / ℓ, by positivity⟩
      (by change 0 < t / (ℓ : ℝ); positivity) a⟩
  have he := MeasurableEmbedding.subtypeVal (measurableSet_compatibleSamples t ht hℓ a x)
  have hK : (K.comapRight he : LegalFiber δ a → Measure _) =
      compatibleSampleLaw t ht hℓ a x :=
    funext (ProbabilityTheory.Kernel.comapRight_apply K he)
  exact hK ▸ (K.comapRight he).measurable

/-- Inclusion of the compatible sample law recovers the full component law,
by `ae_assignedPhysicalCells_matching` and `assignedPhysicalCells_eq_of_fiber`
(DOV Definition D:bridge-rep). -/
theorem map_compatibleSampleLaw {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a) :
    (compatibleSampleLaw t ht hℓ a x y).map Subtype.val = componentProductLaw ⟨t / ℓ, by positivity⟩
      (by
      change 0 < t / (ℓ : ℝ); positivity) a y := by
  -- Endpoint support transfers to the shared assignment on this fiber.
  have hf : ∀ᵐ X ∂componentProductLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a y,
      ∀ i, AdjacentMatching t ℓ (physicalCells t ht ℓ hℓ
        (assignedPhysicalCells t ht hℓ a x X i)) := by
    filter_upwards [ae_assignedPhysicalCells_matching t ht hℓ a y] with X hX
    rw [assignedPhysicalCells_eq_of_fiber t ht hℓ a x y X]
    exact hX
  exact (map_comap_subtypeVal (measurableSet_compatibleSamples t ht hℓ a x) _).trans
    (Measure.restrict_eq_self_of_ae_mem hf)

/-- Common-subtype concatenation is the endpoint construction on every fiber,
by `map_endpointSampleLaw` and `map_compatibleSampleLaw`
(DOV Definition D:bridge-rep). -/
theorem compatibleConcatenation_map {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a) :
    (compatibleSampleLaw t ht hℓ a x y).map (compatibleConcatenation t ht hℓ a x) =
      concatenatedLaw t ht hℓ a y := by
  -- Embed the endpoint samples into the common compatible subtype.
  let E := fun X : endpointSamples ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a y =>
    (⟨X.val, endpointSamples_common_matching t ht hℓ a x y X⟩ :
      {X : ∀ v : ComponentLabel a,
        Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) //
          ∀ i, AdjacentMatching t ℓ
            (physicalCells t ht ℓ hℓ (assignedPhysicalCells t ht hℓ a x X i))})
  have hE : Measurable E := by
    apply Measurable.subtype_mk
    exact measurable_subtypeVal
  have hmap : (endpointSampleLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a y).map E =
      compatibleSampleLaw t ht hℓ a x y := by
    apply (MeasurableEmbedding.subtypeVal (measurableSet_compatibleSamples t ht hℓ a
      x)).map_injective
    calc
      _ = (endpointSampleLaw ⟨t / ℓ, by positivity⟩ (by
          change 0 < t / (ℓ : ℝ); positivity) a y).map (Subtype.val ∘ E) :=
        Measure.map_map measurable_subtypeVal hE
      _ = _ := by
        change (endpointSampleLaw _ _ a y).map Subtype.val = _
        exact (map_endpointSampleLaw ⟨t / ℓ, by positivity⟩ (by
          change 0 < t / (ℓ : ℝ); positivity) a y).trans
          (map_compatibleSampleLaw t ht hℓ a x y).symm
  -- Both concatenations use the same physical cells on the fiber.
  have he : (fun X => compatibleConcatenation t ht hℓ a x (E X)) =
      endpointConcatenation t ht hℓ a y := by
    funext X
    unfold compatibleConcatenation endpointConcatenation
    apply congrArg (concatenateRows n t ht ℓ hℓ)
    apply Subtype.ext
    exact assignedPhysicalCells_eq_of_fiber t ht hℓ a x y X.val
  unfold concatenatedLaw
  rw [← hmap, Measure.map_map (measurable_compatibleConcatenation t ht hℓ a x) hE]
  exact congrArg (fun f => Measure.map f _) he

/-- The conditional concatenated law varies measurably with legal grid values,
by `compatibleConcatenation_map` and `measurable_compatibleSampleLaw`
(DOV Definition D:bridge-rep). -/
theorem measurable_concatenatedLaw {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) :
    Measurable (concatenatedLaw (δ := δ) t ht hℓ a) := by
  -- Choose a common sample space only when the legal fiber is inhabited.
  by_cases h : Nonempty (LegalFiber δ a)
  · obtain ⟨x⟩ := h
    have hm := (Measure.measurable_map _ (measurable_compatibleConcatenation t ht hℓ a x)).comp
      (measurable_compatibleSampleLaw t ht hℓ a x)
    convert hm using 1
    funext y
    exact (compatibleConcatenation_map t ht hℓ a x y).symm
  · let : IsEmpty (LegalFiber δ a) := not_nonempty_iff.mp h
    exact measurable_of_countable _

/-- The common compatible sample law is a probability measure, by
`map_compatibleSampleLaw` and the component probability laws
(DOV Definition D:bridge-rep). -/
theorem compatibleSampleLaw_isProbability {n ℓ : ℕ} {δ : ℝ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (a : Vertex n ℓ → Vertex n ℓ → Bool) (x y : LegalFiber δ a) :
    IsProbabilityMeasure (compatibleSampleLaw t ht hℓ a x y) := by
  classical
  -- The finite product has unit mass, and inclusion preserves total mass.
  have hp : IsProbabilityMeasure (componentProductLaw ⟨t / ℓ, by positivity⟩ (by
      change 0 < t / (ℓ : ℝ); positivity) a y) := by
    unfold componentProductLaw
    have : ∀ v : ComponentLabel a, IsProbabilityMeasure (varianceTwoBridgeLaw
        ⟨t / ℓ, by positivity⟩ (by change 0 < t / (ℓ : ℝ); positivity)
        (componentEndpointPair a v.val y).1 (componentEndpointPair a v.val y).2) :=
      fun v => varianceTwoBridgeLaw_isProbability _ _ _ _
    infer_instance
  have hm : IsProbabilityMeasure ((compatibleSampleLaw t ht hℓ a x y).map Subtype.val) :=
    (map_compatibleSampleLaw t ht hℓ a x y).symm ▸ hp
  exact Measure.isProbabilityMeasure_of_map measurable_subtypeVal.aemeasurable

end
end PathLaws.LastPassage.AiryBridgeConcatenatedLaw
