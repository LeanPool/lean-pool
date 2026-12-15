/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Theorems.Dowker
public import LeanPool.TopologyByExample.Theorems.MillerConeBlowUpBlocks
public import LeanPool.TopologyByExample.Theorems.MillerConeBlowUp

/-!
# Eight non-countably-metacompact dispersion-free biconnected spaces under diamond

Applying `MillerConeBlowUp` (under `Diamond`, which implies the continuum hypothesis) to eight
separable, totally disconnected, non-countably-metacompact fibres built from
`NyikosDowker.Space` realises all eight non-countably-metacompact rows in the Hausdorff
dispersion-free biconnected cluster of the 28-property study:

1. `MillerNyikosBlowUp`: completely normal, not countably metacompact
   (`1111111110100000100100000000`).
2. `MillerNyikosCantorBlowUp`: normal, not completely normal, not countably metacompact
   (`1111111100100000100100000000`).
3. `MillerNyikosSorgenfreyBlowUp`: completely regular, not normal, not countably metacompact
   (`1111111000100000100100000000`).
4. `MillerNyikosDeletedCorkscrewBlowUp`: regular, functionally Hausdorff, not completely regular,
   not countably metacompact (`1111110000100000100100000000`).
5. `MillerNyikosCorkscrewBlowUp`: regular, not functionally Hausdorff, not strongly connected,
   not countably metacompact (`1111010000100000100100000000`).
6. `MillerNyikosRationalKBlowUp`: functionally Hausdorff, not regular, not countably metacompact
   (`1111100000100000100100000000`).
7. `MillerNyikosUrysohnBlowUp`: Urysohn, not functionally Hausdorff, not regular, not strongly
   connected, not countably metacompact (`1111000000100000100100000000`).
8. `MillerNyikosNonUrysohnBlowUp`: Hausdorff, not Urysohn, not strongly connected, not countably
   metacompact (`1110000000100000100100000000`).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Topology TopologicalSpace

namespace TopologyByExample

open OrdinalCombinatorics

/-! ### Helper for non-countably-metacompact sums with `NyikosDowker.Space` -/

private theorem not_countablyMetacompactSpace_sum_nyikos {Y : Type*} [TopologicalSpace Y]
    (hdiam : Diamond) : ¬CountablyMetacompactSpace (NyikosDowker.Space hdiam ⊕ Y) := by
  intro h
  have hc : IsClosedEmbedding (Sum.inl : NyikosDowker.Space hdiam → NyikosDowker.Space hdiam ⊕ Y) :=
    IsClosedEmbedding.inl
  exact NyikosDowker.physical_not_countablyMetacompactSpace _ _ hc.countablyMetacompactSpace

private theorem not_completelyNormalSpace_sum_inr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : ¬CompletelyNormalSpace Y) : ¬CompletelyNormalSpace (X ⊕ Y) :=
  fun hcn ↦ h (completelyNormalSpace_sum_iff.mp hcn).2

private theorem not_normalSpace_sum_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ¬NormalSpace Y) : ¬NormalSpace (X ⊕ Y) :=
  fun hn ↦ h (normalSpace_sum_iff.mp hn).2

private theorem not_completelyRegularSpace_sum_inr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : ¬CompletelyRegularSpace Y) : ¬CompletelyRegularSpace (X ⊕ Y) :=
  fun hcr ↦ h (completelyRegularSpace_sum_iff.mp hcr).2

private theorem not_functionallyHausdorffSpace_sum_inr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : ¬FunctionallyHausdorffSpace Y) :
    ¬FunctionallyHausdorffSpace (X ⊕ Y) :=
  fun hfh ↦ h (functionallyHausdorffSpace_sum_iff.mp hfh).2

private theorem not_regularSpace_sum_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ¬RegularSpace Y) : ¬RegularSpace (X ⊕ Y) :=
  fun hreg ↦ h (regularSpace_sum_iff.mp hreg).2

private theorem not_t25Space_sum_inr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ¬T25Space Y) : ¬T25Space (X ⊕ Y) :=
  fun ht ↦ h (t25Space_sum_iff.mp ht).2

/-! ### Space 1: Completely normal, biconnected, dispersion-free, not countably metacompact -/

/-- The Miller cone blow-up over Nyikos's diamond Dowker space. -/
abbrev MillerNyikosBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis (NyikosDowker.Space hdiam)

namespace MillerNyikosBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosBlowUp hdiam) := inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosBlowUp hdiam) := inferInstance
theorem completelyNormalSpace (hdiam : Diamond) :
    CompletelyNormalSpace (MillerNyikosBlowUp hdiam) := inferInstance
theorem biconnectedSpace (hdiam : Diamond) : BiconnectedSpace (MillerNyikosBlowUp hdiam) :=
  MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (NyikosDowker.physical_not_countablyMetacompactSpace _ _)

end MillerNyikosBlowUp

/-! ### Space 2: Normal, not completely normal, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ CantorContinuumCube`. -/
abbrev MillerNyikosCantorBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis (NyikosDowker.Space hdiam ⊕ CantorContinuumCube)

namespace MillerNyikosCantorBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosCantorBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosCantorBlowUp hdiam) := inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosCantorBlowUp hdiam) := inferInstance
theorem normalSpace (hdiam : Diamond) : NormalSpace (MillerNyikosCantorBlowUp hdiam) :=
  inferInstance
theorem not_completelyNormalSpace (hdiam : Diamond) :
    ¬CompletelyNormalSpace (MillerNyikosCantorBlowUp hdiam) :=
  MillerConeBlowUp.not_completelyNormalSpace_of_not
    (not_completelyNormalSpace_sum_inr CantorContinuumCube.not_completelyNormalSpace)
theorem biconnectedSpace (hdiam : Diamond) : BiconnectedSpace (MillerNyikosCantorBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace (NyikosDowker.Space hdiam ⊕ CantorContinuumCube) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosCantorBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosCantorBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosCantorBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosCantorBlowUp

/-! ### Space 3: Completely regular, not normal, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ (SorgenfreyLine × SorgenfreyLine)`. -/
abbrev MillerNyikosSorgenfreyBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis
    (NyikosDowker.Space hdiam ⊕ (SorgenfreyLine × SorgenfreyLine))

namespace MillerNyikosSorgenfreyBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosSorgenfreyBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosSorgenfreyBlowUp hdiam) :=
  inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosSorgenfreyBlowUp hdiam) := inferInstance
theorem completelyRegularSpace (hdiam : Diamond) :
    CompletelyRegularSpace (MillerNyikosSorgenfreyBlowUp hdiam) := inferInstance
theorem not_normalSpace (hdiam : Diamond) :
    ¬NormalSpace (MillerNyikosSorgenfreyBlowUp hdiam) :=
  MillerConeBlowUp.not_normalSpace_of_not
    (not_normalSpace_sum_inr SorgenfreyLine.not_normalSpace_prod)
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosSorgenfreyBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace
      (NyikosDowker.Space hdiam ⊕ (SorgenfreyLine × SorgenfreyLine)) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosSorgenfreyBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosSorgenfreyBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosSorgenfreyBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosSorgenfreyBlowUp

/-! ### Space 4: Regular, functionally Hausdorff, ¬CR, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ DeletedSorgenfreyCorkscrew`. -/
abbrev MillerNyikosDeletedCorkscrewBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis
    (NyikosDowker.Space hdiam ⊕ DeletedSorgenfreyCorkscrew hdiam.continuum_hypothesis)

namespace MillerNyikosDeletedCorkscrewBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  inferInstance
theorem regularSpace (hdiam : Diamond) :
    RegularSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) := inferInstance
theorem functionallyHausdorffSpace (hdiam : Diamond) :
    FunctionallyHausdorffSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) := inferInstance
theorem not_completelyRegularSpace (hdiam : Diamond) :
    ¬CompletelyRegularSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_completelyRegularSpace_of_not
    (not_completelyRegularSpace_sum_inr DeletedSorgenfreyCorkscrew.not_completelyRegularSpace)
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace
      (NyikosDowker.Space hdiam ⊕ DeletedSorgenfreyCorkscrew hdiam.continuum_hypothesis) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosDeletedCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosDeletedCorkscrewBlowUp

/-! ### Space 5: Regular, ¬FH, ¬SC, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ SorgenfreyCorkscrew`. -/
abbrev MillerNyikosCorkscrewBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis
    (NyikosDowker.Space hdiam ⊕ SorgenfreyCorkscrew hdiam.continuum_hypothesis)

namespace MillerNyikosCorkscrewBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosCorkscrewBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosCorkscrewBlowUp hdiam) :=
  inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosCorkscrewBlowUp hdiam) := inferInstance
theorem regularSpace (hdiam : Diamond) : RegularSpace (MillerNyikosCorkscrewBlowUp hdiam) :=
  inferInstance
theorem not_functionallyHausdorffSpace (hdiam : Diamond) :
    ¬FunctionallyHausdorffSpace (MillerNyikosCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_functionallyHausdorffSpace_of_not
    (not_functionallyHausdorffSpace_sum_inr SorgenfreyCorkscrew.not_functionallyHausdorffSpace)
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosCorkscrewBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace
      (NyikosDowker.Space hdiam ⊕ SorgenfreyCorkscrew hdiam.continuum_hypothesis) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosCorkscrewBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosCorkscrewBlowUp

/-! ### Space 6: Functionally Hausdorff, ¬Regular, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ RationalKSpace`. -/
abbrev MillerNyikosRationalKBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis (NyikosDowker.Space hdiam ⊕ RationalKSpace)

namespace MillerNyikosRationalKBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosRationalKBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosRationalKBlowUp hdiam) :=
  inferInstance
theorem functionallyHausdorffSpace (hdiam : Diamond) :
    FunctionallyHausdorffSpace (MillerNyikosRationalKBlowUp hdiam) := inferInstance
theorem not_regularSpace (hdiam : Diamond) :
    ¬RegularSpace (MillerNyikosRationalKBlowUp hdiam) :=
  MillerConeBlowUp.not_regularSpace_of_not
    (not_regularSpace_sum_inr RationalKSpace.not_regularSpace)
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosRationalKBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace (NyikosDowker.Space hdiam ⊕ RationalKSpace) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosRationalKBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosRationalKBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosRationalKBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosRationalKBlowUp

/-! ### Space 7: Urysohn, ¬FH, ¬Regular, ¬SC, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space ⊕ (SorgenfreyCorkscrew ⊕ RationalKSpace)`. -/
abbrev MillerNyikosUrysohnBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis
    (NyikosDowker.Space hdiam ⊕
      (SorgenfreyCorkscrew hdiam.continuum_hypothesis ⊕ RationalKSpace))

namespace MillerNyikosUrysohnBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosUrysohnBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosUrysohnBlowUp hdiam) := inferInstance
theorem t25Space (hdiam : Diamond) : T25Space (MillerNyikosUrysohnBlowUp hdiam) := inferInstance
theorem not_functionallyHausdorffSpace (hdiam : Diamond) :
    ¬FunctionallyHausdorffSpace (MillerNyikosUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_functionallyHausdorffSpace_of_not
    (not_functionallyHausdorffSpace_sum_inr fun hfh ↦
      SorgenfreyCorkscrew.not_functionallyHausdorffSpace
        (functionallyHausdorffSpace_sum_iff.mp hfh).1)
theorem not_regularSpace (hdiam : Diamond) :
    ¬RegularSpace (MillerNyikosUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_regularSpace_of_not
    (not_regularSpace_sum_inr (not_regularSpace_sum_inr RationalKSpace.not_regularSpace))
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosUrysohnBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace
      (SorgenfreyCorkscrew hdiam.continuum_hypothesis ⊕ RationalKSpace) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  let _ : TotallyDisconnectedSpace
      (NyikosDowker.Space hdiam ⊕
        (SorgenfreyCorkscrew hdiam.continuum_hypothesis ⊕ RationalKSpace)) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosUrysohnBlowUp

/-! ### Space 8: Hausdorff, ¬Urysohn, ¬SC, biconnected, dispersion-free, ¬CM -/

/-- The Miller cone blow-up over `NyikosDowker.Space hdiam ⊕ NonUrysohn`. -/
abbrev MillerNyikosNonUrysohnBlowUp (hdiam : Diamond) : Type :=
  MillerConeBlowUp hdiam.continuum_hypothesis (NyikosDowker.Space hdiam ⊕ NonUrysohn)

namespace MillerNyikosNonUrysohnBlowUp

theorem nonempty (hdiam : Diamond) : Nonempty (MillerNyikosNonUrysohnBlowUp hdiam) := inferInstance
theorem nontrivial (hdiam : Diamond) : Nontrivial (MillerNyikosNonUrysohnBlowUp hdiam) :=
  inferInstance
theorem t2Space (hdiam : Diamond) : T2Space (MillerNyikosNonUrysohnBlowUp hdiam) := inferInstance
theorem not_t25Space (hdiam : Diamond) : ¬T25Space (MillerNyikosNonUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_t25Space_of_not
    (not_t25Space_sum_inr NonUrysohn.not_t25Space)
theorem biconnectedSpace (hdiam : Diamond) :
    BiconnectedSpace (MillerNyikosNonUrysohnBlowUp hdiam) := by
  let _ : TotallyDisconnectedSpace (NyikosDowker.Space hdiam ⊕ NonUrysohn) :=
    totallyDisconnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩
  exact MillerConeBlowUp.biconnectedSpace
theorem not_hasDispersionPoint (hdiam : Diamond) :
    ¬HasDispersionPoint (MillerNyikosNonUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_hasDispersionPoint
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (MillerNyikosNonUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_stronglyConnectedSpace
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (MillerNyikosNonUrysohnBlowUp hdiam) :=
  MillerConeBlowUp.not_countablyMetacompactSpace_of_not
    (not_countablyMetacompactSpace_sum_nyikos hdiam)

end MillerNyikosNonUrysohnBlowUp

end TopologyByExample
