/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenFunctionSpaceReflection
public import Mathlib.Topology.Compactness.LocallyFinite

/-!
# Compact-open function spaces on locally finite closed covers

Restriction identifies the compact-open function space with the closed set of
compatible tuples of functions on a locally finite closed cover. In particular,
a countable such cover by pieces with Polish function spaces has a Polish
function space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.ClopenFunctionSpace

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compatible continuous functions on the members of a cover. -/
def compatible (S : ι → Set X) : Set (∀ i, C(S i, Y)) :=
  {f | ∀ i j x (hi : x ∈ S i) (hj : x ∈ S j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩}

/-- Compatibility is a closed condition when the target is Hausdorff. -/
theorem isClosed_compatible [T2Space Y] (S : ι → Set X) : IsClosed (compatible (Y := Y) S) := by
  simp only [compatible, ofPred_forall]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun hi ↦ isClosed_iInter fun hj ↦ ?_
  exact isClosed_eq
    ((continuous_eval_const (⟨x, hi⟩ : S i)).comp (continuous_apply i))
    ((continuous_eval_const (⟨x, hj⟩ : S j)).comp (continuous_apply j))

/-- The compatible tuple obtained by restriction of a global function. -/
def restriction (S : ι → Set X) (f : C(X, Y)) : compatible (Y := Y) S :=
  ⟨fun i ↦ f.restrict (S i), fun _ _ _ _ _ ↦ rfl⟩

/-- Restriction is continuous for the compact-open topologies. -/
theorem continuous_restriction (S : ι → Set X) : Continuous (restriction (Y := Y) S) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i ↦ ContinuousMap.continuous_restrict (S i)

/-- Choose a piece containing a point in a covered space. -/
def coveringIndex (S : ι → Set X) (hcov : ⋃ i, S i = univ) (x : X) : ι :=
  (mem_iUnion.mp (hcov.symm ▸ mem_univ x)).choose

omit [TopologicalSpace X] in
/-- The selected covering piece contains the point. -/
theorem mem_coveringIndex (S : ι → Set X) (hcov : ⋃ i, S i = univ) (x : X) :
    x ∈ S (coveringIndex S hcov x) :=
  (mem_iUnion.mp (hcov.symm ▸ mem_univ x)).choose_spec

/-- The pointwise glued function from compatible data on a cover. -/
def glueFun (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (f : compatible (Y := Y) S) (x : X) : Y :=
  f.val (coveringIndex S hcov x) ⟨x, mem_coveringIndex S hcov x⟩

/-- Gluing recovers the given function on each piece. -/
theorem glueFun_eq (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (f : compatible (Y := Y) S) (i : ι) (x : S i) :
    glueFun S hcov f x = f.val i x :=
  f.property _ _ x.val _ x.property

/-- Compatible functions on a locally finite closed cover glue continuously. -/
theorem continuous_glueFun (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (hlf : LocallyFinite S) (hcl : ∀ i, IsClosed (S i)) (f : compatible (Y := Y) S) :
    Continuous (glueFun S hcov f) := by
  apply hlf.continuous hcov hcl
  intro i
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (f.val i).continuous.congr (fun x ↦ (glueFun_eq S hcov f i x).symm)

/-- Gluing compatible functions as a bundled continuous map. -/
def glue (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (hlf : LocallyFinite S) (hcl : ∀ i, IsClosed (S i))
    (f : compatible (Y := Y) S) : C(X, Y) :=
  ⟨glueFun S hcov f, continuous_glueFun S hcov hlf hcl f⟩

/-- Gluing is continuous for the compact-open topologies. -/
theorem continuous_glue (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (hlf : LocallyFinite S) (hcl : ∀ i, IsClosed (S i)) :
    Continuous (glue (Y := Y) S hcov hlf hcl) := by
  apply ContinuousMap.continuous_compactOpen.mpr
  intro K hK U hU
  let I := {i | (S i ∩ K).Nonempty}
  have hI : I.Finite := hlf.finite_nonempty_inter_compact hK
  have he : {f : compatible (Y := Y) S | MapsTo (glue S hcov hlf hcl f) K U} =
      ⋂ i ∈ I, {f : compatible (Y := Y) S |
        MapsTo (f.val i) ((Subtype.val : S i → X) ⁻¹' K) U} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hf i _ x hx
      rw [← glueFun_eq S hcov f i x]
      exact hf hx
    · intro hf x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
      have heq := glueFun_eq S hcov f i ⟨x, hi⟩
      change glueFun S hcov f x ∈ U
      rw [heq]
      exact hf i ⟨x, hi, hx⟩ hx
  rw [he]
  apply hI.isOpen_biInter
  intro i _
  have hKi : IsCompact ((Subtype.val : S i → X) ⁻¹' K) :=
    (hcl i).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hc : Continuous (fun f : compatible (Y := Y) S ↦ f.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hKi hU).preimage hc

/-- A locally finite closed cover identifies functions with compatible tuples. -/
def coverHomeomorph (S : ι → Set X) (hcov : ⋃ i, S i = univ)
    (hlf : LocallyFinite S) (hcl : ∀ i, IsClosed (S i)) :
    C(X, Y) ≃ₜ compatible (Y := Y) S where
  toFun := restriction S
  invFun := glue S hcov hlf hcl
  left_inv f := by
    ext x
    rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    apply ContinuousMap.ext
    intro x
    exact glueFun_eq S hcov f i x
  continuous_toFun := continuous_restriction S
  continuous_invFun := continuous_glue S hcov hlf hcl

/-- Polish function spaces on a countable locally finite closed cover give a Polish
global compact-open function space. -/
theorem polishSpace_of_closed_cover [Countable ι] [T2Space Y]
    (S : ι → Set X) (hcov : ⋃ i, S i = univ) (hlf : LocallyFinite S)
    (hcl : ∀ i, IsClosed (S i)) [∀ i, PolishSpace C(S i, Y)] : PolishSpace C(X, Y) := by
  let := (isClosed_compatible (Y := Y) S).polishSpace
  exact (coverHomeomorph (Y := Y) S hcov hlf hcl).isClosedEmbedding.polishSpace

end TopologyByExample.ClopenFunctionSpace
