/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Sequences

/-!
# Completion as equivalence classes of Cauchy sequences

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Filter Topology UniformSpace Set
namespace TopologyByExample.CauchySequenceCompletion
variable (X : Type*) [MetricSpace X]

/-- The Cauchy sequences of the original metric space. -/
def Sequences := {u : ℕ → X // CauchySeq u}

variable {X}

/-- The image of a Cauchy sequence in the completion is Cauchy. -/
theorem cauchy_coe (u : Sequences X) :
    CauchySeq (fun n ↦ (u.val n : Completion X)) := by
  simpa only [CauchySeq, Filter.map_map, Function.comp_def] using
    u.property.map (Completion.uniformContinuous_coe X)

/-- The limit in the completion associated to a Cauchy sequence. -/
def sequenceLimit (u : Sequences X) : Completion X :=
  (cauchySeq_tendsto_of_complete (cauchy_coe u)).choose

/-- The canonical images converge to the associated limit. -/
theorem tendsto_sequenceLimit (u : Sequences X) :
    Tendsto (fun n ↦ (u.val n : Completion X)) atTop (𝓝 (sequenceLimit u)) :=
  (cauchySeq_tendsto_of_complete (cauchy_coe u)).choose_spec

/-- Coordinate distances converge to the distance between the associated limits. -/
theorem tendsto_distance (u v : Sequences X) :
    Tendsto (fun n ↦ dist (u.val n) (v.val n)) atTop
      (𝓝 (dist (sequenceLimit u) (sequenceLimit v))) := by
  simpa only [Completion.dist_eq] using (tendsto_sequenceLimit u).dist (tendsto_sequenceLimit v)

/-- The source equivalence relation is exactly equality of associated limits. -/
theorem equivalent_iff (u v : Sequences X) :
    Tendsto (fun n ↦ dist (u.val n) (v.val n)) atTop (𝓝 0) ↔
      sequenceLimit u = sequenceLimit v := by
  constructor
  · intro h
    exact dist_eq_zero.mp (tendsto_nhds_unique (tendsto_distance u v) h)
  · intro h
    simpa only [h, dist_self] using tendsto_distance u v

/-- Cauchy sequences are equivalent when their coordinate distances tend to zero. -/
def sequenceSetoid (X : Type*) [MetricSpace X] : Setoid (Sequences X) where
  r u v := Tendsto (fun n ↦ dist (u.val n) (v.val n)) atTop (𝓝 0)
  iseqv := ⟨fun u ↦ (equivalent_iff u u).mpr rfl,
    fun h ↦ (equivalent_iff _ _).mpr ((equivalent_iff _ _).mp h).symm,
    fun h k ↦ (equivalent_iff _ _).mpr
      (((equivalent_iff _ _).mp h).trans ((equivalent_iff _ _).mp k))⟩

/-- The quotient carrier used by the Cauchy completion construction. -/
def Space (X : Type*) [MetricSpace X] := Quotient (sequenceSetoid X)

/-- The quotient map to the uniform-space completion. -/
def toCompletion : Space X → Completion X :=
  Quotient.lift sequenceLimit (fun _ _ h ↦ (equivalent_iff _ _).mp h)

/-- This quotient map is injective. -/
theorem toCompletion_injective : Function.Injective (toCompletion (X := X)) := by
  intro a b
  induction a using Quotient.inductionOn with | h u =>
    induction b using Quotient.inductionOn with | h v =>
      intro h
      exact Quotient.sound ((equivalent_iff u v).mpr h)

/-- Every point of the completion is represented by a Cauchy sequence. -/
theorem toCompletion_surjective : Function.Surjective (toCompletion (X := X)) := by
  intro z
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe z)
  choose u hu using hv
  have ht' : Tendsto (fun n ↦ (u n : Completion X)) atTop (𝓝 z) := by
    simpa only [hu] using ht
  have hc : CauchySeq u := by
    apply (Completion.isUniformInducing_coe X).cauchy_map_iff.mp
    simpa only [Filter.map_map, Function.comp_def] using ht'.cauchy_map
  refine ⟨Quotient.mk _ ⟨u, hc⟩, ?_⟩
  exact tendsto_nhds_unique (tendsto_sequenceLimit ⟨u, hc⟩) ht'

/-- The metric on the sequence quotient, obtained from its injective limit map. -/
instance : MetricSpace (Space X) :=
  MetricSpace.induced toCompletion toCompletion_injective inferInstance

/-- The limit map preserves distances. -/
theorem isometry_toCompletion : Isometry (toCompletion (X := X)) :=
  isometry_iff_dist_eq.mpr (fun _ _ ↦ rfl)

/-- The source sequence quotient is isometrically equivalent to the completion. -/
def completionEquiv : Space X ≃ᵢ Completion X where
  toEquiv := Equiv.ofBijective toCompletion ⟨toCompletion_injective, toCompletion_surjective⟩
  isometry_toFun := isometry_toCompletion

/-- The sequence quotient is complete. -/
instance : CompleteSpace (Space X) := completionEquiv.completeSpace

/-- The quotient metric is exactly the limit of the distances between representatives. -/
theorem distance_limit (u v : Sequences X) :
    Tendsto (fun n ↦ dist (u.val n) (v.val n)) atTop
      (𝓝 (@dist (Space X) inferInstance
        (Quotient.mk (sequenceSetoid X) u) (Quotient.mk (sequenceSetoid X) v))) :=
  tendsto_distance u v

/-- Embed a point by its constant sequence. -/
def embed (x : X) : Space X :=
  Quotient.mk (sequenceSetoid X) ⟨fun _ ↦ x, tendsto_const_nhds.cauchy_map⟩

/-- The constant sequence corresponds to the canonical completion embedding. -/
theorem toCompletion_embed (x : X) : toCompletion (embed x) = (x : Completion X) :=
  tendsto_nhds_unique (tendsto_sequenceLimit _) tendsto_const_nhds

/-- The constant-sequence embedding preserves distances. -/
theorem isometry_embed : Isometry (embed (X := X)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [← isometry_toCompletion.dist_eq, toCompletion_embed, toCompletion_embed,
    Completion.dist_eq]

/-- The image of the original space is dense in its sequence quotient. -/
theorem denseRange_embed : DenseRange (embed (X := X)) := by
  have hd := (completionEquiv (X := X)).symm.surjective.denseRange.comp Completion.denseRange_coe
    completionEquiv.symm.continuous
  convert hd using 1
  funext x
  apply completionEquiv.injective
  simp only [Function.comp_apply, IsometryEquiv.apply_symm_apply]
  exact toCompletion_embed x

/-- Completeness and the dense isometric embedding for the sequence construction. -/
theorem completion_spec : CompleteSpace (Space X) ∧ Isometry (embed (X := X)) ∧
    DenseRange (embed (X := X)) :=
  ⟨inferInstance, isometry_embed, denseRange_embed⟩

end TopologyByExample.CauchySequenceCompletion
