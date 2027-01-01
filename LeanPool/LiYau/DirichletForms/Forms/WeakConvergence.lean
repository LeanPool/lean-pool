/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import LeanPool.LiYau.DirichletForms.Forms.Complete

/-!
# Weak convergence and compactness of energy balls

Use mathlib's weak topology, Riesz representation and Banach–Alaoglu.
- a continuous linear inclusion preserves weak convergence;
- in a complete real inner product space, norm-closed balls are weakly compact.
-/

@[expose] public section

namespace DirichletForms

open Filter Topology

section Hilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inverse Riesz map is continuous from the weak dual to the weak space. -/
theorem continuous_weakRieszInverse [CompleteSpace V] :
    Continuous (fun p : WeakDual ℝ V =>
      toWeakSpace ℝ V ((InnerProductSpace.toDual ℝ V).symm
        (WeakDual.toStrongDual p))) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro f
  let w : V := (InnerProductSpace.toDual ℝ V).symm f
  have hw : (InnerProductSpace.toDual ℝ V) w = f := by
    exact (InnerProductSpace.toDual ℝ V).apply_symm_apply f
  have heq : (fun p : WeakDual ℝ V =>
      f ((InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual p))) =
      fun p => p w := by
    funext p
    rw [← hw, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
  change Continuous (fun p : WeakDual ℝ V =>
    f ((InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual p)))
  rw [heq]
  exact WeakDual.continuous_eval continuous_id w

/-- A norm-closed ball about zero is compact in the weak topology. -/
theorem isCompact_weakImage_closedBall [CompleteSpace V] (r : ℝ) :
    IsCompact ((toWeakSpace ℝ V) '' Metric.closedBall (0 : V) r) := by
  let g : WeakDual ℝ V → WeakSpace ℝ V := fun p =>
    toWeakSpace ℝ V ((InnerProductSpace.toDual ℝ V).symm
      (WeakDual.toStrongDual p))
  let B : Set (WeakDual ℝ V) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) r
  have hB : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ V) r
  have hg : Continuous g := continuous_weakRieszInverse
  have himage : g '' B = (toWeakSpace ℝ V) '' Metric.closedBall (0 : V) r := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(InnerProductSpace.toDual ℝ V).symm (WeakDual.toStrongDual p), ?_, rfl⟩
      change WeakDual.toStrongDual p ∈ Metric.closedBall (0 : StrongDual ℝ V) r at hp
      rw [Metric.mem_closedBall, dist_zero_right] at hp ⊢
      simpa only [LinearIsometryEquiv.norm_map] using hp
    · rintro ⟨v, hv, rfl⟩
      refine ⟨StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ V) v), ?_, ?_⟩
      · change WeakDual.toStrongDual (StrongDual.toWeakDual
          ((InnerProductSpace.toDual ℝ V) v)) ∈
          Metric.closedBall (0 : StrongDual ℝ V) r
        rw [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        simpa only [LinearIsometryEquiv.norm_map] using hv
      · simp [g]
  rw [← himage]
  exact hB.image hg

end Hilbert

namespace SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The energy inclusion is the underlying domain element in the ambient space. -/
@[simp] theorem energyInclusion_apply (E : SymmetricForm H) (u : E.EnergySpace) :
    E.energyInclusion u = (E.toDomain u : H) := by
  unfold energyInclusion
  rfl

/-- The natural inclusion is injective. -/
theorem energyInclusion_injective (E : SymmetricForm H) :
    Function.Injective E.energyInclusion := by
  intro u v huv
  have h : E.toDomain u = E.toDomain v := by
    apply Subtype.ext
    simpa only [energyInclusion_apply] using huv
  simpa only [ofDomain_toDomain] using congrArg E.ofDomain h

/-- The natural inclusion commutes with the passage to weak topologies. -/
theorem weakMap_energyInclusion_apply
    (E : SymmetricForm H) (u : E.EnergySpace) :
    WeakSpace.map E.energyInclusion
        (toWeakSpace ℝ E.EnergySpace u) =
      toWeakSpace ℝ H (E.energyInclusion u) := by
  rfl

/-- Weak convergence in the energy space implies weak convergence in H. -/
theorem tendsto_weak_energyInclusion (E : SymmetricForm H)
    {ι : Type*} {l : Filter ι} {u : ι → E.EnergySpace} {v : E.EnergySpace}
    (h : Tendsto (fun i => toWeakSpace ℝ E.EnergySpace (u i)) l
      (𝓝 (toWeakSpace ℝ E.EnergySpace v))) :
    Tendsto (fun i => toWeakSpace ℝ H (E.energyInclusion (u i))) l
      (𝓝 (toWeakSpace ℝ H (E.energyInclusion v))) := by
    have hm := ((WeakSpace.map E.energyInclusion).continuous.tendsto
      (toWeakSpace ℝ E.EnergySpace v)).comp h
    have hfun :
        (⇑(WeakSpace.map E.energyInclusion) ∘
          fun i : ι => toWeakSpace ℝ E.EnergySpace (u i)) =
        (fun i : ι => toWeakSpace ℝ H (E.energyInclusion (u i))) := by
      funext i
      exact E.weakMap_energyInclusion_apply (u i)
    rw [hfun, E.weakMap_energyInclusion_apply v] at hm
    exact hm

/-- The image of a closed energy ball is closed in the ambient norm topology. -/
theorem isClosed_image_energyBall (E : SymmetricForm H) (hc : E.IsClosed) (r : ℝ) :
    _root_.IsClosed (E.energyInclusion '' Metric.closedBall (0 : E.EnergySpace) r) := by
  let : CompleteSpace E.EnergySpace := E.completeEnergySpace hc
  let B : Set (WeakSpace ℝ E.EnergySpace) :=
    (toWeakSpace ℝ E.EnergySpace) '' Metric.closedBall (0 : E.EnergySpace) r
  have hB : IsCompact B := isCompact_weakImage_closedBall r
  have hclosed : _root_.IsClosed (WeakSpace.map E.energyInclusion '' B) :=
    (hB.image (WeakSpace.map E.energyInclusion).continuous).isClosed
  have heq : E.energyInclusion '' Metric.closedBall (0 : E.EnergySpace) r =
      (toWeakSpace ℝ H) ⁻¹' (WeakSpace.map E.energyInclusion '' B) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change toWeakSpace ℝ H (E.energyInclusion u) ∈ WeakSpace.map E.energyInclusion '' B
      refine ⟨toWeakSpace ℝ E.EnergySpace u, ⟨u, hu, rfl⟩, ?_⟩
      simpa only [energyInclusion_apply] using E.weakMap_energyInclusion_apply u
    · intro hx
      change toWeakSpace ℝ H x ∈ WeakSpace.map E.energyInclusion '' B at hx
      rcases hx with ⟨w, ⟨u, hu, rfl⟩, hw⟩
      refine ⟨u, hu, ?_⟩
      apply (toWeakSpace ℝ H).injective
      simpa only [weakMap_energyInclusion_apply] using hw
  rw [heq]
  exact hclosed.preimage (toWeakSpaceCLM ℝ H).continuous

end SymmetricForm
end DirichletForms
