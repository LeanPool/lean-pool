/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantSupportTripleKZero
public import LeanPool.AtiyahSinger.Topology.SupportTripleTransport

/-!
# Equivariant congruence of compact support triples

Transport a compactly supported boundary through equivariant bundle isomorphisms
and retain its class in the equivariant support group.
-/

@[expose] public noncomputable section

namespace AtiyahSinger.ComplexBundle

open Bundle

variable {X G : Type*} [TopologicalSpace X]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X]

/-- Equivariant changes of the source and target bundle preserve the support class. -/
theorem EquivariantSupportBundleTriple.exists_equivariant_congr
    (a : EquivariantSupportBundleTriple G X) (E F : FiniteBundle X)
    (σE : EquivariantStructure G E.Fiber) (σF : EquivariantStructure G F.Fiber)
    (e : Iso a.1.source.Fiber E.Fiber) (f : Iso a.1.target.Fiber F.Fiber)
    (he : e.IsEquivariant a.2.sourceAction σE) (hf : f.IsEquivariant a.2.targetAction σF) :
    let a' := a.1.datum.congr e f
    ∃ ha' : a'.IsEquivariant σE σF,
      (EquivariantSupportBundleTriple.ofBoundary E F a' σE σF ha').kZeroClass =
        a.kZeroClass := by
  intro a'
  have heinv (g : G) (x : X) (v : E.Fiber x) :
      (e.linearEquiv (g • x)).symm (σE.linearMap g x v) =
        a.2.sourceAction.linearMap g x ((e.linearEquiv x).symm v) := by
    apply (e.linearEquiv (g • x)).injective
    exact ((e.linearEquiv (g • x)).apply_symm_apply (σE.linearMap g x v)).trans
      ((he g x ((e.linearEquiv x).symm v)).trans
        (congrArg (σE.linearMap g x) ((e.linearEquiv x).apply_symm_apply v))).symm
  have ha' : a'.IsEquivariant σE σF := by
    refine ⟨a.2.isEquivariant.invariant_control, ?_⟩
    intro g x v
    let gx : (a.1.datum.controlᶜ : Set X) := ⟨g • x.val,
      fun h ↦ x.property ((a.2.isEquivariant.invariant_control g x.val).mp h)⟩
    change f.linearEquiv (g • x.val) (a.1.datum.boundary.linearEquiv gx
        ((e.linearEquiv (g • x.val)).symm (σE.linearMap g x.val v))) =
      σF.linearMap g x.val (f.linearEquiv x.val
        (a.1.datum.boundary.linearEquiv x ((e.linearEquiv x.val).symm v)))
    refine (congrArg (fun w : a.1.source.Fiber (g • x.val) ↦
      f.linearEquiv (g • x.val) (a.1.datum.boundary.linearEquiv gx w))
      (heinv g x.val v)).trans ?_
    exact (congrArg (f.linearEquiv (g • x.val))
      (a.2.isEquivariant.boundary_intertwines g x ((e.linearEquiv x.val).symm v))).trans
      (hf g x.val _)
  let A := EquivariantSupportBundleTriple.ofBoundary E F a' σE σF ha'
  have hA : A.kZeroClass = a.kZeroClass := by
    apply Eq.symm
    apply equivariantSupportTripleKZero_generator_relations.1 a A
    refine ⟨a.1.datum.control, a.1.datum.isCompact_control,
      a.2.isEquivariant.invariant_control, Set.Subset.refl _, Set.Subset.refl _,
      e, f, he, hf, ?_⟩
    intro x v
    refine (congrArg (f.linearEquiv x.val)
      (a.1.datum.enlarge_apply a.1.datum.control a.1.datum.isCompact_control
        (Set.Subset.refl _) x v)).trans ?_
    refine Eq.trans ?_ (a'.enlarge_apply a.1.datum.control a.1.datum.isCompact_control
      (Set.Subset.refl _) x (e.linearEquiv x.val v)).symm
    change f.linearEquiv x.val (a.1.datum.boundary.linearEquiv x v) =
      f.linearEquiv x.val (a.1.datum.boundary.linearEquiv x
        ((e.linearEquiv x.val).symm (e.linearEquiv x.val v)))
    exact congrArg (fun w : a.1.source.Fiber x.val ↦
      f.linearEquiv x.val (a.1.datum.boundary.linearEquiv x w))
      ((e.linearEquiv x.val).symm_apply_apply v).symm
  exact ⟨ha', hA⟩

end AtiyahSinger.ComplexBundle
