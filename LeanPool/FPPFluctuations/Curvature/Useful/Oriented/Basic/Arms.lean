/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Walks
public import LeanPool.FPPFluctuations.Frozen.Curvature.Defs.OrientedPercolationProb
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Critical
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Russo
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Transitive

/-!
# Oriented arm events

An arm depends only on the edges incident to its finite cone. The arm events decrease
with their length, increase with the configuration, and have translation-invariant
probabilities. Their intersection is the event of infinite oriented reachability.

The event lemmas use the Boolean configuration so that a finite dependence set
can be passed directly to the Bernoulli product measure. The carrier identities
at the end transport the conclusions to Mathlib's measure on sets of open edges.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

private theorem oriented_level_zero : level (0 : Vertex 1) = 0 := rfl

/-! ## Decreasing and increasing event families -/

/-- A walk of sufficient length witnesses the arm via its prefix at the requested level. -/
private theorem orientedArm_of_length_le {x y : Vertex 1} {ω : Edge 1 → Bool} {n : ℕ}
    {γ : (latticeGraph 1).Walk x y} (hγ : IsOrientedWalk γ) (hω : IsOpenIn ω Set.univ γ)
    (hn : n ≤ γ.length) : ω ∈ orientedArm x n := by
  obtain ⟨z, q, hq, hqo, hlen⟩ := oriented_prefix hγ hω hn
  exact ⟨z, hq.level_eq.trans (congrArg (fun m : ℕ => level x + (m : ℤ)) hlen), q, hq, hqo⟩

/-- Reaching a later level entails reaching every intermediate level. -/
theorem antitone_orientedArm (x : Vertex 1) : Antitone (orientedArm x) := by
  intro m n hmn ω hω
  obtain ⟨y, hy, γ, hγ, ho⟩ := hω
  have hlen := hγ.level_eq
  exact orientedArm_of_length_le hγ ho (by omega)

/-- Express oriented connectivity as a countable union indexed by the oriented walks. -/
private theorem measurableSet_orientedConnected (x y : Vertex 1) :
    MeasurableSet {ω : Edge 1 → Bool | OrientedConnected ω Set.univ x y} := by
  have h : {ω : Edge 1 → Bool | OrientedConnected ω Set.univ x y} =
      ⋃ γ : {γ : (latticeGraph 1).Walk x y // IsOrientedWalk γ},
        {ω | IsOpenIn ω Set.univ γ.val} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop, OrientedConnected]
  rw [h]
  exact MeasurableSet.iUnion fun γ => measurableSet_isOpenIn _ γ.val

/-- Take the countable union of the connection events at the requested level. -/
theorem measurableSet_orientedArm (x : Vertex 1) (n : ℕ) : MeasurableSet (orientedArm x n) := by
  have h : orientedArm x n =
      ⋃ y : {y : Vertex 1 // level y = level x + n},
        {ω | OrientedConnected ω Set.univ x y.val} := by
    ext ω
    simp only [orientedArm, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun y => measurableSet_orientedConnected x y.val

/-- Opening additional edges preserves any witness to the arm event. -/
theorem isUpperSet_orientedArm (x : Vertex 1) (n : ℕ) : IsUpperSet (orientedArm x n) := by
  intro ω ω' hω ⟨y, hy, γ, hγ, ho⟩
  exact ⟨y, hy, γ, hγ, ho.mono_config hω⟩

/-!
## Finite dependence

Each vertex in the cone contributes its finite incidence set. The test for an
arm of length `n` only reads the coordinates in this union because the first
endpoint of each traversed edge lies strictly below the terminal level.
-/

/-- Finitely many lattice edges have an endpoint in the cone. -/
theorem finite_coneEdges (x : Vertex 1) (n : ℕ) : {e : Edge 1 | e.val ∈ coneEdges x n}.Finite := by
  have h : (⋃ z ∈ (orientedCone x n : Set (Vertex 1)),
      (latticeGraph 1).incidenceSet z).Finite :=
    (orientedCone x n).finite_toSet.biUnion fun z _ => ((latticeGraph 1).incidenceSet z).toFinite
  refine (h.preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  obtain ⟨z, hz, hcone⟩ := he
  exact Set.mem_biUnion (x := z) hcone ⟨e.property, hz⟩

/-- Configurations agreeing on the cone edges have the same oriented arm event. -/
theorem dependsOn_orientedArm (x : Vertex 1) (n : ℕ) :
    DependsOn (· ∈ orientedArm x n) {e : Edge 1 | e.val ∈ coneEdges x n} := by
  have transport (ω ω' : Edge 1 → Bool)
      (h : ∀ e : Edge 1, e.val ∈ coneEdges x n → ω e = ω' e)
      (hω : ω ∈ orientedArm x n) : ω' ∈ orientedArm x n := by
    obtain ⟨y, hy, γ, hγ, ho⟩ := hω
    refine ⟨y, hy, γ, hγ, fun d hd => ⟨Set.mem_univ _, ?_⟩⟩
    exact (h ⟨d.edge, d.edge_mem⟩ (oriented_dart_edge_mem_coneEdges hγ hy hd)).symm.trans
      (ho d hd).2
  intro ω ω' h
  exact propext ⟨transport ω ω' h, transport ω' ω (fun e he => (h e he).symm)⟩

/-- At fixed length the arm probability increases with the Bernoulli parameter. -/
theorem monotone_percolation_orientedArm (x : Vertex 1) (n : ℕ) :
    Monotone fun p => percolation (latticeGraph 1) p (orientedArm x n) := by
  classical
  refine monotone_bernoulliProduct_of_isUpperSet (finite_coneEdges x n).toFinset
    (measurableSet_orientedArm x n) ?_ (isUpperSet_orientedArm x n)
  rw [Set.Finite.coe_toFinset]
  exact dependsOn_orientedArm x n

/-! ## Translation of open oriented walks -/

private theorem oriented_step_shift_iff (a u v : Vertex 1) :
    IsOrientedStep (latticeShift a u) (latticeShift a v) ↔ IsOrientedStep u v := by
  simp only [latticeShift_apply, IsOrientedStep]
  have h₁ : (u + a).1 + 1 = (u.1 + 1) + a.1 := by
    change u.1 + a.1 + 1 = (u.1 + 1) + a.1
    omega
  have h₂ : (u + a).2 + 1 = (u.2 + 1) + a.2 := by
    change u.2 + a.2 + 1 = (u.2 + 1) + a.2
    exact add_right_comm _ _ _
  rw [h₁, h₂]
  change v + a = (u.1 + 1, u.2) + a ∨ v + a = (u.1, u.2 + 1) + a ↔ _
  simp only [add_left_inj]

private theorem oriented_level_shift (a u : Vertex 1) :
    level (latticeShift a u) = level u + level a := by
  change u.1 + a.1 + (u.2 0 + a.2 0) = (u.1 + u.2 0) + (a.1 + a.2 0)
  omega

/-- A step-preserving automorphism transports a witness walk and its open coordinates. -/
private theorem orientedConnected_map_of (g : latticeGraph 1 ≃g latticeGraph 1)
    (hg : ∀ u v, IsOrientedStep u v → IsOrientedStep (g u) (g v))
    {ω : Edge 1 → Bool} {u v : Vertex 1} (h : OrientedConnected ω Set.univ u v) :
    OrientedConnected (mapConfig g ω) Set.univ (g u) (g v) := by
  obtain ⟨γ, hγ, hω⟩ := h
  refine ⟨γ.map g.toHom, ?_, ?_⟩
  · intro d hd
    rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    exact hg _ _ (hγ d' hd')
  · intro d hd
    rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    refine ⟨Set.mem_univ _, ?_⟩
    exact (mapConfig_apply_map g ω ⟨d'.edge, d'.edge_mem⟩).trans (hω d' hd').2

private theorem orientedConnected_shift_iff (a u v : Vertex 1) (ω : Edge 1 → Bool) :
    OrientedConnected (mapConfig (latticeShift a) ω) Set.univ (latticeShift a u) (latticeShift a v)
      ↔
      OrientedConnected ω Set.univ u v := by
  let g := latticeShift a
  refine ⟨?_, orientedConnected_map_of g (fun z w => (oriented_step_shift_iff a z w).2)⟩
  intro h
  have hg : ∀ z w, IsOrientedStep z w → IsOrientedStep (g.symm z) (g.symm w) := by
    intro z w hz
    apply (oriented_step_shift_iff a (g.symm z) (g.symm w)).1
    change IsOrientedStep (g (g.symm z)) (g (g.symm w))
    rw [show g (g.symm z) = z from g.toEquiv.apply_symm_apply z,
      show g (g.symm w) = w from g.toEquiv.apply_symm_apply w]
    exact hz
  have hc := orientedConnected_map_of g.symm hg h
  have hω : mapConfig g.symm (mapConfig g ω) = ω := by
    funext e
    exact congrArg ω (symm_mapEdgeSet_map g e)
  change OrientedConnected (mapConfig g.symm (mapConfig g ω)) Set.univ
    (g.symm (g u)) (g.symm (g v)) at hc
  rwa [hω, show g.symm (g u) = u from g.toEquiv.symm_apply_apply u,
    show g.symm (g v) = v from g.toEquiv.symm_apply_apply v] at hc

private theorem orientedArm_shift_preimage (a x : Vertex 1) (n : ℕ) :
    mapConfig (latticeShift a) ⁻¹' orientedArm (latticeShift a x) n = orientedArm x n := by
  ext ω
  change (∃ y, level y = level (latticeShift a x) + n ∧
      OrientedConnected (mapConfig (latticeShift a) ω) Set.univ (latticeShift a x) y) ↔
    (∃ y, level y = level x + n ∧ OrientedConnected ω Set.univ x y)
  constructor
  · rintro ⟨y, hy, hc⟩
    obtain ⟨z, rfl⟩ := (latticeShift a).toEquiv.surjective y
    change level (latticeShift a z) = level (latticeShift a x) + n at hy
    rw [oriented_level_shift, oriented_level_shift] at hy
    exact ⟨z, by omega, (orientedConnected_shift_iff a x z ω).1 hc⟩
  · rintro ⟨y, hy, hc⟩
    refine ⟨latticeShift a y, ?_, (orientedConnected_shift_iff a x y ω).2 hc⟩
    rw [oriented_level_shift, oriented_level_shift, hy, add_right_comm]

/-- Translation of the starting point leaves the arm probability unchanged. -/
theorem percolation_orientedArm_eq (p : unitInterval) (x : Vertex 1) (n : ℕ) :
    percolation (latticeGraph 1) p (orientedArm x n) =
      percolation (latticeGraph 1) p (orientedArm 0 n) := by
  have h := (measurePreserving_mapConfig (latticeShift x) p).measure_preimage
    (measurableSet_orientedArm (latticeShift x 0) n).nullMeasurableSet
  rw [orientedArm_shift_preimage] at h
  simpa only [latticeShift_apply, zero_add] using h.symm

/-! ## Infinite reachability and the frozen set carrier -/

/-- Infinite reachability gives a vertex outside every finite cone. Conversely, if every
level is reached, the image of the reachable set under the level map is unbounded above. -/
private theorem oriented_infinite_iff_forall_arm (ω : Edge 1 → Bool) (x : Vertex 1) :
    {y | OrientedConnected ω Set.univ x y}.Infinite ↔ ∀ n, ω ∈ orientedArm x n := by
  constructor
  · intro hinf n
    obtain ⟨y, ⟨γ, hγ, ho⟩, hy⟩ := hinf.exists_notMem_finset (orientedCone x n)
    have hlevel : level x + n ≤ level y :=
      le_of_not_gt fun h => hy (oriented_mem_cone_of_walk hγ h)
    have hlen := hγ.level_eq
    exact orientedArm_of_length_le hγ ho (by omega)
  · intro hall hfin
    obtain ⟨b, hb⟩ := (hfin.image level).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (b - level x)
    obtain ⟨y, hy, hc⟩ := hall n
    have hle : level y ≤ b := hb ⟨y, hc, rfl⟩
    omega

/-- The frozen oriented probability is the measure of the intersection of all origin arms. -/
theorem orientedPercolationProb_eq (p : unitInterval) :
    orientedPercolationProb p = percolation (latticeGraph 1) p (⋂ n, orientedArm 0 n) := by
  rw [orientedPercolationProb, setBernoulli_univ_apply_eq]
  congr 1
  ext ω
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, ← oriented_infinite_iff_forall_arm ω 0]
  simp only [reflTransGen_orientedOpenStep_iff]

/-- The set-carrier event of reaching level `n` has the same measure as the Boolean arm event. -/
theorem setBernoulli_orientedReach_level_eq (p : unitInterval) (n : ℕ) :
    setBernoulli (Set.univ : Set (Edge 1)) p
        {S | ∃ x : Vertex 1, Relation.ReflTransGen (orientedOpenStep S) 0 x ∧ x.1 + x.2 0 = (n : ℤ)}
        =
      percolation (latticeGraph 1) p (orientedArm 0 n) := by
  rw [setBernoulli_univ_apply_eq]
  congr 1
  ext ω
  change (∃ x : Vertex 1, Relation.ReflTransGen (orientedOpenStep (openSet ω)) 0 x ∧
      level x = (n : ℤ)) ↔ ∃ x, level x = level (0 : Vertex 1) + n ∧
        OrientedConnected ω Set.univ 0 x
  simp only [reflTransGen_orientedOpenStep_iff, oriented_level_zero, zero_add, and_comm]

end FPPCurvature.Oriented

end
