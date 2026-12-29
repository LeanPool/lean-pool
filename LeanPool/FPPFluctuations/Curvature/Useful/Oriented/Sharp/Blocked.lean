/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Arms
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Explore.Cluster

/-!
# The oriented blocked set

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Differential.lean

An open path to the terminal level can be reconstructed from its endpoint back to its start.
This gives determination of the blocked set by the cone edges outside its interior.
-/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- The blocked set: the vertices of the cone of `0` below level `n` that do not reach level `n`. -/
@[expose] noncomputable def orientedBlockedSet (ω : Edge 1 → Bool) (n : ℕ) :
    Finset (Vertex 1) := by
  classical
  exact (orientedCone 0 n).filter
    fun z => ¬ ∃ y, level y = n ∧ OrientedConnected ω Set.univ z y

theorem mem_orientedBlockedSet {ω : Edge 1 → Bool} {n : ℕ} {z : Vertex 1} :
    z ∈ orientedBlockedSet ω n ↔
      z ∈ orientedCone 0 n ∧ ¬ ∃ y, level y = n ∧ OrientedConnected ω Set.univ z y := by
  classical
  exact Finset.mem_filter

theorem level_lt_of_mem_orientedCone_zero {n : ℕ} {x : Vertex 1}
    (hx : x ∈ orientedCone 0 n) : level x < n := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hx
  have ht := (Finset.mem_filter.1 hab).2
  change (0 : ℤ) + (a : ℤ) + (0 + (fun _ : Fin 1 => (b : ℤ))) 0 < (n : ℤ)
  simpa only [Pi.add_apply, Pi.zero_apply, zero_add, ← Nat.cast_add, Nat.cast_lt] using ht

/-- A successor below the terminal level stays in the cone. -/
theorem mem_orientedCone_zero_of_step {n : ℕ} {x y : Vertex 1}
    (hx : x ∈ orientedCone 0 n) (hxy : IsOrientedStep x y) (hy : level y < n) :
    y ∈ orientedCone 0 n := by
  classical
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.1 hx
  have hxlevel : level ((0 : Vertex 1).1 + (a : ℤ),
      (0 : Vertex 1).2 + fun _ => (b : ℤ)) = (a : ℤ) + b := by
    simp [level]
  have hs := level_of_isOrientedStep hxy
  change level y = level ((0 : Vertex 1).1 + (a : ℤ),
    (0 : Vertex 1).2 + fun _ => (b : ℤ)) + 1 at hs
  rw [hxlevel] at hs
  have build (i j : ℕ) (hij : i + j < n) :
      ((0 : Vertex 1).1 + (i : ℤ), (0 : Vertex 1).2 + fun _ => (j : ℤ)) ∈
        orientedCone 0 n :=
    Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
        hij⟩, rfl⟩
  rcases hxy with rfl | rfl
  · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using build (a + 1) b (by omega)
  · simpa only [Nat.cast_add, Nat.cast_one, Pi.add_def, Pi.one_apply, add_assoc] using build a (b +
    1) (by omega)

theorem oriented_zero_mem_cone {n : ℕ} (hn : 1 ≤ n) : (0 : Vertex 1) ∈ orientedCone 0 n := by
  classical
  exact Finset.mem_image.2 ⟨(0, 0), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
      by omega⟩, by ext <;> simp⟩

theorem zero_mem_orientedBlockedSet_iff {ω : Edge 1 → Bool} {n : ℕ} (hn : 1 ≤ n) :
    (0 : Vertex 1) ∈ orientedBlockedSet ω n ↔ ω ∉ orientedArm 0 n := by
  rw [mem_orientedBlockedSet, and_iff_right (oriented_zero_mem_cone hn)]
  simp only [orientedArm, Set.mem_ofPred_eq, show level (0 : Vertex 1) = 0 from rfl, zero_add]

theorem notMem_orientedArm_of_mem_orientedBlockedSet {ω : Edge 1 → Bool} {n : ℕ}
    (h : (0 : Vertex 1) ∈ orientedBlockedSet ω n) : ω ∉ orientedArm 0 n := by
  have hn := level_lt_of_mem_orientedCone_zero (mem_orientedBlockedSet.1 h).1
  change (0 : ℤ) < n at hn
  exact (zero_mem_orientedBlockedSet_iff (by omega)).1 h

theorem orientedBlockedSet_subset (ω : Edge 1 → Bool) (n : ℕ) :
    orientedBlockedSet ω n ⊆ orientedCone 0 n :=
  fun _ hz => (mem_orientedBlockedSet.1 hz).1

/-- Any oriented successor leaving the blocked set reaches the terminal level. -/
theorem reaches_level_of_orientedBlockedSet_exit {ω : Edge 1 → Bool} {n : ℕ}
    {x y : Vertex 1} (hx : x ∈ orientedBlockedSet ω n) (hxy : IsOrientedStep x y)
    (hy : y ∉ orientedBlockedSet ω n) :
    ∃ z, level z = n ∧ OrientedConnected ω Set.univ y z := by
  have hxc := orientedBlockedSet_subset ω n hx
  have hxl := level_lt_of_mem_orientedCone_zero hxc
  have hyl := level_of_isOrientedStep hxy
  by_cases heq : level y = n
  · exact ⟨y, heq, OrientedConnected.refl _ _ _⟩
  · by_contra h
    exact hy (mem_orientedBlockedSet.2 ⟨mem_orientedCone_zero_of_step hxc hxy (by omega), h⟩)

/-- The edges of the cone with at least one endpoint outside `S`. -/
@[expose] def orientedBlockedEdges (n : ℕ) (S : Finset (Vertex 1)) : Set (Edge 1) :=
  {e | e.val ∈ coneEdges 0 n ∧ e.val ∉ edgesWithin (S : Set (Vertex 1))}

/-- A walk to level `n` starting in the cone is open in either configuration exactly when it is
open in the other, provided they agree on the cone edges outside the blocked set's interior. -/
theorem oriented_walk_to_level_open_iff {ω ω' : Edge 1 → Bool} {n : ℕ}
    (hagree : ∀ e ∈ orientedBlockedEdges n (orientedBlockedSet ω n), ω e = ω' e)
    {x z : Vertex 1} (hz : level z = n) (q : (latticeGraph 1).Walk x z)
    (hq : IsOrientedWalk q) (hx : x ∈ orientedCone 0 n ∨ level x = n) :
    IsOpenIn ω Set.univ q ↔ IsOpenIn ω' Set.univ q := by
  induction q with
  | nil => exact ⟨fun _ => isOpenIn_nil, fun _ => isOpenIn_nil⟩
  | @cons a b c h q ih =>
    obtain ⟨hab, hq⟩ := oriented_walk_cons_iff.1 hq
    have hl := level_of_isOrientedStep hab
    have hc := hq.level_eq
    have ha : a ∈ orientedCone 0 n := hx.resolve_right (by omega)
    have hb : b ∈ orientedCone 0 n ∨ level b = n := by
      by_cases heq : level b = n
      · exact Or.inr heq
      · exact Or.inl (mem_orientedCone_zero_of_step ha hab (by omega))
    have ht := ih hz hq hb
    have hedge (ho : IsOpenIn ω Set.univ q) : ω ⟨s(a, b), h⟩ = ω' ⟨s(a, b), h⟩ := by
      refine hagree _ ⟨⟨a, Sym2.mem_mk_left _ _, ha⟩, fun hin => ?_⟩
      have hblocked : b ∈ orientedBlockedSet ω n := hin b (Sym2.mem_mk_right _ _)
      exact (mem_orientedBlockedSet.1 hblocked).2 ⟨c, hz, q, hq, ho⟩
    rw [isOpenIn_cons, isOpenIn_cons]
    constructor
    · rintro ⟨⟨he, ho⟩, htω⟩
      exact ⟨⟨he, (hedge htω).symm.trans ho⟩, ht.1 htω⟩
    · rintro ⟨⟨he, ho⟩, htω'⟩
      have htω := ht.2 htω'
      exact ⟨⟨he, (hedge htω).trans ho⟩, htω⟩

theorem orientedBlockedSet_eq_of_agree {ω ω' : Edge 1 → Bool} {n : ℕ} {S : Finset (Vertex 1)}
    (hS : orientedBlockedSet ω n = S)
    (hagree : ∀ e ∈ orientedBlockedEdges n S, ω e = ω' e) :
    orientedBlockedSet ω' n = S := by
  subst S
  ext x
  rw [mem_orientedBlockedSet, mem_orientedBlockedSet]
  refine and_congr_right fun hx => not_congr ?_
  constructor
  · rintro ⟨z, hz, q, hq, ho⟩
    exact ⟨z, hz, q, hq, (oriented_walk_to_level_open_iff hagree hz q hq (Or.inl hx)).2 ho⟩
  · rintro ⟨z, hz, q, hq, ho⟩
    exact ⟨z, hz, q, hq, (oriented_walk_to_level_open_iff hagree hz q hq (Or.inl hx)).1 ho⟩

theorem dependsOn_orientedBlockedSet_eq (n : ℕ) (S : Finset (Vertex 1)) :
    DependsOn (· ∈ {ω : Edge 1 → Bool | orientedBlockedSet ω n = S})
      (orientedBlockedEdges n S) := by
  intro ω ω' h
  exact propext ⟨fun hS => orientedBlockedSet_eq_of_agree hS h,
    fun hS => orientedBlockedSet_eq_of_agree hS fun e he => (h e he).symm⟩

theorem measurableSet_orientedBlockedSet_eq (n : ℕ) (S : Finset (Vertex 1)) :
    MeasurableSet {ω : Edge 1 → Bool | orientedBlockedSet ω n = S} := by
  classical
  have heq : {ω : Edge 1 → Bool | orientedBlockedSet ω n = S} =
      {_ω | S ⊆ orientedCone 0 n} ∩ ⋂ z ∈ (orientedCone 0 n : Set (Vertex 1)),
        {ω | (¬ ∃ y, level y = n ∧ OrientedConnected ω Set.univ z y) ↔ z ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
    constructor
    · rintro rfl
      exact ⟨orientedBlockedSet_subset ω n, fun z hz => by
        rw [mem_orientedBlockedSet, and_iff_right hz]⟩
    · rintro ⟨hS, h⟩
      ext z
      rw [mem_orientedBlockedSet]
      exact ⟨fun ⟨hz, hr⟩ => (h z hz).1 hr, fun hz => ⟨hS hz, (h z (hS hz)).2 hz⟩⟩
  rw [heq]
  refine MeasurableSet.inter ?_ (MeasurableSet.biInter (Set.to_countable _) fun z _ => ?_)
  · by_cases hS : S ⊆ orientedCone 0 n <;> simp [hS]
  · have hm := measurableSet_exists_orientedConnected Set.univ z {y | level y = n}
    by_cases hz : z ∈ S
    · simp only [hz, iff_true]
      exact hm.compl
    · simpa only [Set.mem_ofPred_eq, hz, iff_false, not_not] using hm

end FPPCurvature.Oriented
