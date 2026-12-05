/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SectorTiling
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.IntermediateValue

/-! The exact labeled ordering chambers of the C187 Pass B configuration space. -/

public section

open Set
open scoped Nat

namespace C187.PassB

variable {N M : ℕ}

/-- A labeled trap coordinate, with axis 0 longitudinal and axis 1 transverse. -/
@[expose] def trapAxis (a : Fin 2) (x : Configuration N M) (i : Fin (N + M)) : ℝ :=
  x (i, a)

/-- The two species' longitudinal coordinates, in the manuscript's labeling order. -/
@[expose] def longitudinalFirst (x : Configuration N M) (i : Fin N) : ℝ :=
  trapAxis 0 x (Fin.castAdd M i)

/-- The longitudinal coordinate of a particle in the second population. -/
@[expose] def longitudinalSecond (x : Configuration N M) (i : Fin M) : ℝ :=
  trapAxis 0 x (Fin.natAdd N i)

/-- The complement of the same-species longitudinal coincidence walls. -/
@[expose] def OffLongitudinalWalls (x : Configuration N M) : Prop :=
  Function.Injective (longitudinalFirst x) ∧ Function.Injective (longitudinalSecond x)

/-- All longitudinal order inequalities of a pair of label orderings. Transverse coordinates
are unrestricted, as are the longitudinal order comparisons between the two populations. -/
@[expose] def longitudinalWedge (p : SpeciesPermutations N M) : Set (Configuration N M) :=
  {x | StrictMono (longitudinalFirst x ∘ p.1) ∧ StrictMono (longitudinalSecond x ∘ p.2)}

private theorem longitudinalWedge_subset_offWalls (p : SpeciesPermutations N M) :
    longitudinalWedge p ⊆ {x | OffLongitudinalWalls x} := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := hx
  have injective_of_perm {n : ℕ} {f : Fin n → ℝ} (q : Equiv.Perm (Fin n))
      (h : Function.Injective (f ∘ q)) : Function.Injective f := by
    intro i j hij
    simpa using congrArg q (h (a₁ := q.symm i) (a₂ := q.symm j) (by simpa using hij))
  exact ⟨injective_of_perm p.1 h₁.injective, injective_of_perm p.2 h₂.injective⟩

private theorem longitudinalWedge_unique {x : Configuration N M} {p q : SpeciesPermutations N M}
    (hp : x ∈ longitudinalWedge p) (hq : x ∈ longitudinalWedge q) : p = q := by
  obtain ⟨h₁, h₂⟩ := longitudinalWedge_subset_offWalls p hp
  exact Prod.ext (Equiv.ext fun i ↦ h₁ (congrFun (Tuple.unique_monotone hp.1.monotone
      hq.1.monotone) i))
    (Equiv.ext fun i ↦ h₂ (congrFun (Tuple.unique_monotone hp.2.monotone hq.2.monotone) i))

theorem exists_longitudinalWedge {x : Configuration N M} (hx : OffLongitudinalWalls x) :
    ∃ p, x ∈ longitudinalWedge p := by
  classical
  refine ⟨(Tuple.sort (longitudinalFirst x), Tuple.sort (longitudinalSecond x)), ?_, ?_⟩
  · exact (Tuple.monotone_sort _).strictMono_of_injective (hx.1.comp (Equiv.injective _))
  · exact (Tuple.monotone_sort _).strictMono_of_injective (hx.2.comp (Equiv.injective _))

/-- Each product ordering wedge is convex in the full Euclidean configuration space. -/
theorem convex_longitudinalWedge (p : SpeciesPermutations N M) : Convex ℝ (longitudinalWedge
    p) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  have hcoord (i j : Fin (N + M))
      (hxi : x (i, 0) < x (j, 0)) (hyi : y (i, 0) < y (j, 0)) :
      (a • x + b • y) (i, 0) < (a • x + b • y) (j, 0) := by
    change a * x (i, 0) + b * y (i, 0) < a * x (j, 0) + b * y (j, 0)
    rcases ha.eq_or_lt with rfl | ha
    · have hb' : 0 < b := by linarith
      simpa only [zero_mul, zero_add] using mul_lt_mul_of_pos_left hyi hb'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha)
        (mul_le_mul_of_nonneg_left hyi.le hb)
  exact ⟨fun _ _ hij ↦ hcoord _ _ (hx₁ hij) (hy₁ hij),
    fun _ _ hij ↦ hcoord _ _ (hx₂ hij) (hy₂ hij)⟩

private noncomputable def wedgeRepresentative (p : SpeciesPermutations N M) : Configuration N M :=
  WithLp.toLp 2 fun k ↦
    if k.2 = 0 then
      match finSumFinEquiv.symm k.1 with
      | Sum.inl i => ((p.1.symm i : Fin N) : ℕ)
      | Sum.inr i => ((p.2.symm i : Fin M) : ℕ)
    else 0

private theorem wedgeRepresentative_mem (p : SpeciesPermutations N M) :
    wedgeRepresentative p ∈ longitudinalWedge p := by
  have hmon : ∀ {n : ℕ}, StrictMono (fun i : Fin n ↦ ((i : ℕ) : ℝ)) := by
    intro n i j hij
    change ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ)
    exact Nat.cast_lt.mpr hij
  constructor
  · intro i j hij
    simpa [longitudinalFirst, trapAxis, wedgeRepresentative] using hmon hij
  · intro i j hij
    simpa [longitudinalSecond, trapAxis, wedgeRepresentative] using hmon hij

private theorem coordinate_lt_of_preconnected {s : Set (Configuration N M)}
    (hs : IsPreconnected s) {x y : Configuration N M} (hx : x ∈ s) (hy : y ∈ s)
    (i j : Fin (N + M)) (hne : ∀ z ∈ s, z (i, 0) ≠ z (j, 0))
    (hlt : x (i, 0) < x (j, 0)) : y (i, 0) < y (j, 0) := by
  by_contra! h
  obtain ⟨z, hz, heq⟩ := hs.intermediate_value₂ hx hy
    (PiLp.continuous_apply 2 _ (i, 0)).continuousOn
    (PiLp.continuous_apply 2 _ (j, 0)).continuousOn hlt.le h
  exact hne z hz heq

/-- If the nonzero set is exactly the complement of the coincidence walls, the component
of any point in a labeled ordering wedge is exactly that entire wedge. -/
theorem connectedComponentIn_eq_longitudinalWedge {ψ : Configuration N M → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 ↔ OffLongitudinalWalls x)
    {p : SpeciesPermutations N M} {x : Configuration N M} (hx : x ∈ longitudinalWedge p) :
    connectedComponentIn {z | ψ z ≠ 0} x = longitudinalWedge p := by
  have hsub : longitudinalWedge p ⊆ {z | ψ z ≠ 0} :=
    fun _ hz ↦ (hψ _).2 (longitudinalWedge_subset_offWalls p hz)
  refine subset_antisymm ?_
    ((convex_longitudinalWedge p).isPreconnected.subset_connectedComponentIn hx hsub)
  intro y hy
  have hx' := mem_connectedComponentIn (hsub hx)
  have hnonzero z (hz : z ∈ connectedComponentIn {z | ψ z ≠ 0} x) :
      OffLongitudinalWalls z :=
    (hψ z).1 (connectedComponentIn_subset _ _ hz)
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · exact coordinate_lt_of_preconnected isPreconnected_connectedComponentIn hx' hy _ _
      (fun z hz eq ↦ hij.ne (p.1.injective ((hnonzero z hz).1 eq))) (hx.1 hij)
  · exact coordinate_lt_of_preconnected isPreconnected_connectedComponentIn hx' hy _ _
      (fun z hz eq ↦ hij.ne (p.2.injective ((hnonzero z hz).2 eq))) (hx.2 hij)

/-- Product label orderings enumerate the actual connected components of the nonzero set. -/
noncomputable def longitudinalWedgeComponents {ψ : Configuration N M → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 ↔ OffLongitudinalWalls x) :
    SpeciesPermutations N M ≃ NodalDomains ψ := by
  let rep (p : SpeciesPermutations N M) : {x : Configuration N M // ψ x ≠ 0} :=
    ⟨wedgeRepresentative p, (hψ _).2 (longitudinalWedge_subset_offWalls p
        (wedgeRepresentative_mem p))⟩
  refine Equiv.ofBijective (fun p ↦ (rep p : NodalDomains ψ)) ⟨?_, ?_⟩
  · intro p q hpq
    change (rep p : NodalDomains ψ) = (rep q : NodalDomains ψ) at hpq
    have hmem := ConnectedComponents.coe_eq_coe'.1 hpq
    have hw : wedgeRepresentative p ∈ connectedComponentIn {z | ψ z ≠ 0} (wedgeRepresentative
        q) := by
      rw [connectedComponentIn_eq_image (rep q).property]
      exact ⟨rep p, hmem, rfl⟩
    rw [connectedComponentIn_eq_longitudinalWedge hψ (wedgeRepresentative_mem q)] at hw
    exact longitudinalWedge_unique (wedgeRepresentative_mem p) hw
  · intro d
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨p, hp⟩ := exists_longitudinalWedge ((hψ x).1 hx)
    have hw : wedgeRepresentative p ∈ connectedComponentIn {z | ψ z ≠ 0} x := by
      rw [connectedComponentIn_eq_longitudinalWedge hψ hp]
      exact wedgeRepresentative_mem p
    rw [connectedComponentIn_eq_image (show x ∈ {z | ψ z ≠ 0} from hx)] at hw
    obtain ⟨z, hz, heq⟩ := hw
    refine ⟨p, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have hzrep : z = rep p := Subtype.ext heq
    rwa [← hzrep]

/-- The labeled nodal count for a wavefunction with precisely the longitudinal coincidence walls. -/
theorem natCard_nodalDomains_of_longitudinalWalls {ψ : Configuration N M → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 ↔ OffLongitudinalWalls x) :
    Nat.card (NodalDomains ψ) = N ! * M ! := by
  rw [Nat.card_congr (longitudinalWedgeComponents hψ).symm]
  simp [SpeciesPermutations, Nat.card_eq_fintype_card, Fintype.card_perm]

end C187.PassB

end
