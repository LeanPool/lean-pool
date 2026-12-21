/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Compactness.Compact

/-! Compact approximation of finite marginals and the finite intersection argument for
cylinders with compact bases. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZDirectedLandscape.Brownian

private theorem projective_coordinate_nonempty {ι : Type*} {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)]
    (P : ∀ J : Finset ι, Measure (∀ i : J, E i)) [∀ J, IsProbabilityMeasure (P J)]
    (i : ι) : Nonempty (E i) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (P {i})
  exact ⟨x ⟨i, Finset.mem_singleton_self i⟩⟩

private theorem projective_exists_compact_base {ι : Type*} {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    {J : Finset ι} (μ : Measure (∀ i : J, E i)) [IsFiniteMeasure μ]
    {A : Set (∀ i : J, E i)} (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ A, @IsCompact _ (Pi.topologicalSpace
      (t₂ := fun i : J => (upgradeStandardBorel (E i)).toTopologicalSpace)) K ∧
      μ (A \ K) < ε := by
  let : ∀ i : J, UpgradedStandardBorel (E i) := fun i => upgradeStandardBorel (E i)
  exact hA.exists_isCompact_sdiff_lt (measure_ne_top μ A) hε

/-- Confine each coordinate to a compact projection from its first occurrence. A finite
batch can be lifted into this product by adjoining those first occurrences before choosing
a witness, then filling coordinates outside the batch. -/
private theorem projective_compact_cylinders_nonempty {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)] [∀ i, Nonempty (E i)]
    (J : ℕ → Finset ι) (K : ∀ n, Set (∀ i : J n, E i))
    (hK : ∀ n, IsCompact (K n))
    (hfinite : ∀ u : Finset ℕ, (⋂ n ∈ u, cylinder (J n) (K n)).Nonempty) :
    (⋂ n, cylinder (J n) (K n)).Nonempty := by
  classical
  let entry (i : ι) : ℕ := if h : ∃ n, i ∈ J n then Nat.find h else 0
  have hentry (i : ι) (h : ∃ n, i ∈ J n) : i ∈ J (entry i) := by
    simpa only [entry, dite_eq_left h] using Nat.find_spec h
  let B (i : ι) : Set (E i) :=
    if h : i ∈ J (entry i) then (fun x : ∀ j : J (entry i), E j => x ⟨i, h⟩) '' K (entry i)
    else {Classical.choice (inferInstance : Nonempty (E i))}
  have hBc (i : ι) : IsCompact (B i) := by
    unfold B
    split
    · exact (hK (entry i)).image (continuous_apply _)
    · exact isCompact_singleton
  have hBn (i : ι) : (B i).Nonempty := by
    unfold B
    split
    · obtain ⟨x, hx⟩ := hfinite {entry i}
      have hx' : x ∈ cylinder (J (entry i)) (K (entry i)) :=
        mem_iInter.mp (mem_iInter.mp hx (entry i)) (Finset.mem_singleton_self _)
      exact Set.Nonempty.image _ ⟨_, (mem_cylinder _ _ _).mp hx'⟩
    · exact singleton_nonempty _
  choose y hy using hBn
  have hclosed (n : ℕ) : IsClosed (cylinder (J n) (K n)) :=
    (hK n).isClosed.cylinder (J n)
  refine ((isCompact_univ_pi hBc).inter_iInter_nonempty _ hclosed ?_).mono inter_subset_right
  intro u
  let I := u.biUnion J
  obtain ⟨x, hx⟩ := hfinite (u ∪ I.image entry)
  have hxK (n : ℕ) (hn : n ∈ u ∪ I.image entry) : (J n).restrict x ∈ K n :=
    (mem_cylinder _ _ _).mp (mem_iInter.mp (mem_iInter.mp hx n) hn)
  let z (i : ι) : E i := if i ∈ I then x i else y i
  refine ⟨z, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ I
    · obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hi
      have hei := hentry i ⟨n, hn⟩
      have hxB : (J (entry i)).restrict x ∈ K (entry i) :=
        hxK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem entry hi))
      simpa only [B, dite_eq_left hei, z, ite_eq_left hi] using
        (show x i ∈ (fun f : ∀ j : J (entry i), E j => f ⟨i, hei⟩) '' K (entry i) from
          ⟨_, hxB, rfl⟩)
    · simpa only [z, ite_eq_right hi] using hy i
  · refine mem_iInter.mpr fun n => mem_iInter.mpr fun hn => (mem_cylinder _ _ _).mpr ?_
    have hz : (J n).restrict z = (J n).restrict x := by
      funext i
      have hi : (i : ι) ∈ I := Finset.mem_biUnion.mpr ⟨n, hn, i.property⟩
      change z i = x i
      exact ite_eq_left hi
    rw [hz]
    exact hxK n (Finset.mem_union_left _ hn)

end KPZDirectedLandscape.Brownian
