/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Compactness.Compact

/-! # Continuity of projective probability content -/

public section

namespace KPZDirectedLandscape.Brownian

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Compact approximation of finite marginals and the finite intersection argument for
cylinders with compact bases. -/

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

/-! ## Continuity at the empty set of the content of a projective probability family. -/

private theorem projective_compact_base_finite_intersections
    {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (P : ∀ J : Finset ι, Measure (∀ i : J, E i))
    (hP : IsProjectiveMeasureFamily P)
    (J : ℕ → Finset ι) (A K : ∀ n, Set (∀ i : J n, E i))
    (hA : ∀ n, MeasurableSet (A n)) (hK : ∀ n, MeasurableSet (K n))
    (hmono : Antitone (fun n => cylinder (J n) (A n)))
    {ε : ℝ≥0∞} (hε : ∀ n, ε ≤ P (J n) (A n))
    (δ : ℕ → ℝ≥0∞) (hδ : (∑' n, δ n) < ε)
    (hloss : ∀ n, P (J n) (A n \ K n) ≤ δ n) :
    ∀ u : Finset ℕ, (⋂ n ∈ u, cylinder (J n) (K n)).Nonempty := by
  intro u
  let N := u.sup id
  let C := cylinder (J N) (A N)
  let L (n : ℕ) := cylinder (J n) (A n \ K n)
  let U := ⋃ i ≤ N, L i
  have hC : C ∈ measurableCylinders E := cylinder_mem_measurableCylinders _ _ (hA N)
  have hL (i : ℕ) : L i ∈ measurableCylinders E :=
    cylinder_mem_measurableCylinders _ _ ((hA i).diff (hK i))
  have hU : U ∈ measurableCylinders E := by
    change (⋃ i ≤ N, L i) ∈ measurableCylinders E
    simp only [← Finset.mem_range_succ_iff]
    exact isSetAlgebra_measurableCylinders.biUnion_mem _ (fun i _ => hL i)
  have hmassC : ε ≤ projectiveFamilyContent hP C := by
    rw [projectiveFamilyContent_cylinder hP (hA N)]
    exact hε N
  have hmassU : projectiveFamilyContent hP U < ε := by
    calc
      projectiveFamilyContent hP U ≤
          ∑ i ∈ Finset.range (N + 1), projectiveFamilyContent hP (L i) :=
        projectiveFamilyContent_iUnion_le hP hL N
      _ ≤ ∑ i ∈ Finset.range (N + 1), δ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [projectiveFamilyContent_cylinder hP ((hA i).diff (hK i))]
        exact hloss i
      _ ≤ ∑' i, δ i := sum_le_tsum _
      _ < ε := hδ
  have hpos : 0 < projectiveFamilyContent hP (C \ U) :=
    (tsub_pos_iff_lt.mpr (hmassU.trans_le hmassC)).trans_le
      (projectiveFamilyContent_sdiff hP hC hU)
  have hnonempty : (C \ U).Nonempty := by
    by_contra! h
    rw [h, addContent_empty] at hpos
    exact (lt_irrefl 0) hpos
  refine hnonempty.mono fun x hx => mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_
  have hiN : i ≤ N := Finset.le_sup (f := id) hi
  have hxi : x ∈ cylinder (J i) (A i) := hmono hiN hx.1
  refine (mem_cylinder _ _ _).mpr ?_
  by_contra hxK
  exact hx.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiN,
    (mem_cylinder _ _ _).mpr ⟨(mem_cylinder _ _ _).mp hxi, hxK⟩⟩⟩)

/-- The masses of decreasing measurable cylinders with empty intersection tend to zero. -/
theorem tendsto_projective_cylinder_mass_of_antitone
    {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    [∀ i, StandardBorelSpace (E i)]
    (P : ∀ J : Finset ι, Measure (∀ i : J, E i)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P)
    (J : ℕ → Finset ι) (A : ∀ n, Set (∀ i : J n, E i))
    (hA : ∀ n, MeasurableSet (A n))
    (hmono : Antitone (fun n => cylinder (J n) (A n)))
    (hempty : (⋂ n, cylinder (J n) (A n)) = ∅) :
    Tendsto (fun n => P (J n) (A n)) atTop (𝓝 0) := by
  classical
  have hmem (n : ℕ) : cylinder (J n) (A n) ∈ measurableCylinders E :=
    cylinder_mem_measurableCylinders _ _ (hA n)
  have hmass : Antitone (fun n => P (J n) (A n)) := by
    intro i j hij
    change P (J j) (A j) ≤ P (J i) (A i)
    rw [← projectiveFamilyContent_cylinder hP (hA i),
      ← projectiveFamilyContent_cylinder hP (hA j)]
    exact projectiveFamilyContent_mono hP (hmem j) (hmem i) (hmono hij)
  refine (ENNReal.tendsto_atTop_zero_iff_lt_of_antitone hmass).mpr fun ε hε => ?_
  by_contra! hεmass
  obtain ⟨δ, hδpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let : ∀ i, TopologicalSpace (E i) := fun i =>
    (upgradeStandardBorel (E i)).toTopologicalSpace
  have : ∀ i, BorelSpace (E i) := fun i => ⟨eq_borel_upgradeStandardBorel (E i)⟩
  have : ∀ i, PolishSpace (E i) := fun i => (upgradeStandardBorel (E i)).toPolishSpace
  have : ∀ i, Nonempty (E i) := projective_coordinate_nonempty P
  choose K hKA hKc hKloss using fun n =>
    projective_exists_compact_base (P (J n)) (hA n) (hδpos n).ne'
  have hKm (n : ℕ) : MeasurableSet (K n) := (hKc n).measurableSet
  have hfinite :=
    projective_compact_base_finite_intersections P hP J A K hA hKm hmono hεmass δ hδ
      (fun n => (hKloss n).le)
  obtain ⟨x, hx⟩ := projective_compact_cylinders_nonempty (E := E) J K hKc hfinite
  have hxA : x ∈ ⋂ n, cylinder (J n) (A n) := by
    refine mem_iInter.mpr fun n => (mem_cylinder _ _ _).mpr ?_
    exact hKA n ((mem_cylinder _ _ _).mp (mem_iInter.mp hx n))
  rwa [hempty] at hxA

end KPZDirectedLandscape.Brownian

end
