/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import all LeanPool.KPZDirectedLandscape.Brownian.Extension.CompactApproximation

/-! Continuity at the empty set of the content of a projective probability family. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZDirectedLandscape.Brownian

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
