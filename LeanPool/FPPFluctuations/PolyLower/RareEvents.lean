/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset

/-! # Counting simultaneously bad centers in a family of covers

A large set of bad centers has a large subset of one residue class. A union
bound over covers and their subsets then uses independence within that class. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.PolyLower

private theorem poly_exists_large_fiber {ι χ : Type*} [Fintype χ] [DecidableEq χ]
    (s : Finset ι) (color : ι → χ) (k : ℕ) (hk : Fintype.card χ * k ≤ s.card) (hχ : Nonempty χ) :
    ∃ c : χ, k ≤ (s.filter fun i => color i = c).card := by
  by_contra! h
  have hc : (Finset.univ : Finset χ).Nonempty := Finset.univ_nonempty_iff.mpr hχ
  have ht := Finset.sum_lt_sum_of_nonempty hc (fun c _ => h c)
  rw [← Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ)
    (f := color) (fun _ _ => Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      at ht
  exact (not_lt_of_ge hk) ht

/-- A fixed cover of size at most `L` contains `card χ * k` bad centers with
probability at most `2^L p^k` if each residue class is independent. -/
theorem measure_crowded_cover_le {Ω ι χ : Type*} [MeasurableSpace Ω] [Fintype χ] [Nonempty χ]
    (P : Measure Ω) (s : Finset ι) (color : ι → χ) (B : ι → Set Ω)
    {p : ℝ≥0∞} (hp : p ≤ 1) (hProb : ∀ i ∈ s, P (B i) ≤ p)
    (hInd : ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, ∀ j ∈ t, color i = color j) →
      P (⋂ i ∈ t, B i) = ∏ i ∈ t, P (B i))
    (k : ℕ) : open scoped Classical in
    P {ω | Fintype.card χ * k ≤ (s.filter fun i => ω ∈ B i).card} ≤
      (2 : ℝ≥0∞) ^ s.card * p ^ k := by
  classical
  let eligible (t : Finset ι) : Prop := k ≤ t.card ∧ ∀ i ∈ t, ∀ j ∈ t, color i = color j
  let T := s.powerset.filter eligible
  have hCover : {ω | Fintype.card χ * k ≤ (s.filter fun i => ω ∈ B i).card} ⊆
      ⋃ t ∈ T, ⋂ i ∈ t, B i := by
    intro ω hω
    let bad := s.filter fun i => ω ∈ B i
    obtain ⟨c, hc⟩ := poly_exists_large_fiber bad color k hω inferInstance
    let t := bad.filter fun i => color i = c
    have hsub : t ⊆ s := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcolor : ∀ i ∈ t, ∀ j ∈ t, color i = color j := fun i hi j hj =>
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have ht : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hc, hcolor⟩
    refine mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    exact mem_iInter₂.mpr fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  calc
    _ ≤ P (⋃ t ∈ T, ⋂ i ∈ t, B i) := measure_mono hCover
    _ ≤ ∑ t ∈ T, P (⋂ i ∈ t, B i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ T, p ^ k := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨hsub, hsize, hcolor⟩ := Finset.mem_filter.mp ht
      rw [hInd t (Finset.mem_powerset.mp hsub) hcolor]
      calc
        _ ≤ ∏ _ ∈ t, p := Finset.prod_le_prod fun i hi => hProb i (Finset.mem_powerset.mp hsub hi)
        _ = p ^ t.card := Finset.prod_const _
        _ ≤ p ^ k := pow_le_pow_right_of_le_one' hp hsize
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), ← Nat.cast_pow]
      refine mul_le_mul' ?_ le_rfl
      exact Nat.cast_le.mpr (by
        rw [← Finset.card_powerset]
        exact Finset.card_le_card (Finset.filter_subset _ _))

/-- Union bound over a finite family of covers of uniformly bounded size. -/
theorem measure_exists_crowded_cover_le {Ω ι χ W : Type*} [MeasurableSpace Ω]
    [Fintype χ] [Nonempty χ] [Fintype W] (P : Measure Ω) (cover : W → Finset ι)
    (color : ι → χ) (B : ι → Set Ω)
    {p : ℝ≥0∞} (hp : p ≤ 1) (hProb : ∀ i, P (B i) ≤ p)
    (hInd : ∀ t : Finset ι, (∀ i ∈ t, ∀ j ∈ t, color i = color j) →
      P (⋂ i ∈ t, B i) = ∏ i ∈ t, P (B i))
    (L k : ℕ) (hCard : ∀ w, (cover w).card ≤ L) : open scoped Classical in
    P {ω | ∃ w, Fintype.card χ * k ≤ (cover w |>.filter fun i => ω ∈ B i).card} ≤
      (Fintype.card W : ℝ≥0∞) * 2 ^ L * p ^ k := by
  classical
  rw [show {ω | ∃ w, Fintype.card χ * k ≤ ((cover w).filter fun i => ω ∈ B i).card} =
      ⋃ w, {ω | Fintype.card χ * k ≤ ((cover w).filter fun i => ω ∈ B i).card} by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]]
  calc
    _ ≤ ∑ w, P {ω | Fintype.card χ * k ≤ ((cover w).filter fun i => ω ∈ B i).card} :=
      measure_iUnion_fintype_le P _
    _ ≤ ∑ _w : W, (2 : ℝ≥0∞) ^ L * p ^ k := by
      apply Finset.sum_le_sum
      intro w _
      refine (measure_crowded_cover_le P (cover w) color B hp (fun i _ => hProb i)
        (fun t _ => hInd t) k).trans ?_
      gcongr
      · norm_num
      · exact hCard w
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

end FPPFluctuations.PolyLower
