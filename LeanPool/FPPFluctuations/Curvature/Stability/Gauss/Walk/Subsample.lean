/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Walk.Law
import Mathlib.Probability.Independence.InfinitePi

/-! Block summation and exact subsampling of Gaussian grid walks. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem gridBlock_bounds {K' m : ℕ} (a : GridEdge K') (r : Fin m) :
    -(m : ℤ) * K' ≤ (m : ℤ) * a + (r : ℕ) ∧ (m : ℤ) * a + (r : ℕ) < (m : ℤ) * K' := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp a.property
  have hr : (r : ℕ) < m := r.isLt
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ (m : ℤ) by positivity)
  have hu' := mul_le_mul_of_nonneg_left (show (a : ℤ) + 1 ≤ K' by omega)
    (show 0 ≤ (m : ℤ) by positivity)
  rw [mul_add, mul_one] at hu'
  rw [neg_mul, ← mul_neg]
  omega

private def gridBlockIndex {K K' m : ℕ} (hK : m * K' ≤ K) (a : GridEdge K') (r : Fin m) :
    GridEdge K :=
  ⟨(m : ℤ) * a + (r : ℕ), Finset.mem_Ico.mpr (by
    obtain ⟨hl, hu⟩ := gridBlock_bounds a r
    have h : (m : ℤ) * K' ≤ K := by exact_mod_cast hK
    rw [neg_mul] at hl
    exact ⟨by omega, hu.trans_le h⟩)⟩

private theorem gridBlock_div {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (r : Fin m) :
    ((m : ℤ) * a + (r : ℕ)) / (m : ℤ) = a := by
  have hr : (r : ℕ) < m := r.isLt
  apply (Int.ediv_eq_iff_of_pos (by omega : 0 < (m : ℤ))).2
  rw [mul_comm a]
  omega

private theorem gridBlock_injective {K K' m : ℕ} (hm : 1 ≤ m) (hK : m * K' ≤ K) :
    Function.Injective (fun ar : (_ : GridEdge K') × Fin m =>
      gridBlockIndex hK ar.1 ar.2) := by
  intro ⟨a, r⟩ ⟨b, s⟩ he
  have h : (m : ℤ) * a + (r : ℕ) = (m : ℤ) * b + (s : ℕ) := congrArg Subtype.val he
  have hab : (a : ℤ) = b := by
    rw [← gridBlock_div hm (a : ℤ) r, h, gridBlock_div hm]
  rw [hab] at h
  have hrs : (r : ℕ) = s := by omega
  cases Subtype.ext hab
  cases Fin.ext hrs
  rfl

private theorem gridCoeff_gridBlock {m : ℕ} (hm : 1 ≤ m) (i a : ℤ) (r : Fin m) :
    gridCoeff ((m : ℤ) * i) ((m : ℤ) * a + (r : ℕ)) = gridCoeff i a := by
  have hm' : 0 < (m : ℤ) := by omega
  have hr : (r : ℕ) < m := r.isLt
  have hlt (b : ℤ) : (m : ℤ) * a + (r : ℕ) < (m : ℤ) * b ↔ a < b := by
    constructor
    · intro h
      exact lt_of_not_ge fun hn => by
        have := mul_le_mul_of_nonneg_left hn hm'.le
        omega
    · intro h
      have hh := mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hm'.le
      rw [mul_add, mul_one] at hh
      omega
  have hle (b : ℤ) : (m : ℤ) * b ≤ (m : ℤ) * a + (r : ℕ) ↔ b ≤ a := by
    simpa only [not_lt] using not_congr (hlt b)
  have h0 := hlt 0
  have h0' := hle 0
  rw [mul_zero] at h0 h0'
  simp only [gridCoeff, h0, h0', hlt, hle]

private theorem gridWalk_block_sum {K K' m : ℕ} (hm : 1 ≤ m) (hK : m * K' ≤ K)
    (ξ : GridEdge K → ℝ) (i : ℤ) (hi : |i| ≤ (K' : ℤ)) :
    gridWalk ξ ((m : ℤ) * i) = gridWalk (fun a => ∑ r : Fin m, ξ (gridBlockIndex hK a r)) i := by
  classical
  let e : ((_ : GridEdge K') × Fin m) ↪ GridEdge K :=
    ⟨fun ar => gridBlockIndex hK ar.1 ar.2, gridBlock_injective hm hK⟩
  let f (j : GridEdge K) := gridCoeff ((m : ℤ) * i) (j : ℤ) * ξ j
  have hsum : (∑ j, f j) = ∑ ar, f (e ar) := by
    rw [← Finset.sum_map]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    by_contra hn
    have hcoeff : gridCoeff ((m : ℤ) * i) (j : ℤ) ≠ 0 := fun h =>
      hn (show f j = 0 by simp [f, h])
    have hm' : 0 < (m : ℤ) := by omega
    obtain ⟨hil, hiu⟩ := abs_le.mp hi
    have hj0 : (0 ≤ (j : ℤ) ∧ (j : ℤ) < (m : ℤ) * i) ∨
        ((m : ℤ) * i ≤ (j : ℤ) ∧ (j : ℤ) < 0) := by
      by_contra hn'
      obtain ⟨hl, hh⟩ := not_or.mp hn'
      apply hcoeff
      rw [gridCoeff, ite_eq_right hl, ite_eq_right hh]
    have hprod : 0 ≤ (m : ℤ) * K' := by positivity
    have hlow : -(m : ℤ) * K' ≤ (j : ℤ) := by
      have hneg : -(m : ℤ) * K' ≤ 0 := by rw [neg_mul]; omega
      have hi' := mul_le_mul_of_nonneg_left hil hm'.le
      rw [mul_neg, ← neg_mul] at hi'
      rcases hj0 with h | h <;> omega
    have hhigh : (j : ℤ) < (m : ℤ) * K' := by
      have hi' := mul_le_mul_of_nonneg_left hiu hm'.le
      rcases hj0 with h | h <;> omega
    let a : ℤ := (j : ℤ) / (m : ℤ)
    have ha : a ∈ Finset.Ico (-(K' : ℤ)) (K' : ℤ) := by
      apply Finset.mem_Ico.mpr
      dsimp [a]
      rw [Int.le_ediv_iff_mul_le hm', Int.ediv_lt_iff_lt_mul hm']
      rw [mul_comm _ (m : ℤ), mul_comm _ (m : ℤ)]
      simpa only [mul_neg, ← neg_mul] using And.intro hlow hhigh
    let r : Fin m := ⟨((j : ℤ) % (m : ℤ)).toNat, by
      have hn' := Int.emod_nonneg (j : ℤ) hm'.ne'
      have ht := Int.emod_lt_of_pos (j : ℤ) hm'
      omega⟩
    refine hj (Finset.mem_map.mpr ⟨⟨⟨a, ha⟩, r⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    change (m : ℤ) * a + (r : ℕ) = j
    have hn' := Int.emod_nonneg (j : ℤ) hm'.ne'
    dsimp [a, r]
    rw [Int.toNat_of_nonneg hn', add_comm, Int.emod_add_mul_ediv]
  unfold gridWalk
  rw [hsum, Fintype.sum_sigma]
  simp only [f, e, Function.Embedding.coeFn_mk, gridBlockIndex, gridCoeff_gridBlock hm,
    Finset.mul_sum]

private theorem gaussIncrLaw_block_map {K K' m : ℕ} (hm : 1 ≤ m) (hK : m * K' ≤ K)
    (v : ℝ≥0) :
    MeasurePreserving (fun (ξ : GridEdge K → ℝ) (a : GridEdge K') =>
      ∑ r : Fin m, ξ (gridBlockIndex hK a r))
      (gaussIncrLaw (GridEdge K) v) (gaussIncrLaw (GridEdge K') ((m : ℝ≥0) * v)) := by
  let e (ar : (_ : GridEdge K') × Fin m) := gridBlockIndex hK ar.1 ar.2
  let curry := MeasurableEquiv.piCurry (fun (_ : GridEdge K') (_ : Fin m) => ℝ)
  have hrestrict : MeasurePreserving (fun (ξ : GridEdge K → ℝ) ar => ξ (e ar))
      (gaussIncrLaw (GridEdge K) v) (gaussIncrLaw ((_ : GridEdge K') × Fin m) v) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [gaussIncrLaw, Measure.infinitePi_eq_pi] using
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : GridEdge K => gaussianReal 0 v) (gridBlock_injective hm hK)
  have hcurry : MeasurePreserving curry (gaussIncrLaw ((_ : GridEdge K') × Fin m) v)
      (Measure.pi fun _ : GridEdge K' => gaussIncrLaw (Fin m) v) := by
    refine ⟨curry.measurable, ?_⟩
    simpa only [curry, gaussIncrLaw, Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_piCurry (fun (_ : GridEdge K') (_ : Fin m) => gaussianReal 0 v))
  have hsum : MeasurePreserving (fun ξ : Fin m → ℝ => ∑ r, ξ r)
      (gaussIncrLaw (Fin m) v) (gaussianReal 0 ((m : ℝ≥0) * v)) := by
    apply HasLaw.measurePreserving _ (by fun_prop)
    simpa using hasLaw_sum_mul_gaussIncrLaw (Fin m) v (fun _ => 1)
  exact (measurePreserving_pi _ _ (fun _ : GridEdge K' => hsum)).comp
    (hcurry.comp hrestrict)

theorem gaussIncrLaw_map_gridWalk_mul (K K' m : ℕ) (hm : 1 ≤ m) (hK : m * K' ≤ K) (v : ℝ≥0) :
    (gaussIncrLaw (GridEdge K) v).map
        (fun ξ (i : ↥(Finset.Icc (-(K' : ℤ)) (K' : ℤ))) => gridWalk ξ ((m : ℤ) * (i : ℤ))) =
      (gaussIncrLaw (GridEdge K') ((m : ℝ≥0) * v)).map
        (fun ξ (i : ↥(Finset.Icc (-(K' : ℤ)) (K' : ℤ))) => gridWalk ξ (i : ℤ)) := by
  have hb := gaussIncrLaw_block_map hm hK v
  rw [← hb.map_eq, Measure.map_map (by fun_prop) hb.measurable]
  congr 1
  funext ξ i
  exact gridWalk_block_sum hm hK ξ i (abs_le.mpr (Finset.mem_Icc.mp i.property))

end FPPCurvature
