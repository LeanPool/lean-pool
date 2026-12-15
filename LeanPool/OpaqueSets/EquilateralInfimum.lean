/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FiniteInfimum
public import LeanPool.OpaqueSets.PlanarSeed
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! The equilateral bound for the unrestricted Hausdorff barrier infimum. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory
open scoped ENNReal BigOperators

theorem planar_rectangle_segment (f : Space 1 → Space 2) (hf : Isometry f)
    (w : Fin 1 → ℝ) :
    ∃ a b : Space 2, f '' coordinateRectangle w ⊆ segment ℝ a b ∧
      hmeasure 1 (segment ℝ a b) = hmeasure 1 (f '' coordinateRectangle w) := by
  let e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  by_cases hw : 0 ≤ w 0
  · have heq : e '' Icc (-w 0) (w 0) = coordinateRectangle w := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩ i
        have hi : i = 0 := Subsingleton.elim _ _
        exact abs_le.mpr (by simpa only [hi, e, OrthonormalBasis.singleton_repr,
          Set.mem_Icc] using ht)
      · intro hx
        refine ⟨e.symm x,?_, e.apply_symm_apply _⟩
        have ht := abs_le.mp (hx 0)
        have hx0 : e.symm x = x 0 := by
          calc
            _ = (e (e.symm x)) 0 := (OrthonormalBasis.singleton_repr _ _).symm
            _ = _ := by rw [e.apply_symm_apply]
        rw [hx0]
        exact ⟨ht.1, ht.2⟩
    let g := hf.affineIsometryOfStrictConvexSpace.toAffineMap.comp
      e.toLinearEquiv.toAffineEquiv.toAffineMap
    have hg : f '' coordinateRectangle w = segment ℝ (g (-w 0)) (g (w 0)) := by
      rw [← heq, Set.image_image, ← segment_eq_Icc (show -w 0 ≤ w 0 by linarith)]
      exact image_segment ℝ g _ _
    exact ⟨_, _, hg.le, congrArg (hmeasure 1) hg.symm⟩
  · have he : coordinateRectangle w = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hw ((abs_nonneg _).trans (hx 0))
    refine ⟨0, 0, by simp [he],?_⟩
    rw [hmeasure_segment]
    simp [he]

/-- Tanaka's numerical lower bound applies to all rectifiable barriers defined
using normalized Hausdorff measure, including barriers with a null remainder. -/
theorem unrestricted_equilateral_lower :
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ barrierInf PlanarOpaqueSets.unitEquilateralTriangle :=
      by
  rw [← rectangleInf_eq_barrierInf (m := 0) PlanarOpaqueSets.isCompact_unitEquilateralTriangle]
  apply le_sInf
  rintro z ⟨ι, I, F, hop, hf, rfl⟩
  let : Fintype ι := I
  choose f w hiso he using hf
  choose a b hsub hlen using fun i => planar_rectangle_segment (f i) (hiso i) (w i)
  have hblock : BlocksLines PlanarOpaqueSets.unitEquilateralTriangle
      (⋃ i ∈ (Finset.univ : Finset ι), segment ℝ (a i) (b i)) := by
    intro p hp v hv
    obtain ⟨t, ht⟩ := hop p hp v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact ⟨t, mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hsub i ((he i) ▸ hi)⟩⟩
  have h := finite_equilateral_barrier_lower Finset.univ a b hblock
  simp only [Finset.mem_univ, iUnion_true] at h
  refine h.trans ((measure_iUnion_fintype_le (hmeasure 1) _).trans_eq ?_)
  exact Finset.sum_congr rfl (fun i _ => (hlen i).trans (congrArg (hmeasure 1) (he i).symm))

/-- The original half-perimeter Jones bound has excess at least 0.000166
for the unit equilateral triangle in the unrestricted barrier class. -/
theorem unrestricted_equilateral_jones_gap :
    hmeasure 1 (frontier PlanarOpaqueSets.unitEquilateralTriangle) / 2 +
      ENNReal.ofReal (166 / 10 ^ 6) ≤ barrierInf PlanarOpaqueSets.unitEquilateralTriangle := by
  refine le_trans ?_ unrestricted_equilateral_lower
  calc
    _ ≤ (3 : ℝ≥0∞) / 2 + ENNReal.ofReal (166 / 10 ^ 6) := by gcongr; exact
      equilateral_frontier_le_three
    _ = _ := by rw [ENNReal.ofReal_add (by norm_num) (by positivity)]; norm_num
      [ENNReal.ofReal_div_of_pos]

/-- Explicit coordinate statement for the independent benchmark. -/
theorem unit_equilateral_length_lower :
    ENNReal.ofReal (3 / 2 + 166 / 10 ^ 6) ≤ barrierInf (convexHull ℝ
      ({WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]} : Set (Space 2))) :=
  unrestricted_equilateral_lower

end OpaqueSets
