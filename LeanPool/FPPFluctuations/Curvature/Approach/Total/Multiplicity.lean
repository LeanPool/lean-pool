/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
import Mathlib.Data.Int.Interval

/-! Counting the fine grid locations which map to a fixed shifted box (o:number). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
theorem encounterGrid_fiber_card_le (t : ℝ) (L : ℕ) {ρ d D : ℕ}
    (hρ : 0 < ρ) (hd : 0 < d) (hD : 0 < D) (A : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    (A.filter fun o => encounterGridPoint t L ρ D o.1 (o.2 * d) = z).card ≤
      ρ * (⌈(D : ℝ) / d⌉₊ + 2) := by
  let S := A.filter fun o => encounterGridPoint t L ρ D o.1 (o.2 * d) = z
  let C := ⌈(D : ℝ) / d⌉₊
  let shift (i : ℤ) : ℤ :=
    ⌊((z.2 : ℝ) - t * (((z.1 - i) * L : ℤ) : ℝ) - (D : ℝ) / 2) / d⌋
  let T := (Finset.Icc (z.1 - 3 * (ρ : ℤ) + 1) (z.1 - 2 * (ρ : ℤ))) ×ˢ
    Finset.Icc (0 : ℤ) ((C : ℤ) + 1)
  have hT : T.card = ρ * (C + 2) := by
    simp only [T, Finset.card_product, Int.card_Icc]
    congr 1
    omega
  change S.card ≤ ρ * (C + 2)
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun o : ℤ × ℤ => (o.1, o.2 - shift o.1)) ?_ ?_
  · intro o ho
    change o ∈ S at ho
    have hg := (Finset.mem_filter.mp ho).2
    have hf := congrArg Prod.fst hg
    change encounterGridCut ρ o.1 = z.1 at hf
    have hcut := encounterGridCut_bounds hρ o.1
    rw [hf] at hcut
    have hh := encounterGridPoint_rounding t L ρ hD o.1 (o.2 * d)
    rw [hg] at hh
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_zero,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hh
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd
    have hW := abs_le.mp hh
    let x := ((z.2 : ℝ) - t * (((z.1 - o.1) * L : ℤ) : ℝ) - (D : ℝ) / 2) / d
    have hxl : x ≤ o.2 := (div_le_iff₀ hdp).mpr (by push_cast; linarith only [hW.2])
    have hxu : (o.2 : ℝ) ≤ x + (D : ℝ) / d := by
      rw [← add_div]
      exact (le_div_iff₀ hdp).mpr (by push_cast; linarith only [hW.1])
    have hfloor : ¬((o.2 : ℝ) < ⌊x⌋) :=
      not_lt_of_ge ((Int.floor_le x).trans hxl)
    have hceil := Nat.le_ceil ((D : ℝ) / d)
    have hu : (o.2 : ℝ) < (⌊x⌋ : ℝ) + (C : ℝ) + 1 := by
      have hh := Int.lt_floor_add_one x
      linarith only [hh, hxu, hceil]
    have hlo : ⌊x⌋ ≤ o.2 := by exact_mod_cast le_of_not_gt hfloor
    have hhi : o.2 < ⌊x⌋ + (C : ℤ) + 1 := by exact_mod_cast hu
    change (o.1, o.2 - ⌊x⌋) ∈ T
    simp only [T, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro o _ o' _ he
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    change o.1 = o'.1 at hi
    change o.2 - shift o.1 = o'.2 - shift o'.1 at hj
    rw [hi] at hj
    exact Prod.ext hi (by omega)

end FPPCurvature
