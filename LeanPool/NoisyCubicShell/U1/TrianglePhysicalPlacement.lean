/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePartitionNative

/-! # Triangle Physical Placement -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Translate the r-centered square to its containing nonnegative triangle. -/
def translateSquare (r : ℕ) (p : ℤ × ℤ) : ℕ × ℕ :=
  (((r : ℤ) + p.1).toNat, ((r : ℤ) + p.2).toNat)

theorem translateSquare_cast (r : ℕ) (p : ℤ × ℤ) (hp : BoxBound ((3 * r / 4 : ℕ) : ℤ) p) :
    ((translateSquare r p).1 : ℤ) = r + p.1 ∧ ((translateSquare r p).2 : ℤ) = r + p.2 :=
  by
  unfold BoxBound at hp
  unfold translateSquare
  simp only
  exact ⟨Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)⟩

theorem translateSquare_mem (r N : ℕ) (p : ℤ × ℤ) (hN : 6 * r ≤ N)
    (hp : BoxBound ((3 * r / 4 : ℕ) : ℤ) p) : translateSquare r p ∈ triangleGrid N :=
  by
  rw [mem_triangleGrid]
  have h := translateSquare_cast r p hp
  unfold BoxBound at hp
  omega

theorem translateSquare_label (x : U1.Chi.RF) (hx : x ≠ 0) (hz : zVar x ≠ 0) (r : ℕ)
    (p : ℤ × ℤ) (hp : BoxBound ((3 * r / 4 : ℕ) : ℤ) p) :
    x ^ (translateSquare r p).1 * (zVar x) ^ (translateSquare r p).2 =
      (x ^ r * (zVar x) ^ r) * faceLabel x p :=
  by
  have h := translateSquare_cast r p hp
  rw [← zpow_natCast, ← zpow_natCast, h.1, h.2]
  have h' := faceLabel_add x hx hz ((r : ℤ), (r : ℤ)) p
  simp only [faceLabel, zpow_natCast] at h'
  exact h'

/-- The target-changing word on the actual translated triangle pays the full native
superlinear interior-distance cost. This uses the same triangle weight as the partition bound.
-/
theorem local_target_triangle_weight (r N : ℕ) (hr : 64 ≤ r) (hN : 6 * r ≤ N)
    (ell : U1.Chi.RF →+ ZMod 2)
    (h :
      ell (((RatFunc.X : U1.Chi.RF) ^ r * (zVar RatFunc.X) ^ r) * (yVar RatFunc.X) ^ r) ≠ 0) :
    ((r : ℝ) / 64) ^ interiorExponent ≤ (triangleWeight N (triangleRows RatFunc.X ell) : ℝ) :=
  by
  classical
  let x : U1.Chi.RF := RatFunc.X
  let E := scaleEvaluator ell (x ^ r * (zVar x) ^ r)
  have hh : E ((yVar x) ^ r) ≠ 0 := h
  obtain ⟨S, hS, hp⟩ := rational_interior_distance E r hr hh
  let f := translateSquare r
  have hinj : Set.InjOn f ↑S := by
    intro p hpp q hqq he
    have hp' := translateSquare_cast r p (hp p hpp).1
    have hq' := translateSquare_cast r q (hp q hqq).1
    change translateSquare r p = translateSquare r q at he
    rw [he] at hp'
    exact Prod.ext (by omega) (by omega)
  have hsub : S.image f ⊆ (triangleGrid N).filter (fun q => triangleRows x ell q.2 q.1 ≠ 0) :=
    by
    intro q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hq
    obtain ⟨hbox, hl⟩ := hp p hp'
    refine mem_filter.mpr ⟨translateSquare_mem r N p hN hbox, ?_⟩
    change ell (x ^ (translateSquare r p).1 * (zVar x) ^ (translateSquare r p).2) ≠ 0
    rw [translateSquare_label x RatFunc.X_ne_zero rational_zVar_ne r p hbox]
    exact hl
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  have hcount :
    ((triangleGrid N).filter (fun q => triangleRows x ell q.2 q.1 ≠ 0)).card =
      triangleWeight N (triangleRows x ell) :=
    by
    rw [triangleWeight_eq_grid, ← sum_filter]
    simp
  rw [hcount] at hc
  exact hS.trans (by exact_mod_cast hc)

/-- Physical negative-face site obtained from the chosen local triangle. -/
def placedTriangleSite (R r : ℕ) (I J : ℤ) (p : ℕ × ℕ) : U1.Chi.Site :=
  (I - r + p.1, -(R : ℤ), J - r + p.2)

theorem placedTriangleSite_mem (R r N : ℕ) (I J : ℤ) (p : ℕ × ℕ) (hR : 100 ≤ R)
    (hr : r = R / 100) (hN : N ≤ 12 * r + 3) (hI : 0 ≤ I ∧ I ≤ ((R / 2 : ℕ) : ℤ) + 1)
    (hJ : 0 ≤ J ∧ J ≤ ((R / 2 : ℕ) : ℤ) + 1) (hp : p ∈ triangleGrid N) :
    placedTriangleSite R r I J p ∈ U1.Chi.sites R :=
  by
  rw [mem_triangleGrid] at hp
  unfold placedTriangleSite U1.Chi.sites
  simp only [mem_filter, mem_product, mem_Icc, Int.natAbs_neg, Int.natAbs_natCast, true_or,
    or_true, and_true]
  exact ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega, by omega⟩⟩

end
end U1.OpenFace
