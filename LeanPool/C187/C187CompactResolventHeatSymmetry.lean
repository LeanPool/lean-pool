/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactResolventHeat

/-! Symmetry of the exact real compact-resolvent heat from its public spectral data. -/

@[expose] public section

open Module.End
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem hasSum_inner_fixed_left {ι : Type*} {f : ι → H} {v : H}
    (h : HasSum f v) (x : H) : HasSum (fun i => ⟪x, f i⟫_ℝ) ⟪x, v⟫_ℝ :=
  h.map (innerSL ℝ x).toLinearMap.toAddMonoidHom (innerSL ℝ x).continuous

attribute [local irreducible] compactResolventHeat in
/-- The exact spectral heat is symmetric because its real eigenvalue
multipliers act on the complete orthogonal family of resolvent eigenspaces. -/
theorem compactResolventHeat_isSymmetric (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) (shift : ℝ) (t : ℝ≥0) :
    (compactResolventHeat R hc hs shift t).IsSymmetric := by
  let S := compactResolventHeat R hc hs shift t
  let hsum := compactResolvent_isHilbertSum R hc hs
  let e := hsum.linearIsometryEquiv
  let part (x : H) (r : ℝ) : H := (e x r : resolventEigenspace R r)
  let weight (r : ℝ) := resolventHeatWeight shift t r
  have hDec (x : H) : HasSum (part x) x := by
    have h := hsum.hasSum_linearIsometryEquiv_symm (e x)
    rw [show hsum.linearIsometryEquiv.symm (e x) = x from e.symm_apply_apply x] at h
    exact h
  have hEigen (x : H) (r : ℝ) : R (part x r) = r • part x r :=
    mem_eigenspace_iff.mp (e x r).property
  have hAction (x : H) (r : ℝ) : S (part x r) = weight r • part x r :=
    compactResolventHeat_apply_eigenvector R hc hs shift t (hEigen x r)
  have hPairMode {x : H} {r : ℝ} (hx : R x = r • x) (y : H) :
      ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := by
    have hxHeat : S x = weight r • x :=
      compactResolventHeat_apply_eigenvector R hc hs shift t hx
    have hLeft := hasSum_inner_fixed_left (hDec y) (S x)
    have hApply : HasSum (fun q => S (part y q)) (S y) :=
      (hDec y).map S.toLinearMap.toAddMonoidHom S.continuous
    have hRight := hasSum_inner_fixed_left hApply x
    refine (hLeft.congr_fun (fun q => ?_)).unique hRight
    rw [hAction y q, hxHeat, real_inner_smul_right, real_inner_smul_left]
    by_cases heq : r = q
    · rw [heq]
    · have hWeighted : r * ⟪x, part y q⟫_ℝ = q * ⟪x, part y q⟫_ℝ := by
        rw [← real_inner_smul_left, ← real_inner_smul_right, ← hx, ← hEigen y q]
        exact hs x (part y q)
      have hzero : (r - q) * ⟪x, part y q⟫_ℝ = 0 := by
        rw [sub_mul, hWeighted, sub_self]
      have hOrth := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr heq)
      simp only [hOrth, mul_zero]
  intro x y
  change ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
  calc
    _ = ⟪y, S x⟫_ℝ := real_inner_comm _ _
    _ = ⟪S y, x⟫_ℝ := by
      have hApply : HasSum (fun r => S (part x r)) (S x) :=
        (hDec x).map S.toLinearMap.toAddMonoidHom S.continuous
      have hLeft := hasSum_inner_fixed_left hApply y
      have hRight := hasSum_inner_fixed_left (hDec x) (S y)
      refine (hLeft.congr_fun (fun r => ?_)).unique hRight
      calc
        _ = ⟪part x r, S y⟫_ℝ := real_inner_comm _ _
        _ = ⟪S (part x r), y⟫_ℝ := (hPairMode (hEigen x r) y).symm
        _ = _ := real_inner_comm _ _
    _ = _ := real_inner_comm _ _

end C187.PassB
