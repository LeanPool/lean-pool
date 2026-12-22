/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Rigidity.Whiteley

/-!
# Toric `g₂` and the stress dimension theorem

Throughout, `d = finrank ℝ (vectorSpan ℝ R)` is the intrinsic dimension of `R`.

* `toricG2 R = f₁ + Δ₂ - d f₀ + C(d+1, 2)` in `ℤ`, and `toricTau R = toricG2 R - 5`.
* `PolytopeSet.toricG2_le_finrank_stressSpace`: `g₂^tor(R) ≤ dim S(B_R)` for every polytope and
  apex choice, with no dimension hypothesis.
* `PolytopeSet.finrank_stressSpace_twoSkeleton`: `dim S(B_R) = g₂^tor(R)` for `d ≥ 3`
  (`whiteley_rigidity`).
* `PolytopeSet.toricG2_nonneg`: `0 ≤ g₂^tor(R)` for `d ≥ 3`.
* `PolytopeSet.toricG2_eq_zero_of_finrank_eq_three`: `g₂^tor(R) = 0` for `d = 3`
  (`dehn_alexandrov`).

Proof of the rank count: `dim S(B_R) + dim Row(B_R) = |B_R|`
(`finrank_stressSpace_add_finrank_rowspace`), `|B_R| = f₁ + Δ₂`
(`PolytopeSet.ncard_twoSkeleton`), `Row(B_R) ≤ Eq(V(R))` (`rowspace_le_eqLoads`), with equality
for `d ≥ 3` (`whiteley_rigidity`), and `dim Eq(V(R)) + C(d+1, 2) = d f₀`
(`finrank_eqLoads_add_choose`, using `W_{V(R)} = W_R`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Toric `g₂`**: for `R ⊆ E` with intrinsic dimension
`d = finrank ℝ (vectorSpan ℝ R)`,
`g₂^tor(R) = f₁(R) + Δ₂(R) - d f₀(R) + C(d+1, 2)` in `ℤ`, where `f₁` counts the faces of rank `2`
(edges), `Δ₂ = ∑_C (f₀(C) - 3)` runs over the faces `C` of rank `3` (`2`-faces), and `f₀` is the
number of vertices. The first two terms are the right side of `PolytopeSet.ncard_twoSkeleton`. -/
noncomputable def toricG2 (R : Set E) : ℤ :=
  (Nat.card {G : Face R // G.rank = 2} : ℤ) +
    ∑ᶠ C : {C : Face R // C.rank = 3}, (((Set.extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) -
    (finrank ℝ (vectorSpan ℝ R) : ℤ) * ((Set.extremePoints ℝ R).ncard : ℤ) +
    ((finrank ℝ (vectorSpan ℝ R) + 1).choose 2 : ℤ)

/-- **The excess `τ`** (used for `d = 5`): `τ(R) = g₂^tor(R) - 5`. -/
noncomputable def toricTau (R : Set E) : ℤ :=
  toricG2 R - 5

namespace PolytopeSet

variable {R : Set E}

/-- `dim S(B_R) = |B_R| - dim Row(B_R)` and `|B_R| = f₁ + Δ₂`, combined in `ℤ`:
`g₂^tor(R) = dim S(B_R) + dim Row(B_R) - dim Eq(V(R))`. -/
private theorem toricG2_eq (hR : PolytopeSet R) (a : ApexChoice R) :
    toricG2 R = (finrank ℝ (stressSpace (twoSkeleton R a)) : ℤ) +
      (finrank ℝ (rowspace (twoSkeleton R a)) : ℤ) -
      (finrank ℝ (eqLoads (Set.extremePoints ℝ R)) : ℤ) := by
  have hnull := finrank_stressSpace_add_finrank_rowspace (hR.finite_twoSkeleton a)
  have hcount := hR.ncard_twoSkeleton a
  have heq := finrank_eqLoads_add_choose hR.extremePoints_finite
  rw [hR.vectorSpan_extremePoints] at heq
  have hnull' : (finrank ℝ (stressSpace (twoSkeleton R a)) : ℤ) +
      (finrank ℝ (rowspace (twoSkeleton R a)) : ℤ) = ((twoSkeleton R a).ncard : ℤ) := by
    exact_mod_cast hnull
  have heq' : (finrank ℝ (eqLoads (Set.extremePoints ℝ R)) : ℤ) +
      ((finrank ℝ (vectorSpan ℝ R) + 1).choose 2 : ℤ) =
      (finrank ℝ (vectorSpan ℝ R) : ℤ) * ((Set.extremePoints ℝ R).ncard : ℤ) := by
    exact_mod_cast heq
  rw [toricG2]
  linarith

/-- For every polytope `R` and every apex choice,
`g₂^tor(R) ≤ dim S(B_R)`. No dimension hypothesis is needed: the rows of `B_R` are equilibrium
loads on `V(R)` (`rowspace_le_eqLoads`). -/
theorem toricG2_le_finrank_stressSpace (hR : PolytopeSet R) (a : ApexChoice R) :
    toricG2 R ≤ (finrank ℝ (stressSpace (twoSkeleton R a)) : ℤ) := by
  have hle : rowspace (twoSkeleton R a) ≤ eqLoads (Set.extremePoints ℝ R) :=
    rowspace_le_eqLoads fun e he z hz => mem_extremePoints_of_mem_twoSkeleton he hz
  have := finiteDimensional_eqLoads hR.extremePoints_finite
  have hrank : finrank ℝ (rowspace (twoSkeleton R a)) ≤
      finrank ℝ (eqLoads (Set.extremePoints ℝ R)) := Submodule.finrank_mono hle
  have hrank' : (finrank ℝ (rowspace (twoSkeleton R a)) : ℤ) ≤
      (finrank ℝ (eqLoads (Set.extremePoints ℝ R)) : ℤ) := by
    exact_mod_cast hrank
  rw [toricG2_eq hR a]
  linarith

/-- For a polytope `R` of dimension `d ≥ 3` and every apex choice,
`dim S(B_R) = g₂^tor(R)`. By `whiteley_rigidity`, `Row(B_R) = Eq(V(R))`. -/
theorem finrank_stressSpace_twoSkeleton (hR : PolytopeSet R)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ R)) (a : ApexChoice R) :
    (finrank ℝ (stressSpace (twoSkeleton R a)) : ℤ) = toricG2 R := by
  rw [toricG2_eq hR a, whiteley_rigidity hR hd rfl a]
  ring

/-- **Nonnegativity**: for a polytope `R` of dimension `d ≥ 3`,
`0 ≤ g₂^tor(R)`. -/
theorem toricG2_nonneg (hR : PolytopeSet R) (hd : 3 ≤ finrank ℝ (vectorSpan ℝ R)) :
    0 ≤ toricG2 R := by
  obtain ⟨a⟩ := ApexChoice.nonempty hR
  rw [← hR.finrank_stressSpace_twoSkeleton hd a]
  exact Int.natCast_nonneg _

/-- **The case `d = 3`**: for a polytope `R` of dimension `3`,
`g₂^tor(R) = 0`, since `S(B_R) = 0` (`dehn_alexandrov`). -/
theorem toricG2_eq_zero_of_finrank_eq_three (hR : PolytopeSet R)
    (h3 : finrank ℝ (vectorSpan ℝ R) = 3) : toricG2 R = 0 := by
  obtain ⟨a⟩ := ApexChoice.nonempty hR
  rw [← hR.finrank_stressSpace_twoSkeleton h3.ge a, dehn_alexandrov hR h3 a, finrank_bot]
  rfl

end PolytopeSet

end KalaiD5
