/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalCharge
public import LeanPool.KalaiD5.Rigidity.NegativeSector

/-!
# The toric `g₂` of centrally symmetric polytopes

Write `f_k(X) = Nat.card {K : Face X // K.rank = k + 1}`. All arithmetic is in `ℤ`.

* `CentralAt.choose_two_sub_finrank_le_toricG2`: a polytope `P` centred at `0` of dimension
  `d ≥ 3` has `g₂^tor(P) ≥ C(d, 2) - d = d(d-3)/2`. An antipodal apex choice exists
  (`ApexChoice.exists_isAntipodal`), and `g₂^tor(P) - d(d-3)/2 = 2 dim S^-(B_P) ≥ 0`
  (`PolytopeSet.toricG2_eq_two_mul_finrank_negStressSpace`).
* `CentralAt.le_two_mul_faceCount_of_finrank_eq_four`: a centred centrally symmetric four-polytope
  `X` has `2 s(X) ≥ 7 f_0 + 7 f_3 - 6`. Combine `g₂^tor(X) ≥ 2` with the charge bound
  `g₂^tor(X) ≤ 4 f_1 - 7 f_0 - 3 f_3 + 10` (`PolytopeSet.toricG2_le_of_finrank_eq_four`) and
  `s(X) = 1 + 2 f_1 + 2 f_3` (`PolytopeSet.faceCount_eq_of_finrank_eq_four`). Equality holds for
  the `4`-cube and the `4`-cross-polytope (`162 = 162`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace CentralAt

/-- **Lower bound for the toric `g₂`**: a polytope `P` centred
at `0` of dimension `d ≥ 3` satisfies `C(d, 2) - d ≤ g₂^tor(P)` in `ℤ`, that is
`g₂^tor(P) ≥ d(d-3)/2`. -/
theorem choose_two_sub_finrank_le_toricG2 {P : Set E} (hP : PolytopeSet P) (hc : CentralAt 0 P)
    (hd : 3 ≤ finrank ℝ (vectorSpan ℝ P)) :
    ((finrank ℝ (vectorSpan ℝ P)).choose 2 : ℤ) - finrank ℝ (vectorSpan ℝ P) ≤ toricG2 P := by
  obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hP hc hd
  rw [hP.toricG2_eq_two_mul_finrank_negStressSpace hc hd ha]
  have : (0 : ℤ) ≤ finrank ℝ ↥(negStressSpace (twoSkeleton P a)) := Int.natCast_nonneg _
  linarith

/-- **Face count of a centrally symmetric four-polytope**: a polytope `X` centred at `0` of
dimension `4` satisfies `7 f_0 + 7 f_3 - 6 ≤ 2 s(X)`, where `f_0` is the number of vertices and
`f_3` the number of facets (faces of rank `4`). Equality holds for the `4`-cube and the
`4`-cross-polytope. -/
theorem le_two_mul_faceCount_of_finrank_eq_four {X : Set E} (hX : PolytopeSet X)
    (hc : CentralAt 0 X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    7 * ((extremePoints ℝ X).ncard : ℤ) + 7 * (Nat.card {K : Face X // K.rank = 4} : ℤ) - 6 ≤
      2 * faceCount X := by
  have hg := hc.choose_two_sub_finrank_le_toricG2 hX (by omega)
  rw [h4] at hg
  norm_num [Nat.choose] at hg
  have hle := hX.toricG2_le_of_finrank_eq_four h4
  have hs := hX.faceCount_eq_of_finrank_eq_four h4
  linarith

end CentralAt

end KalaiD5
