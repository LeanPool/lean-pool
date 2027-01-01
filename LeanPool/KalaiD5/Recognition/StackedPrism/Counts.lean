/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.SimplexProductType
public import LeanPool.KalaiD5.Recognition.StackedPrism.Labels

/-!
# Stacked prisms: face numbers of `F_h` and of its polar

"`X` has type `F_h`" is the pair `(hh : h ≤ 2)`, `(hT : ∃ Y G w, IsStacking X Y G w ∧ CombEquiv Y
M_h)`
of `Labels.lean`, with `M_h = pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)` written out. All
counts are in `ℤ`; the binomials are cast from `ℕ`.

* (a) `natCard_rank_two_pyrModel_prism`, `natCard_rank_three_pyrModel_prism`,
  `faceCount_pyrModel_prism`: the face numbers of `M_h`, from `natCard_face_pyrModel_prism_eq`
  with the rank predicate (`Q k := k ≠ 0` for the face count, `Face.rank_eq_zero_iff`), then
  `interval_cases h` and `decide` on `P_h`.
* (b) `natCard_rank_two_of_stackedPrism`, `natCard_rank_three_of_stackedPrism`,
  `faceCount_of_stackedPrism`: a realization `X` of `F_h` has `n_2 = 20 - C(h+1, 2)`,
  `n_3 = 20 - C(h, 2)`, `s = 59 - h(h+1)`; stacking adds `C(4, k-1) - [k = 4]` faces of rank `k`
  (`IsStacking.natCard_rank_eq`, `IsStacking.faceCount_eq`, `d = dim Y = 4`), and
  `CombEquiv.natCard_rank_eq`, `CombEquiv.faceCount_eq` transport the counts of `M_h` to `Y`.
* (c) `PolytopeSet.natCard_rank_two_polar_of_stackedPrism`,
  `PolytopeSet.faceCount_polar_of_stackedPrism`: the polar of a realization with core point `0`
  has `n_2 = 20 - C(h, 2)` and `s = 59 - h(h+1)`, by `natCard_rank_polar` with `j = 3`, `k = 2`,
  `j + k = dim W + 1` (`dim W = 4`, `IsStacking.finrank_vectorSpan_of_stackedPrism`) and
  `faceCount_polar_eq`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-! ### (a) Face numbers of `M_h` -/

/-- `n_2(M_h) = 16 - C(h+1, 2)` for `h ≤ 2`. -/
theorem natCard_rank_two_pyrModel_prism {h : ℕ} (hh : h ≤ 2) :
    (Nat.card {K : Face (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) // K.rank = 2} : ℤ) =
      16 - ((h + 1).choose 2 : ℕ) := by
  rw [natCard_face_pyrModel_prism_eq (3 - h) h (fun k ↦ k = 2)]
  interval_cases h <;> decide

/-- `n_3(M_h) = 14 - C(h, 2)` for `h ≤ 2`. -/
theorem natCard_rank_three_pyrModel_prism {h : ℕ} (hh : h ≤ 2) :
    (Nat.card {K : Face (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) // K.rank = 3} : ℤ) =
      14 - (h.choose 2 : ℕ) := by
  rw [natCard_face_pyrModel_prism_eq (3 - h) h (fun k ↦ k = 3)]
  interval_cases h <;> decide

/-- `s(M_h) = 45 - h (h + 1)` for `h ≤ 2`. -/
theorem faceCount_pyrModel_prism {h : ℕ} (hh : h ≤ 2) :
    (faceCount (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) : ℤ) = 45 - h * (h + 1) := by
  have e : faceCount (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) =
      Nat.card {K : Face (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1)) // K.rank ≠ 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ by
      rw [Ne, Face.rank_eq_zero_iff, ← Ne, ← ne_empty_iff_nonempty])
  rw [e, natCard_face_pyrModel_prism_eq (3 - h) h (fun k ↦ k ≠ 0)]
  interval_cases h <;> decide

/-! ### (b) Face numbers of a realization of `F_h` -/

section Realization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} {h : ℕ}

/-- `n_2(X) = 20 - C(h+1, 2)` for a realization `X` of `F_h`. -/
theorem natCard_rank_two_of_stackedPrism (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    (Nat.card {K : Face X // K.rank = 2} : ℤ) = 20 - ((h + 1).choose 2 : ℕ) := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  have h4 := hs.finrank_vectorSpan_of_stackedPrism hh hM
  have hd : finrank ℝ (vectorSpan ℝ Y) = 4 := by rw [← hs.finrank_vectorSpan_eq]; exact h4
  rw [hs.natCard_rank_eq 2, hd, CombEquiv.natCard_rank_eq hs.polytopeSet
    (polytopeSet_pyrModel ((polytopeSet_simplexModel _).prod (polytopeSet_simplexModel 1)) h) hM 2,
    natCard_rank_two_pyrModel_prism hh]
  interval_cases h <;> simp [Nat.choose]

/-- `n_3(X) = 20 - C(h, 2)` for a realization `X` of `F_h`. -/
theorem natCard_rank_three_of_stackedPrism (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    (Nat.card {K : Face X // K.rank = 3} : ℤ) = 20 - (h.choose 2 : ℕ) := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  have h4 := hs.finrank_vectorSpan_of_stackedPrism hh hM
  have hd : finrank ℝ (vectorSpan ℝ Y) = 4 := by rw [← hs.finrank_vectorSpan_eq]; exact h4
  rw [hs.natCard_rank_eq 3, hd, CombEquiv.natCard_rank_eq hs.polytopeSet
    (polytopeSet_pyrModel ((polytopeSet_simplexModel _).prod (polytopeSet_simplexModel 1)) h) hM 3,
    natCard_rank_three_pyrModel_prism hh]
  interval_cases h <;> simp [Nat.choose]

/-- `s(X) = 59 - h (h + 1)` for a realization `X` of `F_h`. -/
theorem faceCount_of_stackedPrism (hh : h ≤ 2)
    (hT : ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    (faceCount X : ℤ) = 59 - h * (h + 1) := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  have h4 := hs.finrank_vectorSpan_of_stackedPrism hh hM
  have hd : finrank ℝ (vectorSpan ℝ Y) = 4 := by rw [← hs.finrank_vectorSpan_eq]; exact h4
  rw [hs.faceCount_eq, hd, hM.faceCount_eq]
  push_cast [faceCount_pyrModel_prism hh]
  ring

end Realization

/-! ### (c) Face numbers of the polar of a realization -/

namespace PolytopeSet

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {F : Set W}

omit [FiniteDimensional ℝ W] in
/-- A realization of `F_h` with core point `0` spans a space of dimension `4`. -/
private theorem finrank_eq_four_of_stackedPrism (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F)
    {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    finrank ℝ W = 4 := by
  obtain ⟨Y, G, w, hs, hM⟩ := hT
  rw [← finrank_top ℝ W, ← vectorSpan_eq_top_of_core h0]
  exact hs.finrank_vectorSpan_of_stackedPrism hh hM

/-- The polar of a realization `F ⊆ W` of `F_h` with core point
`0` has `n_2 = 20 - C(h, 2)`. -/
theorem natCard_rank_two_polar_of_stackedPrism (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    (Nat.card {K : Face (polar F) // K.rank = 2} : ℤ) = 20 - (h.choose 2 : ℕ) := by
  rw [natCard_rank_polar hF h0 (j := 3) (k := 2) (by rw [finrank_eq_four_of_stackedPrism h0 hh hT]),
    natCard_rank_three_of_stackedPrism hh hT]

/-- The polar of a realization `F ⊆ W` of `F_h` with core point
`0` has `s = 59 - h (h + 1)`. -/
theorem faceCount_polar_of_stackedPrism (hF : PolytopeSet F)
    (h0 : ∀ x : W, ∃ t : ℝ, 0 < t ∧ t • x ∈ F) {h : ℕ} (hh : h ≤ 2)
    (hT : ∃ (Y G : Set W) (w : W), IsStacking F Y G w ∧
      CombEquiv Y (pyrModel h (simplexModel (3 - h) ×ˢ simplexModel 1))) :
    (faceCount (polar F) : ℤ) = 59 - h * (h + 1) := by
  rw [faceCount_polar_eq hF h0, faceCount_of_stackedPrism hh hT]

end PolytopeSet

end KalaiD5
