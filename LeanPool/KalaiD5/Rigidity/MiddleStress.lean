/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarDualFaces
public import LeanPool.KalaiD5.Rigidity.FaceLinkStress

/-!
# A middle face uses both stress sectors

Let `P` be a polytope centred at `0`, full-dimensional in a space `E` of dimension `5`. For a
`2`-face `T` (rank `3`) write `p_T` for the number of vertices of `T` and `q_T` for the number of
`3`-faces (rank `4`) of `P` containing `T`.
* `PolytopeSet.finrank_le_natCard_rank_four_ge_add_two`: `dim P ≤ q_T + 2`, for every polytope. The
  interval `[T, P]` is the face poset of a polytope `Y` of dimension `dim P - 3`
  (`PolytopeSet.exists_orderIso_Icc`) whose vertices are the rank-`4` faces above `T`.
* `PolytopeSet.two_mul_mul_le_toricTau`: `2 (p_T - 3)(q_T - 3) ≤ τ(P)`. This is
  `PolytopeSet.finrank_stressSpace_add_mul_le_finrank_negStressSpace` with `A = T`, where the
  stress-space term is nonnegative, and `τ(P) = 2 dim S^-(B_P)`.
* `PolytopeSet.two_mul_mul_le_toricTau_polar`: the same for `τ(P°)`, by applying the previous
  theorem to the polar face `T^◇` of the polar polytope, which has `q_T` vertices and lies in `p_T`
  faces of rank `4`.
* `PolytopeSet.finsum_mul_eq_zero_of_toricTau_eq_zero`: if `τ(P) = 0` or `τ(P°) = 0`, then
  `∑_C (p_C - 3)(q_C - 3) = 0` over the `2`-faces `C`, since every summand is nonnegative and
  at most `τ / 2`.

The Lean forms state `(p - 3)(q - 3) ≤ a` as `2 (p - 3)(q - 3) ≤ τ(P)`, so no apex choice and no
division appears. All inequalities are in `ℤ`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **The lower bound on `q_T`.** A polytope `P` has at most `q_T + 2`
dimensions, where `q_T` is the number of faces of rank `4` containing a face `T` of rank `3`.
The interval `[T, P]` is the face poset of a polytope `Y` of dimension `dim P - 3`
(`PolytopeSet.exists_orderIso_Icc`), whose vertices are those faces, and
`finrank_vectorSpan_add_one_le_ncard` bounds the vertices of `Y`. For `dim P = 2` the face `T`
is `P` and the bound is trivial. -/
theorem finrank_le_natCard_rank_four_ge_add_two {P : Set E} (hP : PolytopeSet P) (T : Face P)
    (hT : T.rank = 3) :
    Module.finrank ℝ (vectorSpan ℝ P) ≤ Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} + 2 := by
  let top : Face P := ⟨P, IsFaceOf.self hP.convex⟩
  have hTtop : T ≤ top := T.isFaceOf.isExtreme.subset
  have hTne : (T : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hPne : P.Nonempty := hTne.mono T.isFaceOf.isExtreme.subset
  have htop : top.rank = Module.finrank ℝ (vectorSpan ℝ P) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one top hPne
  by_cases hd : Module.finrank ℝ (vectorSpan ℝ P) ≤ 2
  · omega
  obtain ⟨Y, hY, Ψ, hΨ⟩ := hP.exists_orderIso_Icc hTtop
  have hrk := hΨ ⟨top, hTtop, le_rfl⟩
  set Ytop : Face Y := Ψ ⟨top, hTtop, le_rfl⟩
  have hYtop : Ytop.rank = Module.finrank ℝ (vectorSpan ℝ P) - 2 := by
    change Ytop.rank + T.rank = top.rank at hrk
    omega
  have hYne : (Ytop : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hYtopY : (Ytop : Set E) = Y := by
    refine subset_antisymm Ytop.isFaceOf.isExtreme.subset ?_
    let topY : Face Y := ⟨Y, IsFaceOf.self hY.convex⟩
    have : Ψ.symm topY ≤ ⟨top, hTtop, le_rfl⟩ := (Ψ.symm topY).property.2
    have h2 : topY ≤ Ytop := by
      simpa using Ψ.monotone this
    exact h2
  have hvs := Face.rank_eq_finrank_vectorSpan_add_one Ytop hYne
  rw [hYtopY] at hvs
  have hcard := hY.finrank_vectorSpan_add_one_le_ncard (hYtopY ▸ hYne)
  have hq : Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} = (Set.extremePoints ℝ Y).ncard := by
    rw [← hY.natCard_rank_eq_one]
    let e₁ : {R : Face P // T ≤ R ∧ R.rank = 4} ≃ {H : Set.Icc T top // H.val.rank = 4} :=
      { toFun := fun R ↦ ⟨⟨R.val, R.property.1, R.val.isFaceOf.isExtreme.subset⟩, R.property.2⟩
        invFun := fun H ↦ ⟨H.val.val, H.val.property.1, H.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Nat.card_congr (e₁.trans (Equiv.subtypeEquiv Ψ.toEquiv fun H ↦ ?_))
    have := hΨ H
    change (Ψ H).rank + T.rank = H.val.rank at this
    change H.val.rank = 4 ↔ (Ψ H).rank = 1
    omega
  omega

variable [FiniteDimensional ℝ E]

/-- **The primal bound.** For a full-dimensional polytope `P` centred at `0`
in a space of dimension `5` and a `2`-face `T` with `p_T` vertices and `q_T` faces of rank `4`
above it, `2 (p_T - 3)(q_T - 3) ≤ τ(P)`. This is `(p - 3)(q - 3) ≤ a` for `a = τ(P) / 2`, stated
without an apex choice or a division. -/
theorem two_mul_mul_le_toricTau {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : Module.finrank ℝ E = 5) (T : Face P) (hT : T.rank = 3) :
    2 * ((((Set.extremePoints ℝ (T : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} : ℤ) - 3)) ≤ toricTau P := by
  have hspan : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top]
  have hdP : finrank ℝ (vectorSpan ℝ P) = 5 := by rw [hspan, finrank_top, h5]
  obtain ⟨a, ha⟩ := ApexChoice.exists_isAntipodal hP hc (by omega)
  have hne : (T : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    omega
  have hTP : (T : Set E) ≠ P := by
    intro h
    have := Face.rank_eq_finrank_vectorSpan_add_one T hne
    rw [h, hdP] at this
    omega
  have h := hP.finrank_stressSpace_add_mul_le_finrank_negStressSpace hfull hc (by omega) ha T
    hne hTP
  rw [hT, h5] at h
  have hq : Nat.card {R : Face P // T ≤ R ∧ R.rank = 3 + 1} =
      Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} := rfl
  rw [hq] at h
  rw [hP.toricTau_eq_two_mul_finrank_negStressSpace hc hdP ha]
  push_cast at h
  have := Int.natCast_nonneg (finrank ℝ (stressSpace (twoSkeleton (T : Set E) (a.restrict T))))
  nlinarith

/-- **The polar bound.** The same bound `2 (p_T - 3)(q_T - 3) ≤ τ(P°)`, from
the primal bound for the polar polytope `Q = P°` and the face `T^◇` of `Q`, which has `q_T`
vertices and lies in `p_T` faces of rank `4` of `Q`. -/
theorem two_mul_mul_le_toricTau_polar {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : Module.finrank ℝ E = 5) (T : Face P) (hT : T.rank = 3) :
    2 * ((((Set.extremePoints ℝ (T : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} : ℤ) - 3)) ≤ toricTau (polar P) := by
  have h0 := CentralAt.core_zero hP hfull hc
  have hQ := hP.polytopeSet_polar h0
  set Td : Face (polar P) := OrderDual.ofDual (polarFaceEquiv hP h0 T)
  have hrank : T.rank + Td.rank = Module.finrank ℝ E + 1 := rank_add_rank_polarFaceEquiv hP h0 T
  have hTd : Td.rank = 3 := by omega
  have h5' : Module.finrank ℝ (Module.Dual ℝ E) = 5 := by
    rw [Subspace.dual_finrank_eq, h5]
  have e : (Td : Set (Module.Dual ℝ E)) = polarFace P T := coe_polarFaceEquiv hP h0 T
  have hp : (Set.extremePoints ℝ (Td : Set (Module.Dual ℝ E))).ncard =
      Nat.card {R : Face P // T ≤ R ∧ R.rank = 4} := by
    rw [e, ncard_extremePoints_polarFace hP h0 T, h5]
    exact natCard_rank_four_ge_eq_natCard_rank_five_ge hP h0 h5 T hT |>.symm
  have hq : Nat.card {R : Face (polar P) // Td ≤ R ∧ R.rank = 4} =
      (Set.extremePoints ℝ (T : Set E)).ncard := by
    rw [← natCard_rank_four_supset_polarFace hP h0 h5 T hT]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun R ↦ by rw [← e]; exact Iff.rfl)
  have := two_mul_mul_le_toricTau hQ (hP.fullDim_polar) (centralAt_polar hc) h5' Td hTd
  rw [hp, hq] at this
  linarith

/-- **The vanishing of the mixed polygon defect.** If `τ(P) = 0` or
`τ(P°) = 0`, then `∑_C (p_C - 3)(q_C - 3) = 0` over the `2`-faces `C` of `P`. Each summand is
nonnegative (`p_C ≥ 3` by `finrank_vectorSpan_add_one_le_ncard`, `q_C ≥ 3` by
`finrank_le_natCard_rank_four_ge_add_two`) and at most `τ / 2`. -/
theorem finsum_mul_eq_zero_of_toricTau_eq_zero {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P)
    (hc : CentralAt 0 P) (h5 : Module.finrank ℝ E = 5)
    (h : toricTau P = 0 ∨ toricTau (polar P) = 0) :
    ∑ᶠ C : {C : Face P // C.rank = 3},
      (((Set.extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) *
        ((Nat.card {R : Face P // C.val ≤ R ∧ R.rank = 4} : ℤ) - 3) = 0 := by
  have hspan : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top]
  have hdP : finrank ℝ (vectorSpan ℝ P) = 5 := by rw [hspan, finrank_top, h5]
  refine finsum_eq_zero_of_forall_eq_zero fun C ↦ ?_
  have hne : (C.val : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff]
    have := C.property
    omega
  have hp : 3 ≤ (Set.extremePoints ℝ (C.val : Set E)).ncard := by
    have h1 : finrank ℝ (vectorSpan ℝ (C.val : Set E)) + 1 ≤
        (Set.extremePoints ℝ (C.val : Set E)).ncard :=
      (C.val.isFaceOf.polytopeSet hP).finrank_vectorSpan_add_one_le_ncard hne
    have h2 := Face.rank_eq_finrank_vectorSpan_add_one C.val hne
    have := C.property
    omega
  have hq : 3 ≤ Nat.card {R : Face P // C.val ≤ R ∧ R.rank = 4} := by
    have := finrank_le_natCard_rank_four_ge_add_two hP C.val C.property
    omega
  have hnn : 0 ≤ (((Set.extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {R : Face P // C.val ≤ R ∧ R.rank = 4} : ℤ) - 3) :=
    mul_nonneg (by omega) (by omega)
  have hle : 2 * ((((Set.extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) *
      ((Nat.card {R : Face P // C.val ≤ R ∧ R.rank = 4} : ℤ) - 3)) ≤ 0 := by
    rcases h with h | h
    · exact (two_mul_mul_le_toricTau hP hfull hc h5 C.val C.property).trans h.le
    · exact (two_mul_mul_le_toricTau_polar hP hfull hc h5 C.val C.property).trans h.le
  omega

end PolytopeSet

end KalaiD5
