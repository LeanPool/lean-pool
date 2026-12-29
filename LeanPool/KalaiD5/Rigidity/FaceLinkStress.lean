/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.ConeCore
public import LeanPool.KalaiD5.Rigidity.ConeInstallation
public import LeanPool.KalaiD5.Rigidity.FacetStress
public import LeanPool.KalaiD5.Rigidity.LowDimStress
public import LeanPool.KalaiD5.Rigidity.NegativeSector

/-!
# Face stresses and face-figure surplus

Let `P` be a polytope centred at `0`, full-dimensional in `E` with `d = dim E ≥ 4`, with an
antipodal apex choice, and `A` a nonempty proper face of dimension `r` (rank `r + 1`), with
`p = f₀(A)` vertices and `q_A` faces of dimension `r + 1` containing it.
`PolytopeSet.finrank_stressSpace_add_mul_le_finrank_negStressSpace` proves, in `ℤ`,
`dim S(B_A) + (p - r - 1)(q_A - d + r) ≤ dim S^-(B_P)`.

* Cases `r ∈ {0, 1}`: `p = r + 1` (`Face.rank_eq_one_iff`, `Face.rank_eq_two_iff`).
  Case `r = d - 1`: `P` is the only face of rank `rk A + 1` containing `A`
  (`Face.coe_eq_iff_rank_eq`), so `q_A = 1`. In these cases the product vanishes and
  `PolytopeSet.finrank_stressSpace_le_finrank_negStressSpace` gives the bound.
* Main case `2 ≤ r ≤ d - 2`: the covers are enumerated by `Fin q_A` and `w_i ∈ V(R_i) \ V(A)` is
  chosen by `Face.extremePoints_ssubset_of_lt`; the `w_i` are distinct
  (`Face.eq_of_mem_extremePoints_diff`). Base rigidity `Row(B_A) = Eq(V(A))` is
  `PolytopeSet.rowspace_twoSkeleton_of_finrank_eq_two` for `r = 2` and `whiteley_rigidity` for `r ≥
  3`. `finrank_stressSpace_cone_ge` with `Y = V(A)` bounds `dim S(H)` from below for the core
  `H = B_A ∪ ⋃ C_i`; `PolytopeSet.exists_cone_installation` gives an antipodal `G' ⊇ H` with
  `dim S^-(G') = dim S^-(B_P)`, and `IsAntipodal.exists_signedExt` with
  `CentralAt.disjoint_coreBars_neg` injects `S(H)` into `S^-(G')`.

The companion clauses are existing declarations:
`Face.stressSpace_twoSkeleton_restrict_of_rank_le_four` (`dim S(B_A) = 0` for `r ≤ 3`) and
`PolytopeSet.toricG2_eq_two_mul_finrank_negStressSpace` (the formula for `a_d(P)`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A face of rank at most `2` (empty, a vertex or an edge) has exactly `rank` vertices. -/
private theorem ncard_extremePoints_of_rank_le_two {P : Set E} (hP : PolytopeSet P) (A : Face P)
    (h : A.rank ≤ 2) : ((Set.extremePoints ℝ (A : Set E)).ncard : ℤ) = A.rank := by
  rcases (show A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 2 by omega) with h0 | h1 | h2
  · rw [h0, (Face.rank_eq_zero_iff A).1 h0, extremePoints_empty, ncard_empty]
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hP A).1 h1
    rw [h1, hv, extremePoints_singleton, ncard_singleton]
  · obtain ⟨v, -, w, -, hvw, hA⟩ := (Face.rank_eq_two_iff hP A).1 h2
    rw [h2, hA, extremePoints_segment, ncard_pair hvw]

/-- If a nonempty proper face `A` of a polytope has rank `dim P`, then `P` is the only face of
rank `rk A + 1` containing it. -/
private theorem natCard_covers_eq_one {P : Set E} (hP : PolytopeSet P) (hne : P.Nonempty)
    (A : Face P) (hA : A.rank = Module.finrank ℝ (vectorSpan ℝ P)) :
    Nat.card {R : Face P // A ≤ R ∧ R.rank = A.rank + 1} = 1 := by
  let T : Face P := ⟨P, IsFaceOf.self hP.convex⟩
  have hT : T.rank = A.rank + 1 := by
    rw [hA]
    exact (Face.coe_eq_iff_rank_eq hP hne T).1 rfl
  refine Nat.card_eq_one_iff_exists.2
    ⟨⟨T, show (A : Set E) ⊆ P from A.isFaceOf.isExtreme.subset, hT⟩, fun R ↦ ?_⟩
  refine Subtype.ext (SetLike.coe_injective ?_)
  change (R.val : Set E) = P
  rw [Face.coe_eq_iff_rank_eq hP hne, R.property.2, hA]

/-- The main case `2 ≤ dim A ≤ d - 2` of the face-link stress theorem. -/
private theorem finrank_stressSpace_add_mul_le_of_three_le_rank [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hspan : vectorSpan ℝ P = ⊤) (hc : CentralAt 0 P)
    {a : ApexChoice P} (ha : a.IsAntipodal) (A : Face P) (hA : 3 ≤ A.rank)
    (hAd : A.rank + 1 ≤ Module.finrank ℝ E) :
    (Module.finrank ℝ (stressSpace (twoSkeleton (A : Set E) (a.restrict A))) : ℤ) +
        (((Set.extremePoints ℝ (A : Set E)).ncard : ℤ) - A.rank) *
          ((Nat.card {R : Face P // A ≤ R ∧ R.rank = A.rank + 1} : ℤ) -
            Module.finrank ℝ E + A.rank - 1) ≤
      Module.finrank ℝ (negStressSpace (twoSkeleton P a)) := by
  classical
  have hdP : finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by rw [hspan, finrank_top]
  have hAne : (A : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    rw [(Face.rank_eq_zero_iff A).2 h] at hA
    omega
  have hPne : P.Nonempty := hAne.mono A.isFaceOf.isExtreme.subset
  have hApoly : PolytopeSet (A : Set E) := A.isFaceOf.polytopeSet hP
  have hrA := Face.rank_eq_finrank_vectorSpan_add_one A hAne
  have hYspan := hApoly.vectorSpan_extremePoints
  -- base rigidity: `Row(B_A) = Eq(V(A))`
  have hbase : rowspace (twoSkeleton (A : Set E) (a.restrict A)) =
      eqLoads (Set.extremePoints ℝ (A : Set E)) := by
    rcases (show finrank ℝ (vectorSpan ℝ (A : Set E)) = 2 ∨
        3 ≤ finrank ℝ (vectorSpan ℝ (A : Set E)) by omega) with h | h
    · exact hApoly.rowspace_twoSkeleton_of_finrank_eq_two h _
    · exact whiteley_rigidity hApoly h rfl _
  -- the covers, enumerated by `Fin q`, and the points `w_i`
  have := hP.finite_face
  let ι := {R : Face P // A ≤ R ∧ R.rank = A.rank + 1}
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let R : Fin (Nat.card ι) → Face P := fun i ↦ (e i).val
  have hR : Function.Injective R := Subtype.val_injective.comp e.injective
  have hAR : ∀ i, A ≤ R i := fun i ↦ (e i).property.1
  have hRr : ∀ i, (R i).rank = A.rank + 1 := fun i ↦ (e i).property.2
  have hex : ∀ i, ∃ x, x ∈ Set.extremePoints ℝ (R i : Set E) \ Set.extremePoints ℝ (A : Set E) :=
    fun i ↦ by
      have hlt : A < R i := lt_of_le_of_ne (hAR i) fun h ↦ by
        have := hRr i
        rw [← h] at this
        omega
      exact Set.exists_of_ssubset (Face.extremePoints_ssubset_of_lt hP hlt)
  choose w hw using hex
  have hwinj : Function.Injective w := fun i j h ↦ hR <|
    Face.eq_of_mem_extremePoints_diff hP (hAR i) (hAR j) (hRr i) (hRr j) (hw i).1 (hw i).2
      (h ▸ (hw j).1.1)
  -- core stresses
  have hcone := finrank_stressSpace_cone_ge hApoly.extremePoints_finite
    (hApoly.extremePoints_nonempty hAne)
    (fun e he z hz ↦ mem_extremePoints_of_mem_twoSkeleton he hz) hbase w hwinj fun i ↦ (hw i).2
  have hH : twoSkeleton (A : Set E) (a.restrict A) ∪
        {e | ∃ v ∈ Set.extremePoints ℝ (A : Set E), ∃ i, e = s(v, w i)} =
      twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i) := by
    congr 1
    ext e
    simp only [mem_ofPred_eq, mem_iUnion, coneBars]
    exact ⟨fun ⟨v, hv, i, h⟩ ↦ ⟨i, v, hv, h⟩, fun ⟨i, v, hv, h⟩ ↦ ⟨v, hv, i, h⟩⟩
  rw [hH, hYspan] at hcone
  -- the injection `S(H) → S^-(G')`
  have hproper : ∀ F : Face P, F.rank ≤ finrank ℝ E → (F : Set E) ≠ P := fun F hF h ↦ by
    have := (Face.coe_eq_iff_rank_eq hP hPne F).1 h
    omega
  obtain ⟨G', hG'fin, hG'anti, -, -, hHG', hneg⟩ :=
    hP.exists_cone_installation hc ha A hA (hdP ▸ hAd) R hR hAR hRr w hw
  have hdisj := hc.disjoint_coreBars_neg a R w (hproper A (by omega)) hAR
    (fun i ↦ hproper _ (by rw [hRr]; exact hAd)) fun i ↦ (hw i).1.1
  obtain ⟨f, hf, -⟩ := hG'anti.exists_signedExt hHG'
    fun e he he' ↦ disjoint_left.1 hdisj he' (mem_image_of_mem _ he)
  have := hG'fin.to_subtype
  have hinj := LinearMap.finrank_le_finrank_of_injective hf
  rw [hneg] at hinj
  -- integer bookkeeping
  have hinj' : (finrank ℝ (stressSpace (twoSkeleton (A : Set E) (a.restrict A) ∪
      ⋃ i, coneBars (A : Set E) (w i))) : ℤ) ≤
      finrank ℝ (negStressSpace (twoSkeleton P a)) := by exact_mod_cast hinj
  have hkey : ((Set.extremePoints ℝ (A : Set E)).ncard - (A.rank : ℤ)) *
        ((Nat.card ι : ℤ) - finrank ℝ E + A.rank - 1) =
      ((Set.extremePoints ℝ (A : Set E)).ncard - (finrank ℝ (vectorSpan ℝ (A : Set E)) : ℤ) - 1) *
        ((Nat.card ι : ℤ) - ((finrank ℝ E : ℤ) - finrank ℝ (vectorSpan ℝ (A : Set E)))) := by
    rw [hrA]
    push_cast
    ring
  linarith

namespace PolytopeSet

/-- **Face stresses and face-figure surplus.** Let `P` be a
full-dimensional polytope centred at `0` in `E` with `d = dim E ≥ 4`, with an antipodal apex
choice, and `A` a nonempty proper face of `P` of dimension `r` (rank `r + 1`). With `p = f₀(A)`
and `q_A` the number of faces of `P` of dimension `r + 1` containing `A`, in `ℤ`:
`dim S(B_A) + (p - r - 1)(q_A - d + r) ≤ a_d(P) = dim S^-(B_P)`.
The formula for `a_d(P)` is `toricG2_eq_two_mul_finrank_negStressSpace`, and `dim S(B_A) = 0` for
`r ≤ 3` is `Face.stressSpace_twoSkeleton_restrict_of_rank_le_four`. -/
theorem finrank_stressSpace_add_mul_le_finrank_negStressSpace [FiniteDimensional ℝ E]
    {P : Set E} (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P)
    (hd : 4 ≤ Module.finrank ℝ E) {a : ApexChoice P} (ha : a.IsAntipodal) (A : Face P)
    (hne : (A : Set E).Nonempty) (hAP : (A : Set E) ≠ P) :
    (Module.finrank ℝ (stressSpace (twoSkeleton (A : Set E) (a.restrict A))) : ℤ) +
        (((Set.extremePoints ℝ (A : Set E)).ncard : ℤ) - A.rank) *
          ((Nat.card {R : Face P // A ≤ R ∧ R.rank = A.rank + 1} : ℤ) -
            Module.finrank ℝ E + A.rank - 1) ≤
      Module.finrank ℝ (negStressSpace (twoSkeleton P a)) := by
  have hspan : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top]
  have hdP : finrank ℝ (vectorSpan ℝ P) = finrank ℝ E := by rw [hspan, finrank_top]
  have hPne : P.Nonempty := hfull.nonempty
  have hAle : A.rank ≤ finrank ℝ E := by
    have h1 := Face.rank_le hP A
    have h2 := mt (Face.coe_eq_iff_rank_eq hP hPne A).2 hAP
    omega
  have hrA := Face.rank_eq_finrank_vectorSpan_add_one A hne
  have hbase : (finrank ℝ (stressSpace (twoSkeleton (A : Set E) (a.restrict A))) : ℤ) ≤
      finrank ℝ (negStressSpace (twoSkeleton P a)) := by
    exact_mod_cast finrank_stressSpace_le_finrank_negStressSpace hP hc (by omega) ha A hAP
  by_cases hlow : A.rank ≤ 2
  · rw [ncard_extremePoints_of_rank_le_two hP A hlow, sub_self, zero_mul, add_zero]
    exact hbase
  by_cases htop : A.rank = finrank ℝ E
  · rw [natCard_covers_eq_one hP hPne A (htop.trans hdP.symm), htop]
    simpa using hbase
  exact finrank_stressSpace_add_mul_le_of_three_le_rank hP hspan hc ha A (by omega) (by omega)

end PolytopeSet

end KalaiD5
