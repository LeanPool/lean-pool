/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.CentralFaces
public import LeanPool.KalaiD5.Geometry.FaceCovers
public import LeanPool.KalaiD5.Rigidity.Skeleton

/-!
# Cover data of a face and its separation properties

Let `A ≤ R_i` be faces of a polytope `P`, with `R_i` of rank `rk A + 1`, and `w_i` a vertex of
`R_i` outside `A`. The cover data of `A` are
* the cross pairs `Ξ_i = crossPairs A R_i`, the pairs `{v, x}` with `v ∈ V(A)` and
  `x ∈ V(R_i) \ V(A)`;
* the cone bars `C_i = coneBars A w_i`, the pairs `{v, w_i}` with `v ∈ V(A)`;
* the protected bars `Π_i`, written inline as `twoSkeleton R_i (a.restrict R_i) \ crossPairs A R_i`;
* the core `H`, written inline as `twoSkeleton A (a.restrict A) ∪ ⋃ i, coneBars A (w i)`.
The negative of a bar set `S` is `Sym2.map Neg.neg '' S`.

Separation:
* (a) `Face.notMem_affineSpan_of_mem_extremePoints`: `w_i ∉ aff A`, since `P ∩ aff A = A`
  (`IsFaceOf.mem_of_mem_affineSpan`) and a vertex of `P` in `A` is a vertex of `A`;
  `Face.eq_of_mem_extremePoints_diff`: `w_i` lies in no other cover, since distinct covers meet
  in `A` (`Face.coe_inter_eq_of_rank_eq_add_one`). Hence the `w_i` are distinct.
* (b) `disjoint_crossPairs_completeBars`, `disjoint_crossPairs`: a cross pair of `R_i` has an
  endpoint in `V(R_i) \ V(A)`, which is not a vertex of `R_j` for `j ≠ i`
  (`Face.extremePoints_inter_eq_of_rank_eq_add_one`).
  `CentralAt.disjoint_crossPairs_completeBars_neg`, `CentralAt.disjoint_crossPairs_neg`: an
  endpoint `v ∈ V(A)` with `-v ∈ R_j` would put `v, -v` in the proper face `R_j`
  (`CentralAt.eq_of_mem_of_neg_mem`).
* (c) `disjoint_protected_crossPairs`: a bar of `B_{R_i}` (both endpoints vertices of `R_i`,
  `mem_extremePoints_of_mem_twoSkeleton`) of the form `{v, x}`, `v ∈ V(A)`, `x ∉ V(A)`, is a cross
  pair of `R_i`, so is not protected. `CentralAt.disjoint_twoSkeleton_neg_crossPairs`: no bar of
  `B_{R_i}` lies in `-Ξ_j`, since it would have an endpoint `-v`, `v ∈ V(A)`, in the proper face
  `R_i ∋ v`. This is stated for all of `B_{R_i} ⊇ Π_i`.
* (d) `CentralAt.disjoint_coreBars_neg`: `H ∩ (-H) = ∅`, since every bar of `H` has an endpoint
  in `V(A)` and the other in `V(A) ∪ {w_1, …, w_q}`.

Hypotheses that the proofs do not use are dropped: the polytope hypothesis in
(a1), (c) and (d), and `A ≤ R` in (a1) and in `disjoint_protected_crossPairs`.
-/

@[expose] public section

open Set

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-- The cross pairs `Ξ_i` of a face `A` in a cover `R`: the pairs `{v, x}` with
`v` a vertex of `A` and `x` a vertex of `R` that is not a vertex of `A`. -/
def crossPairs (A R : Set E) : Set (Sym2 E) :=
  {e | ∃ v ∈ Set.extremePoints ℝ A, ∃ x ∈ Set.extremePoints ℝ R \ Set.extremePoints ℝ A,
    e = s(v, x)}

/-- The cone bars `C_i` of a face `A` towards a point `w`: the pairs `{v, w}`
with `v` a vertex of `A`. -/
def coneBars (A : Set E) (w : E) : Set (Sym2 E) :=
  {e | ∃ v ∈ Set.extremePoints ℝ A, e = s(v, w)}

/-- A vertex of `P` lying in a face `A` of `P` is a vertex of `A`. -/
private theorem mem_extremePoints_face_of_mem {A G : Face P} {x : E}
    (hx : x ∈ Set.extremePoints ℝ (G : Set E)) (hxA : x ∈ (A : Set E)) :
    x ∈ Set.extremePoints ℝ (A : Set E) := by
  have hA : Set.extremePoints ℝ (A : Set E) = (A : Set E) ∩ Set.extremePoints ℝ P :=
    A.isFaceOf.extremePoints_eq
  have hG : Set.extremePoints ℝ (G : Set E) = (G : Set E) ∩ Set.extremePoints ℝ P :=
    G.isFaceOf.extremePoints_eq
  rw [hA]
  exact ⟨hxA, (hG ▸ hx).2⟩

/-- A vertex of a face `A` is a vertex of every face `R ≥ A`. -/
private theorem mem_extremePoints_of_le {A R : Face P} (hAR : A ≤ R) {x : E}
    (hx : x ∈ Set.extremePoints ℝ (A : Set E)) : x ∈ Set.extremePoints ℝ (R : Set E) := by
  have hA : Set.extremePoints ℝ (A : Set E) = (A : Set E) ∩ Set.extremePoints ℝ P :=
    A.isFaceOf.extremePoints_eq
  have hR : Set.extremePoints ℝ (R : Set E) = (R : Set E) ∩ Set.extremePoints ℝ P :=
    R.isFaceOf.extremePoints_eq
  rw [hR]
  exact ⟨hAR hx.1, (hA ▸ hx).2⟩

namespace Face

/-- A vertex of a face `R` that is not a vertex of a face `A` is not in the affine span of `A`.
Neither a polytope hypothesis nor `A ≤ R` is needed: `P ∩ aff A = A` holds for every face
(`IsFaceOf.mem_of_mem_affineSpan`). -/
theorem notMem_affineSpan_of_mem_extremePoints {A R : Face P} {w : E}
    (hw : w ∈ Set.extremePoints ℝ (R : Set E)) (hwA : w ∉ Set.extremePoints ℝ (A : Set E)) :
    w ∉ affineSpan ℝ (A : Set E) := fun h ↦
  hwA (mem_extremePoints_face_of_mem hw
    (A.isFaceOf.mem_of_mem_affineSpan (R.isFaceOf.isExtreme.subset hw.1) h))

/-- A vertex of a cover `R` of `A` outside `A` lies in no other cover `R'` of `A`: distinct covers
meet exactly in `A`. Hence the chosen exterior vertices `w_i` of distinct covers are distinct. -/
theorem eq_of_mem_extremePoints_diff (hP : PolytopeSet P) {A R R' : Face P} (hAR : A ≤ R)
    (hAR' : A ≤ R') (hr : R.rank = A.rank + 1) (hr' : R'.rank = A.rank + 1) {w : E}
    (hw : w ∈ Set.extremePoints ℝ (R : Set E)) (hwA : w ∉ Set.extremePoints ℝ (A : Set E))
    (hw' : w ∈ (R' : Set E)) : R = R' := by
  by_contra hne
  have hwA' : w ∈ (A : Set E) := by
    rw [← coe_inter_eq_of_rank_eq_add_one hP hAR hAR' hr hr' hne]
    exact ⟨hw.1, hw'⟩
  exact hwA (mem_extremePoints_face_of_mem hw hwA')

end Face

/-- A cross pair of a cover `R` of `A` is not a bar of another cover `R'` of `A`: its endpoint
outside `A` is not a vertex of `R'`. -/
theorem disjoint_crossPairs_completeBars (hP : PolytopeSet P) {A R R' : Face P} (hAR : A ≤ R)
    (hAR' : A ≤ R') (hr : R.rank = A.rank + 1) (hr' : R'.rank = A.rank + 1) (hne : R ≠ R') :
    Disjoint (crossPairs (A : Set E) R) (completeBars (Set.extremePoints ℝ (R' : Set E))) := by
  refine Set.disjoint_left.2 ?_
  rintro e ⟨v, -, x, ⟨hxR, hxA⟩, rfl⟩ ⟨y, hy, z, hz, -, he⟩
  have hx : x ∈ Set.extremePoints ℝ (R' : Set E) := by
    rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_right v x) with rfl | rfl
    exacts [hy, hz]
  refine hxA ?_
  rw [← Face.extremePoints_inter_eq_of_rank_eq_add_one hP hAR hAR' hr hr' hne]
  exact ⟨hxR, hx⟩

/-- Distinct covers of `A` have disjoint cross pairs. -/
theorem disjoint_crossPairs (hP : PolytopeSet P) {A R R' : Face P} (hAR : A ≤ R)
    (hAR' : A ≤ R') (hr : R.rank = A.rank + 1) (hr' : R'.rank = A.rank + 1) (hne : R ≠ R') :
    Disjoint (crossPairs (A : Set E) R) (crossPairs (A : Set E) R') := by
  refine (disjoint_crossPairs_completeBars hP hAR hAR' hr hr' hne).mono_right ?_
  rintro e ⟨v, hv, x, ⟨hxR, hxA⟩, rfl⟩
  exact ⟨v, mem_extremePoints_of_le hAR' hv, x, hxR, fun h ↦ hxA (h ▸ hv), rfl⟩

/-- No cross pair of `A` is a bar between vertices of `-R'`, for a proper face `R' ≥ A` of a
polytope centred at `0`; `R' = R` is allowed. -/
theorem CentralAt.disjoint_crossPairs_completeBars_neg (hc : CentralAt 0 P) {A R R' : Face P}
    (hAR' : A ≤ R') (hR'P : (R' : Set E) ≠ P) :
    Disjoint (crossPairs (A : Set E) R) (completeBars (-Set.extremePoints ℝ (R' : Set E))) := by
  refine Set.disjoint_left.2 ?_
  rintro e ⟨v, hv, x, -, rfl⟩ ⟨y, hy, z, hz, -, he⟩
  have hv' : v ∈ -Set.extremePoints ℝ (R' : Set E) := by
    rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left v x) with rfl | rfl
    exacts [hy, hz]
  exact hR'P (hc.eq_of_mem_of_neg_mem R'.isFaceOf (hAR' hv.1) hv'.1)

/-- The negative of a bar set lying in `binom(V(R'), 2)` lies in `binom(-V(R'), 2)`. -/
private theorem map_neg_crossPairs_subset {A R' : Face P} (hAR' : A ≤ R') :
    Sym2.map Neg.neg '' crossPairs (A : Set E) R' ⊆
      completeBars (-Set.extremePoints ℝ (R' : Set E)) := by
  rintro _ ⟨_, ⟨v, hv, x, ⟨hxR, hxA⟩, rfl⟩, rfl⟩
  refine ⟨-v, by simpa using mem_extremePoints_of_le hAR' hv, -x, by simpa using hxR,
    fun h ↦ hxA (neg_injective h ▸ hv), by simp⟩

/-- The cross pairs of `A` in `R` are disjoint from the negatives of the cross pairs of `A` in a
proper face `R' ≥ A` of a polytope centred at `0`; `R' = R` is
allowed. -/
theorem CentralAt.disjoint_crossPairs_neg (hc : CentralAt 0 P) {A R R' : Face P} (hAR' : A ≤ R')
    (hR'P : (R' : Set E) ≠ P) :
    Disjoint (crossPairs (A : Set E) R) (Sym2.map Neg.neg '' crossPairs (A : Set E) R') :=
  (hc.disjoint_crossPairs_completeBars_neg hAR' hR'P).mono_right (map_neg_crossPairs_subset hAR')

/-- The protected bars `Π_R = B_R \ Ξ_R` of a face `R` contain no cross pair of `A` in any face
`R'`: a bar of `B_R` has both endpoints vertices of `R`, so a cross
pair of `A` among them is a cross pair of `A` in `R`. Neither a polytope hypothesis nor `A ≤ R`
is needed. -/
theorem disjoint_protected_crossPairs (a : ApexChoice P) {A R R' : Face P} :
    Disjoint (twoSkeleton (R : Set E) (a.restrict R) \ crossPairs (A : Set E) R)
      (crossPairs (A : Set E) R') := by
  refine Set.disjoint_left.2 ?_
  rintro e ⟨he, hne⟩ ⟨v, hv, x, ⟨-, hxA⟩, rfl⟩
  exact hne ⟨v, hv, x, ⟨mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_right v x), hxA⟩, rfl⟩

/-- No bar of the triangulated two-skeleton `B_R` of a proper face `R ≥ A` of a polytope centred
at `0` is the negative of a cross pair of `A` (the cover-separation lemma (c), for all of
`B_R ⊇ Π_R`). The polytope hypothesis is not needed. -/
theorem CentralAt.disjoint_twoSkeleton_neg_crossPairs (hc : CentralAt 0 P) (a : ApexChoice P)
    {A R R' : Face P} (hAR : A ≤ R) (hRP : (R : Set E) ≠ P) :
    Disjoint (twoSkeleton (R : Set E) (a.restrict R))
      (Sym2.map Neg.neg '' crossPairs (A : Set E) R') := by
  refine Set.disjoint_left.2 ?_
  rintro e he ⟨_, ⟨v, hv, x, -, rfl⟩, rfl⟩
  have hv' : -v ∈ (R : Set E) :=
    (mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_left (-v) (-x))).1
  exact hRP (hc.eq_of_mem_of_neg_mem R.isFaceOf (hAR hv.1) hv')

/-- Every bar of the core `H = B_A ∪ ⋃ C_i` has an endpoint that is a vertex of `A`, and its
other endpoint is a vertex of `A` or one of the `w_i`. -/
private theorem exists_of_mem_core {a : ApexChoice P} {A : Face P} {ι : Type*} {w : ι → E}
    {e : Sym2 E}
    (he : e ∈ twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i)) :
    ∃ x ∈ Set.extremePoints ℝ (A : Set E), ∃ y, (y ∈ Set.extremePoints ℝ (A : Set E) ∨
      ∃ i, y = w i) ∧ e = s(x, y) := by
  rcases he with he | he
  · obtain ⟨x, y, rfl, -⟩ := id he
    exact ⟨x, mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_left x y), y,
      Or.inl (mem_extremePoints_of_mem_twoSkeleton he (Sym2.mem_mk_right x y)), rfl⟩
  · obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.1 he
    exact ⟨v, hv, w i, Or.inr ⟨i, rfl⟩, rfl⟩

/-- The core `H = B_A ∪ ⋃ C_i` of a proper face `A` of a polytope centred at `0`, with cone
points `w_i` in proper faces `R_i ≥ A`, is disjoint from its negative. The polytope hypothesis is
not needed. -/
theorem CentralAt.disjoint_coreBars_neg (hc : CentralAt 0 P) (a : ApexChoice P) {A : Face P}
    {ι : Type*} (R : ι → Face P) (w : ι → E) (hAP : (A : Set E) ≠ P) (hAR : ∀ i, A ≤ R i)
    (hRP : ∀ i, (R i : Set E) ≠ P) (hw : ∀ i, w i ∈ (R i : Set E)) :
    Disjoint (twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i))
      (Sym2.map Neg.neg ''
        (twoSkeleton (A : Set E) (a.restrict A) ∪ ⋃ i, coneBars (A : Set E) (w i))) := by
  refine Set.disjoint_left.2 ?_
  rintro e he ⟨e', he', rfl⟩
  obtain ⟨x', hx', y', hy', rfl⟩ := exists_of_mem_core he'
  obtain ⟨x, hx, y, -, hxy⟩ := exists_of_mem_core he
  have hA : ∀ u ∈ (A : Set E), -u ∉ (A : Set E) := fun u hu hu' ↦
    hAP (hc.eq_of_mem_of_neg_mem A.isFaceOf hu hu')
  have hmem : x = -x' ∨ x = -y' := by
    have := Sym2.mem_map.1 (hxy ▸ Sym2.mem_mk_left x y : x ∈ Sym2.map Neg.neg s(x', y'))
    obtain ⟨u, hu, rfl⟩ := this
    rcases Sym2.mem_iff.1 hu with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  rcases hmem with rfl | rfl
  · exact hA _ hx'.1 hx.1
  · rcases hy' with hy' | ⟨i, rfl⟩
    · exact hA _ hy'.1 hx.1
    · exact hRP i (hc.eq_of_mem_of_neg_mem (R i).isFaceOf (hAR i hx.1) (by simpa using hw i))

end KalaiD5
