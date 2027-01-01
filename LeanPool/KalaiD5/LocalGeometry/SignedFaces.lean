/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaces
public import LeanPool.KalaiD5.LocalGeometry.OneDependenceEdges

/-!
# Signed faces of a one-dependence cube section

A cube face with positive fixed set `A`, negative fixed set `B` and a nonempty free set meets the
section `{z ∈ [-1, 1]^p | ∑ a_i z_i = 0}` in its relative interior precisely when
`a(A), a(B) < 1/2`. The edge case `|A| + |B| = 2` is treated in `OneDependenceEdges.lean`.

Let `v : ι → E` be antipodal representatives of a polytope `Q`.

* `IsAntipodalReps.centralAt` (a): `Q` is centrally symmetric about `0`, since
  `Q = conv (range v ∪ -range v)` and this vertex set is symmetric.
* `IsAntipodalReps.isFaceOf_convexHull_signed_of_weights` (b): let `c` be weights of sum `1` such
  that every `z` with `∑ c i * z i = 0` is realized by a functional on the representatives (the
  realization property of `OneDependenceEdges.lean`). For disjoint `A`, `B` with
  `c(A), c(B) < 1/2` the *signed hull* `conv (v '' A ∪ -(v '' B))` is a face of `Q`: it is the
  level set `{φ = 1}` of a functional equal to `1` on `A`, `-1` on `B`, and a constant `t` with
  `|t| < 1` elsewhere.
* `IsAntipodalReps.extremePoints_convexHull_signed`, `mem_signed_iff`, `neg_mem_signed_iff` (c):
  the vertices of the signed hull are the points of `v '' A ∪ -(v '' B)`, which determine `A`
  and `B`.
* `Face.rank_eq_three_of_coe_eq_convexHull`, `IsAntipodalReps.rank_eq_three_of_coe_eq_signed` (d):
  the convex hull of three distinct vertices has rank `3` (three vertices are not collinear).
* `signedTriples c`, `IsAntipodalReps.card_signedTriples_le_natCard_twoFaces` (d): the pairs
  `(A, B)` with `|A| + |B| = 3` and `c(A), c(B) < 1/2` index distinct `2`-faces.

Note that `isFaceOf_convexHull_signed_of_weights` does not assume
`0 < c i`: it is not used (`∑ c i = 1` and `c(A), c(B) < 1/2` give `1 - c(A) - c(B) > 0`), so
dropping it only strengthens the statement.

Everything here is general: an arbitrary finite index type, no reference to dimension five.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} {Q : Set E} {v : ι → E}

/-- The level set `{φ = 1}` of a functional `φ ∈ Q°` is a face of `Q`. -/
private theorem isFaceOf_level (hQ : Convex ℝ Q) {φ : Module.Dual ℝ E} (hφ : φ ∈ polar Q) :
    IsFaceOf {x ∈ Q | φ x = 1} Q := by
  have := isFaceOf_copolarFace hQ (singleton_subset_iff.2 hφ)
  simpa [copolarFace] using this

/-- A face whose underlying set is the convex hull of three distinct
vertices of `Q` has rank `3`, since three distinct vertices are not collinear. -/
theorem Face.rank_eq_three_of_coe_eq_convexHull (K : Face Q) {x y z : E}
    (hx : x ∈ Set.extremePoints ℝ Q) (hy : y ∈ Set.extremePoints ℝ Q)
    (hz : z ∈ Set.extremePoints ℝ Q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hK : (K : Set E) = convexHull ℝ {x, y, z}) : K.rank = 3 := by
  have hne : (K : Set E).Nonempty := hK ▸ ⟨x, subset_convexHull ℝ _ (by simp)⟩
  have hind : AffineIndependent ℝ ![x, y, z] :=
    affineIndependent_iff_not_collinear_set.2
      (not_collinear_of_mem_extremePoints hx hy hz hxy hxz hyz)
  have h2 := hind.finrank_vectorSpan (n := 2) (by simp)
  have hr : Set.range ![x, y, z] = {x, y, z} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union]
  rw [Face.rank_eq_finrank_vectorSpan_add_one K hne, hK, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan, ← hr, h2]

namespace IsAntipodalReps

/-- A polytope with antipodal representatives is centrally symmetric about
`0`, being the convex hull of the symmetric set `range v ∪ -range v`. -/
theorem centralAt (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) : CentralAt 0 Q := by
  intro x hx
  rw [h.convexHull_eq hQ] at hx ⊢
  have hS : -(Set.range v ∪ -Set.range v) = Set.range v ∪ -Set.range v := by
    rw [Set.union_neg, neg_neg, Set.union_comm]
  have hneg : -x ∈ convexHull ℝ (-(Set.range v ∪ -Set.range v)) := by
    rw [convexHull_neg, Set.mem_neg, neg_neg]
    exact hx
  rw [hS] at hneg
  have hx' : AffineEquiv.pointReflection ℝ (0 : E) x = -x := by
    rw [AffineEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, zero_sub, add_zero]
  rwa [hx']

/-- Let `c` be weights with `∑ c i = 1` such that every `z` with
`∑ c i * z i = 0` is realized by a functional on the representatives. Then for disjoint `A`, `B`
with `c(A) < 1/2` and `c(B) < 1/2`, the signed hull `conv (v '' A ∪ -(v '' B))` is a face of `Q`.
It is the level set `{φ = 1}` of a functional with `φ (v i) = 1` on `A`, `-1` on `B`, and
`t = (c(B) - c(A)) / (1 - c(A) - c(B))` elsewhere; `|t| < 1` because
`|c(A) - c(B)| < 1 - c(A) - c(B)`. Positivity of the weights is not needed. -/
theorem isFaceOf_convexHull_signed_of_weights [Fintype ι] (h : IsAntipodalReps Q v)
    (hQ : PolytopeSet Q) {c : ι → ℝ} (hsum : ∑ i, c i = 1)
    (hreal : ∀ z : ι → ℝ, ∑ i, c i * z i = 0 → ∃ φ : Module.Dual ℝ E, ∀ i, φ (v i) = z i)
    {A B : Finset ι} (hAB : Disjoint A B) (hA : ∑ i ∈ A, c i < 1 / 2)
    (hB : ∑ i ∈ B, c i < 1 / 2) :
    IsFaceOf (convexHull ℝ (v '' ↑A ∪ -(v '' ↑B))) Q := by
  classical
  have hd : 0 < 1 - ∑ i ∈ A, c i - ∑ i ∈ B, c i := by linarith
  set t : ℝ := (∑ i ∈ B, c i - ∑ i ∈ A, c i) / (1 - ∑ i ∈ A, c i - ∑ i ∈ B, c i) with ht
  have ht1 : |t| < 1 := by
    rw [ht, abs_div, abs_of_pos hd, div_lt_one hd, abs_sub_lt_iff]
    constructor <;> linarith
  have htd : t * (1 - ∑ i ∈ A, c i - ∑ i ∈ B, c i) = ∑ i ∈ B, c i - ∑ i ∈ A, c i := by
    rw [ht]
    field_simp
  set z : ι → ℝ := fun i ↦ t + (if i ∈ A then 1 - t else 0) + if i ∈ B then -1 - t else 0
    with hz
  have hzA : ∀ i ∈ A, z i = 1 := fun i hi ↦ by
    simp [hz, hi, Finset.disjoint_left.1 hAB hi]
  have hzB : ∀ i ∈ B, z i = -1 := fun i hi ↦ by
    simp [hz, hi, Finset.disjoint_right.1 hAB hi]
  have hzR : ∀ i, i ∉ A → i ∉ B → z i = t := fun i hiA hiB ↦ by simp [hz, hiA, hiB]
  have hzsum : ∑ i, c i * z i = 0 := by
    have : ∑ i, c i * z i = t * ∑ i, c i + (1 - t) * ∑ i ∈ A, c i +
        (-1 - t) * ∑ i ∈ B, c i := by
      simp only [hz, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
        Finset.univ_inter, ← Finset.sum_mul]
      ring
    rw [this, hsum]
    linear_combination htd
  obtain ⟨φ, hφ⟩ := hreal z hzsum
  have hzle : ∀ i, |z i| ≤ 1 := fun i ↦ by
    by_cases hiA : i ∈ A
    · rw [hzA i hiA, abs_one]
    by_cases hiB : i ∈ B
    · rw [hzB i hiB, abs_neg, abs_one]
    rw [hzR i hiA hiB]
    exact ht1.le
  have hpol : φ ∈ polar Q := by
    rw [h.polar_eq hQ]
    intro i
    rw [hφ]
    exact hzle i
  have hset : {x | ∃ i, |φ (v i)| = 1 ∧ x = φ (v i) • v i} = v '' ↑A ∪ -(v '' ↑B) := by
    ext x
    simp only [hφ, mem_ofPred_eq, mem_union, mem_image, Finset.mem_coe, mem_neg]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hiA : i ∈ A
      · exact Or.inl ⟨i, hiA, by rw [hzA i hiA, one_smul]⟩
      by_cases hiB : i ∈ B
      · exact Or.inr ⟨i, hiB, by rw [hzB i hiB, neg_one_smul, neg_neg]⟩
      rw [hzR i hiA hiB] at hi
      exact absurd hi ht1.ne
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, hix⟩)
      · exact ⟨i, by rw [hzA i hi, abs_one], by rw [hzA i hi, one_smul]⟩
      · refine ⟨i, by rw [hzB i hi, abs_neg, abs_one], ?_⟩
        rw [hzB i hi, neg_one_smul, hix, neg_neg]
  rw [← hset, ← h.level_eq_convexHull hQ hpol]
  exact isFaceOf_level hQ.convex hpol

/-- The signed set `v '' A ∪ -(v '' B)` consists of vertices of `Q`. -/
theorem signed_subset_extremePoints (h : IsAntipodalReps Q v) (A B : Set ι) :
    v '' A ∪ -(v '' B) ⊆ Set.extremePoints ℝ Q := by
  rw [h.extremePoints_eq]
  exact Set.union_subset_union (Set.image_subset_range v A)
    (Set.neg_subset_neg.2 (Set.image_subset_range v B))

/-- The vertices of the signed hull `conv (v '' A ∪ -(v '' B))` are the
points of `v '' A ∪ -(v '' B)`. -/
theorem extremePoints_convexHull_signed (h : IsAntipodalReps Q v) (hQ : Convex ℝ Q)
    (A B : Set ι) :
    Set.extremePoints ℝ (convexHull ℝ (v '' A ∪ -(v '' B))) = v '' A ∪ -(v '' B) := by
  have hS := h.signed_subset_extremePoints A B
  have hsub : convexHull ℝ (v '' A ∪ -(v '' B)) ⊆ Q :=
    convexHull_min (hS.trans fun _ hx ↦ extremePoints_subset hx) hQ
  refine extremePoints_convexHull_subset.antisymm fun x hx ↦ ?_
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ hx, hS hx⟩

/-- `v i` lies in the signed set `v '' A ∪ -(v '' B)` iff `i ∈ A`. -/
theorem mem_signed_iff (h : IsAntipodalReps Q v) {A B : Set ι} {i : ι} :
    v i ∈ v '' A ∪ -(v '' B) ↔ i ∈ A := by
  rw [mem_union, h.injective.mem_set_image, mem_neg, mem_image]
  exact ⟨fun h' ↦ h'.resolve_right fun ⟨j, _, hj⟩ ↦ h.ne_neg j i hj, Or.inl⟩

/-- `-v i` lies in the signed set `v '' A ∪ -(v '' B)` iff `i ∈ B`. -/
theorem neg_mem_signed_iff (h : IsAntipodalReps Q v) {A B : Set ι} {i : ι} :
    -v i ∈ v '' A ∪ -(v '' B) ↔ i ∈ B := by
  rw [mem_union, mem_neg, neg_neg, h.injective.mem_set_image, mem_image]
  exact ⟨fun h' ↦ h'.resolve_left fun ⟨j, _, hj⟩ ↦ h.ne_neg j i hj, Or.inr⟩

/-- If `|A| + |B| = 3`, a face whose underlying set is the signed hull
`conv (v '' A ∪ -(v '' B))` has rank `3`: the signed set consists of three distinct vertices. -/
theorem rank_eq_three_of_coe_eq_signed (h : IsAntipodalReps Q v) {A B : Finset ι}
    (hcard : A.card + B.card = 3) (K : Face Q)
    (hK : (K : Set E) = convexHull ℝ (v '' ↑A ∪ -(v '' ↑B))) : K.rank = 3 := by
  classical
  set S : Finset E := A.image v ∪ B.image fun i ↦ -v i with hSdef
  have hScoe : (S : Set E) = v '' ↑A ∪ -(v '' ↑B) := by
    ext x
    simp only [hSdef, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
      mem_neg]
    refine or_congr Iff.rfl (exists_congr fun i ↦ and_congr Iff.rfl ?_)
    exact neg_eq_iff_eq_neg
  have hdisj : Disjoint (A.image v) (B.image fun i ↦ -v i) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image]
    rintro _ ⟨i, -, rfl⟩ ⟨j, -, hj⟩
    exact h.ne_neg i j hj.symm
  have hcardS : S.card = 3 := by
    rw [hSdef, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ h.injective,
      Finset.card_image_of_injective _ fun i j hij ↦ h.injective (neg_injective hij), hcard]
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.1 hcardS
  have hext : ∀ u ∈ S, u ∈ Set.extremePoints ℝ Q := fun u hu ↦
    h.signed_subset_extremePoints _ _ (hScoe ▸ Finset.mem_coe.2 hu)
  refine K.rank_eq_three_of_coe_eq_convexHull (hext x (by simp [hxyz]))
    (hext y (by simp [hxyz])) (hext z (by simp [hxyz])) hxy hxz hyz ?_
  rw [hK, ← hScoe, hxyz]
  simp

end IsAntipodalReps

/-- The *signed triples* of weights `c`: the pairs `(A, B)` of disjoint
index sets with `|A| + |B| = 3`, `c(A) < 1/2` and `c(B) < 1/2`. This is only an index set: each
signed triple is sent to the geometric face `conv (v '' A ∪ -(v '' B))` of rank `3` by
`IsAntipodalReps.card_signedTriples_le_natCard_twoFaces`. -/
noncomputable def signedTriples [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    Finset (Finset ι × Finset ι) :=
  Finset.univ.filter fun AB ↦ Disjoint AB.1 AB.2 ∧ AB.1.card + AB.2.card = 3 ∧
    ∑ i ∈ AB.1, c i < 1 / 2 ∧ ∑ i ∈ AB.2, c i < 1 / 2

/-- Membership in `signedTriples c`. -/
theorem mem_signedTriples [Fintype ι] [DecidableEq ι] {c : ι → ℝ} {AB : Finset ι × Finset ι} :
    AB ∈ signedTriples c ↔ Disjoint AB.1 AB.2 ∧ AB.1.card + AB.2.card = 3 ∧
      ∑ i ∈ AB.1, c i < 1 / 2 ∧ ∑ i ∈ AB.2, c i < 1 / 2 := by
  simp [signedTriples]

namespace IsAntipodalReps

/-- Under the hypotheses of `isFaceOf_convexHull_signed_of_weights`, the
signed hulls of the signed triples of `c` are pairwise distinct faces of rank `3`; so the number
of signed triples is at most `f_2(Q)`. -/
theorem card_signedTriples_le_natCard_twoFaces [Fintype ι] [DecidableEq ι]
    (h : IsAntipodalReps Q v) (hQ : PolytopeSet Q) {c : ι → ℝ} (hsum : ∑ i, c i = 1)
    (hreal : ∀ z : ι → ℝ, ∑ i, c i * z i = 0 → ∃ φ : Module.Dual ℝ E, ∀ i, φ (v i) = z i) :
    (signedTriples c).card ≤ Nat.card {K : Face Q // K.rank = 3} := by
  have := hQ.finite_face
  have hface : ∀ AB ∈ signedTriples c,
      IsFaceOf (convexHull ℝ (v '' ↑AB.1 ∪ -(v '' ↑AB.2))) Q := fun AB hAB ↦ by
    obtain ⟨hd, -, hA, hB⟩ := mem_signedTriples.1 hAB
    exact h.isFaceOf_convexHull_signed_of_weights hQ hsum hreal hd hA hB
  let f : signedTriples c → {K : Face Q // K.rank = 3} := fun AB ↦
    ⟨⟨_, hface AB.val AB.property⟩,
        h.rank_eq_three_of_coe_eq_signed (mem_signedTriples.1 AB.property).2.1 _ rfl⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨A, B⟩, hAB⟩ ⟨⟨A', B'⟩, hAB'⟩ hf
    have hcoe : convexHull ℝ (v '' ↑A ∪ -(v '' ↑B)) = convexHull ℝ (v '' ↑A' ∪ -(v '' ↑B')) :=
      congrArg (fun K : {K : Face Q // K.rank = 3} ↦ (K.val : Set E)) hf
    have hS := congrArg (Set.extremePoints ℝ) hcoe
    rw [h.extremePoints_convexHull_signed hQ.convex,
      h.extremePoints_convexHull_signed hQ.convex] at hS
    have hA : A = A' := Finset.ext fun i ↦ by
      rw [← Finset.mem_coe, ← h.mem_signed_iff (B := (B : Set ι)), hS, h.mem_signed_iff,
        Finset.mem_coe]
    have hB : B = B' := Finset.ext fun i ↦ by
      rw [← Finset.mem_coe, ← h.neg_mem_signed_iff (A := (A : Set ι)), hS,
        h.neg_mem_signed_iff, Finset.mem_coe]
    subst hA hB
    rfl
  calc (signedTriples c).card = Nat.card (signedTriples c) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ _ := Nat.card_le_card_of_injective f hinj

end IsAntipodalReps

end KalaiD5
