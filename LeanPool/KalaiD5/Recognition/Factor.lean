/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.InternalSum
public import LeanPool.KalaiD5.Geometry.Polar
public import LeanPool.KalaiD5.Recognition.LowDimFour

/-!
# Factor recognition, bound form and Hanner form

Let `P` be a full-dimensional polytope in a five-dimensional space, centred at `0`, and let
`E = V ⊕ W` with `V, W ≠ 0`. If `P = A + B` or `P = conv (A ∪ B)` for polytopes `A ⊆ V` and
`B ⊆ W`, then:
* (a0) `A` and `B` are centred at `0`, and `0` is a core point of `A` relative to `V` and of `B`
  relative to `W`;
* (a) `s(P) = s(A) s(B)` and `243 ≤ s(P)`.

All of (a0) comes from one observation (`CentralAt.of_image_projection`): if the projection
`π` onto `V` along `W` maps `P` onto `A`, then `A` inherits central symmetry and the core point
from `P`, because `π` is linear and fixes `V` pointwise. For the sum, `π (a + b) = a`
(`image_projection_add`). For the free sum, `0 ∈ A` (`CentralAt.zero_mem_of_convexHull_union`): for
`a ∈ A`, the point `-a ∈ P` is `s a' + t b` with `a' ∈ A`, `b ∈ B`; then `t b ∈ V ∩ W = 0`, so
`a + s a' = 0` and `0` is a convex combination of `a` and `a'`. With `0 ∈ A` and `0 ∈ B`,
`π (conv (A ∪ B)) = conv (A ∪ {0}) = A` (`image_projection_convexHull_union`). Both factors are
nonempty because the full-dimensional `P` lies in neither `V` nor `W`. This is
`CentralAt.factor_left_of_isCompl`, applied to `(V, A)` and, after swapping, to `(W, B)`.

For (a), `faceCount_add_of_isCompl` and `faceCount_convexHull_union_of_isCompl`
 give `s(P) = s(A) s(B)`. The core point gives `vectorSpan ℝ A = V`
(`vectorSpan_eq_of_core`); as `dim V + dim W = 5` with both positive, both are at most `4`, and
the low-dimensional bound (`CentralAt.three_pow_finrank_le_faceCount_of_finrank_le_four`) gives
`s(P) ≥ 3 ^ dim V · 3 ^ dim W = 243`.

The Hanner form (`CentralAt.hanner_of_factor_of_isCompl`) adds `s(P) = 243`. Then `s(A) s(B) = 243`
with `3 ^ dim V ≤ s(A)` and `3 ^ dim W ≤ s(B)` forces both to be equalities; the recognition
`CentralAt.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four` makes `A` and `B` Hanner polytopes
spanning `V` and `W`, and `HannerIn.prod` or `HannerIn.freeSum` (with `Disjoint V W`, `V ⊔ W = ⊤`)
makes `P` Hanner.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If a linear map `f` that fixes `V` pointwise maps a set `P` centred at `0` with core point `0`
onto `A`, then `A` is centred at `0` and `0` is a core point of `A` relative to `V`. -/
theorem CentralAt.of_image_linearMap {P A : Set E} {V : Submodule ℝ E} (hc : CentralAt 0 P)
    (hcore : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) (f : E →ₗ[ℝ] E) (hfV : ∀ x ∈ V, f x = x)
    (himg : f '' P = A) :
    CentralAt 0 A ∧ ∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A := by
  subst himg
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, hc.neg_mem hx, ?_⟩
    simp [Equiv.pointReflection_apply]
  · obtain ⟨t, ht, htx⟩ := hcore x
    exact ⟨t, ht, t • x, htx, hfV _ (V.smul_mem t hx)⟩

/-- The projection onto `V` along `W` maps an internal sum `A + B`, with `A ⊆ V`, `B ⊆ W` and `B`
nonempty, onto `A`. -/
theorem image_projection_add {V W : Submodule ℝ E} (hVW : IsCompl V W) {A B : Set E}
    (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E)) (hB : B.Nonempty) :
    V.projection W hVW '' (A + B) = A := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    rwa [map_add, Submodule.projection_apply_of_mem_left hVW (hAV ha),
      Submodule.projection_apply_of_mem_right hVW (hBW hb), add_zero]
  · intro hx
    obtain ⟨b, hb⟩ := hB
    refine ⟨x + b, ⟨x, hx, b, hb, rfl⟩, ?_⟩
    rw [map_add, Submodule.projection_apply_of_mem_left hVW (hAV hx),
      Submodule.projection_apply_of_mem_right hVW (hBW hb), add_zero]

/-- If `conv (A ∪ B)`, for nonempty convex `A ⊆ V` and `B ⊆ W` with `V ∩ W = 0`, is centred at
`0`, then `0 ∈ A`. For `a ∈ A` write `-a = s a' + t b`; then `t b ∈ V ∩ W` vanishes, and `0` is a
convex combination of `a` and `a'`. -/
theorem CentralAt.zero_mem_of_convexHull_union {V W : Submodule ℝ E} (hVW : Disjoint V W) {A B :
    Set E}
    (hAc : Convex ℝ A) (hBc : Convex ℝ B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E)) (hc : CentralAt 0 (convexHull ℝ (A ∪ B))) :
    (0 : E) ∈ A := by
  obtain ⟨a, ha⟩ := id hAn
  have hneg := hc.neg_mem (subset_convexHull ℝ _ (Or.inl ha))
  rw [convexHull_union hAn hBn, hAc.convexHull_eq, hBc.convexHull_eq, mem_convexJoin] at hneg
  obtain ⟨a', ha', b, hb, s, t, hs, ht, hst, hx⟩ := hneg
  have htb : t • b = 0 := by
    refine Submodule.disjoint_def.1 hVW _ ?_ (W.smul_mem t (hBW hb))
    have : t • b = -a - s • a' := by rw [← hx]; abel
    rw [this]
    exact V.sub_mem (V.neg_mem (hAV ha)) (V.smul_mem s (hAV ha'))
  rw [htb, add_zero] at hx
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hmem := hAc ha ha' (inv_nonneg.2 h1.le) (div_nonneg hs h1.le)
    (by field_simp)
  convert hmem using 1
  rw [div_eq_inv_mul, mul_smul, ← smul_add, hx, add_neg_cancel, smul_zero]

/-- The projection onto `V` along `W` maps `conv (A ∪ B)`, for `A ⊆ V` convex with `0 ∈ A` and
nonempty `B ⊆ W`, onto `A`. -/
theorem image_projection_convexHull_union {V W : Submodule ℝ E} (hVW : IsCompl V W) {A B : Set E}
    (hAc : Convex ℝ A) (hA0 : (0 : E) ∈ A) (hBn : B.Nonempty) (hAV : A ⊆ (V : Set E))
    (hBW : B ⊆ (W : Set E)) :
    V.projection W hVW '' convexHull ℝ (A ∪ B) = A := by
  rw [LinearMap.image_convexHull, image_union]
  have hA : V.projection W hVW '' A = A := by
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx ↦ Submodule.projection_apply_of_mem_left hVW (hAV hx)
  have hB : V.projection W hVW '' B = {0} := by
    rw [← hBn.image_const 0]
    exact image_congr fun y hy ↦ Submodule.projection_apply_of_mem_right hVW (hBW hy)
  rw [hA, hB, union_singleton, insert_eq_of_mem hA0, hAc.convexHull_eq]

/-- A subset `A` of a submodule `V` having `0` as a core point relative to `V` spans `V`. -/
theorem vectorSpan_eq_of_core {V : Submodule ℝ E} {A : Set E} (hAV : A ⊆ (V : Set E))
    (hcore : ∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A) : vectorSpan ℝ A = V := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact V.sub_mem (hAV ha) (hAV hb)
  · obtain ⟨s, -, hs⟩ := hcore 0 V.zero_mem
    obtain ⟨t, ht, htx⟩ := hcore x hx
    have h := vsub_mem_vectorSpan ℝ htx hs
    rw [smul_zero, vsub_eq_sub, sub_zero] at h
    simpa [ht.ne'] using (vectorSpan ℝ A).smul_mem t⁻¹ h

/-- A full-dimensional set does not lie in a proper submodule. -/
private theorem FullDim.eq_top_of_subset {P : Set E} (hfull : FullDim P) {W : Submodule ℝ E}
    (hPW : P ⊆ (W : Set E)) : W = ⊤ := by
  have h : affineSpan ℝ P ≤ W.toAffineSubspace := affineSpan_le.2 (by simpa using hPW)
  rw [show affineSpan ℝ P = ⊤ from hfull, top_le_iff] at h
  exact eq_top_iff.2 fun x _ ↦ by
    simpa using (show x ∈ W.toAffineSubspace from h ▸ AffineSubspace.mem_top ℝ E x)

/-- **Factor recognition, clause (a0), one factor**. If a full-dimensional
polytope `P` centred at `0` is `A + B` or `conv (A ∪ B)`, for convex `A ⊆ V` and `B ⊆ W` in
complementary nonzero subspaces, then `A` is centred at `0` and `0` is a core point of `A`
relative to `V`. The projection onto `V` along `W` maps `P` onto `A`
(`image_projection_add`, `image_projection_convexHull_union`). -/
theorem CentralAt.factor_left_of_isCompl [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) {V W : Submodule ℝ E}
    (hVW : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) {A B : Set E} (hAc : Convex ℝ A)
    (hBc : Convex ℝ B) (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E))
    (hPAB : P = A + B ∨ P = convexHull ℝ (A ∪ B)) :
    CentralAt 0 A ∧ ∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A := by
  refine hc.of_image_linearMap (hc.core_zero hP hfull) (V.projection W hVW)
    (fun x hx ↦ Submodule.projection_apply_of_mem_left hVW hx) ?_
  rcases hPAB with rfl | rfl
  · exact image_projection_add hVW hAV hBW (add_nonempty.1 hfull.nonempty).2
  · -- neither factor is empty, since `P` lies in neither `V` nor `W`
    have hAn : A.Nonempty := by
      refine nonempty_iff_ne_empty.2 fun hA ↦ hV ?_
      have hWtop := FullDim.eq_top_of_subset hfull (W := W) (by
        rw [hA, empty_union]
        exact convexHull_min hBW W.convex)
      simpa [hWtop] using hVW.inf_eq_bot
    have hBn : B.Nonempty := by
      refine nonempty_iff_ne_empty.2 fun hB ↦ hW ?_
      have hVtop := FullDim.eq_top_of_subset hfull (W := V) (by
        rw [hB, union_empty]
        exact convexHull_min hAV V.convex)
      simpa [hVtop] using hVW.inf_eq_bot
    exact image_projection_convexHull_union hVW hAc
      (hc.zero_mem_of_convexHull_union hVW.disjoint hAc hBc hAn hBn hAV hBW) hBn hAV hBW

/-- **Factor recognition, dimension five, bound form**.  Let `P` be a
centred centrally symmetric five-polytope that is an internal product `A + B` or free sum
`conv (A ∪ B)` of polytopes `A ⊆ V`, `B ⊆ W`, with `IsCompl V W` and `V, W ≠ 0`.
(a0) `A` and `B` are centred and centrally symmetric, with `0` a core point relative to `V`, resp.
`W` (they are `P ∩ V`, `P ∩ W` for the free sum and the projections along `W`, `V` for the
product); (a) `s(P) = s(A) s(B)` and `243 ≤ s(P)` (the low-dimensional bound on `A` and on `B`). -/
theorem CentralAt.factor_of_isCompl [FiniteDimensional ℝ E] {P : Set E} (hP : PolytopeSet P)
    (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5) {V W : Submodule ℝ E}
    (hVW : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) {A B : Set E} (hA : PolytopeSet A)
    (hB : PolytopeSet B) (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E))
    (hPAB : P = A + B ∨ P = convexHull ℝ (A ∪ B)) :
    (CentralAt 0 A ∧ CentralAt 0 B ∧ (∀ x ∈ V, ∃ t : ℝ, 0 < t ∧ t • x ∈ A) ∧
        (∀ y ∈ W, ∃ t : ℝ, 0 < t ∧ t • y ∈ B)) ∧
      faceCount P = faceCount A * faceCount B ∧ 243 ≤ faceCount P := by
  -- (a0)
  obtain ⟨hcA, hA0⟩ := hc.factor_left_of_isCompl hP hfull hVW hV hW hA.convex hB.convex hAV hBW hPAB
  obtain ⟨hcB, hB0⟩ := hc.factor_left_of_isCompl hP hfull hVW.symm hW hV hB.convex hA.convex hBW
    hAV (by rwa [add_comm, union_comm])
  -- (a) multiplicativity
  have hmul : faceCount P = faceCount A * faceCount B := by
    rcases hPAB with rfl | rfl
    · exact faceCount_add_of_isCompl hVW hAV hBW
    · exact faceCount_convexHull_union_of_isCompl hVW hA hB hAV hBW hA0 hB0
  refine ⟨⟨hcA, hcB, hA0, hB0⟩, hmul, ?_⟩
  -- (a) the bound, from the low-dimensional bound on each factor
  have hspanA := vectorSpan_eq_of_core hAV hA0
  have hspanB := vectorSpan_eq_of_core hBW hB0
  have hdim := Submodule.finrank_add_eq_of_isCompl hVW
  have hVpos : 0 < finrank ℝ V := Nat.pos_of_ne_zero fun h ↦ hV (Submodule.finrank_eq_zero.1 h)
  have hWpos : 0 < finrank ℝ W := Nat.pos_of_ne_zero fun h ↦ hW (Submodule.finrank_eq_zero.1 h)
  have hAn : A.Nonempty := by
    obtain ⟨t, -, h⟩ := hA0 0 V.zero_mem
    exact ⟨_, h⟩
  have hBn : B.Nonempty := by
    obtain ⟨t, -, h⟩ := hB0 0 W.zero_mem
    exact ⟨_, h⟩
  have hA3 := hcA.three_pow_finrank_le_faceCount_of_finrank_le_four hA hAn
    (by rw [hspanA]; omega)
  have hB3 := hcB.three_pow_finrank_le_faceCount_of_finrank_le_four hB hBn
    (by rw [hspanB]; omega)
  rw [hspanA] at hA3
  rw [hspanB] at hB3
  calc 243 = 3 ^ finrank ℝ V * 3 ^ finrank ℝ W := by rw [← pow_add, hdim, h5]; norm_num
    _ ≤ faceCount A * faceCount B := Nat.mul_le_mul hA3 hB3
    _ = faceCount P := hmul.symm

/-- A subset `A` of a submodule `V` with `vectorSpan ℝ A = V` spans `V` linearly. -/
private theorem span_eq_of_vectorSpan_eq {V : Submodule ℝ E} {A : Set E}
    (hAV : A ⊆ (V : Set E)) (hspan : vectorSpan ℝ A = V) : Submodule.span ℝ A = V := by
  refine le_antisymm (Submodule.span_le.2 hAV) ?_
  rw [← hspan, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

/-- **Factor recognition, dimension five, Hanner form** (clause (b)). In the setting of
`CentralAt.factor_of_isCompl`, if `s(P) = 243` then `A` is a geometric Hanner polytope spanning `V`,
`B` is one spanning `W`, and `P` is a Hanner polytope. By `factor_of_isCompl`, `243 = s(A) s(B)`
with `3 ^ dim V ≤ s(A)` and `3 ^ dim W ≤ s(B)`, where `dim V + dim W = 5`; so both are equalities,
the low-dimensional recognition theorem recognises the factors, and the product or free-sum clause
of `HannerIn` (with `V ⊓ W = ⊥`, `V ⊔ W = ⊤`) gives `P`. -/
theorem CentralAt.hanner_of_factor_of_isCompl [FiniteDimensional ℝ E] {P : Set E}
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) (h5 : finrank ℝ E = 5)
    {V W : Submodule ℝ E} (hVW : IsCompl V W) (hV : V ≠ ⊥) (hW : W ≠ ⊥) {A B : Set E}
    (hA : PolytopeSet A) (hB : PolytopeSet B) (hAV : A ⊆ (V : Set E)) (hBW : B ⊆ (W : Set E))
    (hPAB : P = A + B ∨ P = convexHull ℝ (A ∪ B)) (h243 : faceCount P = 243) :
    HannerIn V A ∧ HannerIn W B ∧ Hanner P := by
  obtain ⟨⟨hcA, hcB, hA0, hB0⟩, hmul, -⟩ :=
    hc.factor_of_isCompl hP hfull h5 hVW hV hW hA hB hAV hBW hPAB
  have hspanA := vectorSpan_eq_of_core hAV hA0
  have hspanB := vectorSpan_eq_of_core hBW hB0
  have hdim := Submodule.finrank_add_eq_of_isCompl hVW
  have hVpos : 0 < finrank ℝ V := Nat.pos_of_ne_zero fun h ↦ hV (Submodule.finrank_eq_zero.1 h)
  have hWpos : 0 < finrank ℝ W := Nat.pos_of_ne_zero fun h ↦ hW (Submodule.finrank_eq_zero.1 h)
  have hAn : A.Nonempty := by
    obtain ⟨t, -, h⟩ := hA0 0 V.zero_mem
    exact ⟨_, h⟩
  have hBn : B.Nonempty := by
    obtain ⟨t, -, h⟩ := hB0 0 W.zero_mem
    exact ⟨_, h⟩
  have hA4 : finrank ℝ (vectorSpan ℝ A) ≤ 4 := by rw [hspanA]; omega
  have hB4 : finrank ℝ (vectorSpan ℝ B) ≤ 4 := by rw [hspanB]; omega
  have hA3 := hcA.three_pow_finrank_le_faceCount_of_finrank_le_four hA hAn hA4
  have hB3 := hcB.three_pow_finrank_le_faceCount_of_finrank_le_four hB hBn hB4
  have hAs : faceCount A = 3 ^ finrank ℝ (vectorSpan ℝ A) := by
    rw [hspanA] at hA3 ⊢
    rw [hspanB] at hB3
    have h35 : 3 ^ finrank ℝ V * 3 ^ finrank ℝ W = 243 := by
      rw [← pow_add, hdim, h5]; norm_num
    by_contra hne
    have := Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne hA3 (Ne.symm hne)) hB3
      (lt_of_lt_of_le (by positivity) hB3)
    omega
  have hBs : faceCount B = 3 ^ finrank ℝ (vectorSpan ℝ B) := by
    rw [hspanA] at hA3 hAs
    rw [hspanB] at hB3 ⊢
    have h35 : 3 ^ finrank ℝ V * 3 ^ finrank ℝ W = 243 := by
      rw [← pow_add, hdim, h5]; norm_num
    by_contra hne
    have := Nat.mul_lt_mul_of_le_of_lt hA3 (lt_of_le_of_ne hB3 (Ne.symm hne))
      (lt_of_lt_of_le (by positivity) hA3)
    omega
  have hAH := hcA.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four hA hAn hA4 hAs
  have hBH := hcB.hannerIn_of_faceCount_eq_three_pow_of_finrank_le_four hB hBn hB4 hBs
  rw [span_eq_of_vectorSpan_eq hAV hspanA] at hAH
  rw [span_eq_of_vectorSpan_eq hBW hspanB] at hBH
  refine ⟨hAH, hBH, ?_⟩
  have hsup : V ⊔ W = ⊤ := hVW.sup_eq_top
  rcases hPAB with rfl | rfl
  · simpa [Hanner, hsup] using HannerIn.prod hAH hBH hVW.disjoint
  · simpa [Hanner, hsup] using HannerIn.freeSum hAH hBH hVW.disjoint

end KalaiD5
