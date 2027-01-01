/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.Geometry.VertexRemoval

/-!
# Geometric pyramids and their faces

`X` is the pyramid over the polytope `R` with apex `a` if `a ∉ aff R` and
`X = conv (R ∪ {a})` (`IsPyramid X R a`). The ambient space is an arbitrary real vector space.
* (a) `IsPyramid.polytopeSet_self`, `IsPyramid.extremePoints_eq` (`V(X) = V(R) ∪ {a}`),
  `IsPyramid.isFaceOf` (`R` is a face of `X`) and `IsPyramid.finrank_vectorSpan`
  (`dim X = dim R + 1` for nonempty `R`).
* (b) `IsPyramid.exists_orderIso`: `G ↦ (G ∩ R, [a ∈ G])` is an order isomorphism
  `Face X ≃o Face R × Bool`, with `rk G = rk (G ∩ R) + [a ∈ G]`; its inverse sends `(K, true)` to
  `conv (K ∪ {a})` (`IsPyramid.isFaceOf_convexHull_insert`).
* (c) `IsPyramid.eq_of_rank_eq_of_notMem` (`R` is the only facet avoiding `a`) and
  `IsPyramid.natCard_facets` (`X` has one more facet than `R`).
Clause (d) (the iterated-pyramid models) is not treated here.

The functional `ℓ`, constant on `R` and larger at `a`, is
`exists_dual_eq_lt_of_notMem_affineSpan`. Faces are computed from finite presentations: if a
functional `φ` is at most `m` on a finite set `S`, then `{x ∈ conv S | φ x = m}` is a face of
`conv S` equal to `conv {s ∈ S | φ s = m}`. For a face `K = R^ψ` of `R` the face
`conv (K ∪ {a})` of `X` is cut out by `ψ + tℓ` with `t` chosen so that `a` is a maximizer; the
remaining steps use `IsFaceOf.eq_convexHull_inter` instead of the vertex-removal lemmas, since `X`
is presented by the finite set `S ∪ {a}` for any finite `S` with `R = conv S`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `X` is the geometric pyramid over the polytope `R` with apex `a`:
`a` lies outside the affine span of `R` and `X = conv (R ∪ {a})`. -/
structure IsPyramid (X R : Set E) (a : E) : Prop where
  /-- The base is a polytope. -/
  polytopeSet : PolytopeSet R
  /-- The apex lies outside the affine span of the base. -/
  notMem_affineSpan : a ∉ affineSpan ℝ R
  /-- The pyramid is the convex hull of the base and the apex. -/
  eq_convexHull : X = convexHull ℝ (insert a R)

/-! ### General lemmas -/

/-- A point `a` outside the affine span of `S` is separated from `S` by a linear functional that is
constant on `S` and larger at `a` . -/
theorem exists_dual_eq_lt_of_notMem_affineSpan {S : Set E} {a : E} (ha : a ∉ affineSpan ℝ S) :
    ∃ ℓ : Module.Dual ℝ E, ∃ c : ℝ, (∀ x ∈ S, ℓ x = c) ∧ c < ℓ a := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, -1, fun _ h ↦ h.elim, by simp⟩
  have hnot : a - v₀ ∉ vectorSpan ℝ S := by
    rw [← direction_affineSpan]
    intro h
    exact ha ((AffineSubspace.vsub_right_mem_direction_iff_mem
      (subset_affineSpan ℝ _ hv₀) a).1 h)
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨f (a - v₀) • f, f (a - v₀) * f v₀, fun x hx ↦ ?_, ?_⟩
  · have h : f (x - v₀) = 0 := by
      simpa [hmap] using Submodule.mem_map_of_mem (f := f) (vsub_mem_vectorSpan ℝ hx hv₀)
    rw [map_sub, sub_eq_zero] at h
    simp [h]
  · have hpos : 0 < f (a - v₀) * f (a - v₀) := mul_self_pos.2 hf
    have e : f (a - v₀) * f a - f (a - v₀) * f v₀ = f (a - v₀) * f (a - v₀) := by
      rw [← mul_sub, ← map_sub]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith

/-- A face of the convex hull of a finite set `S` is the convex hull of the points of `S` it
contains. -/
private theorem eq_convexHull_inter_of_finite {S F : Set E} (hS : S.Finite)
    (hF : IsFaceOf F (convexHull ℝ S)) : F = convexHull ℝ (S ∩ F) := by
  obtain ⟨T, rfl⟩ := hS.exists_finset_coe
  exact hF.eq_convexHull_inter

/-- If a linear functional `φ` is at most `m` on a finite set `S`, then the points of `conv S`
where `φ = m` form a face of `conv S`, the convex hull of the points of `S` where `φ = m`. -/
private theorem isFaceOf_level {S : Set E} (hS : S.Finite) (φ : Module.Dual ℝ E) {m : ℝ}
    (hφ : ∀ s ∈ S, φ s ≤ m) :
    IsFaceOf {x ∈ convexHull ℝ S | φ x = m} (convexHull ℝ S) ∧
      {x ∈ convexHull ℝ S | φ x = m} = convexHull ℝ {s ∈ S | φ s = m} := by
  have hle : ∀ y ∈ convexHull ℝ S, φ y ≤ m := fun y hy ↦
    convexHull_min (t := {w | φ w ≤ m}) hφ (convex_halfSpace_le φ.isLinear m) hy
  have hF : IsFaceOf {x ∈ convexHull ℝ S | φ x = m} (convexHull ℝ S) := by
    rcases ({x ∈ convexHull ℝ S | φ x = m} : Set E).eq_empty_or_nonempty with h | ⟨z, hz, hzm⟩
    · rw [h]
      exact IsFaceOf.empty
    convert isFaceOf_argmax (convex_convexHull ℝ S) φ using 1
    ext x
    exact ⟨fun ⟨hx, hxm⟩ ↦ ⟨hx, fun y hy ↦ hxm ▸ hle y hy⟩,
      fun ⟨hx, hmax⟩ ↦ ⟨hx, le_antisymm (hle x hx) (hzm ▸ hmax z hz)⟩⟩
  refine ⟨hF, ?_⟩
  conv_lhs => rw [eq_convexHull_inter_of_finite hS hF]
  congr 1
  ext s
  exact ⟨fun ⟨hs, _, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨hs, subset_convexHull ℝ _ hs, h⟩⟩

/-- If `ℓ = c` on a finite set `T` and `c < ℓ a`, then `conv T` is the face of `conv (T ∪ {a})`
where `ℓ = c`. -/
private theorem level_insert {ℓ : Module.Dual ℝ E} {c : ℝ} {a : E} (hc : c < ℓ a) {T : Set E}
    (hT : T.Finite) (hTc : ∀ x ∈ T, ℓ x = c) :
    IsFaceOf {x ∈ convexHull ℝ (insert a T) | ℓ x = c} (convexHull ℝ (insert a T)) ∧
      {x ∈ convexHull ℝ (insert a T) | ℓ x = c} = convexHull ℝ T := by
  have hneg : ∀ U : Set E, {x ∈ U | (-ℓ) x = -c} = {x ∈ U | ℓ x = c} := fun U ↦ by
    ext x
    simp [neg_inj]
  obtain ⟨hF, heq⟩ := isFaceOf_level (hT.insert a) (-ℓ) (m := -c) (by
    rintro s (rfl | hs)
    · simp only [LinearMap.neg_apply, neg_le_neg_iff]
      exact hc.le
    · simp [hTc s hs])
  rw [hneg, hneg] at heq
  rw [hneg] at hF
  refine ⟨hF, heq.trans (congrArg _ ?_)⟩
  ext s
  refine ⟨fun ⟨hs, hsc⟩ ↦ ?_, fun hs ↦ ⟨mem_insert_of_mem a hs, hTc s hs⟩⟩
  rcases hs with rfl | hs
  · exact absurd hsc hc.ne'
  · exact hs

/-- `conv (insert a (conv T)) = conv (insert a T)`. -/
private theorem convexHull_insert_convexHull (a : E) (T : Set E) :
    convexHull ℝ (insert a (convexHull ℝ T)) = convexHull ℝ (insert a T) := by
  rw [insert_eq, insert_eq, convexHull_convexHull_union_right]

/-- The convex hull of a polytope and a point is a polytope. -/
private theorem polytopeSet_convexHull_insert {K : Set E} (hK : PolytopeSet K) (a : E) :
    PolytopeSet (convexHull ℝ (insert a K)) := by
  classical
  obtain ⟨S, rfl⟩ := hK
  exact ⟨insert a S, by rw [Finset.coe_insert, convexHull_insert_convexHull]⟩

/-- Adding a point outside the affine span of a nonempty polytope raises the dimension by one. -/
private theorem finrank_vectorSpan_convexHull_insert {K : Set E} (hK : PolytopeSet K)
    (hne : K.Nonempty) {a : E} (ha : a ∉ affineSpan ℝ K) :
    finrank ℝ (vectorSpan ℝ (convexHull ℝ (insert a K))) = finrank ℝ (vectorSpan ℝ K) + 1 := by
  have hv : vectorSpan ℝ (convexHull ℝ (insert a K)) = vectorSpan ℝ (insert a K) := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  have := (polytopeSet_convexHull_insert hK a).finiteDimensional_vectorSpan
  rw [hv] at this ⊢
  obtain ⟨k, hk⟩ := hne
  have hlt : vectorSpan ℝ K < vectorSpan ℝ (insert a K) := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ (subset_insert a K)) fun h ↦ ha ?_
    have hmem : a -ᵥ k ∈ vectorSpan ℝ K := by
      rw [h]
      exact vsub_mem_vectorSpan ℝ (mem_insert a K) (mem_insert_of_mem a hk)
    rw [← direction_affineSpan] at hmem
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hk) a).1 hmem
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := finrank_vectorSpan_insert_le_set ℝ K a
  omega

/-- A face whose underlying set is `conv (K ∪ {a})`, for a polytope `K` with `a ∉ aff K`, has rank
`rk K + 1`. -/
private theorem rank_eq_rank_add_one {P Q : Set E} {a : E} (F : Face P) (K : Face Q)
    (hK : PolytopeSet (K : Set E)) (ha : a ∉ affineSpan ℝ (K : Set E))
    (hF : (F : Set E) = convexHull ℝ (insert a (K : Set E))) : F.rank = K.rank + 1 := by
  have hFne : (F : Set E).Nonempty := ⟨a, hF ▸ subset_convexHull ℝ _ (mem_insert a _)⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one F hFne, hF]
  rcases (K : Set E).eq_empty_or_nonempty with hK0 | hKne
  · rw [(Face.rank_eq_zero_iff K).2 hK0, hK0, insert_empty_eq, convexHull_singleton,
      vectorSpan_singleton, finrank_bot]
  · rw [Face.rank_eq_finrank_vectorSpan_add_one K hKne,
      finrank_vectorSpan_convexHull_insert hK hKne ha]

/-! ### Pyramids -/

namespace IsPyramid

variable {X R : Set E} {a : E}

/-- A finite presentation of a pyramid: `R = conv S` and `X = conv (S ∪ {a})`. -/
private theorem exists_finite (h : IsPyramid X R a) :
    ∃ S : Set E, S.Finite ∧ R = convexHull ℝ S ∧ X = convexHull ℝ (insert a S) := by
  obtain ⟨S, hS⟩ := h.polytopeSet
  exact ⟨S, S.finite_toSet, hS, by rw [h.eq_convexHull, hS, convexHull_insert_convexHull]⟩

/-- A pyramid is a polytope. -/
theorem polytopeSet_self (h : IsPyramid X R a) : PolytopeSet X :=
  h.eq_convexHull ▸ polytopeSet_convexHull_insert h.polytopeSet a

/-- The base of a pyramid is a face of it: it is the face where
a functional constant on `R` and larger at `a` is minimal. -/
theorem isFaceOf (h : IsPyramid X R a) : IsFaceOf R X := by
  obtain ⟨S, hSf, hS, hX⟩ := h.exists_finite
  obtain ⟨ℓ, c, hℓ, hc⟩ := exists_dual_eq_lt_of_notMem_affineSpan h.notMem_affineSpan
  have hSR : S ⊆ R := hS ▸ subset_convexHull ℝ S
  obtain ⟨hF, heq⟩ := level_insert hc hSf fun x hx ↦ hℓ x (hSR hx)
  rw [heq, ← hX, ← hS] at hF
  exact hF

/-- For a face `K` of the base, `conv (K ∪ {a})` is a face of the pyramid. If `K = R^ψ`, it is the
face of `X` where `ψ + tℓ` is
maximal, for `ℓ` constant on `R` and larger at `a` and `t` chosen so that `a` is a maximizer. -/
theorem isFaceOf_convexHull_insert (h : IsPyramid X R a) {K : Set E} (hK : IsFaceOf K R) :
    IsFaceOf (convexHull ℝ (insert a K)) X := by
  obtain ⟨S, hSf, hS, hX⟩ := h.exists_finite
  obtain ⟨ℓ, c, hℓ, hc⟩ := exists_dual_eq_lt_of_notMem_affineSpan h.notMem_affineSpan
  have hSR : S ⊆ R := hS ▸ subset_convexHull ℝ S
  -- A functional `ψ` and a value `M` cutting `K ∩ S` out of `S`.
  obtain ⟨ψ, M, hψS, hψK⟩ : ∃ (ψ : Module.Dual ℝ E) (M : ℝ),
      (∀ s ∈ S, ψ s ≤ M) ∧ ∀ s ∈ S, (ψ s = M ↔ s ∈ K) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    obtain ⟨ψ, hψ⟩ := hK.exists_eq_argmax h.polytopeSet hne
    obtain ⟨k, hk⟩ := hne
    rw [hψ] at hk
    refine ⟨ψ, ψ k, fun s hs ↦ hk.2 s (hSR hs), fun s hs ↦ ?_⟩
    rw [hψ]
    exact ⟨fun e ↦ ⟨hSR hs, fun y hy ↦ e ▸ hk.2 y hy⟩,
      fun hsK ↦ le_antisymm (hk.2 s (hSR hs)) (hsK.2 k hk.1)⟩
  set t := (M - ψ a) / (ℓ a - c)
  have ht : ψ a + t * ℓ a = M + t * c := by
    have h1 : t * (ℓ a - c) = M - ψ a := div_mul_cancel₀ _ (sub_ne_zero.2 hc.ne')
    linear_combination h1
  have hφ : ∀ x, (ψ + t • ℓ) x = ψ x + t * ℓ x := fun x ↦ by simp
  obtain ⟨hF, heq⟩ := isFaceOf_level (hSf.insert a) (ψ + t • ℓ) (m := M + t * c) (by
    rintro s (rfl | hs)
    · rw [hφ, ht]
    · rw [hφ, hℓ s (hSR hs)]
      linarith [hψS s hs])
  have hlev : {s ∈ insert a S | (ψ + t • ℓ) s = M + t * c} = insert a (S ∩ K) := by
    ext s
    refine ⟨fun ⟨hs, he⟩ ↦ ?_, fun hs ↦ ?_⟩
    · rcases hs with rfl | hs
      · exact mem_insert s _
      · rw [hφ, hℓ s (hSR hs)] at he
        exact mem_insert_of_mem a ⟨hs, (hψK s hs).1 (by linarith)⟩
    · rcases hs with rfl | ⟨hs, hsK⟩
      · exact ⟨mem_insert s S, by rw [hφ, ht]⟩
      · exact ⟨mem_insert_of_mem a hs, by rw [hφ, hℓ s (hSR hs), (hψK s hs).2 hsK]⟩
  have hK' : K = convexHull ℝ (S ∩ K) := eq_convexHull_inter_of_finite hSf (hS ▸ hK)
  rw [heq, hlev, ← convexHull_insert_convexHull, ← hK', ← hX] at hF
  exact hF

/-- For a face `K` of the base, `conv (K ∪ {a})` meets the base in `K`. -/
theorem convexHull_insert_inter (h : IsPyramid X R a) {K : Set E} (hK : IsFaceOf K R) :
    convexHull ℝ (insert a K) ∩ R = K := by
  obtain ⟨S, hSf, hS, -⟩ := h.exists_finite
  obtain ⟨ℓ, c, hℓ, hc⟩ := exists_dual_eq_lt_of_notMem_affineSpan h.notMem_affineSpan
  have hSR : S ⊆ R := hS ▸ subset_convexHull ℝ S
  have hK' : K = convexHull ℝ (S ∩ K) := eq_convexHull_inter_of_finite hSf (hS ▸ hK)
  refine Subset.antisymm (fun x ⟨hx, hxR⟩ ↦ ?_)
    fun x hx ↦ ⟨subset_convexHull ℝ _ (mem_insert_of_mem a hx), hK.isExtreme.subset hx⟩
  obtain ⟨-, heq⟩ := level_insert hc (hSf.subset inter_subset_left)
    fun y hy ↦ hℓ y (hSR hy.1)
  rw [hK', convexHull_insert_convexHull] at hx
  rw [hK', ← heq]
  exact ⟨hx, hℓ x hxR⟩

/-- A face of the pyramid is the convex hull of the points of `S ∪ {a}` it contains, for a finite
`S` with `R = conv S`; a face avoiding the apex lies in the base. -/
theorem subset_of_notMem (h : IsPyramid X R a) {G : Set E} (hG : IsFaceOf G X) (ha : a ∉ G) :
    G ⊆ R := by
  obtain ⟨S, hSf, hS, hX⟩ := h.exists_finite
  rw [eq_convexHull_inter_of_finite (F := G) (hSf.insert a) (hX ▸ hG), hS]
  refine convexHull_mono fun s ⟨hs, hsG⟩ ↦ ?_
  rcases hs with rfl | hs
  · exact absurd hsG ha
  · exact hs

/-- A face of the pyramid through the apex is the convex hull of the apex and its intersection
with the base. -/
theorem eq_convexHull_insert_inter (h : IsPyramid X R a) {G : Set E} (hG : IsFaceOf G X)
    (ha : a ∈ G) : G = convexHull ℝ (insert a (G ∩ R)) := by
  obtain ⟨S, hSf, hS, hX⟩ := h.exists_finite
  have hSR : S ⊆ R := hS ▸ subset_convexHull ℝ S
  refine Subset.antisymm ?_ (convexHull_min (insert_subset ha inter_subset_left) hG.convex)
  conv_lhs => rw [eq_convexHull_inter_of_finite (F := G) (hSf.insert a) (hX ▸ hG)]
  refine convexHull_mono fun s ⟨hs, hsG⟩ ↦ ?_
  rcases hs with rfl | hs
  · exact mem_insert s _
  · exact mem_insert_of_mem a ⟨hsG, hSR hs⟩

/-- The vertices of a pyramid are the vertices of the base and the apex. -/
theorem extremePoints_eq (h : IsPyramid X R a) :
    Set.extremePoints ℝ X = insert a (Set.extremePoints ℝ R) := by
  have hRX := h.isFaceOf
  refine Subset.antisymm (fun v hv ↦ ?_) (insert_subset ?_ fun v hv ↦ ?_)
  · have hv' : v ∈ insert a R := by
      rw [h.eq_convexHull] at hv
      exact extremePoints_convexHull_subset hv
    rcases hv' with rfl | hvR
    · exact mem_insert v _
    · exact mem_insert_of_mem a (hRX.extremePoints_eq ▸ ⟨hvR, hv⟩)
  · have hF := h.isFaceOf_convexHull_insert (IsFaceOf.empty (P := R))
    rw [insert_empty_eq, convexHull_singleton] at hF
    have h1 := hF.extremePoints_eq
    rw [extremePoints_singleton] at h1
    exact (h1.subset (mem_singleton a)).2
  · rw [hRX.extremePoints_eq] at hv
    exact hv.2

/-- The dimension of a pyramid over a nonempty base is one more than that of the base. For `R = ∅`
both dimensions are `0`. -/
theorem finrank_vectorSpan (h : IsPyramid X R a) (hR : R.Nonempty) :
    finrank ℝ (vectorSpan ℝ X) = finrank ℝ (vectorSpan ℝ R) + 1 := by
  rw [h.eq_convexHull]
  exact finrank_vectorSpan_convexHull_insert h.polytopeSet hR h.notMem_affineSpan

/-- The faces of a pyramid: `G ↦ (G ∩ R, [a ∈ G])` is an order
isomorphism `Face X ≃o Face R × Bool` (product order), and `rk G = rk (G ∩ R) + [a ∈ G]`. The
inverse sends `(K, false)` to `K` and `(K, true)` to `conv (K ∪ {a})`. -/
theorem exists_orderIso (h : IsPyramid X R a) :
    ∃ e : Face X ≃o Face R × Bool, ∀ G : Face X,
      ((e G).1 : Set E) = (G : Set E) ∩ R ∧ ((e G).2 = true ↔ a ∈ (G : Set E)) ∧
        G.rank = (e G).1.rank + (if (e G).2 then 1 else 0) := by
  classical
  have haR : a ∉ R := fun haR ↦ h.notMem_affineSpan (subset_affineSpan ℝ R haR)
  let f : Face X → Face R × Bool := fun G ↦
    (⟨(G : Set E) ∩ R, (G.isFaceOf.inter h.isFaceOf).of_subset h.isFaceOf inter_subset_right⟩,
      decide (a ∈ (G : Set E)))
  let g : Face R × Bool → Face X := fun p ↦
    cond p.2 ⟨convexHull ℝ (insert a (p.1 : Set E)), h.isFaceOf_convexHull_insert p.1.isFaceOf⟩
      ⟨p.1, p.1.isFaceOf.trans h.isFaceOf⟩
  have hfg : ∀ p, f (g p) = p := by
    rintro ⟨K, _ | _⟩
    · refine Prod.ext (SetLike.coe_injective ?_) ?_
      · exact inter_eq_left.2 K.isFaceOf.isExtreme.subset
      · exact decide_eq_false fun haK ↦ haR (K.isFaceOf.isExtreme.subset haK)
    · refine Prod.ext (SetLike.coe_injective (h.convexHull_insert_inter K.isFaceOf)) ?_
      exact decide_eq_true (subset_convexHull ℝ _ (mem_insert a _))
  have hgf : ∀ G, g (f G) = G := by
    intro G
    apply SetLike.coe_injective
    by_cases ha : a ∈ (G : Set E)
    · simp only [f, g, decide_eq_true ha, Bool.cond_true]
      exact (h.eq_convexHull_insert_inter G.isFaceOf ha).symm
    · simp only [f, g, decide_eq_false ha, Bool.cond_false]
      exact inter_eq_left.2 (h.subset_of_notMem G.isFaceOf ha)
  have hf : Monotone f := fun G G' hGG' ↦ by
    have hs : (G : Set E) ⊆ G' := hGG'
    refine Prod.mk_le_mk.2 ⟨fun x hx ↦ ⟨hs hx.1, hx.2⟩, Bool.le_iff_imp.2 fun hb ↦ ?_⟩
    exact decide_eq_true (hs (of_decide_eq_true hb))
  have hg : Monotone g := by
    rintro ⟨K, b⟩ ⟨K', b'⟩ hp
    obtain ⟨hKK', hbb'⟩ := Prod.mk_le_mk.1 hp
    have hs : (K : Set E) ⊆ K' := hKK'
    cases b <;> cases b'
    · exact hs
    · change (K : Set E) ⊆ convexHull ℝ (insert a (K' : Set E))
      exact fun x hx ↦ subset_convexHull ℝ _ (mem_insert_of_mem a (hs hx))
    · exact absurd hbb' (by decide)
    · change convexHull ℝ (insert a (K : Set E)) ⊆ convexHull ℝ (insert a (K' : Set E))
      exact convexHull_mono (insert_subset_insert hs)
  refine ⟨Equiv.toOrderIso ⟨f, g, hgf, hfg⟩ hf hg, fun G ↦ ⟨rfl, decide_eq_true_iff, ?_⟩⟩
  change G.rank = (f G).1.rank + (if (f G).2 then 1 else 0)
  by_cases ha : a ∈ (G : Set E)
  · have hb : (f G).2 = true := decide_eq_true ha
    simp only [hb, ↓reduceIte]
    exact rank_eq_rank_add_one G (f G).1 ((f G).1.isFaceOf.polytopeSet h.polytopeSet)
      (fun h' ↦ h.notMem_affineSpan (affineSpan_mono ℝ inter_subset_right h'))
      (h.eq_convexHull_insert_inter G.isFaceOf ha)
  · have hb : (f G).2 = false := decide_eq_false ha
    simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact Face.rank_eq_of_coe_eq (inter_eq_left.2 (h.subset_of_notMem G.isFaceOf ha)).symm

/-- The base is the only facet of a pyramid not containing the apex. Facets are the faces of rank
`dim X`. -/
theorem eq_of_rank_eq_of_notMem (h : IsPyramid X R a) (G : Face X)
    (hG : G.rank = finrank ℝ (vectorSpan ℝ X)) (ha : a ∉ (G : Set E)) : (G : Set E) = R := by
  have hGR := h.subset_of_notMem G.isFaceOf ha
  rcases R.eq_empty_or_nonempty with hR0 | hR
  · rw [hR0] at hGR ⊢
    exact subset_empty_iff.1 hGR
  let T : Face X := ⟨R, h.isFaceOf⟩
  have hT : T.rank = finrank ℝ (vectorSpan ℝ X) := by
    rw [h.finrank_vectorSpan hR]
    exact Face.rank_eq_finrank_vectorSpan_add_one T hR
  have hle : G ≤ T := hGR
  by_contra hne
  have hlt : G < T :=
    lt_of_le_of_ne hle fun e ↦ hne (congrArg (fun F : Face X ↦ (F : Set E)) e)
  have := Face.rank_strictMono h.polytopeSet_self hlt
  omega

/-- A pyramid over a nonempty base has one more facet than its base: its facets are `R` and the
pyramids over the facets of `R`. For `R = ∅`
the pyramid `{a}` has one facet, `∅`, and so does `R`. -/
theorem natCard_facets (h : IsPyramid X R a) (hR : R.Nonempty) :
    Nat.card {G : Face X // G.rank = finrank ℝ (vectorSpan ℝ X)} =
      Nat.card {K : Face R // K.rank = finrank ℝ (vectorSpan ℝ R)} + 1 := by
  have := h.polytopeSet.finite_face
  obtain ⟨e, he⟩ := h.exists_orderIso
  rw [h.finrank_vectorSpan hR]
  set d := finrank ℝ (vectorSpan ℝ R)
  let T : Face R := ⟨R, IsFaceOf.self h.polytopeSet.convex⟩
  have hT : ∀ K : Face R, K.rank = d + 1 → K = T := fun K hK ↦
    SetLike.coe_injective ((Face.coe_eq_iff_rank_eq h.polytopeSet hR K).2 hK)
  have hTr : T.rank = d + 1 := Face.rank_eq_finrank_vectorSpan_add_one T hR
  let φ : {p : Face R × Bool // p.1.rank + (if p.2 then 1 else 0) = d + 1} ≃
      Option {K : Face R // K.rank = d} :=
    { toFun := fun p ↦ match p with
        | ⟨(K, true), hp⟩ => some ⟨K, by simpa using hp⟩
        | ⟨(_, false), _⟩ => none
      invFun := fun o ↦ match o with
        | none => ⟨(T, false), by simpa using hTr⟩
        | some K => ⟨(K.val, true), by simpa using K.property⟩
      left_inv := by
        rintro ⟨⟨K, _ | _⟩, hp⟩
        · obtain rfl : K = T := hT K (by simpa using hp)
          rfl
        · rfl
      right_inv := by
        rintro (_ | K) <;> rfl }
  rw [← Finite.card_option]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv fun G ↦ by rw [(he G).2.2]; exact Iff.rfl).trans φ)

end IsPyramid

end KalaiD5
