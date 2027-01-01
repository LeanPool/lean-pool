/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.FullNormalForm

/-!
# Mixed faces of the two-base hull

For sets `A B : Set H` in a real vector space, the two-base hull is
`twoBaseHull A B = conv ((A × {1}) ∪ ((-B) × {-1}))`; the polytope `Q'` of the full-facet setting is
`twoBaseHull F₀ F₀`, which is definitionally the expression used in `FullNormalForm.lean`. For a
set `X` (a face of `D = A - A`), `diffLeft A X = α(X)` and `diffRight A X = β(X)` are the sets of
first and second terms of decompositions `a - b ∈ X`, and `μ X = twoBaseHull α(X) β(X)`. For a set
`G ⊆ H × ℝ`, `mixedDiff G = ν(G) = {a - b | (a, 1) ∈ G, (-b, -1) ∈ G}`. A face `G` of `Q'` is
*mixed* when it meets both bases; this is written inline as
`(G ∩ A ×ˢ {1}).Nonempty ∧ (G ∩ (-A) ×ˢ {-1}).Nonempty`. Support faces are written inline as
`{x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}`, as in `DifferenceBody.lean`.

* (a) `PolytopeSet.argmax_twoBaseHull`: for `a ∈ A^ℓ`, `b ∈ A^(-ℓ)` and
  `τ = -(ℓ a + ℓ b) / 2 = t_ℓ`, the support face of `Q'` for `λ (h, t) = ℓ h + τ t` is
  `μ ((A - A)^ℓ)`. `PolytopeSet.isMixed_twoBaseHull_diff`: `μ X` meets both bases.
* (b) `PolytopeSet.isFaceOf_twoBaseHull_diff`, `PolytopeSet.mixedDiff_twoBaseHull_diff`,
  `PolytopeSet.exists_eq_twoBaseHull_diff`: `μ` maps nonempty faces of `D` to mixed faces of `Q'`,
  `ν ∘ μ = id`, and every mixed face is `μ (ν G)` with `ν G` a nonempty face of `D`.
* (c) `PolytopeSet.finrank_vectorSpan_twoBaseHull_diff`: `dim μ X = dim X + 1`;
  `PolytopeSet.twoBaseHull_diff_self`: `μ D = Q'`.
* (d) `PolytopeSet.subset_or_subset_of_not_mixed`: a nonempty face of `Q'` that is not mixed lies
  in exactly one base; `isFaceOf_twoBaseHull_iff_of_subset_top`,
  `isFaceOf_twoBaseHull_iff_of_subset_bot`: the faces of `Q'` inside a base are the faces of that
  base.

`μ` is combinatorial data, not a geometric equivalence. Faces are the geometric `IsFaceOf`, and
dimensions are `finrank` of `vectorSpan` (the rank is this plus one by
`Face.rank_eq_finrank_vectorSpan_add_one`). Everything holds for an arbitrary polytope `A` in an
arbitrary real vector space; no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-! ### Definitions -/

/-- The two-base hull `conv ((A × {1}) ∪ ((-B) × {-1}))` in `H × ℝ`. The polytope `Q'` of the
full-facet setting is `twoBaseHull F₀ F₀`, and
for `A = α(X)`, `B = β(X)` this is `μ(X)`. -/
def twoBaseHull (A B : Set H) : Set (H × ℝ) :=
  convexHull ℝ ((A ×ˢ {1}) ∪ ((-B) ×ˢ {-1}))

/-- `α(X) = {a ∈ A | ∃ b ∈ A, a - b ∈ X}`: the first terms of decompositions of points of `X` as
differences of points of `A`. -/
def diffLeft (A X : Set H) : Set H :=
  {a ∈ A | ∃ b ∈ A, a - b ∈ X}

/-- `β(X) = {b ∈ A | ∃ a ∈ A, a - b ∈ X}`: the second terms of decompositions of points of `X` as
differences of points of `A`. -/
def diffRight (A X : Set H) : Set H :=
  {b ∈ A | ∃ a ∈ A, a - b ∈ X}

/-- `ν(G) = {a - b | (a, 1) ∈ G, (-b, -1) ∈ G}` for `G ⊆ H × ℝ`. -/
def mixedDiff (G : Set (H × ℝ)) : Set H :=
  {x | ∃ a b, (a, 1) ∈ G ∧ (-b, -1) ∈ G ∧ x = a - b}

/-! ### Level sets of convex hulls -/

section Level

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `ψ ≤ M` on `S`, a point of `conv S` where `ψ = M` is a convex combination of points of `S`
where `ψ = M`: in a convex combination with value `M`, every point with positive weight has
value `M`. -/
theorem mem_convexHull_level {S : Set E} {ψ : Module.Dual ℝ E} {M : ℝ}
    (hS : ∀ s ∈ S, ψ s ≤ M) {x : E} (hx : x ∈ convexHull ℝ S) (hxM : ψ x = M) :
    x ∈ convexHull ℝ {s ∈ S | ψ s = M} := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hzS, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hsum : ∑ i, w i * (M - ψ (z i)) = 0 := by
    simp only [map_sum, map_smul, smul_eq_mul] at hxM
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hxM, sub_self]
  have hz : ∀ i, w i ≠ 0 → ψ (z i) = M := fun i hi ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw0 i) (sub_nonneg.2 (hS _ (hzS i)))).1 hsum i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hi
    · linarith
  rw [← Finset.centerMass_eq_of_sum_1 _ _ hw1, ← Finset.centerMass_filter_ne_zero]
  refine Finset.centerMass_mem_convexHull _ (fun i _ ↦ hw0 i) ?_
    fun i hi ↦ ⟨hzS i, hz i (Finset.mem_filter.1 hi).2⟩
  rw [Finset.sum_filter_ne_zero, hw1]
  exact one_pos

/-- If `ψ ≤ M` on `S` with equality at some point of `S`, the support face of `conv S` for `ψ` is
the convex hull of the points of `S` where `ψ = M`. -/
private theorem argmax_convexHull_eq {S : Set E} {ψ : Module.Dual ℝ E} {M : ℝ}
    (hS : ∀ s ∈ S, ψ s ≤ M) {s₀ : E} (hs₀ : s₀ ∈ S) (hs₀M : ψ s₀ = M) :
    {x ∈ convexHull ℝ S | ∀ y ∈ convexHull ℝ S, ψ y ≤ ψ x} = convexHull ℝ {s ∈ S | ψ s = M} := by
  have hle : ∀ y ∈ convexHull ℝ S, ψ y ≤ M :=
    fun y hy ↦ convexHull_min (show S ⊆ {x | ψ x ≤ M} from hS)
      (convex_halfSpace_le ψ.isLinear M) hy
  ext x
  refine ⟨fun ⟨hx, hmax⟩ ↦ mem_convexHull_level hS hx ?_, fun hx ↦ ⟨?_, fun y hy ↦ ?_⟩⟩
  · exact le_antisymm (hle x hx) (hs₀M ▸ hmax s₀ (subset_convexHull ℝ S hs₀))
  · exact convexHull_mono (sep_subset S _) hx
  · have : ψ x = M := convexHull_min (s := {s ∈ S | ψ s = M}) (fun _ hs ↦ hs.2)
      (convex_hyperplane ψ.isLinear M) hx
    rw [this]
    exact hle y hy

/-- A nonempty face of a polytope `conv S` (with `S` arbitrary) lies in the convex hull of the
points of `S` it contains. -/
private theorem subset_convexHull_inter_of_isFaceOf {S G : Set E}
    (hP : PolytopeSet (convexHull ℝ S)) (hG : IsFaceOf G (convexHull ℝ S)) :
    G ⊆ convexHull ℝ (S ∩ G) := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  obtain ⟨ψ, rfl⟩ := hG.exists_eq_argmax hP hne
  obtain ⟨g, hgS, hg⟩ := hne
  have hS : ∀ s ∈ S, ψ s ≤ ψ g := fun s hs ↦ hg s (subset_convexHull ℝ S hs)
  intro x ⟨hxS, hx⟩
  refine convexHull_mono ?_ (mem_convexHull_level hS hxS (le_antisymm (hg x hxS) (hx g hgS)))
  rintro s ⟨hs, hsg⟩
  exact ⟨hs, subset_convexHull ℝ S hs, fun y hy ↦ hsg ▸ hg y hy⟩

end Level

/-! ### Slices and polytopality of the two-base hull -/

section Slices

variable {A B : Set H}

/-- The top slice of a two-base hull of convex sets is the top base:
`(x, 1) ∈ conv ((A × {1}) ∪ ((-B) × {-1}))` iff `x ∈ A`. -/
theorem mk_one_mem_twoBaseHull_iff (hA : Convex ℝ A) (B : Set H) {x : H} :
    (x, (1 : ℝ)) ∈ twoBaseHull A B ↔ x ∈ A := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_convexHull ℝ _ (Or.inl ⟨hx, rfl⟩)⟩
  have hS : ∀ s ∈ (A ×ˢ {(1 : ℝ)}) ∪ ((-B) ×ˢ {-1}), LinearMap.snd ℝ H ℝ s ≤ 1 := by
    rintro ⟨_, t⟩ (⟨_, ht⟩ | ⟨_, ht⟩) <;> simp only [mem_singleton_iff] at ht <;> simp [ht]
  have h := mem_convexHull_level hS hx rfl
  have hsub : {s ∈ (A ×ˢ {(1 : ℝ)}) ∪ ((-B) ×ˢ {-1}) | LinearMap.snd ℝ H ℝ s = 1} ⊆
      A ×ˢ {(1 : ℝ)} := by
    rintro ⟨_, t⟩ ⟨⟨hs, ht⟩ | ⟨_, ht⟩, h1⟩
    · exact ⟨hs, ht⟩
    · simp only [mem_singleton_iff] at ht
      simp only [LinearMap.snd_apply, ht] at h1
      norm_num at h1
  exact (((hA.prod (convex_singleton (1 : ℝ))).convexHull_eq ▸ convexHull_mono hsub h) :
    (x, (1 : ℝ)) ∈ A ×ˢ {(1 : ℝ)}).1

/-- The bottom slice of a two-base hull of convex sets is the bottom base:
`(-y, -1) ∈ conv ((A × {1}) ∪ ((-B) × {-1}))` iff `y ∈ B`. -/
theorem neg_mk_neg_one_mem_twoBaseHull_iff (A : Set H) (hB : Convex ℝ B) {y : H} :
    (-y, (-1 : ℝ)) ∈ twoBaseHull A B ↔ y ∈ B := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ subset_convexHull ℝ _ (Or.inr ⟨by simpa using hy, rfl⟩)⟩
  have hS : ∀ s ∈ (A ×ˢ {(1 : ℝ)}) ∪ ((-B) ×ˢ {-1}), (-LinearMap.snd ℝ H ℝ) s ≤ 1 := by
    rintro ⟨_, t⟩ (⟨_, ht⟩ | ⟨_, ht⟩) <;> simp only [mem_singleton_iff] at ht <;> simp [ht]
  have h := mem_convexHull_level hS hy (by simp)
  have hsub : {s ∈ (A ×ˢ {(1 : ℝ)}) ∪ ((-B) ×ˢ {-1}) | (-LinearMap.snd ℝ H ℝ) s = 1} ⊆
      (-B) ×ˢ {(-1 : ℝ)} := by
    rintro ⟨_, t⟩ ⟨⟨_, ht⟩ | ⟨hs, ht⟩, h1⟩
    · simp only [mem_singleton_iff] at ht
      simp only [LinearMap.neg_apply, LinearMap.snd_apply, ht] at h1
      norm_num at h1
    · exact ⟨hs, ht⟩
  have := (((hB.neg.prod (convex_singleton (-1 : ℝ))).convexHull_eq ▸ convexHull_mono hsub h) :
    (-y, (-1 : ℝ)) ∈ (-B) ×ˢ {(-1 : ℝ)}).1
  simpa using this

/-- `ν` inverts the two-base hull of convex sets: `ν (conv ((A × {1}) ∪ ((-B) × {-1}))) = A - B`. -/
theorem mixedDiff_twoBaseHull (hA : Convex ℝ A) (hB : Convex ℝ B) :
    mixedDiff (twoBaseHull A B) = A - B := by
  ext x
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, (mk_one_mem_twoBaseHull_iff hA B).1 ha, b,
      (neg_mk_neg_one_mem_twoBaseHull_iff A hB).1 hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, (mk_one_mem_twoBaseHull_iff hA B).2 ha,
      (neg_mk_neg_one_mem_twoBaseHull_iff A hB).2 hb, rfl⟩

/-- The two-base hull of two polytopes is a polytope. -/
theorem PolytopeSet.polytopeSet_twoBaseHull (hA : PolytopeSet A) (hB : PolytopeSet B) :
    PolytopeSet (twoBaseHull A B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  have hfin : ((S : Set H) ×ˢ {(1 : ℝ)} ∪ (-(T : Set H)) ×ˢ {-1}).Finite :=
    (S.finite_toSet.prod (finite_singleton _)).union
      (T.finite_toSet.neg.prod (finite_singleton _))
  refine ⟨hfin.toFinset, ?_⟩
  have hprod : ∀ (U : Set H) (r : ℝ), convexHull ℝ U ×ˢ {r} = convexHull ℝ (U ×ˢ {r}) :=
    fun U r ↦ by rw [convexHull_prod, convexHull_singleton]
  rw [hfin.coe_toFinset, twoBaseHull, ← convexHull_neg, hprod, hprod,
    convexHull_convexHull_union_left, convexHull_convexHull_union_right]

end Slices

/-! ### (a) Support faces of the two-base hull -/

section Argmax

variable {A : Set H} {ℓ : Module.Dual ℝ H} {a b : H}

/-- If `b` maximizes `-ℓ` on `A`, then `α((A - A)^ℓ) = A^ℓ`. -/
private theorem diffLeft_argmax_sub (hb : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x}) :
    diffLeft A {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} = {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := by
  ext a'
  refine ⟨fun ⟨ha', b', hb', _, hmax⟩ ↦ ⟨ha', fun y hy ↦ ?_⟩, fun ⟨ha', hmax⟩ ↦ ?_⟩
  · simpa using hmax (y - b') (sub_mem_sub hy hb')
  · refine ⟨ha', b, hb.1, sub_mem_sub ha' hb.1, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have := hb.2 z hz
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    simp only [map_sub]
    linarith [hmax y hy]

/-- If `a` maximizes `ℓ` on `A`, then `β((A - A)^ℓ) = A^(-ℓ)`. -/
private theorem diffRight_argmax_sub (ha : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}) :
    diffRight A {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} =
      {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by
  ext b'
  refine ⟨fun ⟨hb', a', ha', _, hmax⟩ ↦ ⟨hb', fun y hy ↦ ?_⟩, fun ⟨hb', hmax⟩ ↦ ?_⟩
  · have := hmax (a' - y) (sub_mem_sub ha' hy)
    simp only [map_sub] at this
    simp only [LinearMap.neg_apply, neg_le_neg_iff]
    linarith
  · refine ⟨hb', a, ha.1, sub_mem_sub ha.1 hb', ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have := hmax z hz
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    simp only [map_sub]
    linarith [ha.2 y hy]

/-- The support face of `Q' = twoBaseHull A A` for `λ (h, t) = ℓ h + τ t`, with
`τ = -(ℓ a + ℓ b) / 2` for `a ∈ A^ℓ` and `b ∈ A^(-ℓ)`, is `twoBaseHull A^ℓ A^(-ℓ)`. -/
private theorem argmax_twoBaseHull_eq (ha : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x})
    (hb : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x}) :
    {z ∈ twoBaseHull A A | ∀ y ∈ twoBaseHull A A,
        (ℓ ∘ₗ LinearMap.fst ℝ H ℝ + (-(ℓ a + ℓ b) / 2) • LinearMap.snd ℝ H ℝ) y ≤
          (ℓ ∘ₗ LinearMap.fst ℝ H ℝ + (-(ℓ a + ℓ b) / 2) • LinearMap.snd ℝ H ℝ) z} =
      twoBaseHull {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by
  have hbmax : ∀ y ∈ A, ℓ b ≤ ℓ y := fun y hy ↦ by
    have := hb.2 y hy
    simpa using this
  refine argmax_convexHull_eq (M := (ℓ a - ℓ b) / 2) ?_ (s₀ := (a, 1)) (Or.inl ⟨ha.1, rfl⟩)
    (by simp; ring) |>.trans ?_
  · rintro ⟨h, t⟩ (⟨hh, ht⟩ | ⟨hh, ht⟩) <;> simp only [mem_singleton_iff] at ht <;>
      simp only [ht, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
    · linarith [ha.2 h hh]
    · have := hbmax (-h) hh
      simp only [map_neg] at this
      linarith
  · congr 1
    ext ⟨h, t⟩
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, mem_ofPred_eq, mem_union, mem_prod,
      mem_singleton_iff, mem_neg, LinearMap.neg_apply, map_neg]
    constructor
    · rintro ⟨⟨hh, rfl⟩ | ⟨hh, rfl⟩, hM⟩
      · refine Or.inl ⟨⟨hh, fun y hy ↦ ?_⟩, rfl⟩
        linarith [ha.2 y hy]
      · refine Or.inr ⟨⟨hh, fun y hy ↦ ?_⟩, rfl⟩
        linarith [hbmax y hy]
    · rintro (⟨⟨hh, hmax⟩, rfl⟩ | ⟨⟨hh, hmax⟩, rfl⟩)
      · refine ⟨Or.inl ⟨hh, rfl⟩, ?_⟩
        linarith [hmax a ha.1, ha.2 h hh]
      · refine ⟨Or.inr ⟨hh, rfl⟩, ?_⟩
        linarith [hmax b hb.1, hbmax (-h) hh, map_neg ℓ h]

/-- The support face of `Q' = twoBaseHull A A` for `λ (h, t) = ℓ h + τ t` is
`μ((A - A)^ℓ) = twoBaseHull α((A - A)^ℓ) β((A - A)^ℓ)`. Here
`a ∈ A^ℓ`, `b ∈ A^(-ℓ)` and `τ = -(ℓ a + ℓ b) / 2`, which is
`t_ℓ = (h_A(-ℓ) - h_A(ℓ)) / 2`: the two maxima of `λ` on the bases are then both
`(ℓ a - ℓ b) / 2`. No polytope hypothesis is needed once the maximizers `a` and `b` are given. -/
theorem PolytopeSet.argmax_twoBaseHull (ℓ : Module.Dual ℝ H) {a b : H}
    (ha : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}) (hb : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x}) :
    {z ∈ twoBaseHull A A | ∀ y ∈ twoBaseHull A A,
        (ℓ ∘ₗ LinearMap.fst ℝ H ℝ + (-(ℓ a + ℓ b) / 2) • LinearMap.snd ℝ H ℝ) y ≤
          (ℓ ∘ₗ LinearMap.fst ℝ H ℝ + (-(ℓ a + ℓ b) / 2) • LinearMap.snd ℝ H ℝ) z} =
      twoBaseHull (diffLeft A {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x})
        (diffRight A {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x}) := by
  rw [diffLeft_argmax_sub hb, diffRight_argmax_sub ha]
  exact argmax_twoBaseHull_eq ha hb

/-- `μ X` is mixed for every nonempty face `X` of `A - A`: a point
`a - b ∈ X` gives `(a, 1)` and `(-b, -1)` in `μ X`. Only `X ⊆ A - A` is used. -/
theorem PolytopeSet.isMixed_twoBaseHull_diff {X : Set H} (hX : IsFaceOf X (A - A))
    (hne : X.Nonempty) :
    (twoBaseHull (diffLeft A X) (diffRight A X) ∩ A ×ˢ {1}).Nonempty ∧
      (twoBaseHull (diffLeft A X) (diffRight A X) ∩ (-A) ×ˢ {-1}).Nonempty := by
  obtain ⟨_, hx⟩ := hne
  obtain ⟨a, ha, b, hb, rfl⟩ := hX.isExtreme.subset hx
  exact ⟨⟨(a, 1), subset_convexHull ℝ _ (Or.inl ⟨⟨ha, b, hb, hx⟩, rfl⟩), ha, rfl⟩,
    ⟨(-b, -1), subset_convexHull ℝ _ (Or.inr ⟨by simpa using ⟨hb, a, ha, hx⟩, rfl⟩),
      by simpa using hb, rfl⟩⟩

end Argmax

/-! ### (b) `μ` and `ν` between nonempty faces of `D` and mixed faces of `Q'` -/

section Bijection

variable {A : Set H}

/-- `μ X` is a face of `Q'` for every nonempty face `X` of `D = A - A`: writing `X = D^ℓ`, it is
the support face of `Q'` from (a). -/
theorem PolytopeSet.isFaceOf_twoBaseHull_diff (hA : PolytopeSet A) {X : Set H}
    (hX : IsFaceOf X (A - A)) (hne : X.Nonempty) :
    IsFaceOf (twoBaseHull (diffLeft A X) (diffRight A X)) (twoBaseHull A A) := by
  obtain ⟨ℓ, rfl⟩ := hX.exists_eq_argmax (hA.sub hA) hne
  obtain ⟨_, ⟨a₀, ha₀, -⟩, -⟩ := hne
  obtain ⟨a, ha⟩ := hA.argmax_nonempty ⟨a₀, ha₀⟩ ℓ
  obtain ⟨b, hb⟩ := hA.argmax_nonempty ⟨a₀, ha₀⟩ (-ℓ)
  rw [← PolytopeSet.argmax_twoBaseHull ℓ ha hb]
  exact isFaceOf_argmax (convex_convexHull ℝ _) _

/-- `ν (μ X) = X` for every nonempty face `X` of `D = A - A`:
the slices of `μ X` at heights `1` and `-1` are `α(X)` and `β(X)`, which are convex, and
`X = α(X) - β(X)` (`PolytopeSet.exists_argmax_of_isFaceOf_sub_self`). In particular `μ` is
injective on nonempty faces of `D`. -/
theorem PolytopeSet.mixedDiff_twoBaseHull_diff (hA : PolytopeSet A) {X : Set H}
    (hX : IsFaceOf X (A - A)) (hne : X.Nonempty) :
    mixedDiff (twoBaseHull (diffLeft A X) (diffRight A X)) = X := by
  obtain ⟨ℓ, -, hα, hβ, hXαβ⟩ := hA.exists_argmax_of_isFaceOf_sub_self hX hne
  have hαc : Convex ℝ (diffLeft A X) := by
    rw [diffLeft, hα]
    exact (isFaceOf_argmax hA.convex ℓ).convex
  have hβc : Convex ℝ (diffRight A X) := by
    rw [diffRight, hβ]
    exact (isFaceOf_argmax hA.convex (-ℓ)).convex
  rw [mixedDiff_twoBaseHull hαc hβc]
  exact hXαβ.symm

/-- Every mixed face `G` of `Q' = twoBaseHull A A` is `μ (ν G)`, where `ν G` is a nonempty face of
`D = A - A`. Write `G = Q'^λ` with `λ (h, t) = ℓ h + τ t`; a
point `(a, 1)` of `G` maximizes `λ` on the top base, so `a ∈ A^ℓ`, a point `(-b, -1)` of `G` gives
`b ∈ A^(-ℓ)`, and both values equal the maximum, so `τ = -(ℓ a + ℓ b) / 2` and (a) applies. With
`isFaceOf_twoBaseHull_diff` and `mixedDiff_twoBaseHull_diff`, `μ` is a bijection from the nonempty
faces of `D` onto the mixed faces of `Q'`, with inverse `ν`. -/
theorem PolytopeSet.exists_eq_twoBaseHull_diff (hA : PolytopeSet A) {G : Set (H × ℝ)}
    (hG : IsFaceOf G (twoBaseHull A A))
    (hmix : (G ∩ A ×ˢ {1}).Nonempty ∧ (G ∩ (-A) ×ˢ {-1}).Nonempty) :
    IsFaceOf (mixedDiff G) (A - A) ∧ (mixedDiff G).Nonempty ∧
      G = twoBaseHull (diffLeft A (mixedDiff G)) (diffRight A (mixedDiff G)) := by
  obtain ⟨⟨a, t⟩, haG, ha, rfl : t = 1⟩ := hmix.1
  obtain ⟨⟨b', t'⟩, hbG, hb', rfl : t' = -1⟩ := hmix.2
  obtain ⟨b, rfl⟩ : ∃ b, b' = -b := ⟨-b', (neg_neg b').symm⟩
  have hb : b ∈ A := by simpa using hb'
  obtain ⟨ψ, rfl⟩ := hG.exists_eq_argmax (hA.polytopeSet_twoBaseHull hA) ⟨_, haG⟩
  obtain ⟨ℓ, τ, rfl⟩ : ∃ (ℓ : Module.Dual ℝ H) (τ : ℝ),
      ψ = ℓ ∘ₗ LinearMap.fst ℝ H ℝ + τ • LinearMap.snd ℝ H ℝ :=
    ⟨ψ ∘ₗ LinearMap.inl ℝ H ℝ, ψ (0, 1),
      LinearMap.prod_ext (by ext; simp) (by ext; simp [Prod.mk_zero_zero])⟩
  have hval : ∀ h t, (ℓ ∘ₗ LinearMap.fst ℝ H ℝ + τ • LinearMap.snd ℝ H ℝ) (h, t) = ℓ h + τ * t :=
    fun h t ↦ by simp
  have hmemA : ∀ x ∈ A, (x, (1 : ℝ)) ∈ twoBaseHull A A :=
    fun x hx ↦ subset_convexHull ℝ _ (Or.inl ⟨hx, rfl⟩)
  have hmemB : ∀ y ∈ A, (-y, (-1 : ℝ)) ∈ twoBaseHull A A :=
    fun y hy ↦ subset_convexHull ℝ _ (Or.inr ⟨neg_mem_neg.2 hy, rfl⟩)
  have ha' : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := ⟨ha, fun y hy ↦ by
    have := haG.2 _ (hmemA y hy)
    simp only [hval] at this
    linarith⟩
  have hb'' : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := ⟨hb, fun y hy ↦ by
    have := hbG.2 _ (hmemB y hy)
    simp only [hval, map_neg] at this
    simp only [LinearMap.neg_apply]
    linarith⟩
  obtain rfl : τ = -(ℓ a + ℓ b) / 2 := by
    have h1 := haG.2 _ (hmemB b hb)
    have h2 := hbG.2 _ (hmemA a ha)
    simp only [hval, map_neg] at h1 h2
    linarith
  have hXf : IsFaceOf {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} (A - A) :=
    isFaceOf_argmax (hA.sub hA).convex ℓ
  have hXne : ({x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} : Set H).Nonempty := by
    refine ⟨a - b, sub_mem_sub ha hb, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have := hb''.2 z hz
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    simp only [map_sub]
    linarith [ha'.2 y hy]
  rw [PolytopeSet.argmax_twoBaseHull ℓ ha' hb'', hA.mixedDiff_twoBaseHull_diff hXf hXne]
  exact ⟨hXf, hXne, rfl⟩

end Bijection

/-! ### (c) The dimension shift -/

section Dimension

variable {A : Set H}

/-- `μ D = Q'`: `α(A - A) = β(A - A) = A`. -/
theorem PolytopeSet.twoBaseHull_diff_self (A : Set H) :
    twoBaseHull (diffLeft A (A - A)) (diffRight A (A - A)) = twoBaseHull A A := by
  have h1 : diffLeft A (A - A) = A :=
    Subset.antisymm (fun _ h ↦ h.1) fun a ha ↦ ⟨ha, a, ha, sub_mem_sub ha ha⟩
  have h2 : diffRight A (A - A) = A :=
    Subset.antisymm (fun _ h ↦ h.1) fun b hb ↦ ⟨hb, b, hb, sub_mem_sub hb hb⟩
  rw [h1, h2]

/-- `dim μ X = dim X + 1` for every nonempty face `X` of `D = A - A`. With `X = α - β`
(`PolytopeSet.exists_argmax_of_isFaceOf_sub_self`),
`a₀ ∈ α` and `b₀ ∈ β`, the direction of `μ X` is `(dir X × {0}) ⊕ ℝ (a₀ + b₀, 2)`: the generators
`(a, 1) - (-b₀, -1) = (a - a₀, 0) + (a₀ + b₀, 2)` and `(-b, -1) - (-b₀, -1) = (b₀ - b, 0)` lie in
this sum, and conversely `((a - b) - (a' - b'), 0) = ((a, 1) - (a', 1)) + ((-b, -1) - (-b', -1))`.
The last vector does not lie in `H × {0}`. -/
theorem PolytopeSet.finrank_vectorSpan_twoBaseHull_diff (hA : PolytopeSet A) {X : Set H}
    (hX : IsFaceOf X (A - A)) (hne : X.Nonempty) :
    finrank ℝ (vectorSpan ℝ (twoBaseHull (diffLeft A X) (diffRight A X))) =
      finrank ℝ (vectorSpan ℝ X) + 1 := by
  obtain ⟨-, -, -, -, hXαβ⟩ := hA.exists_argmax_of_isFaceOf_sub_self hX hne
  have hfin : FiniteDimensional ℝ (vectorSpan ℝ X) :=
    (hX.polytopeSet (hA.sub hA)).finiteDimensional_vectorSpan
  change X = diffLeft A X - diffRight A X at hXαβ
  generalize diffLeft A X = α at hXαβ ⊢
  generalize diffRight A X = β at hXαβ ⊢
  subst hXαβ
  obtain ⟨_, ⟨a₀, ha₀, b₀, hb₀, rfl⟩⟩ := hne
  set S : Set (H × ℝ) := (α ×ˢ {(1 : ℝ)}) ∪ ((-β) ×ˢ {-1})
  have hmemα : ∀ a ∈ α, ((a, 1) : H × ℝ) ∈ S := fun a ha ↦ Or.inl ⟨ha, rfl⟩
  have hmemβ : ∀ b ∈ β, ((-b, -1) : H × ℝ) ∈ S := fun b hb ↦ Or.inr ⟨neg_mem_neg.2 hb, rfl⟩
  set u : H × ℝ := (a₀ + b₀, 2)
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrArg Prod.snd h
  set s := (vectorSpan ℝ (α - β)).map (LinearMap.inl ℝ H ℝ)
  set t := ℝ ∙ u
  have hV : vectorSpan ℝ (twoBaseHull α β) = s ⊔ t := by
    rw [twoBaseHull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [vectorSpan_eq_span_vsub_set_right ℝ (hmemβ b₀ hb₀), Submodule.span_le]
      rintro _ ⟨⟨h, r⟩, ⟨hh, hr⟩ | ⟨hh, hr⟩, rfl⟩ <;> simp only [mem_singleton_iff] at hr <;>
        subst hr
      · have heq : ((h, (1 : ℝ)) -ᵥ ((-b₀, -1) : H × ℝ)) =
            LinearMap.inl ℝ H ℝ ((h - b₀) - (a₀ - b₀)) + u := by
          ext
          · simp [u]
            abel
          · simp [u]
            norm_num
        rw [SetLike.mem_coe]
        beta_reduce
        rw [heq]
        exact Submodule.add_mem_sup (Submodule.mem_map_of_mem
          (vsub_mem_vectorSpan ℝ (sub_mem_sub hh hb₀) (sub_mem_sub ha₀ hb₀)))
          (Submodule.mem_span_singleton_self u)
      · have heq : ((h, (-1 : ℝ)) -ᵥ ((-b₀, -1) : H × ℝ)) =
            LinearMap.inl ℝ H ℝ ((a₀ - -h) - (a₀ - b₀)) := by
          ext <;> simp
        rw [SetLike.mem_coe]
        beta_reduce
        rw [heq]
        exact Submodule.mem_sup_left (Submodule.mem_map_of_mem
          (vsub_mem_vectorSpan ℝ (sub_mem_sub ha₀ hh) (sub_mem_sub ha₀ hb₀)))
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨a', ha', b', hb', rfl⟩, rfl⟩
      have h := add_mem (vsub_mem_vectorSpan ℝ (hmemα a ha) (hmemα a' ha'))
        (vsub_mem_vectorSpan ℝ (hmemβ b hb) (hmemβ b' hb'))
      rw [SetLike.mem_coe, Submodule.mem_comap]
      convert h using 1
      ext <;> simp
      abel
    · rw [Submodule.span_singleton_le_iff_mem]
      convert vsub_mem_vectorSpan ℝ (hmemα a₀ ha₀) (hmemβ b₀ hb₀) using 1
      ext <;> simp [u]
      norm_num
  have hst : s ⊓ t = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvs, hvt⟩
    obtain ⟨w, -, rfl⟩ := Submodule.mem_map.1 hvs
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hvt
    have h2 : c = 0 := by simpa [u] using congrArg Prod.snd hc
    rw [Submodule.mem_bot, ← hc, h2, zero_smul]
  have hs : finrank ℝ s = finrank ℝ (vectorSpan ℝ (α - β)) :=
    (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq.symm
  have := Submodule.finrank_sup_add_finrank_inf_eq s t
  rw [hst, finrank_bot, finrank_span_singleton hu, hs] at this
  rw [hV]
  omega

end Dimension

/-! ### (d) Faces that are not mixed -/

section NotMixed

/-- The faces of `twoBaseHull A B` contained in the top base `A × {1}` are exactly the faces of the
top base, for convex `A`: `A × {1}` is a face of the hull
(`isFaceOf_prod_one_convexHull_union`). -/
theorem isFaceOf_twoBaseHull_iff_of_subset_top {A : Set H} (hA : Convex ℝ A) (B : Set H)
    {G : Set (H × ℝ)} (hG : G ⊆ A ×ˢ {1}) :
    IsFaceOf G (twoBaseHull A B) ↔ IsFaceOf G (A ×ˢ {1}) :=
  ⟨fun h ↦ h.of_subset (isFaceOf_prod_one_convexHull_union hA (-B)) hG,
    fun h ↦ h.trans (isFaceOf_prod_one_convexHull_union hA (-B))⟩

/-- The faces of `twoBaseHull A B` contained in the bottom base `(-B) × {-1}` are exactly the faces
of the bottom base, for convex `B`: `(-B) × {-1}` is a face of
the hull (`isFaceOf_prod_neg_one_convexHull_union`). -/
theorem isFaceOf_twoBaseHull_iff_of_subset_bot (A : Set H) {B : Set H} (hB : Convex ℝ B)
    {G : Set (H × ℝ)} (hG : G ⊆ (-B) ×ˢ {-1}) :
    IsFaceOf G (twoBaseHull A B) ↔ IsFaceOf G ((-B) ×ˢ {-1}) :=
  ⟨fun h ↦ h.of_subset (isFaceOf_prod_neg_one_convexHull_union A hB.neg) hG,
    fun h ↦ h.trans (isFaceOf_prod_neg_one_convexHull_union A hB.neg)⟩

variable {A : Set H}

/-- A nonempty face of `Q' = twoBaseHull A A` that is not mixed lies in exactly one of the bases
`A × {1}` and `(-A) × {-1}`. A face of `Q'` lies in the convex
hull of the generators it contains; if it misses one base, these all lie in the other, which is
convex. The bases are disjoint, so a nonempty face is not in both. -/
theorem PolytopeSet.subset_or_subset_of_not_mixed (hA : PolytopeSet A) {G : Set (H × ℝ)}
    (hG : IsFaceOf G (twoBaseHull A A)) (hne : G.Nonempty)
    (hmix : ¬ ((G ∩ A ×ˢ {1}).Nonempty ∧ (G ∩ (-A) ×ˢ {-1}).Nonempty)) :
    Xor (G ⊆ A ×ˢ {1}) (G ⊆ (-A) ×ˢ {-1}) := by
  have hsub := subset_convexHull_inter_of_isFaceOf (hA.polytopeSet_twoBaseHull hA) hG
  have hboth : ¬ (G ⊆ A ×ˢ {1} ∧ G ⊆ (-A) ×ˢ {-1}) := by
    rintro ⟨h1, h2⟩
    obtain ⟨g, hg⟩ := hne
    have := (h1 hg).2.symm.trans (h2 hg).2
    norm_num at this
  refine (xor_iff_or_and_not_and _ _).2 ⟨?_, hboth⟩
  rcases not_and_or.1 hmix with h | h
  · refine Or.inr (hsub.trans (convexHull_min ?_ (hA.convex.neg.prod (convex_singleton _))))
    rintro z ⟨hzS | hzS, hzG⟩
    · exact absurd ⟨z, hzG, hzS⟩ h
    · exact hzS
  · refine Or.inl (hsub.trans (convexHull_min ?_ (hA.convex.prod (convex_singleton _))))
    rintro z ⟨hzS | hzS, hzG⟩
    · exact hzS
    · exact absurd ⟨z, hzG, hzS⟩ h

end NotMixed

end KalaiD5
