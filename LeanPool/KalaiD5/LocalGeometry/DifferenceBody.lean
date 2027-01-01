/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.SupportFunctionals
public import LeanPool.KalaiD5.Geometry.AffineTransport

/-!
# Difference bodies and their support faces

Support faces are written inline as `{x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}`, as in `SupportFunctionals.lean`.

* `argmax_sub`: `(A - B)^ℓ = A^ℓ - B^(-ℓ)` for arbitrary sets.
* `PolytopeSet.sub`, `PolytopeSet.sub_self_eq_convexHull`, `centralAt_zero_sub_self`,
  `vectorSpan_sub_self`, `FullDim.sub_self`: the difference body `D = A - A` of a polytope is a
  centred, centrally symmetric polytope `conv (V(A) - V(A))` with the same direction space as `A`,
  full-dimensional when `A` is.
* `PolytopeSet.setOf_exists_sub_mem_argmax_left`, `..._right`,
  `PolytopeSet.exists_argmax_of_isFaceOf_sub_self`: for a nonempty face `X` of `D` and every `ℓ`
  with
  `X = D^ℓ`, `α(X) = A^ℓ`, `β(X) = A^(-ℓ)` and `X = α(X) - β(X)`.

The motivating case is `A = F₀`, the base of a full facet; the statements here hold for any
polytope `A` in any real vector space. No reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Support faces of a difference -/

/-- The support face of a difference is the difference of the support faces for `ℓ` and `-ℓ`, for
arbitrary sets `A` and `B`. -/
theorem argmax_sub {A B : Set E} (ℓ : Module.Dual ℝ E) :
    {x ∈ A - B | ∀ y ∈ A - B, ℓ y ≤ ℓ x} =
      {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} - {x ∈ B | ∀ y ∈ B, (-ℓ) y ≤ (-ℓ) x} := by
  rw [sub_eq_add_neg, argmax_add, argmax_neg, ← sub_eq_add_neg]

/-! ### The difference body -/

/-- The difference of two polytopes is a polytope. -/
theorem PolytopeSet.sub {A B : Set E} (hA : PolytopeSet A) (hB : PolytopeSet B) :
    PolytopeSet (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- The difference body of a polytope is the convex hull of the differences of its vertices: `A - A
= conv (V(A) - V(A))`. -/
theorem PolytopeSet.sub_self_eq_convexHull {A : Set E} (hA : PolytopeSet A) :
    A - A = convexHull ℝ (extremePoints ℝ A - extremePoints ℝ A) := by
  conv_lhs => rw [← hA.convexHull_extremePoints]
  rw [sub_eq_add_neg, ← convexHull_neg, ← convexHull_add, ← sub_eq_add_neg]

/-- A difference body `A - A` is centrally symmetric about `0`. -/
theorem centralAt_zero_sub_self (A : Set E) : CentralAt 0 (A - A) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨b, hb, a, ha, by simp [Equiv.pointReflection_apply]⟩

/-- A difference body spans the same directions as the set: `vectorSpan (A - A) = vectorSpan A`
(the dimension of `D`). No hypothesis is needed: for
`A = ∅` both sides are `⊥`. -/
theorem vectorSpan_sub_self (A : Set E) : vectorSpan ℝ (A - A) = vectorSpan ℝ A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  simp only [vectorSpan_def]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, _, ⟨z, hz, w, hw, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (sub_mem_sub hx hy))
      (Submodule.subset_span (sub_mem_sub hz hw))
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x - y, sub_mem_sub hx hy, a - a, sub_mem_sub ha ha, by simp⟩

/-- The difference body of a full-dimensional set is full-dimensional: it contains the translate
`A - a` for any `a ∈ A`. -/
theorem FullDim.sub_self {A : Set E} (h : FullDim A) : FullDim (A - A) := by
  obtain ⟨a, ha⟩ := h.nonempty
  have ht : FullDim (AffineEquiv.constVAdd ℝ E (-a) '' A) := h.image _
  refine top_unique (le_trans (top_le_iff.2 ht) (affineSpan_mono ℝ ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, a, ha, by simp [sub_eq_neg_add]⟩

/-! ### The maps `α` and `β` on support faces of the difference body -/

/-- `α(D^ℓ) = A^ℓ`: the points `a ∈ A` occurring
as the first term of a decomposition `a - b` of a point of `(A - A)^ℓ` are exactly the maximizers
of `ℓ` on `A`. No nonemptiness is needed, since for `A = ∅` both sides are empty. -/
theorem PolytopeSet.setOf_exists_sub_mem_argmax_left {A : Set E} (hA : PolytopeSet A)
    (ℓ : Module.Dual ℝ E) :
    {a ∈ A | ∃ b ∈ A, a - b ∈ {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x}} =
      {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := by
  ext a
  refine ⟨fun ⟨haA, b, hbA, _, hmax⟩ ↦ ⟨haA, fun y hy ↦ ?_⟩, fun ⟨haA, hamax⟩ ↦ ?_⟩
  · simpa using hmax (y - b) (sub_mem_sub hy hbA)
  · obtain ⟨b, hbA, hbmax⟩ := hA.argmax_nonempty ⟨a, haA⟩ (-ℓ)
    refine ⟨haA, b, hbA, sub_mem_sub haA hbA, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have := hbmax z hz
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    simp only [map_sub]
    linarith [hamax y hy]

/-- `β(D^ℓ) = A^(-ℓ)`: the points `b ∈ A` occurring
as the second term of a decomposition `a - b` of a point of `(A - A)^ℓ` are exactly the maximizers
of `-ℓ` on `A`. -/
theorem PolytopeSet.setOf_exists_sub_mem_argmax_right {A : Set E} (hA : PolytopeSet A)
    (ℓ : Module.Dual ℝ E) :
    {b ∈ A | ∃ a ∈ A, a - b ∈ {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x}} =
      {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by
  ext b
  refine ⟨fun ⟨hbA, a, haA, _, hmax⟩ ↦ ⟨hbA, fun y hy ↦ ?_⟩, fun ⟨hbA, hbmax⟩ ↦ ?_⟩
  · have := hmax (a - y) (sub_mem_sub haA hy)
    simp only [map_sub] at this
    simp only [LinearMap.neg_apply, neg_le_neg_iff]
    linarith
  · obtain ⟨a, haA, hamax⟩ := hA.argmax_nonempty ⟨b, hbA⟩ ℓ
    refine ⟨hbA, a, haA, sub_mem_sub haA hbA, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have := hbmax z hz
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    simp only [map_sub]
    linarith [hamax y hy]

/-- Every nonempty face `X` of the difference body `A - A` of a polytope is a support face
`(A - A)^ℓ`, and then `α(X) = A^ℓ`, `β(X) = A^(-ℓ)` and `X = α(X) - β(X)`. Here
`α(X) = {a ∈ A | ∃ b ∈ A, a - b ∈ X}` and `β(X) = {b ∈ A | ∃ a ∈ A, a - b ∈ X}`. The identities
for `α` and `β` hold for every `ℓ` exposing `X`, by `setOf_exists_sub_mem_argmax_left` and
`setOf_exists_sub_mem_argmax_right`. -/
theorem PolytopeSet.exists_argmax_of_isFaceOf_sub_self {A : Set E} (hA : PolytopeSet A) {X : Set E}
    (hX : IsFaceOf X (A - A)) (hne : X.Nonempty) :
    ∃ ℓ : Module.Dual ℝ E, X = {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} ∧
      {a ∈ A | ∃ b ∈ A, a - b ∈ X} = {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} ∧
      {b ∈ A | ∃ a ∈ A, a - b ∈ X} = {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} ∧
      X = {a ∈ A | ∃ b ∈ A, a - b ∈ X} - {b ∈ A | ∃ a ∈ A, a - b ∈ X} := by
  obtain ⟨ℓ, rfl⟩ := hX.exists_eq_argmax (hA.sub hA) hne
  refine ⟨ℓ, rfl, hA.setOf_exists_sub_mem_argmax_left ℓ, hA.setOf_exists_sub_mem_argmax_right ℓ,
    ?_⟩
  rw [hA.setOf_exists_sub_mem_argmax_left ℓ, hA.setOf_exists_sub_mem_argmax_right ℓ, argmax_sub]

end KalaiD5
