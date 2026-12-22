/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.DifferenceBody
public import LeanPool.KalaiD5.Geometry.Edge

/-!
# Vertices and edges of a difference body

For a polytope `A` and `D = A - A`, with `A^ℓ = {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}` written inline as in
`argmax_sub`:

* `eq_and_eq_of_sub_eq_of_argmax_eq_singleton`: uniqueness, for any set `A`: if `A^ℓ = {a}` and
  `A^(-ℓ) = {b}`, then `a' - b' = a - b` with `a', b' ∈ A` forces `a' = a` and `b' = b`.
* `PolytopeSet.exists_argmax_eq_singleton_of_mem_extremePoints_sub_self`: existence, with no
  nontriviality hypothesis: a vertex `v` of `A - A` is `a - b` with `A^ℓ = {a}` and `A^(-ℓ) = {b}`.
* (a) `PolytopeSet.eq_and_eq_of_mem_extremePoints_sub_self`: a vertex of `A - A` has exactly one
  decomposition `a - b`; `PolytopeSet.mem_extremePoints_of_sub_eq_of_mem_extremePoints_sub_self`:
  both terms are vertices of `A`. That `-x` is a vertex is `CentralAt.neg_extremePoints` with
  `centralAt_zero_sub_self`.
* (b) `PolytopeSet.exists_sub_eq_smul_of_isEdge_sub_self`: along an edge `[x, y]` of `A - A`,
  `τ(x) - τ(y) = t • (x - y)` with `t ∈ [0, 1]`.
* (c) `PolytopeSet.exists_mem_extremePoints_sub_self_of_mem_extremePoints`: every vertex of `A` is
  the first term of the decomposition of a vertex of `A - A`.

The statements use explicit decompositions in place of the map `τ`. Nothing here uses central
symmetry of `A`, a facet or a dimension.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniqueness of the decomposition: if `ℓ` attains
its maximum on `A` only at `a` and its minimum only at `b`, a decomposition `a' - b' = a - b` with
`a', b' ∈ A` has `a' = a` and `b' = b`. Indeed `ℓ a' - ℓ b' = ℓ a - ℓ b` with `ℓ a' ≤ ℓ a` and
`ℓ b' ≥ ℓ b` makes both inequalities equalities. No hypothesis on `A`. -/
theorem eq_and_eq_of_sub_eq_of_argmax_eq_singleton {A : Set E} {ℓ : Module.Dual ℝ E} {a b a' b' : E}
    (ha : {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} = {a}) (hb : {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} = {b})
    (ha' : a' ∈ A) (hb' : b' ∈ A) (h : a' - b' = a - b) : a' = a ∧ b' = b := by
  have haA : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := by rw [ha]; exact mem_singleton a
  have hbA : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by rw [hb]; exact mem_singleton b
  have hℓ : ℓ a' - ℓ b' = ℓ a - ℓ b := by rw [← map_sub, h, map_sub]
  have h1 := haA.2 a' ha'
  have h2 := hbA.2 b' hb'
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at h2
  have ha'' : a' ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := ⟨ha', fun y hy ↦ by linarith [haA.2 y hy]⟩
  have hb'' : b' ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} :=
    ⟨hb', fun y hy ↦ by
      have := hbA.2 y hy
      simp only [LinearMap.neg_apply, neg_le_neg_iff] at this ⊢
      linarith⟩
  rw [ha] at ha''
  rw [hb] at hb''
  exact ⟨ha'', hb''⟩

/-- Existence of the decomposition: a vertex `v` of
`A - A` is a support face `{v} = (A - A)^ℓ = A^ℓ - A^(-ℓ)`, so `v = a - b` with `A^ℓ = {a}` and
`A^(-ℓ) = {b}`. No nontriviality hypothesis: for `A = {a}` the vertex is `0 = a - a`. -/
theorem PolytopeSet.exists_argmax_eq_singleton_of_mem_extremePoints_sub_self {A : Set E}
    (hA : PolytopeSet A) {v : E} (hv : v ∈ extremePoints ℝ (A - A)) :
    ∃ (ℓ : Module.Dual ℝ E) (a b : E), {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} = {a} ∧
      {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} = {b} ∧ a - b = v := by
  have hX : IsFaceOf {v} (A - A) := ⟨convex_singleton v, isExtreme_singleton.2 hv⟩
  obtain ⟨ℓ, hℓ⟩ := hX.exists_eq_argmax (hA.sub hA) (singleton_nonempty v)
  rw [argmax_sub] at hℓ
  obtain ⟨a, ha, b, hb, hvab⟩ : v ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} -
      {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by
    rw [← hℓ]; exact mem_singleton v
  refine ⟨ℓ, a, b, eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' ↦ ?_⟩,
    eq_singleton_iff_unique_mem.2 ⟨hb, fun b' hb' ↦ ?_⟩, hvab⟩
  · have : a' - b ∈ ({v} : Set E) := by rw [hℓ]; exact sub_mem_sub ha' hb
    rw [mem_singleton_iff, ← hvab] at this
    exact sub_left_injective this
  · have : a - b' ∈ ({v} : Set E) := by rw [hℓ]; exact sub_mem_sub ha hb'
    rw [mem_singleton_iff, ← hvab] at this
    exact sub_right_injective this

variable {A : Set E} {x y a b a' b' : E}

/-- A vertex `x` of `A - A` has exactly one decomposition `x = a - b` with `a, b ∈ A`
(uniqueness of the decomposition). -/
theorem PolytopeSet.eq_and_eq_of_mem_extremePoints_sub_self (hA : PolytopeSet A)
    (hx : x ∈ extremePoints ℝ (A - A)) (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ A) (hb' : b' ∈ A)
    (h : a - b = x) (h' : a' - b' = x) : a = a' ∧ b = b' := by
  obtain ⟨ℓ, a₀, b₀, h₁, h₂, h₀⟩ := hA.exists_argmax_eq_singleton_of_mem_extremePoints_sub_self hx
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_sub_eq_of_argmax_eq_singleton h₁ h₂ ha hb (h.trans h₀.symm)
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_sub_eq_of_argmax_eq_singleton h₁ h₂ ha' hb' (h'.trans h₀.symm)
  exact ⟨rfl, rfl⟩

/-- In the decomposition `x = a - b` of a vertex `x` of `A - A`, both `a` and `b` are vertices of
`A`: `{a} = A^ℓ` and `{b} = A^(-ℓ)` are support
faces. -/
theorem PolytopeSet.mem_extremePoints_of_sub_eq_of_mem_extremePoints_sub_self (hA : PolytopeSet A)
    (hx : x ∈ extremePoints ℝ (A - A)) (ha : a ∈ A) (hb : b ∈ A) (h : a - b = x) :
    a ∈ extremePoints ℝ A ∧ b ∈ extremePoints ℝ A := by
  obtain ⟨ℓ, a₀, b₀, h₁, h₂, h₀⟩ := hA.exists_argmax_eq_singleton_of_mem_extremePoints_sub_self hx
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_sub_eq_of_argmax_eq_singleton h₁ h₂ ha hb (h.trans h₀.symm)
  exact ⟨isExtreme_singleton.1 (h₁ ▸ (isFaceOf_argmax hA.convex ℓ).isExtreme),
    isExtreme_singleton.1 (h₂ ▸ (isFaceOf_argmax hA.convex (-ℓ)).isExtreme)⟩

/-- Along an edge `[x, y]` of `A - A`, the decompositions `x = a - b` and `y = a' - b'` satisfy
`a - a' = t • (x - y)` for some `t ∈ [0, 1]` (with
`a = τ(x)` and `a' = τ(y)`). The segment `[x, y]` is a face `X`, and `a ∈ α(X)`, `b' ∈ β(X)`
(`PolytopeSet.exists_argmax_of_isFaceOf_sub_self`), so `a - b' ∈ X = [x, y]`. -/
theorem PolytopeSet.exists_sub_eq_smul_of_isEdge_sub_self (hA : PolytopeSet A)
    (hxy : IsEdge (A - A) x y) (ha : a ∈ A) (hb : b ∈ A) (ha' : a' ∈ A) (hb' : b' ∈ A)
    (h : a - b = x) (h' : a' - b' = y) : ∃ t ∈ Icc (0 : ℝ) 1, a - a' = t • (x - y) := by
  obtain ⟨-, hX⟩ := isEdge_iff_isFaceOf_segment.1 hxy
  obtain ⟨ℓ, -, hα, hβ, hXe⟩ := hA.exists_argmax_of_isFaceOf_sub_self hX
    ⟨x, left_mem_segment ℝ x y⟩
  have haα : a ∈ {a ∈ A | ∃ b ∈ A, a - b ∈ segment ℝ x y} :=
    ⟨ha, b, hb, h ▸ left_mem_segment ℝ x y⟩
  have hbβ : b' ∈ {b ∈ A | ∃ a ∈ A, a - b ∈ segment ℝ x y} :=
    ⟨hb', a', ha', h' ▸ right_mem_segment ℝ x y⟩
  have hmem : a - b' ∈ segment ℝ x y := by
    rw [hXe]; exact sub_mem_sub haα hbβ
  obtain ⟨p, q, hp, hq, hpq, hz⟩ := hmem
  refine ⟨p, ⟨hp, by linarith⟩, ?_⟩
  have : a - a' = (a - b') - (a' - b') := by abel
  rw [this, ← hz, h', show q = 1 - p by linarith, sub_smul, one_smul, smul_sub]
  abel

/-- Every vertex `a` of `A` is the first term of the decomposition of a vertex of `A - A`: `{a} =
A^ℓ`, so `(A - A)^ℓ = a - A^(-ℓ)` is a
nonempty face of the polytope `A - A` and contains a vertex of `A - A`. -/
theorem PolytopeSet.exists_mem_extremePoints_sub_self_of_mem_extremePoints (hA : PolytopeSet A)
    (ha : a ∈ extremePoints ℝ A) :
    ∃ x ∈ extremePoints ℝ (A - A), ∃ b ∈ A, a - b = x := by
  have hX : IsFaceOf {a} A := ⟨convex_singleton a, isExtreme_singleton.2 ha⟩
  obtain ⟨ℓ, hℓ⟩ := hX.exists_eq_argmax hA (singleton_nonempty a)
  have hD := hA.sub hA
  have hDf := isFaceOf_argmax hD.convex ℓ
  have hDe : {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x}.Nonempty := by
    obtain ⟨b, hb⟩ := hA.argmax_nonempty ⟨a, ha.1⟩ (-ℓ)
    refine ⟨a - b, ?_⟩
    rw [argmax_sub, ← hℓ]
    exact sub_mem_sub rfl hb
  obtain ⟨x, hx⟩ := (hDf.polytopeSet hD).extremePoints_nonempty hDe
  rw [hDf.extremePoints_eq] at hx
  obtain ⟨hxl, hxe⟩ := hx
  rw [argmax_sub, ← hℓ] at hxl
  obtain ⟨a'', ha'', b, hb, rfl⟩ := hxl
  rw [mem_singleton_iff] at ha''
  exact ⟨_, hxe, b, hb.1, by rw [ha'']⟩

end KalaiD5
