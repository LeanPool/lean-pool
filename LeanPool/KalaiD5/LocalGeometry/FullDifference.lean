/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Hanner.Count
public import LeanPool.KalaiD5.LocalGeometry.DifferenceVertices
public import LeanPool.KalaiD5.LocalGeometry.FullSign
public import LeanPool.KalaiD5.LocalGeometry.MixedFaces

/-!
# The full-facet difference identity and strictly antipodal pairs

Write `f[X, k]` for the number of faces of `X` of rank `k` (rank `= dim + 1`, so `f[X, k + 1]` is
the number of `k`-dimensional faces `f_k(X)`), and `A^ℓ = {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x}`.

* `IsStrictlyAntipodal F a b`: `a ≠ b` and some functional has `F^ℓ = {a}`
  and minimizers `{b}`. These are ordered pairs.
* (c) `IsStrictlyAntipodal.symm`, `even_natCard_isStrictlyAntipodal`: the relation is symmetric and
  the number of ordered pairs is even, so `a(F)`, the number of unordered pairs, is
  the integer `#{ordered pairs} / 2`.

Generic results, for a polytope `A` in a real vector space `H`, with `Q' = twoBaseHull A A` and
`D = A - A`:

* (a) `PolytopeSet.natCard_rank_twoBaseHull`: `f[Q', r + 1] = 2 f[A, r + 1] + #{X ≠ ∅ | rk X = r}`,
  the nonempty faces of `D` of rank `r`. The nonempty faces of `Q'` lie in the top base, in the
  bottom base, or are mixed; the first two classes are the faces of `A`
  under the injective affine maps `h ↦ (h, 1)` and `h ↦ (-h, -1)`, and the mixed faces are the
  `μ X` (the mixed faces lemma (b), (c)).
* (b) `PolytopeSet.faceCount_twoBaseHull`: `s(Q') = 2 s(A) + s(D)`.
* (d) `PolytopeSet.ncard_extremePoints_sub_self`: for a polytope `A` with two points, the vertices
  of `D` are the differences `a - b` of the ordered strictly antipodal pairs, bijectively.

The instance: `Q` is a centred centrally symmetric
full-dimensional polytope and `F` a full facet (`IsFullFacet`). The facet functional `φ` with
`F = {x ∈ Q | φ x = 1}` comes from `PolytopeSet.exists_dual_eq_level`, and `p ∈ F`. With
`F₀ = {h ∈ ker φ | h + p ∈ F}`, `Q = Ψ (Q')` for the linear isomorphism `Ψ = normalFormEquiv`, `F`
is the image of `F₀` under `h ↦ h + p`, and `F - F` the image of
`F₀ - F₀` under the inclusion `ker φ → E`. All three maps are injective and affine, so they
preserve faces and ranks.

* (e) `CentralAt.natCard_rank_of_isFullFacet`: `f[Q, r + 1] = 2 f[F, r + 1] + #{X ≠ ∅ | rk X = r}`
  for faces `X` of `F - F` (clause (a));
* (f) `CentralAt.faceCount_of_isFullFacet`: `s(Q) = 2 s(F) + s(F - F)` (clause (b));
* (g) `CentralAt.natCard_facets_of_isFullFacet`: `f[Q, d] = 2 + #{X | rk X + 1 = d}` for `d ≥ 2`
  (clause (c));
* (h) `CentralAt.natCard_edges_of_isFullFacet`: `f[Q, 2] = 2 f[F, 2] + #{ordered strictly antipodal
  pairs of F}` for `d ≥ 2` (clause (d), with (d) above applied to `F`).

Faces are the geometric `IsFaceOf`, and ranks are `Face.rank`. The generic results need neither
finite dimension nor `A ≠ ∅` (for `A = ∅` all terms vanish). The instance does not assume
`FiniteDimensional ℝ E` either: a full-dimensional polytope forces it, and no proof step uses it.
The hypothesis `2 ≤ finrank ℝ E` is used only in (g) and (h), where it is necessary (for `d = 1`,
`Q` is a segment and both identities fail).
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

/-- `f[X, k]`: the number of faces of `X` of rank `k`. -/
local notation "f[" X ", " k "]" => Nat.card {K : Face X // Face.rank K = k}

/-! ### Transport of face counts along injective affine maps -/

section Transport

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- A face is nonempty iff its rank is nonzero. -/
private theorem nonempty_iff_rank_ne_zero {P : Set E} (K : Face P) :
    (K : Set E).Nonempty ↔ K.rank ≠ 0 := by
  rw [Ne, Face.rank_eq_zero_iff, ← ne_empty_iff_nonempty]

/-- An injective affine map `φ` gives a bijection `K ↦ φ '' K` from the faces of `P` onto those of
`φ '' P`. -/
private noncomputable def faceImageEquiv (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    (P : Set E') : Face P ≃ Face (φ '' P) where
  toFun K := ⟨φ '' K, (isFaceOf_image_iff_of_injective φ hφ).2 K.isFaceOf⟩
  invFun G := ⟨φ ⁻¹' G, (G.isFaceOf.preimage_of_injective φ hφ).1⟩
  left_inv _ := SetLike.coe_injective (hφ.preimage_image _)
  right_inv G := SetLike.coe_injective (G.isFaceOf.preimage_of_injective φ hφ).2

/-- A face of any set whose carrier is the image `φ '' K` of a face `K` under an injective affine
map has the rank of `K`. -/
private theorem rank_eq_of_coe_eq_image (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ) {P : Set E'}
    (K : Face P) {S : Set E} (G : Face S) (h : (G : Set E) = φ '' K) : G.rank = K.rank :=
  (Face.rank_eq_of_coe_eq (L := faceImageEquiv φ hφ P K) h).trans
    (Face.rank_image_of_injective φ hφ K _)

/-- An injective affine map preserves the number of faces whose rank satisfies `q`. -/
private theorem natCard_image_of_injective (φ : E' →ᵃ[ℝ] E) (hφ : Function.Injective φ)
    (P : Set E') (q : ℕ → Prop) :
    Nat.card {K : Face (φ '' P) // q K.rank} = Nat.card {K : Face P // q K.rank} :=
  (Nat.card_congr ((faceImageEquiv φ hφ P).subtypeEquiv fun K ↦ by
    rw [rank_eq_of_coe_eq_image φ hφ K _ rfl])).symm

/-- `s(P)` counts the faces of nonzero rank. -/
private theorem faceCount_eq_natCard_rank_ne_zero (P : Set E) :
    faceCount P = Nat.card {K : Face P // K.rank ≠ 0} :=
  Nat.card_congr (Equiv.subtypeEquivRight nonempty_iff_rank_ne_zero)

/-- The nonempty faces whose rank satisfies `q (· + 1)`, counted through their rank alone. -/
private theorem natCard_nonempty_eq (P : Set E) (q : ℕ → Prop) :
    Nat.card {X : Face P // q (X.rank + 1) ∧ (X : Set E).Nonempty} =
      Nat.card {X : Face P // (fun k ↦ q (k + 1) ∧ k ≠ 0) X.rank} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ and_congr_right' (nonempty_iff_rank_ne_zero X))

end Transport

/-! ### Strictly antipodal pairs -/

section StrictlyAntipodal

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two points `a` and `b` are *strictly antipodal* in `F` if
`a ≠ b` and some functional `ℓ` attains its maximum on `F` only at `a` and its minimum on `F` only
at `b`, that is `F^ℓ = {a}` and `F^(-ℓ) = {b}`. These are ordered pairs. The relation is symmetric
(`IsStrictlyAntipodal.symm`), and `a(F)`, the number of unordered pairs, is half
the number of ordered pairs, which is even (`even_natCard_isStrictlyAntipodal`). -/
def IsStrictlyAntipodal (F : Set E) (a b : E) : Prop :=
  a ≠ b ∧ ∃ ℓ : Module.Dual ℝ E,
    {x ∈ F | ∀ y ∈ F, ℓ y ≤ ℓ x} = {a} ∧ {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = {b}

/-- The minimizers of `ℓ` are the maximizers of `-ℓ`. -/
private theorem setOf_forall_le_eq_argmax_neg (F : Set E) (ℓ : Module.Dual ℝ E) :
    {x ∈ F | ∀ y ∈ F, ℓ x ≤ ℓ y} = {x ∈ F | ∀ y ∈ F, (-ℓ) y ≤ (-ℓ) x} := by
  simp only [LinearMap.neg_apply, neg_le_neg_iff]

/-- Strict antipodality is symmetric: use `-ℓ`. -/
theorem IsStrictlyAntipodal.symm {F : Set E} {a b : E} (h : IsStrictlyAntipodal F a b) :
    IsStrictlyAntipodal F b a := by
  obtain ⟨hab, ℓ, ha, hb⟩ := h
  refine ⟨hab.symm, -ℓ, ?_, ?_⟩
  · rwa [← setOf_forall_le_eq_argmax_neg]
  · simpa only [LinearMap.neg_apply, neg_le_neg_iff] using ha

/-- A fixed-point-free involution forces an even cardinality. -/
private theorem even_natCard_of_involutive {α : Type*} {s : α → α} (hs : Function.Involutive s)
    (hfix : ∀ x, s x ≠ x) : Even (Nat.card α) := by
  classical
  rcases finite_or_infinite α with hfin | hinf
  · have := Fintype.ofFinite α
    have h := Equiv.Perm.card_fixedPoints_modEq (f := (s : Function.End α)) (p := 2) (n := 1)
      (hp := ⟨Nat.prime_two⟩) (by
        funext x
        exact hs x)
    have h0 : Fintype.card (Function.fixedPoints s) = 0 := by
      have : IsEmpty (Function.fixedPoints s) := ⟨fun ⟨x, hx⟩ ↦ hfix x hx⟩
      exact Fintype.card_of_isEmpty
    rw [h0, Nat.modEq_zero_iff_dvd] at h
    rw [Nat.card_eq_fintype_card]
    exact even_iff_two_dvd.2 h
  · rw [Nat.card_eq_zero_of_infinite]
    exact ⟨0, rfl⟩

/-- The number of ordered strictly antipodal pairs of `F` is even: `(a, b) ↦ (b, a)` is a
fixed-point-free involution, since `a ≠ b`. So the
number `a(F)` of unordered pairs is an integer, half of it. No hypothesis on `F` is needed: if
there are infinitely many pairs, `Nat.card` is `0`. -/
theorem even_natCard_isStrictlyAntipodal (F : Set E) :
    Even (Nat.card {p : E × E // IsStrictlyAntipodal F p.1 p.2}) :=
  even_natCard_of_involutive (s := fun p ↦ ⟨p.val.swap, p.property.symm⟩) (fun _ ↦ rfl)
    fun p h ↦ p.property.1 (congrArg (fun q : {p : E × E // IsStrictlyAntipodal F p.1 p.2} ↦
        q.val.2) h)

variable {A : Set E} {a b : E}

/-- The first point of a strictly antipodal pair lies in the set. -/
private theorem IsStrictlyAntipodal.mem_left (h : IsStrictlyAntipodal A a b) : a ∈ A := by
  obtain ⟨-, ℓ, ha, -⟩ := h
  have : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := by rw [ha]; exact mem_singleton a
  exact this.1

/-- The second point of a strictly antipodal pair lies in the set. -/
private theorem IsStrictlyAntipodal.mem_right (h : IsStrictlyAntipodal A a b) : b ∈ A :=
  h.symm.mem_left

/-- For a strictly antipodal pair, `a - b` is a vertex of `A - A`:
`(A - A)^ℓ = A^ℓ - A^(-ℓ) = {a - b}` (`argmax_sub`). -/
private theorem IsStrictlyAntipodal.sub_mem_extremePoints (hA : Convex ℝ A)
    (h : IsStrictlyAntipodal A a b) : a - b ∈ extremePoints ℝ (A - A) := by
  obtain ⟨-, ℓ, ha, hb⟩ := h
  have hX : {x ∈ A - A | ∀ y ∈ A - A, ℓ y ≤ ℓ x} = {a - b} := by
    rw [argmax_sub, ha, ← setOf_forall_le_eq_argmax_neg, hb, singleton_sub_singleton]
  rw [← isExtreme_singleton, ← hX]
  exact (isFaceOf_argmax (hA.sub hA) ℓ).isExtreme

/-- A strictly antipodal pair `(a, b)` is recovered from `a - b`: if `a' - b' = a - b` with
`a', b' ∈ A`, then `ℓ a' - ℓ b' = ℓ a - ℓ b` forces `a'` to maximize and `b'` to minimize `ℓ`. -/
private theorem IsStrictlyAntipodal.eq_of_sub_eq (h : IsStrictlyAntipodal A a b) {a' b' : E}
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hsub : a' - b' = a - b) : a' = a ∧ b' = b := by
  obtain ⟨-, ℓ, ha, hb⟩ := h
  rw [setOf_forall_le_eq_argmax_neg] at hb
  exact eq_and_eq_of_sub_eq_of_argmax_eq_singleton ha hb ha' hb' hsub

/-- **The vertices of a difference body** (generic form): for a polytope `A` with at least two
points, `(a, b) ↦ a - b` is a bijection from
the ordered strictly antipodal pairs of `A` onto the vertices of `A - A`. A vertex `x` of `A - A`
is a support face `{x} = (A - A)^ℓ = A^ℓ - A^(-ℓ)`, so `A^ℓ = {a}` and `A^(-ℓ) = {b}` with
`x = a - b`; and `a ≠ b`, since otherwise `ℓ` is constant on `A` and `A = A^ℓ = {a}`. The map is
injective because a decomposition `a' - b' = a - b` with `a', b' ∈ A` must attain both support
maxima (the identities `α(X) = A^ℓ`, `β(X) = A^(-ℓ)` of
`PolytopeSet.exists_argmax_of_isFaceOf_sub_self`). Nontriviality is needed: for `A = {a}` the
left side is `1` and the right side `0`. -/
theorem PolytopeSet.ncard_extremePoints_sub_self (hA : PolytopeSet A) (hA2 : A.Nontrivial) :
    (extremePoints ℝ (A - A)).ncard = Nat.card {p : E × E // IsStrictlyAntipodal A p.1 p.2} := by
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_eq_of_bijective (fun p ↦ ⟨p.val.1 - p.val.2,
    p.property.sub_mem_extremePoints hA.convex⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ h
    have hsub : a' - b' = a - b := (congrArg Subtype.val h).symm
    obtain ⟨rfl, rfl⟩ := hab.eq_of_sub_eq hab'.mem_left hab'.mem_right hsub
    rfl
  rintro ⟨v, hv⟩
  -- `{v}` is a support face `(A - A)^ℓ = A^ℓ - A^(-ℓ)`, so both support faces are singletons
  obtain ⟨ℓ, a, b, hAa, hAb, hvab⟩ :=
    hA.exists_argmax_eq_singleton_of_mem_extremePoints_sub_self hv
  have ha : a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := by rw [hAa]; exact mem_singleton a
  have hb : b ∈ {x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by rw [hAb]; exact mem_singleton b
  -- `a ≠ b`: otherwise `ℓ` is constant on `A`, and `A = A^ℓ = {a}`
  have hab : a ≠ b := by
    rintro rfl
    have key : ∀ w ∈ A, w = a := fun w hw ↦ by
      have h2 := hb.2 w hw
      simp only [LinearMap.neg_apply, neg_le_neg_iff] at h2
      have : w ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} := ⟨hw, fun y hy ↦ by linarith [ha.2 y hy]⟩
      rw [hAa] at this
      exact this
    obtain ⟨y, hy, z, hz, hyz⟩ := hA2
    exact hyz ((key y hy).trans (key z hz).symm)
  refine ⟨⟨(a, b), hab, ℓ, hAa, ?_⟩, Subtype.ext hvab⟩
  rw [setOf_forall_le_eq_argmax_neg]
  exact hAb

end StrictlyAntipodal

/-! ### (a), (b): the face counts of the two-base hull -/

section TwoBaseHull

variable {H : Type*} [AddCommGroup H] [Module ℝ H] {A : Set H}

variable (H) in
/-- The embedding `h ↦ (h, 1)` onto the level of the top base. -/
private def topEmb : H →ᵃ[ℝ] H × ℝ :=
  ⟨fun h ↦ (h, 1), LinearMap.inl ℝ H ℝ, fun h v ↦ by ext <;> simp⟩

variable (H) in
/-- The embedding `h ↦ (-h, -1)` onto the level of the bottom base. -/
private def botEmb : H →ᵃ[ℝ] H × ℝ :=
  ⟨fun h ↦ (-h, -1), -LinearMap.inl ℝ H ℝ, fun h v ↦ by ext <;> simp [add_comm]⟩

private theorem topEmb_injective : Function.Injective (topEmb H) :=
  fun _ _ h ↦ congrArg Prod.fst h

private theorem botEmb_injective : Function.Injective (botEmb H) :=
  fun _ _ h ↦ neg_injective (congrArg Prod.fst h)

private theorem topEmb_image (A : Set H) : topEmb H '' A = A ×ˢ {1} := by
  ext ⟨h, t⟩
  simp [topEmb, eq_comm]

private theorem botEmb_image (A : Set H) : botEmb H '' A = (-A) ×ˢ {-1} := by
  ext ⟨h, t⟩
  refine ⟨?_, fun ⟨hh, ht⟩ ↦ ⟨-h, hh, by
    have ht' : t = -1 := ht
    simp [botEmb, ht']⟩⟩
  rintro ⟨x, hx, he⟩
  simp only [botEmb, AffineMap.coe_mk, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨by simpa using hx, rfl⟩

/-- The image of a face of `A` in the top base is a face of `Q'`. -/
private theorem isFaceOf_topEmb_image (hA : Convex ℝ A) {G : Set H} (hG : IsFaceOf G A) :
    IsFaceOf (topEmb H '' G) (twoBaseHull A A) := by
  have h := (isFaceOf_image_iff_of_injective _ topEmb_injective).2 hG
  rw [topEmb_image A] at h
  exact (isFaceOf_twoBaseHull_iff_of_subset_top hA A h.isExtreme.subset).2 h

/-- The image of a face of `A` in the bottom base is a face of `Q'`. -/
private theorem isFaceOf_botEmb_image (hA : Convex ℝ A) {G : Set H} (hG : IsFaceOf G A) :
    IsFaceOf (botEmb H '' G) (twoBaseHull A A) := by
  have h := (isFaceOf_image_iff_of_injective _ botEmb_injective).2 hG
  rw [botEmb_image A] at h
  exact (isFaceOf_twoBaseHull_iff_of_subset_bot A hA h.isExtreme.subset).2 h

/-- A face of `Q'` inside the top base is the image of a face of `A`. -/
private theorem isFaceOf_preimage_topEmb (hA : Convex ℝ A) {G : Set (H × ℝ)}
    (hG : IsFaceOf G (twoBaseHull A A)) (hsub : G ⊆ A ×ˢ {1}) :
    IsFaceOf (topEmb H ⁻¹' G) A ∧ topEmb H '' (topEmb H ⁻¹' G) = G := by
  have h := (isFaceOf_twoBaseHull_iff_of_subset_top hA A hsub).1 hG
  rw [← topEmb_image] at h
  exact h.preimage_of_injective _ topEmb_injective

/-- A face of `Q'` inside the bottom base is the image of a face of `A`. -/
private theorem isFaceOf_preimage_botEmb (hA : Convex ℝ A) {G : Set (H × ℝ)}
    (hG : IsFaceOf G (twoBaseHull A A)) (hsub : G ⊆ (-A) ×ˢ {-1}) :
    IsFaceOf (botEmb H ⁻¹' G) A ∧ botEmb H '' (botEmb H ⁻¹' G) = G := by
  have h := (isFaceOf_twoBaseHull_iff_of_subset_bot A hA hsub).1 hG
  rw [← botEmb_image] at h
  exact h.preimage_of_injective _ botEmb_injective

/-- `rk μ X = rk X + 1` for a nonempty face `X` of `A - A`, for any face
`G` with carrier `μ X`. -/
private theorem rank_eq_rank_add_one_of_coe_eq (hA : PolytopeSet A) (X : Face (A - A))
    (hne : (X : Set H).Nonempty) {S : Set (H × ℝ)} (G : Face S)
    (hG : (G : Set (H × ℝ)) = twoBaseHull (diffLeft A X) (diffRight A X)) :
    G.rank = X.rank + 1 := by
  have hX : IsFaceOf (X : Set H) (A - A) := X.isFaceOf
  have hGne : (G : Set (H × ℝ)).Nonempty := by
    obtain ⟨⟨z, hz, -⟩, -⟩ := PolytopeSet.isMixed_twoBaseHull_diff hX hne
    exact ⟨z, hG ▸ hz⟩
  rw [Face.rank_eq_finrank_vectorSpan_add_one G hGne, hG,
    hA.finrank_vectorSpan_twoBaseHull_diff hX hne, Face.rank_eq_finrank_vectorSpan_add_one X hne]

/-- A face of `A`, placed in the top base of `Q'`. -/
private def topFace (hA : Convex ℝ A) (K : Face A) : Face (twoBaseHull A A) :=
  ⟨topEmb H '' K, isFaceOf_topEmb_image hA K.isFaceOf⟩

/-- A face of `A`, placed in the bottom base of `Q'` (as `(-K) × {-1}`). -/
private def botFace (hA : Convex ℝ A) (K : Face A) : Face (twoBaseHull A A) :=
  ⟨botEmb H '' K, isFaceOf_botEmb_image hA K.isFaceOf⟩

/-- The mixed face `μ X` of `Q'` for a nonempty face `X` of `A - A`. -/
private def mixedFace (hA : PolytopeSet A) (X : Face (A - A)) (hX : (X : Set H).Nonempty) :
    Face (twoBaseHull A A) :=
  ⟨twoBaseHull (diffLeft A X) (diffRight A X), hA.isFaceOf_twoBaseHull_diff X.isFaceOf hX⟩

/-- The three classes of nonempty faces of `Q' = twoBaseHull A A` (from the proof of the full-facet
difference identity): for any condition `q` on ranks that excludes `0`, the
faces of `Q'` with rank in `q` are the faces of `A` with rank in `q`, placed in the top base and in
the bottom base, and the mixed faces `μ X` for nonempty faces `X` of `A - A` with
`rk X + 1 ∈ q`. The three classes are told apart by the levels `1` and `-1` of the last
coordinate. -/
private theorem natCard_twoBaseHull (hA : PolytopeSet A) (q : ℕ → Prop) (hq : ¬ q 0) :
    Nat.card {G : Face (twoBaseHull A A) // q G.rank} =
      2 * Nat.card {K : Face A // q K.rank} +
        Nat.card {X : Face (A - A) // q (X.rank + 1) ∧ (X : Set H).Nonempty} := by
  have := hA.finite_face
  have := (hA.sub hA).finite_face
  have hne : ∀ {S : Set (H × ℝ)} (G : Face S), q G.rank → (G : Set (H × ℝ)).Nonempty :=
    fun G hG ↦ (nonempty_iff_rank_ne_zero G).2 fun h ↦ hq (h ▸ hG)
  have hneA : ∀ K : Face A, q K.rank → (K : Set H).Nonempty :=
    fun K hK ↦ (nonempty_iff_rank_ne_zero K).2 fun h ↦ hq (h ▸ hK)
  have hXf : ∀ X : Face (A - A), IsFaceOf (X : Set H) (A - A) := fun X ↦ X.isFaceOf
  let Φ : {K : Face A // q K.rank} ⊕ ({K : Face A // q K.rank} ⊕
      {X : Face (A - A) // q (X.rank + 1) ∧ (X : Set H).Nonempty}) →
      {G : Face (twoBaseHull A A) // q G.rank}
    | .inl K => ⟨topFace hA.convex K.val,
        (rank_eq_of_coe_eq_image _ topEmb_injective K.val (topFace hA.convex K.val) rfl).symm ▸
            K.property⟩
    | .inr (.inl K) => ⟨botFace hA.convex K.val,
        (rank_eq_of_coe_eq_image _ botEmb_injective K.val (botFace hA.convex K.val) rfl).symm ▸
            K.property⟩
    | .inr (.inr X) => ⟨mixedFace hA X.val X.property.2,
        (rank_eq_rank_add_one_of_coe_eq hA X.val X.property.2 (mixedFace hA X.val X.property.2)
            rfl).symm ▸ X.property.1⟩
  -- the three classes are told apart by the levels `1` and `-1` of the last coordinate
  have htop : ∀ K : Face A, ∀ z ∈ topEmb H '' K, z.2 = 1 := by rintro K _ ⟨x, -, rfl⟩; rfl
  have hbot : ∀ K : Face A, ∀ z ∈ botEmb H '' K, z.2 = -1 := by rintro K _ ⟨x, -, rfl⟩; rfl
  have htb : ∀ K K' : {K : Face A // q K.rank}, topEmb H '' (K.val : Set H) ≠ botEmb H '' K'.val :=
    fun K K' h ↦ by
      obtain ⟨x, hx⟩ := hneA K.val K.property
      have := hbot K'.val _ (h ▸ mem_image_of_mem _ hx)
      norm_num [topEmb] at this
  have hmix : ∀ X : {X : Face (A - A) // q (X.rank + 1) ∧ (X : Set H).Nonempty}, ∀ K : Face A,
      topEmb H '' (K : Set H) ≠ mixedFace hA X.val X.property.2 ∧
        botEmb H '' (K : Set H) ≠ mixedFace hA X.val X.property.2 := fun X K ↦ by
    obtain ⟨⟨z, hz, -, hz1⟩, ⟨w, hw, -, hw1⟩⟩ := PolytopeSet.isMixed_twoBaseHull_diff (hXf X.val)
      X.property.2
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := (htop K w (h ▸ hw)).symm.trans (mem_singleton_iff.1 hw1)
      norm_num at this
    · have := (hbot K z (h ▸ hz)).symm.trans (mem_singleton_iff.1 hz1)
      norm_num at this
  have hinj : Function.Injective Φ := by
    have key : ∀ x y, (((Φ x).val : Face _) : Set (H × ℝ)) = (Φ y).val → x = y := by
      rintro (K | K | X) (K' | K' | X') h
      · exact congrArg Sum.inl (Subtype.ext (SetLike.coe_injective
          ((image_injective.2 topEmb_injective) h)))
      · exact absurd h (htb K K')
      · exact absurd h (hmix X' K.val).1
      · exact absurd h.symm (htb K' K)
      · exact congrArg (fun K ↦ Sum.inr (Sum.inl K)) (Subtype.ext (SetLike.coe_injective
          ((image_injective.2 botEmb_injective) h)))
      · exact absurd h (hmix X' K.val).2
      · exact absurd h.symm (hmix X K'.val).1
      · exact absurd h.symm (hmix X K'.val).2
      · have h' := congrArg mixedDiff h
        change mixedDiff (twoBaseHull (diffLeft A X.val) (diffRight A X.val)) =
          mixedDiff (twoBaseHull (diffLeft A X'.val) (diffRight A X'.val)) at h'
        rw [hA.mixedDiff_twoBaseHull_diff (hXf X.val) X.property.2,
          hA.mixedDiff_twoBaseHull_diff (hXf X'.val) X'.property.2] at h'
        exact congrArg (fun X ↦ Sum.inr (Sum.inr X)) (Subtype.ext (SetLike.coe_injective h'))
    exact fun x y h ↦ key x y (congrArg (fun G ↦ ((G.val : Face _) : Set (H × ℝ))) h)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨G, hG⟩
    have hGne := hne G hG
    by_cases hGmix : ((G : Set (H × ℝ)) ∩ A ×ˢ {1}).Nonempty ∧
        ((G : Set (H × ℝ)) ∩ (-A) ×ˢ {-1}).Nonempty
    · obtain ⟨hXf, hXne, hGeq⟩ := hA.exists_eq_twoBaseHull_diff G.isFaceOf hGmix
      let X : Face (A - A) := ⟨mixedDiff G, hXf⟩
      have hrank : G.rank = X.rank + 1 := rank_eq_rank_add_one_of_coe_eq hA X hXne G hGeq
      exact ⟨.inr (.inr ⟨X, hrank ▸ hG, hXne⟩), Subtype.ext (SetLike.coe_injective hGeq.symm)⟩
    rcases (hA.subset_or_subset_of_not_mixed G.isFaceOf hGne hGmix).or with hsub | hsub
    · obtain ⟨hK, hKG⟩ := isFaceOf_preimage_topEmb hA.convex G.isFaceOf hsub
      let K : Face A := ⟨_, hK⟩
      have hrank : G.rank = K.rank := rank_eq_of_coe_eq_image _ topEmb_injective K G hKG.symm
      exact ⟨.inl ⟨K, hrank ▸ hG⟩, Subtype.ext (SetLike.coe_injective hKG)⟩
    · obtain ⟨hK, hKG⟩ := isFaceOf_preimage_botEmb hA.convex G.isFaceOf hsub
      let K : Face A := ⟨_, hK⟩
      have hrank : G.rank = K.rank := rank_eq_of_coe_eq_image _ botEmb_injective K G hKG.symm
      exact ⟨.inr (.inl ⟨K, hrank ▸ hG⟩), Subtype.ext (SetLike.coe_injective hKG)⟩
  rw [← Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_sum, Nat.card_sum, two_mul, add_assoc]

/-- **Face numbers of the two-base hull** (generic form): for a polytope `A` and `Q' = twoBaseHull
A A`, `f_r(Q') = 2 f_r(A) + f_{r-1}(A - A)`, that is
`f[Q', r + 1] = 2 f[A, r + 1] + #{nonempty faces of A - A of rank r}`. The nonempty faces of `Q'`
lie in the top base, in the bottom base, or are mixed; the first two
classes are the faces of `A`, placed by the injective affine maps `h ↦ (h, 1)` and `h ↦ (-h, -1)`,
and the mixed faces are the `μ X`, with `rk μ X = rk X + 1` (the mixed faces lemma (b), (c)). For
`r = 0` the last term is `0`. -/
theorem PolytopeSet.natCard_rank_twoBaseHull (hA : PolytopeSet A) (r : ℕ) :
    f[twoBaseHull A A, r + 1] =
      2 * f[A, r + 1] + Nat.card {X : Face (A - A) // X.rank = r ∧ (X : Set H).Nonempty} := by
  rw [natCard_twoBaseHull hA (· = r + 1) (by simp)]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by simp))

/-- **Face count of the two-base hull** (generic form): `s(Q') = 2 s(A) + s(A - A)` for a polytope
`A` and `Q' = twoBaseHull A A`. -/
theorem PolytopeSet.faceCount_twoBaseHull (hA : PolytopeSet A) :
    faceCount (twoBaseHull A A) = 2 * faceCount A + faceCount (A - A) := by
  rw [faceCount_eq_natCard_rank_ne_zero, faceCount_eq_natCard_rank_ne_zero A,
    natCard_twoBaseHull hA (· ≠ 0) (by simp)]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by simp))

end TwoBaseHull

/-! ### The full-facet instance -/

section FullFacet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The translation `h ↦ h + p` from a submodule `V` into `E`. -/
private def translFrom (V : Submodule ℝ E) (p : E) : V →ᵃ[ℝ] E :=
  ⟨fun h ↦ (h : E) + p, V.subtype, fun h v ↦ by simp [add_assoc]⟩

private theorem translFrom_injective (V : Submodule ℝ E) (p : E) :
    Function.Injective (translFrom V p) :=
  fun _ _ h ↦ Subtype.ext (add_right_cancel h)

variable {Q : Set E}

/-- The normal form of a full facet, as used for counting:
with the facet functional `φ` of `F` and a point `p ∈ F`, the base
`F₀ = {h ∈ ker φ | h + p ∈ F}` is a polytope, `Q = Ψ (twoBaseHull F₀ F₀)`, `F` is the translate
`F₀ + p`, and `F - F` is `F₀ - F₀`, included in `E`. -/
private theorem CentralAt.exists_normalForm (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    ∃ (φ : Module.Dual ℝ E) (p : E) (hp : φ p = 1),
      PolytopeSet {h : LinearMap.ker φ | (h : E) + p ∈ F} ∧
      Q = (normalFormEquiv hp).toLinearMap.toAffineMap ''
        twoBaseHull {h : LinearMap.ker φ | (h : E) + p ∈ F}
          {h : LinearMap.ker φ | (h : E) + p ∈ F} ∧
      (F : Set E) = translFrom (LinearMap.ker φ) p '' {h : LinearMap.ker φ | (h : E) + p ∈ F} ∧
      (F : Set E) - (F : Set E) = (LinearMap.ker φ).subtype.toAffineMap ''
        ({h : LinearMap.ker φ | (h : E) + p ∈ F} - {h : LinearMap.ker φ | (h : E) + p ∈ F}) := by
  -- the facet is nonempty and proper
  have hne : (F : Set E).Nonempty := by
    obtain ⟨x, hx⟩ := hQ.extremePoints_nonempty hfull.nonempty
    rcases hF.2 hx with hx | hx
    · exact ⟨x, hx⟩
    · exact ⟨-x, hx⟩
  have hFQ : (F : Set E) ≠ Q := by
    intro h
    have := hF.1
    rw [Face.rank_eq_finrank_vectorSpan_add_one F hne, h, ← direction_affineSpan, hfull,
      AffineSubspace.direction_top, finrank_top] at this
    omega
  obtain ⟨φ, -, hFφ⟩ := hQ.exists_dual_eq_level (hc.core_zero hQ hfull) F.isFaceOf hne hFQ
  change (F : Set E) = _ at hFφ
  have hF1 : ∀ x ∈ (F : Set E), φ x = 1 := fun x hx ↦ by rw [hFφ] at hx; exact hx.2
  obtain ⟨p, hpF⟩ := hne
  have hp : φ p = 1 := hF1 p hpF
  set F₀ := {h : LinearMap.ker φ | (h : E) + p ∈ F}
  have hmem : ∀ x ∈ (F : Set E), ∃ h : LinearMap.ker φ, h ∈ F₀ ∧ (h : E) + p = x :=
    fun x hx ↦ ⟨⟨x - p, by simp [hF1 x hx, hp]⟩, by simpa [F₀] using hx, sub_add_cancel x p⟩
  refine ⟨φ, p, hp, hQ.polytopeSet_facetBase F hFφ hp, ?_, ?_, ?_⟩
  · exact (hc.eq_convexHull_union_neg_of_extremePoints_subset hQ F.isFaceOf.isExtreme.subset
      hF.2).trans (normalFormEquiv_image_convexHull hp hF1).symm
  · ext x
    exact ⟨fun hx ↦ hmem x hx, fun ⟨h, hh, hx⟩ ↦ hx ▸ hh⟩
  · ext x
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a', ha', rfl⟩ := hmem a ha
      obtain ⟨b', hb', rfl⟩ := hmem b hb
      exact ⟨a' - b', sub_mem_sub ha' hb', by simp⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨_, ha, _, hb, by simp⟩

/-- The full-facet count for any condition `q` on ranks that excludes `0`, transported from the
two-base hull through `Ψ`, `h ↦ h + p` and the inclusion of `ker φ`. -/
private theorem CentralAt.natCard_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (q : ℕ → Prop) (hq : ¬ q 0) :
    Nat.card {K : Face Q // q K.rank} =
      2 * Nat.card {K : Face (F : Set E) // q K.rank} +
        Nat.card {X : Face ((F : Set E) - (F : Set E)) // q (X.rank + 1) ∧
          (X : Set E).Nonempty} := by
  obtain ⟨φ, p, hp, hF₀, hQeq, hFeq, hDeq⟩ := hc.exists_normalForm hQ hfull hF
  have e1 := (congrArg (fun S ↦ Nat.card {K : Face S // q K.rank}) hQeq).trans
    (natCard_image_of_injective _ (normalFormEquiv hp).injective _ q)
  have e2 := (congrArg (fun S ↦ Nat.card {K : Face S // q K.rank}) hFeq).trans
    (natCard_image_of_injective _ (translFrom_injective _ p) _ q)
  have e3 := (congrArg (fun S ↦ Nat.card {K : Face S // (fun k ↦ q (k + 1) ∧ k ≠ 0) K.rank})
    hDeq).trans (natCard_image_of_injective (LinearMap.ker φ).subtype.toAffineMap
      (LinearMap.ker φ).injective_subtype _ fun k ↦ q (k + 1) ∧ k ≠ 0)
  simp only at e1 e2 e3
  rw [e1, e2, natCard_nonempty_eq, e3, natCard_twoBaseHull hF₀ q hq, natCard_nonempty_eq]

/-- **The full-facet difference identity, face numbers**: for a full facet `F` of a centred
centrally symmetric
full-dimensional polytope `Q`, `f_r(Q) = 2 f_r(F) + f_{r-1}(F - F)`, that is
`f[Q, r + 1] = 2 f[F, r + 1] + #{nonempty faces of F - F of rank r}`. The facet functional is
obtained from `PolytopeSet.exists_dual_eq_level`; the identity is
`PolytopeSet.natCard_rank_twoBaseHull` for the base `F₀`, transported through `normalFormEquiv`. -/
theorem CentralAt.natCard_rank_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (r : ℕ) :
    f[Q, r + 1] = 2 * f[(F : Set E), r + 1] +
      Nat.card {X : Face ((F : Set E) - (F : Set E)) // X.rank = r ∧ (X : Set E).Nonempty} := by
  rw [hc.natCard_of_isFullFacet hQ hfull hF (· = r + 1) (by simp)]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by simp))

/-- **The full-facet difference identity, face count**: `s(Q) = 2 s(F) + s(F - F)` for a full facet
`F`. -/
theorem CentralAt.faceCount_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) :
    faceCount Q = 2 * faceCount (F : Set E) + faceCount ((F : Set E) - (F : Set E)) := by
  rw [faceCount_eq_natCard_rank_ne_zero, faceCount_eq_natCard_rank_ne_zero (F : Set E),
    hc.natCard_of_isFullFacet hQ hfull hF (· ≠ 0) (by simp)]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by simp))

/-- **The full-facet difference identity, facets**:
for `d = finrank E ≥ 2`, `f_n(Q) = 2 + f_{n-1}(F - F)` with `n = d - 1`, that is
`f[Q, d] = 2 + #{faces of F - F of rank d - 1}`: the only face of `F` of rank `d` is `F`. For
`d = 1` the identity fails (`Q` is a segment, and the empty face of `F - F = {0}` has rank `0`). -/
theorem CentralAt.natCard_facets_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h2 : 2 ≤ finrank ℝ E) :
    f[Q, finrank ℝ E] =
      2 + Nat.card {X : Face ((F : Set E) - (F : Set E)) // X.rank + 1 = finrank ℝ E} := by
  obtain ⟨r, hr⟩ : ∃ r, finrank ℝ E = r + 1 + 1 := ⟨finrank ℝ E - 2, by omega⟩
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hF.1]
    omega
  have hFd : finrank ℝ (vectorSpan ℝ (F : Set E)) = r + 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [hF.1] at this
    omega
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  rw [hr, hc.natCard_rank_of_isFullFacet hQ hfull hF (r + 1),
    hFpoly.natCard_rank_eq_finrank_add_one hFne hFd, mul_one]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ by
    rw [nonempty_iff_rank_ne_zero]
    omega))

/-- **The full-facet difference identity, edges**:
for `finrank E ≥ 2`, `f_1(Q) = 2 f_1(F) + 2 a(F)`, where `2 a(F)` is the number of ordered strictly
antipodal pairs of `F`. This is (a) for `r = 1`, since the vertices of `F - F` correspond to the
ordered strictly antipodal pairs (`PolytopeSet.ncard_extremePoints_sub_self`, as `F` has at least
two points). -/
theorem CentralAt.natCard_edges_of_isFullFacet (hQ : PolytopeSet Q) (hc : CentralAt 0 Q)
    (hfull : FullDim Q) {F : Face Q} (hF : IsFullFacet F) (h2 : 2 ≤ finrank ℝ E) :
    f[Q, 2] = 2 * f[(F : Set E), 2] +
      Nat.card {p : E × E // IsStrictlyAntipodal (F : Set E) p.1 p.2} := by
  have hFpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hQ
  have hFne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← Face.rank_eq_zero_iff, hF.1]
    omega
  have hFnt : (F : Set E).Nontrivial := by
    rw [← not_subsingleton_iff, ← vectorSpan_eq_bot_iff_subsingleton ℝ]
    intro h
    have := Face.rank_eq_finrank_vectorSpan_add_one F hFne
    rw [hF.1, h, finrank_bot] at this
    omega
  have h := hc.natCard_rank_of_isFullFacet hQ hfull hF 1
  simp only [Nat.reduceAdd] at h
  rw [← hFpoly.ncard_extremePoints_sub_self hFnt, ← (hFpoly.sub hFpoly).natCard_rank_eq_one]
  refine h.trans (congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun X ↦ ?_)))
  rw [nonempty_iff_rank_ne_zero]
  omega

end FullFacet

end KalaiD5
