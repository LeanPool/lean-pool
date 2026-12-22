/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarPolytope

/-!
# Normalized facet functionals, support faces of Minkowski sums, and the facet description

Support faces are written inline as `{x ∈ P | ∀ y ∈ P, ℓ y ≤ ℓ x}`, as in `Exposed.lean`. The
hypothesis `h0` is the core-point-`0` condition `∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P`; the
facet functionals are usually stated for a centred centrally symmetric `P`, which is covered by
`CentralAt.core_zero`.

* `PolytopeSet.exists_dual_eq_level`, `eq_of_facet_level`: a nonempty proper face is the level set
  `{φ = 1}` of a functional with `φ ≤ 1` on `P`, and for a facet the functional is unique.
* `PolytopeSet.add`, `PolytopeSet.neg`, `argmax_add`, `mem_argmax_of_add_mem_argmax`, `argmax_neg`:
  Minkowski sums and negatives of polytopes, and their support faces. These need no finiteness or
  nonemptiness hypotheses.
* `PolytopeSet.mem_iff_forall_facet_level`, `PolytopeSet.span_facet_level`: the facet description
  `P = {x | φ x ≤ 1 for all facet functionals φ}` and the facet functionals span the dual. This is
  proved through polarity (the vertices of `P°` are the facet functionals of `P`, through
  `polarFaceEquiv` and rank duality), not through Minkowski–Weyl.
* `CentralAt.neg_facet_level`, `CentralAt.two_mul_finrank_le_ncard_extremePoints`,
  `CentralAt.two_mul_finrank_le_natCard_facets`: a centrally symmetric full-dimensional polytope
  has at least `2 d` vertices and at least `2 d` facets.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}

/-! ### Normalized functionals of faces -/

/-- A nonempty proper face `G` of a polytope `P` with core point `0` is the level set `{φ = 1}` of a
functional `φ` with `φ ≤ 1` on `P`. -/
theorem PolytopeSet.exists_dual_eq_level (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {G : Set E} (hG : IsFaceOf G P) (hne : G.Nonempty)
    (hGP : G ≠ P) :
    ∃ φ : Module.Dual ℝ E, (∀ x ∈ P, φ x ≤ 1) ∧ G = {x ∈ P | φ x = 1} := by
  obtain ⟨φ, ⟨hφ, h1⟩, hφG⟩ := exists_polarFace_eq hP h0 hG hne hGP
  exact ⟨φ, hφ, Subset.antisymm (fun x hx ↦ ⟨hG.isExtreme.subset hx, h1 x hx⟩)
    fun x hx ↦ hφG x hx.1 hx.2⟩

/-- A functional is determined by a facet it exposes at level `1`: if `G` has rank `d`, and `φ`, `ψ`
satisfy `G = {φ = 1} ∩ P = {ψ = 1} ∩ P`, then `φ = ψ`. The bounds `φ ≤ 1`, `ψ ≤ 1` on `P` are not
needed. -/
theorem eq_of_facet_level [FiniteDimensional ℝ E] (G : Face P) (hG : G.rank = finrank ℝ E)
    {φ ψ : Module.Dual ℝ E} (hGφ : (G : Set E) = {x ∈ P | φ x = 1})
    (hGψ : (G : Set E) = {x ∈ P | ψ x = 1}) : φ = ψ := by
  rcases (G : Set E).eq_empty_or_nonempty with hemp | ⟨g, hg⟩
  · -- the rank is `0`, so the space is trivial
    have : finrank ℝ E = 0 := by rw [← hG]; exact (Face.rank_eq_zero_iff G).2 hemp
    have : Subsingleton E := Module.finrank_zero_iff.1 this
    exact Subsingleton.elim _ _
  have hφg : φ g = 1 := by rw [hGφ] at hg; exact hg.2
  have hψg : ψ g = 1 := by rw [hGψ] at hg; exact hg.2
  have hφ1 : ∀ x ∈ (G : Set E), φ x = 1 := fun x hx ↦ by rw [hGφ] at hx; exact hx.2
  have hψ1 : ∀ x ∈ (G : Set E), ψ x = 1 := fun x hx ↦ by rw [hGψ] at hx; exact hx.2
  have hφ0 : φ ≠ 0 := fun h ↦ by simp [h] at hφg
  -- `vectorSpan G` lies in `ker φ` and `ker ψ`, and `ker φ` has the same dimension
  have hle : vectorSpan ℝ (G : Set E) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hφ1 x hx, hφ1 y hy]
  have hle' : vectorSpan ℝ (G : Set E) ≤ LinearMap.ker ψ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [hψ1 x hx, hψ1 y hy]
  have hrk := Face.rank_eq_finrank_vectorSpan_add_one G ⟨g, hg⟩
  have hker : finrank ℝ (LinearMap.ker φ) + 1 = finrank ℝ E := by
    have hrange : LinearMap.range φ = ⊤ := by
      exact LinearMap.range_eq_top.2 fun r ↦ ⟨r • g, by simp [hφg]⟩
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at this
    omega
  have heq : vectorSpan ℝ (G : Set E) = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    omega
  -- for any `x`, `x - φ x • g ∈ ker φ ≤ ker ψ`, so `ψ x = φ x * ψ g = φ x`
  refine LinearMap.ext fun x ↦ ?_
  have hx : x - φ x • g ∈ LinearMap.ker φ := by simp [hφg]
  have := hle' (heq ▸ hx)
  simp [hψg] at this
  linarith

/-! ### Minkowski sums and negatives -/

/-- The Minkowski sum of two polytopes is a polytope: `conv S + conv T = conv (S + T)`. -/
theorem PolytopeSet.add {A B : Set E} (hA : PolytopeSet A) (hB : PolytopeSet B) :
    PolytopeSet (A + B) := by
  classical
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  exact ⟨S + T, by rw [Finset.coe_add, convexHull_add]⟩

/-- The negative of a polytope is a polytope. -/
theorem PolytopeSet.neg {A : Set E} (hA : PolytopeSet A) : PolytopeSet (-A) := by
  obtain ⟨S, rfl⟩ := hA
  classical
  exact ⟨S.image Neg.neg, by rw [Finset.coe_image, Set.image_neg_eq_neg, convexHull_neg]⟩

section Argmax

variable {A B : Set E}

/-- The support face of a Minkowski sum is the sum of the support faces. No hypothesis on `A` and
`B` is needed: a point `a + b` maximizing `ℓ` over `A + B` has `a` maximizing over `A` and `b` over
`B`. -/
theorem argmax_add (ℓ : Module.Dual ℝ E) :
    {x ∈ A + B | ∀ y ∈ A + B, ℓ y ≤ ℓ x} =
      {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} + {x ∈ B | ∀ y ∈ B, ℓ y ≤ ℓ x} := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hmax⟩
    refine ⟨a, ⟨ha, fun a' ha' ↦ ?_⟩, b, ⟨hb, fun b' hb' ↦ ?_⟩, rfl⟩
    · simpa using hmax (a' + b) (Set.add_mem_add ha' hb)
    · simpa using hmax (a + b') (Set.add_mem_add ha hb')
  · rintro ⟨a, ⟨ha, hamax⟩, b, ⟨hb, hbmax⟩, rfl⟩
    refine ⟨Set.add_mem_add ha hb, ?_⟩
    rintro _ ⟨a', ha', b', hb', rfl⟩
    simpa using add_le_add (hamax a' ha') (hbmax b' hb')

/-- If `a + b` maximizes `ℓ` over `A + B`, with `a ∈ A` and `b ∈ B`, then `a` maximizes `ℓ` over `A`
and `b` over `B`. -/
theorem mem_argmax_of_add_mem_argmax {ℓ : Module.Dual ℝ E} {a b : E} (ha : a ∈ A) (hb : b ∈ B)
    (h : a + b ∈ {x ∈ A + B | ∀ y ∈ A + B, ℓ y ≤ ℓ x}) :
    a ∈ {x ∈ A | ∀ y ∈ A, ℓ y ≤ ℓ x} ∧ b ∈ {x ∈ B | ∀ y ∈ B, ℓ y ≤ ℓ x} := by
  rw [argmax_add] at h
  obtain ⟨a', ha', b', hb', hab⟩ := h
  refine ⟨⟨ha, fun y hy ↦ ?_⟩, ⟨hb, fun y hy ↦ ?_⟩⟩
  · have h1 := ha'.2 y hy
    have h2 := (hb'.2 b hb)
    have := congrArg ℓ hab
    simp only [map_add] at this
    linarith [ha'.2 a ha, hb'.2 b hb]
  · have := congrArg ℓ hab
    simp only [map_add] at this
    linarith [ha'.2 a ha, hb'.2 b hb, hb'.2 y hy]

/-- The support face of the negative is the negative of the support face of the opposite functional.
-/
theorem argmax_neg (ℓ : Module.Dual ℝ E) :
    {x ∈ -A | ∀ y ∈ -A, ℓ y ≤ ℓ x} = -{x ∈ A | ∀ y ∈ A, (-ℓ) y ≤ (-ℓ) x} := by
  ext x
  simp only [Set.mem_neg, Set.mem_ofPred_eq, LinearMap.neg_apply, map_neg]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa using h (-y) (by simpa using hy)
  · simpa using h (-y) (by simpa using hy)

end Argmax

/-! ### The facet description -/

section Facets

variable [FiniteDimensional ℝ E]

/-- A vertex `ℓ` of the polar `P°` is a facet functional of `P`: the face of `P` corresponding to
the vertex `{ℓ}` under `polarFaceEquiv` is `{y ∈ P | ℓ y = 1}`, and has rank `d` by rank duality. -/
theorem PolytopeSet.exists_facet_level_of_mem_extremePoints_polar (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {ℓ : Module.Dual ℝ E}
    (hℓ : ℓ ∈ Set.extremePoints ℝ (polar P)) :
    ∃ G : Face P, G.rank = finrank ℝ E ∧ (∀ y ∈ P, ℓ y ≤ 1) ∧
      (G : Set E) = {y ∈ P | ℓ y = 1} := by
  set H : Face (polar P) := ⟨{ℓ}, convex_singleton ℓ, isExtreme_singleton.2 hℓ⟩
  have hH : H.rank = 1 :=
    (Face.rank_eq_one_iff (PolytopeSet.polytopeSet_polar hP h0) H).2 ⟨ℓ, hℓ, rfl⟩
  refine ⟨(polarFaceEquiv hP h0).symm (OrderDual.toDual H), ?_, extremePoints_subset hℓ, ?_⟩
  · have := rank_add_rank_polarFaceEquiv hP h0 ((polarFaceEquiv hP h0).symm (OrderDual.toDual H))
    simp only [OrderIso.apply_symm_apply, OrderDual.ofDual_toDual, hH] at this
    omega
  · rw [coe_polarFaceEquiv_symm]
    ext y
    change y ∈ copolarFace P {ℓ} ↔ _
    simp [copolarFace]

/-- The facet description of a polytope with core point `0`:
a point lies in `P` iff `φ x ≤ 1` for every functional `φ` with `φ ≤ 1` on `P` whose level set
`{φ = 1}` is a facet of `P`. Since `P = {x | ℓ x ≤ 1 for all ℓ ∈ P°}` and `P°` is the convex hull of
its vertices, it suffices to treat the vertices, which are facet functionals. -/
theorem PolytopeSet.mem_iff_forall_facet_level (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) {x : E} :
    x ∈ P ↔ ∀ (G : Face P) (φ : Module.Dual ℝ E), G.rank = finrank ℝ E → (∀ y ∈ P, φ y ≤ 1) →
      (G : Set E) = {y ∈ P | φ y = 1} → φ x ≤ 1 := by
  refine ⟨fun hx G φ _ hφ _ ↦ hφ x hx, fun h ↦ ?_⟩
  rw [hP.mem_iff_forall_mem_polar (zero_mem_of_core h0)]
  intro ℓ hℓ
  have hQ := PolytopeSet.polytopeSet_polar hP h0
  rw [← hQ.convexHull_extremePoints] at hℓ
  refine convexHull_min (fun v hv ↦ ?_)
    (convex_halfSpace_le (f := fun v : Module.Dual ℝ E ↦ v x)
      (Module.Dual.eval ℝ E x).isLinear 1) hℓ
  obtain ⟨G, hG, hv1, hGv⟩ := hP.exists_facet_level_of_mem_extremePoints_polar h0 hv
  exact h G v hG hv1 hGv

/-- The facet functionals of a polytope with core point `0` span the dual space: they include the
vertices of `P°`, which span the dual because `P°` has core point `0` and is the convex hull of its
vertices. -/
theorem PolytopeSet.span_facet_level (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    Submodule.span ℝ {φ : Module.Dual ℝ E | ∃ G : Face P, G.rank = finrank ℝ E ∧
      (∀ y ∈ P, φ y ≤ 1) ∧ (G : Set E) = {y ∈ P | φ y = 1}} = ⊤ := by
  refine eq_top_iff.2 ?_
  have hQ := PolytopeSet.polytopeSet_polar hP h0
  have hV : Set.extremePoints ℝ (polar P) ⊆ {φ : Module.Dual ℝ E | ∃ G : Face P,
      G.rank = finrank ℝ E ∧ (∀ y ∈ P, φ y ≤ 1) ∧ (G : Set E) = {y ∈ P | φ y = 1}} :=
    fun ℓ hℓ ↦ hP.exists_facet_level_of_mem_extremePoints_polar h0 hℓ
  have hsub : polar P ⊆ Submodule.span ℝ (Set.extremePoints ℝ (polar P)) := by
    intro x hx
    rw [← hQ.convexHull_extremePoints] at hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
  rw [← vectorSpan_eq_top_of_core (PolytopeSet.core_polar hP), vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.span_mono hV (sub_mem (hsub ha) (hsub hb))

end Facets

/-! ### Central symmetry -/

section Central

/-- A centrally symmetric set is invariant under negation. -/
private theorem neg_eq_of_centralAt (hc : CentralAt 0 P) : -P = P := by
  have h : ∀ x ∈ P, -x ∈ P := fun x hx ↦ by
    simpa [Equiv.pointReflection_apply] using hc x hx
  exact Subset.antisymm (fun x hx ↦ by simpa using h _ hx) fun x hx ↦ h x hx

/-- Negating a face-supporting functional of a centrally symmetric polytope gives one again, and
the corresponding level set is the negative: the face
opposite to `G` is `-G`, supported by `-φ`. -/
theorem CentralAt.neg_facet_level (hc : CentralAt 0 P) {φ : Module.Dual ℝ E}
    (hφ : ∀ y ∈ P, φ y ≤ 1) {G : Set E} (hG : G = {y ∈ P | φ y = 1}) :
    (∀ y ∈ P, (-φ) y ≤ 1) ∧ -G = {y ∈ P | (-φ) y = 1} := by
  have hneg := neg_eq_of_centralAt hc
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have : -y ∈ P := by rw [← hneg]; simpa using hy
    simpa using hφ _ this
  · ext y
    simp only [hG, Set.mem_neg, Set.mem_ofPred_eq, LinearMap.neg_apply, map_neg]
    rw [show -y ∈ P ↔ y ∈ P by rw [← Set.mem_neg, hneg]]

/-- A finite set `V = -V` spanning `E` has at least `2 * finrank E` elements: a linearly independent
spanning subset `b` of `V` has `finrank E` elements and is disjoint from `-b`. -/
private theorem two_mul_finrank_le_ncard_of_neg_eq [FiniteDimensional ℝ E] {V : Set E}
    (hV : V.Finite) (hneg : -V = V) (hspan : Submodule.span ℝ V = ⊤) :
    2 * finrank ℝ E ≤ V.ncard := by
  obtain ⟨b, hbV, hbspan, hli⟩ := exists_linearIndependent ℝ V
  have hb : b.Finite := hV.subset hbV
  have hcard : finrank ℝ E = b.ncard := by
    have := hb.fintype
    have := finrank_span_set_eq_card (R := ℝ) (s := b) hli
    rw [hbspan, hspan, finrank_top] at this
    rw [this, Set.ncard_eq_toFinset_card']
  have hdisj : Disjoint b (-b) := by
    rw [Set.disjoint_left]
    intro x hx hxb
    rw [Set.mem_neg] at hxb
    have hx0 : x ≠ 0 := hli.ne_zero ⟨x, hx⟩
    have hne : (⟨x, hx⟩ : b) ≠ ⟨-x, hxb⟩ := fun h ↦ hx0 (by
      have h' : x = -x := congrArg Subtype.val h
      have h2 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h']
        exact neg_add_cancel x
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hinj : Function.Injective ![(⟨x, hx⟩ : b), ⟨-x, hxb⟩] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij (by simpa using hne) | exact absurd hij.symm (by simpa
          using hne)
    have hpair : LinearIndependent ℝ ![x, -x] := by
      convert hli.comp _ hinj using 1
      ext i
      fin_cases i <;> rfl
    have h2 := LinearIndependent.pair_iff.1 hpair (1 : ℝ) 1 (by simp)
    exact one_ne_zero h2.1
  have hsub : b ∪ -b ⊆ V := Set.union_subset hbV (hneg ▸ Set.neg_subset_neg.2 hbV)
  have := Set.ncard_le_ncard hsub hV
  rw [Set.ncard_union_eq hdisj hb hb.neg, Set.ncard_neg] at this
  omega

/-- A polytope with core point `0` is spanned, as a vector space, by its vertices. -/
private theorem PolytopeSet.span_extremePoints_eq_top (hP : PolytopeSet P)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ P) :
    Submodule.span ℝ (Set.extremePoints ℝ P) = ⊤ := by
  refine eq_top_iff.2 ?_
  have hsub : P ⊆ Submodule.span ℝ (Set.extremePoints ℝ P) := by
    intro x hx
    rw [← hP.convexHull_extremePoints] at hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex hx
  rw [← vectorSpan_eq_top_of_core h0, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact sub_mem (hsub ha) (hsub hb)

/-- A centrally symmetric full-dimensional polytope in a space of dimension `d` has at least `2 d`
vertices (the vertices are symmetric and span). -/
theorem CentralAt.two_mul_finrank_le_ncard_extremePoints [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) :
    2 * finrank ℝ E ≤ (Set.extremePoints ℝ P).ncard := by
  have h0 := hc.core_zero hP hfull
  have hneg : -Set.extremePoints ℝ P = Set.extremePoints ℝ P := by
    have := image_extremePoints (𝕜 := ℝ) (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) P
    have himg : ∀ S : Set E, (LinearEquiv.neg ℝ : E ≃ₗ[ℝ] E) '' S = -S := fun S ↦
      Set.image_neg_eq_neg
    rwa [himg, himg, neg_eq_of_centralAt hc] at this
  exact two_mul_finrank_le_ncard_of_neg_eq hP.extremePoints_finite hneg
    (hP.span_extremePoints_eq_top h0)

/-- A centrally symmetric full-dimensional polytope in a space of dimension `d` has at least `2 d`
facets. Apply the vertex bound to the polar `P°`, whose
vertices give rank-`1` faces, and transfer the count to rank-`d` faces of `P` by rank duality. -/
theorem CentralAt.two_mul_finrank_le_natCard_facets [FiniteDimensional ℝ E]
    (hP : PolytopeSet P) (hfull : FullDim P) (hc : CentralAt 0 P) :
    2 * finrank ℝ E ≤ Nat.card {G : Face P // G.rank = finrank ℝ E} := by
  have h0 := hc.core_zero hP hfull
  have hQ := PolytopeSet.polytopeSet_polar hP h0
  have h1 := CentralAt.two_mul_finrank_le_ncard_extremePoints hQ (PolytopeSet.fullDim_polar hP)
    (centralAt_polar hc)
  rw [Subspace.dual_finrank_eq] at h1
  have := PolytopeSet.finite_face hQ
  -- the vertices of `P°` inject into its faces of rank `1`
  have h2 : (Set.extremePoints ℝ (polar P)).ncard ≤
      Nat.card {H : Face (polar P) // H.rank = 1} := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun v ↦ ⟨⟨{(v : Module.Dual ℝ E)}, convex_singleton _, isExtreme_singleton.2 v.2⟩,
        (Face.rank_eq_one_iff hQ _).2 ⟨v, v.2, rfl⟩⟩) fun v w h ↦ ?_
    have := congrArg (fun H : {H : Face (polar P) // H.rank = 1} ↦ ((H.1 : Face (polar P)) : Set
      (Module.Dual ℝ E))) h
    exact Subtype.ext (Set.singleton_eq_singleton_iff.1 this)
  have h3 := natCard_rank_polar hP h0 (j := finrank ℝ E) (k := 1) rfl
  omega

end Central

end KalaiD5
