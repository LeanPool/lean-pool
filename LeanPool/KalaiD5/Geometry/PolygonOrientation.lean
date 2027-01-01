/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Exposed
public import LeanPool.KalaiD5.Geometry.FaceStructure

/-!
# Orientation of a polygon by a sign test

Throughout, `E` is a real vector space with no finite-dimension or topology assumption, and an
alternating bilinear form is a bilinear map `A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` with `A u u = 0` for all `u`.

* `cramer_identity`: in a plane `W`, `A(v,w) u + A(w,u) v + A(u,v) w = 0`.
* `alt_sub_sub_rotate`: `A(b - a, c - a)` is invariant under the cyclic rotation
  `(a,b,c) ↦ (b,c,a)`; this is the identity behind clause (d).
* `PolytopeSet.exists_oriented_listing`: the vertices of a polygon `C` (a polytope with
  two-dimensional vector span) can be listed as `x₀, x₁, …, x_{p-1}`, with `p ≥ 3` and
  `A(x_j - x_i, x_l - x_i) > 0` for all `i < j < l`; clauses (a) and (b).

The order is a sign test, not an angular sort: `x₀` is exposed by a linear functional `ψ`, the
other vertices are compared by the real key `A(d, y - x₀) / ψ(y - x₀)` for a fixed `d` with
`ψ d > 0`, which the Cramer identity shows to induce `y ≺ z ↔ 0 < A(y - x₀, z - x₀)` (steps
(2)–(4)). Applying `ψ` to the Cramer identity, with `d` in place of one of
the three vectors, gives this; transitivity of `≺` is then that of `<` on `ℝ`. The general case `0 <
i` follows
from extremality (step (5)). No angle, inner product or planar
embedding occurs. Clause (c) (the edges are the consecutive pairs) is not formalized here.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Alternating forms -/

/-- An alternating bilinear form is skew-symmetric. -/
private lemma alt_swap {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : ∀ u, A u u = 0) (u v : E) :
    A u v = -A v u :=
  neg_eq_iff_eq_neg.1 (LinearMap.IsAlt.neg hA u v)

/-- **Cramer identity in a plane**. If `W` is a two-dimensional
subspace and `A` is alternating, then `A(v,w) u + A(w,u) v + A(u,v) w = 0` for all `u, v, w ∈ W`.
Only the restriction of `A` to `W` matters. -/
theorem cramer_identity {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) {u v w : E} (hu : u ∈ W) (hv : v ∈ W)
    (hw : w ∈ W) : A v w • u + A w u • v + A u v • w = 0 := by
  have : Module.Finite ℝ W := Module.finite_of_finrank_eq_succ hW
  let b := Module.finBasisOfFinrankEq ℝ W hW
  -- Every vector of `W` is a combination of the two basis vectors.
  have key : ∀ x ∈ W, ∃ s t : ℝ, x = s • (b 0 : E) + t • (b 1 : E) := by
    intro x hx
    refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Fin.sum_univ_two] at h
    simpa using h.symm
  obtain ⟨u₁, u₂, rfl⟩ := key u hu
  obtain ⟨v₁, v₂, rfl⟩ := key v hv
  obtain ⟨w₁, w₂, rfl⟩ := key w hw
  have h10 := alt_swap hA (b 1 : E) (b 0 : E)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA, h10]
  module

/-- The orientation `A(b - a, c - a)` of a triple is invariant under cyclic rotation of the triple
(the identity behind the rotation invariance of positive orientation). -/
theorem alt_sub_sub_rotate (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) (a b c : E) :
    A (b - a) (c - a) = A (c - b) (a - b) := by
  simp only [map_sub, LinearMap.sub_apply, hA]
  linarith [alt_swap hA a b, alt_swap hA a c, alt_swap hA b c]

/-- Nondegeneracy in a plane: if `A` is nonzero on the plane `W`, `u ≠ 0` and `A(u,v) = 0`, then
`v` is a multiple of `u`. Proved from the Cramer identity. -/
private lemma exists_eq_smul_of_alt_eq_zero {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAalt : ∀ u, A u u = 0) (hA : ∃ p ∈ W, ∃ q ∈ W, A p q ≠ 0)
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hu0 : u ≠ 0) (huv : A u v = 0) :
    ∃ r : ℝ, v = r • u := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA
  -- Some `w ∈ W` has `A(w,u) ≠ 0`, otherwise `A(p,q) u = 0` by the Cramer identity.
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ W, A w u ≠ 0 := by
    by_contra! h
    have hc := cramer_identity hW A hAalt hu hp hq
    rw [h q hq, alt_swap hAalt u p, h p hp, neg_zero, zero_smul, zero_smul, add_zero,
      add_zero, smul_eq_zero] at hc
    exact hc.elim hpq hu0
  have hc := cramer_identity hW A hAalt hu hv hw
  rw [huv, zero_smul, add_zero] at hc
  refine ⟨-(A v w / A w u), smul_right_injective E hwu ?_⟩
  change A w u • v = A w u • (-(A v w / A w u) • u)
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ hwu, neg_smul]
  exact eq_neg_of_add_eq_zero_right hc

/-- Three distinct vertices `x₀, y, z` of a set whose vector span is a plane on which `A` is
nonzero have nonzero orientation `A(y - x₀, z - x₀)`: otherwise they would be collinear. -/
private lemma alt_sub_ne_zero {C : Set E} (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2)
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAalt : ∀ u, A u u = 0)
    (hA : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0) {x₀ y z : E}
    (hx₀ : x₀ ∈ extremePoints ℝ C) (hy : y ∈ extremePoints ℝ C) (hz : z ∈ extremePoints ℝ C)
    (hx₀y : x₀ ≠ y) (hx₀z : x₀ ≠ z) (hyz : y ≠ z) : A (y - x₀) (z - x₀) ≠ 0 := by
  intro h0
  obtain ⟨r, hr⟩ := exists_eq_smul_of_alt_eq_zero h2 hAalt hA
    (vsub_mem_vectorSpan ℝ hy.1 hx₀.1) (vsub_mem_vectorSpan ℝ hz.1 hx₀.1)
    (sub_ne_zero.2 hx₀y.symm) h0
  refine not_collinear_of_mem_extremePoints hx₀ hy hz hx₀y hx₀z hyz
    ((collinear_iff_of_mem (p₀ := x₀) (mem_insert _ _)).2 ⟨y - x₀, ?_⟩)
  simp only [mem_insert_iff, mem_singleton_iff, vadd_eq_add]
  rintro p (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [← vsub_eq_sub y, ← hr, vsub_eq_sub, sub_add_cancel]⟩

/-- A vertex `x₀` of a polytope is exposed: some linear functional `ψ` has `ψ(y - x₀) < 0` for
every other point `y` of the polytope. -/
private lemma exists_dual_lt_of_mem_extremePoints {C : Set E} (hC : PolytopeSet C) {x₀ : E}
    (hx₀ : x₀ ∈ extremePoints ℝ C) :
    ∃ ψ : Module.Dual ℝ E, ∀ y ∈ C, y ≠ x₀ → ψ (y - x₀) < 0 := by
  have hF : IsFaceOf {x₀} C := ⟨convex_singleton x₀, isExtreme_singleton.2 hx₀⟩
  obtain ⟨ψ, hψ⟩ := hF.exists_eq_argmax hC (singleton_nonempty x₀)
  have hmax : ∀ y ∈ C, ψ y ≤ ψ x₀ := by
    have h : x₀ ∈ {x ∈ C | ∀ y ∈ C, ψ y ≤ ψ x} := hψ ▸ mem_singleton x₀
    exact h.2
  refine ⟨ψ, fun y hy hne ↦ ?_⟩
  rw [map_sub, sub_neg]
  refine lt_of_le_of_ne (hmax y hy) fun h ↦ hne ?_
  have hy' : y ∈ ({x₀} : Set E) := by
    rw [hψ]
    exact ⟨hy, fun z hz ↦ h ▸ hmax z hz⟩
  exact hy'

/-- Clause (a): a polygon has at least three vertices. If all vertices lay in `{x₀} ∪ S` with
`|S| ≤ 1`, the vector span would be a line, on which `A` vanishes. -/
private lemma two_le_card {C : Set E} (hC : PolytopeSet C) {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hAalt : ∀ u, A u u = 0) (hA : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0)
    {x₀ : E} {S : Finset E} (hS : extremePoints ℝ C ⊆ insert x₀ (S : Set E)) : 2 ≤ S.card := by
  by_contra! hlt
  obtain ⟨y, hy⟩ := Finset.card_le_one_iff_subset_singleton.1 (Nat.lt_succ_iff.1 hlt)
  have hV : extremePoints ℝ C ⊆ {x₀, y} := hS.trans (insert_subset_insert (by exact_mod_cast hy))
  have hW : vectorSpan ℝ C ≤ ℝ ∙ (x₀ - y) := by
    rw [← vsub_eq_sub, ← vectorSpan_pair, ← hC.convexHull_extremePoints, ← direction_affineSpan,
      affineSpan_convexHull, direction_affineSpan]
    exact vectorSpan_mono ℝ hV
  obtain ⟨u, hu, w, hw, hne⟩ := hA
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hW hu)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hW hw)
  simp [hAalt, alt_swap hAalt x₀ y] at hne

/-- The sign test as a comparison of real keys.
Let `ψ(d) > 0` and `ψ(u), ψ(v) < 0` for `d, u, v` in the plane `W`. Then `A(u,v) > 0` if and only if
`A(d,u)/ψ(u) < A(d,v)/ψ(v)`: apply `ψ` to the Cramer identity for `d, u, v`. -/
private lemma alt_pos_iff_div_lt {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAalt : ∀ u, A u u = 0) (ψ : Module.Dual ℝ E) {d u v : E}
    (hd : d ∈ W) (hu : u ∈ W) (hv : v ∈ W) (hψd : 0 < ψ d) (hψu : ψ u < 0) (hψv : ψ v < 0) :
    0 < A u v ↔ A d u / ψ u < A d v / ψ v := by
  have hc := congrArg ψ (cramer_identity hW A hAalt hd hu hv)
  simp only [map_add, map_smul, smul_eq_mul, map_zero, alt_swap hAalt v d] at hc
  rw [← neg_div_neg_eq (A d u), ← neg_div_neg_eq (A d v),
    div_lt_div_iff₀ (neg_pos.2 hψu) (neg_pos.2 hψv)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Let `a, b, e` be points of a convex set `C`
whose vector span is a plane, and `c` a vertex of `C` different from them. If the triples
`(a,b,c)`, `(a,c,e)` and `(a,b,e)` are positively oriented, so is `(b,c,e)`: otherwise the Cramer
identity writes `c` as a convex combination of `a, b, e`, contradicting extremality. -/
private lemma alt_pos_of_mem_extremePoints {C : Set E} (hCc : Convex ℝ C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hAalt : ∀ u, A u u = 0) {a b c e : E} (ha : a ∈ C) (hb : b ∈ C)
    (hc : c ∈ extremePoints ℝ C) (he : e ∈ C) (hca : c ≠ a) (hcb : c ≠ b) (hce : c ≠ e)
    (h₁ : 0 < A (b - a) (c - a)) (h₂ : 0 < A (c - a) (e - a)) (h₃ : 0 < A (b - a) (e - a)) :
    0 < A (c - b) (e - b) := by
  have hcr := cramer_identity h2 A hAalt (vsub_mem_vectorSpan ℝ hb ha)
    (vsub_mem_vectorSpan ℝ hc.1 ha) (vsub_mem_vectorSpan ℝ he ha)
  simp only [vsub_eq_sub, alt_swap hAalt (e - a) (b - a)] at hcr
  have hexp : ∀ u v w : E, A (v - u) (w - u) = A v w + A u v - A u w := fun u v w ↦ by
    simp only [map_sub, LinearMap.sub_apply, hAalt]
    linarith [alt_swap hAalt v u]
  rw [show c - b = (c - a) - (b - a) by abel, show e - b = (e - a) - (b - a) by abel, hexp]
  by_contra! hle
  -- With `D = A(b-a, e-a)`, the Cramer identity gives
  -- `c = (1 - α - γ) a + α b + γ e` for `α = A(c-a, e-a)/D` and `γ = A(b-a, c-a)/D`.
  set D := A (b - a) (e - a)
  set α := A (c - a) (e - a) / D with hα
  set γ := A (b - a) (c - a) / D with hγ
  have hcomb : c = (1 - α - γ) • a + α • b + γ • e := by
    apply smul_right_injective E h₃.ne'
    simp only [hα, hγ, smul_add, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ h₃.ne']
    linear_combination (norm := module) (-1 : ℝ) • hcr
  have hαγ : α + γ ≤ 1 := by
    rw [hα, hγ, ← add_div, div_le_one h₃]
    linarith
  have hmem : c ∈ convexHull ℝ ({a, b, e} : Set E) := by
    have hsum := (convex_convexHull ℝ ({a, b, e} : Set E)).sum_mem (t := Finset.univ)
      (w := ![1 - α - γ, α, γ]) (z := ![a, b, e]) ?_ ?_ ?_
    · rw [hcomb]
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    · intro i _
      fin_cases i
      · simpa [le_sub_iff_add_le'] using hαγ
      · exact (div_pos h₂ h₃).le
      · exact (div_pos h₁ h₃).le
    · simp only [Fin.sum_univ_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)
  have hsub : convexHull ℝ ({a, b, e} : Set E) ⊆ C :=
    convexHull_min (insert_subset ha (insert_subset hb (singleton_subset_iff.2 he))) hCc
  have := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hc⟩)
  simp only [mem_insert_iff, mem_singleton_iff] at this
  rcases this with h | h | h
  exacts [hca h, hcb h, hce h]

/-- A finite set on which a real-valued key is injective can be listed in increasing order of the
key. -/
private lemma exists_listing_strictMono {α : Type*} {S : Finset α} {m : ℕ} (hm : S.card = m)
    (g : α → ℝ) (hg : InjOn g S) :
    ∃ y : Fin m → α, (∀ k, y k ∈ S) ∧ (∀ z ∈ S, ∃ k, y k = z) ∧ StrictMono (g ∘ y) := by
  classical
  have hT : (S.image g).card = m := (Finset.card_image_of_injOn hg).trans hm
  set φ := (S.image g).orderEmbOfFin hT
  have hφ : ∀ k, ∃ z ∈ S, g z = φ k := fun k ↦
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hT k)
  choose y hyS hyg using hφ
  refine ⟨y, hyS, fun z hz ↦ ?_, fun k l hkl ↦ ?_⟩
  · obtain ⟨k, hk⟩ : g z ∈ range φ := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem g hz)
    exact ⟨k, hg (hyS k) hz ((hyg k).trans hk)⟩
  · simpa only [Function.comp_apply, hyg] using φ.strictMono hkl

/-- **Oriented listing of a polygon**. Let `C` be
a polytope whose vector span `W_C` is two-dimensional, `A` an alternating bilinear form that is
nonzero on `W_C`, and `x₀` a vertex of `C`. Then the vertices of `C` can be listed without
repetition as `x₀ = x 0, x 1, …, x (p - 1)` with `A(x j - x i, x l - x i) > 0` for all `i < j < l`.
The index type `Fin (n + 3)` records clause (a), `p = f₀(C) ≥ 3`.

The form `A` is given on all of `E`, alternating there, with `A u w ≠ 0` for some `u, w ∈ W_C`.
This is equivalent to assuming a nonzero alternating form on `W_C`: only the
restriction of `A` to `W_C` enters, the restriction of an alternating form is alternating, and
every bilinear form on a subspace extends to `E` (extend along a linear projection onto the
subspace; an alternating form on `W_C` extends to an alternating form on `E`).

The order is a sign test, not an angular sort (proof steps (1)–(5)): no angle, inner product or
planar embedding is used. -/
theorem PolytopeSet.exists_oriented_listing {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hAalt : ∀ u, A u u = 0) (hA : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0)
    {x₀ : E} (hx₀ : x₀ ∈ Set.extremePoints ℝ C) :
    ∃ (n : ℕ) (x : Fin (n + 3) → E), Function.Injective x ∧
      Set.range x = Set.extremePoints ℝ C ∧ x 0 = x₀ ∧
      ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (x j - x i) (x l - x i) := by
  classical
  -- (1) A linear functional `ψ` exposing `x₀`.
  obtain ⟨ψ, hψ⟩ := exists_dual_lt_of_mem_extremePoints hC hx₀
  -- The other vertices.
  set S := hC.extremePoints_finite.toFinset.erase x₀ with hS_def
  have hS : ∀ y, y ∈ S ↔ y ∈ extremePoints ℝ C ∧ y ≠ x₀ := fun y ↦ by
    rw [hS_def, Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]
  have hVS : extremePoints ℝ C = insert x₀ (S : Set E) := by
    ext y
    by_cases hy : y = x₀
    · simp [hy, hx₀]
    · simp [hS, hy]
  -- (a) At least two other vertices.
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 2 :=
    ⟨S.card - 2, by have := two_le_card hC hAalt hA hVS.subset; omega⟩
  -- (2)–(3) The sign test as a comparison of real keys.
  obtain ⟨y₁, hy₁⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hSC : ∀ y ∈ S, y ∈ C := fun y hy ↦ ((hS y).1 hy).1.1
  have hψS : ∀ y ∈ S, ψ (y - x₀) < 0 := fun y hy ↦ hψ y (hSC y hy) ((hS y).1 hy).2
  have hd : 0 < ψ (x₀ - y₁) := by
    rw [← neg_sub, map_neg]
    exact neg_pos.2 (hψS y₁ hy₁)
  set g : E → ℝ := fun y ↦ A (x₀ - y₁) (y - x₀) / ψ (y - x₀)
  have hg : ∀ y ∈ S, ∀ z ∈ S, (0 < A (y - x₀) (z - x₀) ↔ g y < g z) := fun y hy z hz ↦
    alt_pos_iff_div_lt h2 hAalt ψ (vsub_mem_vectorSpan ℝ hx₀.1 (hSC y₁ hy₁))
      (vsub_mem_vectorSpan ℝ (hSC y hy) hx₀.1) (vsub_mem_vectorSpan ℝ (hSC z hz) hx₀.1) hd
      (hψS y hy) (hψS z hz)
  have hginj : InjOn g S := by
    intro y hy z hz hyz
    by_contra hne
    have h0 := alt_sub_ne_zero h2 hAalt hA hx₀ ((hS y).1 hy).1 ((hS z).1 hz).1
      (Ne.symm ((hS y).1 hy).2) (Ne.symm ((hS z).1 hz).2) hne
    rcases h0.lt_or_gt with h | h
    · refine ((hg z hz y hy).1 ?_).ne' hyz
      rw [alt_swap hAalt]
      exact neg_pos.2 h
    · exact ((hg y hy z hz).1 h).ne hyz
  -- (4) List the other vertices increasingly.
  obtain ⟨y, hyS, hyon, hymono⟩ := exists_listing_strictMono hn g hginj
  have hy_pos : ∀ k l, k < l → 0 < A (y k - x₀) (y l - x₀) := fun k l hkl ↦
    (hg _ (hyS k) _ (hyS l)).2 (hymono hkl)
  have hyinj : Function.Injective y := hymono.injective.of_comp
  refine ⟨n, Fin.cons x₀ y, ?_, ?_, rfl, ?_⟩
  · rw [Fin.cons_injective_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ((hS _).1 (hyS k)).2 hk, hyinj⟩
  · rw [Fin.range_cons, hVS]
    congr 1
    ext z
    exact ⟨by rintro ⟨k, rfl⟩; exact hyS k, fun hz ↦ hyon z hz⟩
  -- (5) The general case.
  · intro i j l hij hjl
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjl))
    rw [Fin.succ_lt_succ_iff] at hjl
    simp only [Fin.cons_succ]
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hy_pos j l hjl
    | succ i =>
      rw [Fin.succ_lt_succ_iff] at hij
      simp only [Fin.cons_succ]
      exact alt_pos_of_mem_extremePoints hC.convex h2 hAalt hx₀.1 (hSC _ (hyS i))
        ((hS _).1 (hyS j)).1 (hSC _ (hyS l)) ((hS _).1 (hyS j)).2 (hyinj.ne hij.ne')
        (hyinj.ne hjl.ne) (hy_pos i j hij) (hy_pos j l hjl) (hy_pos i l (hij.trans hjl))

end KalaiD5
