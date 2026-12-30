/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonOrientation

/-!
# Edges of a polygon from an oriented listing

Throughout, `E` is a real vector space with no finite-dimension or topology assumption, and
`A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` is alternating (`A u u = 0`). Indices lie in `Fin (n + 3)`, where `i + 1`
wraps modulo `n + 3`.

* `alt_pos_rotate_of_pos`: clause (d), positivity for every rotation of a positive triple.
* `PolytopeSet.isEdge_iff_of_oriented_listing`: clause (c), the edges of a polygon listed as in
  `PolytopeSet.exists_oriented_listing` are exactly the consecutive pairs. A consecutive pair is
  cut out by the linear functional `A (x (i + 1) - x i)`; a non-consecutive pair `x i, x l` is
  not a face, because the line through them separates `x (i + 1)` from another vertex.
* `PolytopeSet.exists_polygon_labelling`: every polygon has such a labelling, with no listing
  hypothesis; the alternating form is built from the coordinate functionals of a basis of the
  plane, extended to `E`.
* `PolytopeSet.natCard_polygon_edges`, `natCard_polygon_edges_mem`, `polygon_face_cases`: the
  consequences: a polygon has as many edges as vertices, every
  vertex lies in exactly two edges, and the faces are `∅`, the vertices, the edges and the polygon.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Rotation of a positive triple -/

/-- **Clause (d)**: if `(a, b, c)` is positively oriented, so are its
rotations `(b, c, a)` and `(c, a, b)`. -/
theorem alt_pos_rotate_of_pos (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) {a b c : E}
    (h : 0 < A (b - a) (c - a)) : 0 < A (c - b) (a - b) ∧ 0 < A (a - c) (b - c) := by
  have h₁ := alt_sub_sub_rotate A hA a b c
  have h₂ := alt_sub_sub_rotate A hA b c a
  exact ⟨h₁ ▸ h, h₂ ▸ h₁ ▸ h⟩

/-! ### Indices modulo `n + 3` -/

private lemma val_add_one (n : ℕ) (i : Fin (n + 3)) :
    (i + 1).val = if i.val = n + 2 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

private lemma self_ne_add_one (n : ℕ) (i : Fin (n + 3)) : i ≠ i + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [val_add_one] at this
  split_ifs at this <;> omega

/-! ### Consecutive pairs are edges -/

/-- If a linear functional `ℓ` takes the same value at two vertices `y, z` and a strictly larger
value at every other vertex, then `[y, z]` is a face (the set where `-ℓ` is maximal). -/
private theorem isFaceOf_segment_of_lt {C : Set E} (hC : PolytopeSet C) {y z : E}
    (hy : y ∈ extremePoints ℝ C) (hz : z ∈ extremePoints ℝ C) (ℓ : Module.Dual ℝ E)
    (hyz : ℓ y = ℓ z) (hlt : ∀ v ∈ extremePoints ℝ C, v ≠ y → v ≠ z → ℓ y < ℓ v) :
    IsFaceOf (segment ℝ y z) C := by
  have hmin : ∀ w ∈ C, ℓ y ≤ ℓ w := by
    intro w hw
    rw [← hC.convexHull_extremePoints] at hw
    refine convexHull_min (fun v hv ↦ ?_) (convex_halfSpace_ge ℓ.isLinear (ℓ y)) hw
    by_cases h₁ : v = y
    · simp [h₁]
    by_cases h₂ : v = z
    · simp [h₂, hyz]
    exact (hlt v hv h₁ h₂).le
  have hF := isFaceOf_argmax hC.convex (-ℓ)
  have heq : {x ∈ C | ∀ w ∈ C, (-ℓ) w ≤ (-ℓ) x} = segment ℝ y z := by
    rw [hC.argmax_eq_convexHull, ← convexHull_pair]
    congr 1
    ext v
    constructor
    · rintro ⟨hv, hmax⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      have h₁ := hlt v hv hne.1 hne.2
      have h₂ := hmax y hy.1
      simp only [LinearMap.neg_apply] at h₂
      linarith
    · rintro (rfl | rfl)
      · exact ⟨hy, fun w hw ↦ by simpa using hmin w hw⟩
      · exact ⟨hz, fun w hw ↦ by simpa [hyz] using hmin w hw⟩
  rwa [heq] at hF

section Listing

variable {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : Set E} {n : ℕ} {x : Fin (n + 3) → E}

/-- For a positively oriented listing, a vertex `x j` other than `x i` and `x (i + 1)` has
`A (x (i + 1) - x i) (x j - x i) > 0`: the triple `(i, i + 1, j)` is cyclically ordered. -/
private lemma alt_consec_pos (hA : ∀ u, A u u = 0)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (x j - x i) (x l - x i))
    (i j : Fin (n + 3)) (hji : j ≠ i) (hji' : j ≠ i + 1) :
    0 < A (x (i + 1) - x i) (x j - x i) := by
  have hval := val_add_one n i
  have hj := Fin.ext_iff.not.1 hji
  have hj' := Fin.ext_iff.not.1 hji'
  rw [val_add_one] at hj'
  by_cases hi : i.val = n + 2
  · -- `i` is the last index, `i + 1 = 0`, and `0 < j < i`.
    have h0 : i + 1 = 0 := Fin.ext (by simp [hval, hi])
    rw [h0]
    simp only [hi, ↓reduceIte] at hj'
    have := (alt_pos_rotate_of_pos A hA
      (hpos 0 j i (Fin.pos_iff_ne_zero.2 (fun h ↦ hj' (by simp [h]))) (by
        rw [Fin.lt_def]; omega))).2
    exact this
  · simp only [hi, ↓reduceIte] at hval hj'
    have hlt : i < i + 1 := by rw [Fin.lt_def, hval]; omega
    rcases lt_or_gt_of_ne hji with h | h
    · exact (alt_pos_rotate_of_pos A hA (hpos j i (i + 1) h hlt)).1
    · exact hpos i (i + 1) j hlt (by rw [Fin.lt_def, hval]; omega)

/-! ### Non-consecutive pairs are not edges -/

/-- Nondegeneracy in a plane: if `A` is nonzero on the plane `W`, `u ≠ 0` and `A(u,v) = 0`, then
`v` is a multiple of `u`. (The same argument as the private lemma of `PolygonOrientation`.) -/
private lemma exists_eq_smul_of_alt_eq_zero {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAalt : ∀ u, A u u = 0) (hA : ∃ p ∈ W, ∃ q ∈ W, A p q ≠ 0)
    {u v : E} (hu : u ∈ W) (hv : v ∈ W) (hu0 : u ≠ 0) (huv : A u v = 0) :
    ∃ r : ℝ, v = r • u := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA
  have hswap : A u p = -A p u := neg_eq_iff_eq_neg.1 (LinearMap.IsAlt.neg hAalt u p)
  obtain ⟨w, hw, hwu⟩ : ∃ w ∈ W, A w u ≠ 0 := by
    by_contra! h
    have hc := cramer_identity hW A hAalt hu hp hq
    rw [h q hq, hswap, h p hp, neg_zero, zero_smul, zero_smul, add_zero,
      add_zero, smul_eq_zero] at hc
    exact hc.elim hpq hu0
  have hc := cramer_identity hW A hAalt hu hv hw
  rw [huv, zero_smul, add_zero] at hc
  refine ⟨-(A v w / A w u), smul_right_injective E hwu ?_⟩
  change A w u • v = A w u • (-(A v w / A w u) • u)
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ hwu, neg_smul]
  exact eq_neg_of_add_eq_zero_right hc

/-- A vertex `j` of a polygon `C`, different from `p, q ∈ C`, is not strictly separated from
another point `m` of `C` by the line through `p, q` unless `[p, q]` fails to be an edge. Precisely:
if `A (q - p)` is negative at `j - p` and positive at `m - p`, then `[p, q]` is not an edge. The
segment `[j, m]` meets the line `pq` in a point of the open segment `(j, m)`; were `[p, q]` a face,
that point would lie in it (`F = C ∩ aff F`), and extremality would put the vertex `j` in `[p, q]`.
-/
private lemma not_isEdge_of_sep (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (hAalt : ∀ u, A u u = 0)
    (hA : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0) {p q j m : E} (hp : p ∈ C)
    (hq : q ∈ C) (hj : j ∈ extremePoints ℝ C) (hm : m ∈ C) (hjp : j ≠ p) (hjq : j ≠ q)
    (hneg : A (q - p) (j - p) < 0) (hpos : 0 < A (q - p) (m - p)) : ¬ IsEdge C p q := by
  intro h
  obtain ⟨hne, hface⟩ := isEdge_iff_isFaceOf_segment.1 h
  set u := A (q - p) (j - p) with hu
  set w := A (q - p) (m - p) with hw
  have hwu : 0 < w - u := by linarith
  set t := w / (w - u) with ht
  have ht0 : 0 < t := div_pos hpos hwu
  have ht1 : 0 < 1 - t := by rw [sub_pos, ht, div_lt_one hwu]; linarith
  set y := t • j + (1 - t) • m with hy
  have hyC : y ∈ C := hC.convex hj.1 hm ht0.le ht1.le (by ring)
  have hyo : y ∈ openSegment ℝ j m := ⟨t, 1 - t, ht0, ht1, by ring, rfl⟩
  have hA0 : A (q - p) (y - p) = 0 := by
    have : y - p = t • (j - p) + (1 - t) • (m - p) := by rw [hy]; module
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hu, ← hw, ht]
    field_simp
    ring
  obtain ⟨r, hr⟩ := exists_eq_smul_of_alt_eq_zero h2 hAalt hA (vsub_mem_vectorSpan ℝ hq hp)
    (vsub_mem_vectorSpan ℝ hyC hp) (sub_ne_zero.2 hne.symm) hA0
  have hyline : y = AffineMap.lineMap p q r := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    simp only [vsub_eq_sub] at hr
    rw [← hr, sub_add_cancel]
  have hyspan : y ∈ affineSpan ℝ (segment ℝ p q) :=
    affineSpan_mono ℝ (insert_subset (left_mem_segment ℝ p q)
      (singleton_subset_iff.2 (right_mem_segment ℝ p q))) (hyline ▸
        AffineMap.lineMap_mem_affineSpan_pair r p q)
  have hyG : y ∈ segment ℝ p q := hface.mem_of_mem_affineSpan hyC hyspan
  have hjG : j ∈ segment ℝ p q := hface.isExtreme.left_mem_of_mem_openSegment hj.1 hm hyG hyo
  have hjext : j ∈ extremePoints ℝ (segment ℝ p q) := by
    rw [hface.extremePoints_eq]
    exact ⟨hjG, hj⟩
  rw [extremePoints_segment] at hjext
  rcases hjext with h' | h'
  exacts [hjp h', hjq h']

/-- In a positively oriented listing, an edge `[x a, x b]` with `a < b` joins consecutive indices,
modulo `n + 3`. If `b ≠ a + 1` and
`a ≠ b + 1`, then `j = a + 1` lies strictly between `a` and `b`, and some `m` lies before `a` or
after `b`; the sign of `A (x b - x a)` on `x j` and `x m` is opposite, by (b) and (d). -/
private lemma consec_of_isEdge (hC : PolytopeSet C) (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2)
    (hAalt : ∀ u, A u u = 0) (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ C)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (x j - x i) (x l - x i))
    (hA : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0) {a b : Fin (n + 3)}
    (hab : a < b) (h : IsEdge C (x a) (x b)) : b = a + 1 ∨ a = b + 1 := by
  by_contra hcon
  obtain ⟨h₁, h₂⟩ := not_or.1 hcon
  have hext : ∀ i, x i ∈ extremePoints ℝ C := fun i ↦ hrange ▸ mem_range_self i
  have hv₁ := Fin.ext_iff.not.1 h₁
  have hv₂ := Fin.ext_iff.not.1 h₂
  have hab' := Fin.lt_def.1 hab
  rw [val_add_one] at hv₁ hv₂
  have hval := val_add_one n a
  have ha : a.val ≠ n + 2 := by have := b.isLt; omega
  simp only [ha, ↓reduceIte] at hval hv₁
  have hja : a < a + 1 := by rw [Fin.lt_def, hval]; omega
  have hjb : a + 1 < b := by rw [Fin.lt_def, hval]; omega
  have hneg : A (x b - x a) (x (a + 1) - x a) < 0 := by
    have := hpos a (a + 1) b hja hjb
    have hswap := LinearMap.IsAlt.neg hAalt (x (a + 1) - x a) (x b - x a)
    linarith
  -- a vertex `m` on the other side of the line through `x a`, `x b`
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 3), 0 < A (x b - x a) (x m - x a) := by
    by_cases h0 : 0 < a
    · exact ⟨0, (alt_pos_rotate_of_pos A hAalt (hpos 0 a b h0 hab)).1⟩
    · have ha0 : a.val = 0 := by rw [Fin.le_zero_iff.1 (not_lt.1 h0)]; rfl
      have hb : b.val ≠ n + 2 := fun hb ↦ hv₂ (by simp [hb, ha0])
      exact ⟨Fin.last (n + 2), hpos a b (Fin.last (n + 2)) hab (by
        rw [Fin.lt_def]; simp only [Fin.val_last]; have := b.isLt; omega)⟩
  exact not_isEdge_of_sep hC h2 hAalt hA (hext a).1 (hext b).1 (hext (a + 1))
    (extremePoints_subset (hext m)) (hinj.ne hja.ne') (hinj.ne hjb.ne) hneg hm h

end Listing

/-! ### Clause (c) -/

/-- **Clause (c).** Let `C` be a polygon and `x₀, …, x_{n+2}` an
oriented listing of its vertices, `A (x j - x i) (x l - x i) > 0` for `i < j < l`. Then `[y, z]` is
an edge of `C` if and only if `y, z` are consecutive vertices, indices modulo `n + 3`.

Consecutive pairs `x i, x (i + 1)` are cut out by the linear functional `A (x (i + 1) - x i)`,
which is positive at every other vertex by (d); for a non-consecutive pair, the line through the
two vertices separates `x (i + 1)` from another vertex, so the segment is not a face. The form
`A` is nonzero on the plane because the listing is oriented, so no such hypothesis is needed. -/
theorem PolytopeSet.isEdge_iff_of_oriented_listing {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ u, A u u = 0) {n : ℕ} {x : Fin (n + 3) → E} (hinj : Function.Injective x)
    (hrange : Set.range x = Set.extremePoints ℝ C)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (x j - x i) (x l - x i)) {y z : E} :
    IsEdge C y z ↔
      ∃ i : Fin (n + 3), (y = x i ∧ z = x (i + 1)) ∨ (y = x (i + 1) ∧ z = x i) := by
  have hext : ∀ i, x i ∈ extremePoints ℝ C := fun i ↦ hrange ▸ mem_range_self i
  have hnz : A (x 1 - x 0) (x 2 - x 0) ≠ 0 :=
    (hpos 0 1 2 (by simp) (by
      simp [Fin.lt_def, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)])).ne'
  have hAW : ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0 :=
    ⟨_, vsub_mem_vectorSpan ℝ (hext 1).1 (hext 0).1, _,
      vsub_mem_vectorSpan ℝ (hext 2).1 (hext 0).1, hnz⟩
  constructor
  · intro h
    obtain ⟨hne, hface⟩ := isEdge_iff_isFaceOf_segment.1 h
    have hvert : ∀ v ∈ ({y, z} : Set E), v ∈ extremePoints ℝ C := fun v hv ↦ by
      rw [← extremePoints_segment, hface.extremePoints_eq] at hv
      exact hv.2
    obtain ⟨a, ha⟩ : y ∈ range x := hrange ▸ hvert y (by simp)
    obtain ⟨b, hb⟩ : z ∈ range x := hrange ▸ hvert z (by simp)
    subst ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases consec_of_isEdge hC h2 hA hinj hrange hpos hAW hab h with h' | h'
      · exact ⟨a, Or.inl ⟨rfl, by rw [h']⟩⟩
      · exact ⟨b, Or.inr ⟨by rw [h'], rfl⟩⟩
    · exact (hne rfl).elim
    · rcases consec_of_isEdge hC h2 hA hinj hrange hpos hAW hba h.symm with h' | h'
      · exact ⟨b, Or.inr ⟨by rw [h'], rfl⟩⟩
      · exact ⟨a, Or.inl ⟨rfl, by rw [h']⟩⟩
  · -- Consecutive pairs.
    have hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1)) := fun i ↦ by
      refine isEdge_iff_isFaceOf_segment.2 ⟨hinj.ne (self_ne_add_one n i),
        isFaceOf_segment_of_lt hC (hext i) (hext (i + 1)) (A (x (i + 1) - x i)) ?_ ?_⟩
      · have := hA (x (i + 1) - x i)
        rw [map_sub (A (x (i + 1) - x i))] at this
        linarith
      · rintro v hv hvi hvi'
        obtain ⟨j, rfl⟩ : v ∈ range x := hrange ▸ hv
        have := alt_consec_pos hA hpos i j (fun e ↦ hvi (by rw [e])) (fun e ↦ hvi' (by rw [e]))
        rw [map_sub (A (x (i + 1) - x i))] at this
        linarith
    rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hcons i, (hcons i).symm]

/-! ### Every polygon has an oriented listing -/

/-- A polygon carries an alternating form that is nonzero on its vector span: extend the two
coordinate functionals `φ₁, φ₂` of a basis of the plane to `E` and take `φ₁ ⊗ φ₂ - φ₂ ⊗ φ₁`.
No finite dimension of `E` is used. -/
private lemma exists_alt_ne_zero {C : Set E} (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) :
    ∃ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) ∧
      ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0 := by
  have : Module.Finite ℝ (vectorSpan ℝ C) := Module.finite_of_finrank_eq_succ h2
  let b := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ C) h2
  obtain ⟨φ₁, hφ₁⟩ := LinearMap.exists_extend (b.coord 0)
  obtain ⟨φ₂, hφ₂⟩ := LinearMap.exists_extend (b.coord 1)
  let A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun u v ↦ φ₁ u * φ₂ v - φ₂ u * φ₁ v)
    (fun u u' v ↦ by simp only [map_add]; ring) (fun c u v ↦ by
      simp only [map_smul, smul_eq_mul]
      ring)
    (fun u v v' ↦ by simp only [map_add]; ring) (fun c u v ↦ by
      simp only [map_smul, smul_eq_mul]
      ring)
  have hb : ∀ (φ : E →ₗ[ℝ] ℝ) (i j : Fin 2), φ ∘ₗ (vectorSpan ℝ C).subtype = b.coord i →
      φ (b j : E) = if j = i then 1 else 0 := fun φ i j h ↦ by
    have := LinearMap.congr_fun h (b j)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply] at this
    simp only [this, eq_comm]
  refine ⟨A, fun u ↦ by simp [A]; ring, b 0, (b 0).property, b 1, (b 1).property, ?_⟩
  have h₁₀ := hb φ₁ 0 0 hφ₁
  have h₁₁ := hb φ₁ 0 1 hφ₁
  have h₂₀ := hb φ₂ 1 0 hφ₂
  have h₂₁ := hb φ₂ 1 1 hφ₂
  simp only [A, LinearMap.mk₂_apply, h₁₀, h₁₁, h₂₀, h₂₁]
  simp

/-- **Polygons have oriented labellings**. If `C` is a polytope with two-dimensional vector span,
its vertices can
be labelled `x₀, …, x_{n+2}` without repetition (so `p = n + 3 ≥ 3`) so that the edges of `C` are
exactly the segments `[x i, x (i + 1)]`, indices modulo `n + 3`. -/
theorem PolytopeSet.exists_polygon_labelling {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) :
    ∃ (n : ℕ) (x : Fin (n + 3) → E), Function.Injective x ∧
      Set.range x = Set.extremePoints ℝ C ∧
      ∀ y z, IsEdge C y z ↔
        ∃ i : Fin (n + 3), (y = x i ∧ z = x (i + 1)) ∨ (y = x (i + 1) ∧ z = x i) := by
  obtain ⟨A, hAalt, hA⟩ := exists_alt_ne_zero h2
  have hne : C.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h2
    omega
  obtain ⟨x₀, hx₀⟩ := hC.extremePoints_nonempty hne
  obtain ⟨n, x, hinj, hrange, -, hpos⟩ := hC.exists_oriented_listing h2 A hAalt hA hx₀
  exact ⟨n, x, hinj, hrange, fun y z ↦
    hC.isEdge_iff_of_oriented_listing h2 A hAalt hinj hrange hpos⟩

/-! ### Counting the edges and the faces of a polygon -/

section Counting

variable {C : Set E} {n : ℕ} {x : Fin (n + 3) → E}

/-- The edge `[x i, x (i + 1)]` of a polygon, as a face of rank `2`, given that the consecutive
pairs are edges. -/
private def polygonEdge (hinj : Function.Injective x)
    (hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1))) (i : Fin (n + 3)) :
    {G : Face C // G.rank = 2} :=
  ⟨⟨segment ℝ (x i) (x (i + 1)), (isEdge_iff_isFaceOf_segment.1 (hcons i)).2⟩,
    (Face.rank_eq_two_iff_of_coe_eq_segment _ rfl).2 (hinj.ne (self_ne_add_one n i))⟩

private lemma coe_polygonEdge (hinj : Function.Injective x)
    (hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1))) (i : Fin (n + 3)) :
    ((polygonEdge hinj hcons i).val : Set E) = segment ℝ (x i) (x (i + 1)) :=
  rfl

/-- A vertex `x k` lies in the edge `[x i, x (i + 1)]` iff `k = i` or `k = i + 1`. -/
private lemma mem_polygonEdge_iff (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ C)
    (hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1))) (i k : Fin (n + 3)) :
    x k ∈ ((polygonEdge hinj hcons i).val : Set E) ↔ k = i ∨ k = i + 1 := by
  rw [coe_polygonEdge]
  constructor
  · intro hk
    have hext : x k ∈ extremePoints ℝ C := hrange ▸ mem_range_self k
    have hF := (isEdge_iff_isFaceOf_segment.1 (hcons i)).2
    have : x k ∈ extremePoints ℝ (segment ℝ (x i) (x (i + 1))) := by
      rw [hF.extremePoints_eq]
      exact ⟨hk, hext⟩
    rw [extremePoints_segment] at this
    rcases this with h | h
    exacts [Or.inl (hinj h), Or.inr (hinj h)]
  · rintro (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- The map `i ↦ [x i, x (i + 1)]` is a bijection from the indices onto the edges. -/
private lemma polygonEdge_bijective (hC : PolytopeSet C) (hinj : Function.Injective x)
    (hrange : Set.range x = extremePoints ℝ C)
    (hedge : ∀ y z, IsEdge C y z ↔
      ∃ i : Fin (n + 3), (y = x i ∧ z = x (i + 1)) ∨ (y = x (i + 1) ∧ z = x i)) :
    Function.Bijective (polygonEdge hinj fun i ↦ (hedge _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩) := by
  set hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1)) :=
    fun i ↦ (hedge _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  constructor
  · intro i j hij
    have hmem : ∀ k, (x k ∈ ((polygonEdge hinj hcons i).val : Set E)) ↔
        x k ∈ ((polygonEdge hinj hcons j).val : Set E) := fun k ↦ by rw [hij]
    have h₁ := (mem_polygonEdge_iff hinj hrange hcons j i).1
      ((hmem i).1 ((mem_polygonEdge_iff hinj hrange hcons i i).2 (Or.inl rfl)))
    have h₂ := (mem_polygonEdge_iff hinj hrange hcons j (i + 1)).1
      ((hmem (i + 1)).1 ((mem_polygonEdge_iff hinj hrange hcons i _).2 (Or.inr rfl)))
    rcases h₁ with h₁ | h₁
    · exact h₁
    · rcases h₂ with h₂ | h₂
      · rw [h₁] at h₂
        simp only [Fin.ext_iff, val_add_one] at h₂
        split_ifs at h₂ <;> omega
      · exact add_right_cancel h₂
  · rintro ⟨G, hG⟩
    obtain ⟨v, -, w, -, -, hGvw⟩ := (G.rank_eq_two_iff hC).1 hG
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hedge v w).1 ⟨G, hG, hGvw⟩
    · exact ⟨i, Subtype.ext (SetLike.coe_injective hGvw.symm)⟩
    · exact ⟨i, Subtype.ext (SetLike.coe_injective (hGvw.trans (segment_symm ℝ _ _)).symm)⟩

/-- **A polygon has as many edges as vertices**. -/
theorem PolytopeSet.natCard_polygon_edges {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) :
    Nat.card {G : Face C // G.rank = 2} = (Set.extremePoints ℝ C).ncard := by
  obtain ⟨n, x, hinj, hrange, hedge⟩ := hC.exists_polygon_labelling h2
  rw [← hrange, Set.ncard_range_of_injective hinj]
  exact (Nat.card_congr (Equiv.ofBijective _ (polygonEdge_bijective hC hinj hrange hedge))).symm

/-- **Every vertex of a polygon lies in exactly two edges**. -/
theorem PolytopeSet.natCard_polygon_edges_mem {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) {v : E} (hv : v ∈ Set.extremePoints ℝ C) :
    Nat.card {G : Face C // G.rank = 2 ∧ v ∈ (G : Set E)} = 2 := by
  obtain ⟨n, x, hinj, hrange, hedge⟩ := hC.exists_polygon_labelling h2
  obtain ⟨k, rfl⟩ : v ∈ range x := hrange ▸ hv
  set hcons : ∀ i : Fin (n + 3), IsEdge C (x i) (x (i + 1)) :=
    fun i ↦ (hedge _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  let e := Equiv.ofBijective _ (polygonEdge_bijective hC hinj hrange hedge)
  have hcard : Nat.card {G : Face C // G.rank = 2 ∧ x k ∈ (G : Set E)} =
      Nat.card {i : Fin (n + 3) // k = i ∨ k = i + 1} := by
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face C ↦ G.rank = 2)
      (fun G ↦ x k ∈ (G : Set E))).symm.trans
      (Equiv.subtypeEquiv (p := fun g : {G : Face C // G.rank =
          2} ↦ x k ∈ ((g.val : Face C) : Set E))
        (q := fun i : Fin (n + 3) ↦ k = i ∨ k = i + 1) e.symm (fun g ↦ ?_)))
    obtain ⟨i, rfl⟩ := e.surjective g
    rw [e.symm_apply_apply]
    exact mem_polygonEdge_iff hinj hrange hcons i k
  rw [hcard]
  have hset : {i : Fin (n + 3) | k = i ∨ k = i + 1} = {k, k - 1} := by
    ext i
    simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h ↦ h.imp Eq.symm fun h ↦ eq_sub_of_add_eq h.symm,
      fun h ↦ h.imp Eq.symm fun h ↦ (eq_sub_iff_add_eq.1 h).symm⟩
  change Nat.card ↥{i : Fin (n + 3) | k = i ∨ k = i + 1} = 2
  rw [Nat.card_coe_set_eq, hset]
  exact Set.ncard_pair fun h ↦ one_ne_zero (sub_eq_self.1 h.symm)

end Counting

/-- **The faces of a polygon**: each face of a polytope `C` with
two-dimensional vector span is `∅`, a vertex, an edge `[v, w]`, or `C`. The rank of a face is at
most `3`. -/
theorem PolytopeSet.polygon_face_cases {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) (G : Face C) :
    (G : Set E) = ∅ ∨ (∃ v ∈ Set.extremePoints ℝ C, (G : Set E) = {v}) ∨
      (∃ v w, IsEdge C v w ∧ (G : Set E) = segment ℝ v w) ∨ (G : Set E) = C := by
  have hne : C.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    rw [vectorSpan_empty, finrank_bot] at h2
    omega
  have hle := Face.rank_le hC G
  rw [h2] at hle
  have hcases : G.rank = 0 ∨ G.rank = 1 ∨ G.rank = 2 ∨ G.rank = 3 := by omega
  rcases hcases with h | h | h | h
  · exact Or.inl ((Face.rank_eq_zero_iff G).1 h)
  · exact Or.inr (Or.inl ((Face.rank_eq_one_iff hC G).1 h))
  · obtain ⟨v, -, w, -, -, hG⟩ := (Face.rank_eq_two_iff hC G).1 h
    exact Or.inr (Or.inr (Or.inl ⟨v, w, ⟨G, h, hG⟩, hG⟩))
  · exact Or.inr (Or.inr (Or.inr
      ((Face.coe_eq_iff_rank_eq hC hne G).2 (by rw [h2, h]))))

end KalaiD5
