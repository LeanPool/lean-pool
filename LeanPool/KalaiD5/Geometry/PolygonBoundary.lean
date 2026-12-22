/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonEdges

/-!
# Boundary points of a polygon in boundary order

Throughout, `E` is a real vector space with no finite-dimension or topology assumption, and
`A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` is alternating (`A u u = 0`). The vertices are listed as
`q : Fin (n + 3) → E` with `A (q j - q i) (q l - q i) > 0` for `i < j < l`. Side `s` is the segment
`[q s, q (s + 1)]`, indices modulo `n + 3`, so the last side `[q (n + 2), q 0]` wraps around. The
boundary points are `p a = lineMap (q (σ a)) (q (σ a + 1)) (t a)` with `t a ∈ [0, 1)`, and the pairs
`(σ a, t a)` increase lexicographically.

* `alt_nonneg_of_boundary_order`: clause (a), `A (p b - p a) (p c - p a) ≥ 0` for `a < b < c`.
* `alt_eq_zero_iff_of_boundary_order`: clause (b), equality holds iff the three points lie on one
  side `[q s, q (s + 1)]`.
* `PolytopeSet.alt_eq_zero_iff_of_boundary_order`: clause (b) in edge form, for a
  polygon `Q` whose vertices are listed by `q`: equality holds iff the three points lie on one edge
  of `Q`. It follows from the previous statement and `PolytopeSet.isEdge_iff_of_oriented_listing`.

The first two statements need no polytope hypothesis, nor that the `q i` span a plane. The proof
only uses that `T(x, y, z) = A (y - x) (z - x)` is affine in each argument and invariant under
rotation (`alt_sub_sub_rotate`). A vertex triple in weak cyclic order has `T ≥ 0`, and `T > 0` if
the three indices are distinct. Then there are three cases on `σ`. If `p a, p b` lie on one side
`s`, then `T(p a, p b, p c) = (t b - t a) · T(q s, q (s + 1), p c)`; this grouping is necessary,
since a naive expansion produces negative terms. If `p b, p c` lie on one side, the same holds after
a rotation. If the three sides are distinct, the full expansion has only nonnegative terms, and a
positive one.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Expanding the orientation along a segment -/

section Expansion

variable {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

private lemma lineMap_sub_eq (u v x : E) (τ : ℝ) :
    AffineMap.lineMap u v τ - x = (1 - τ) • (u - x) + τ • (v - x) := by
  rw [AffineMap.lineMap_apply_module]
  module

/-- The orientation `A (y - x) (z - x)` is affine in `z`. -/
private lemma alt_sub_lineMap_right (y x u v : E) (τ : ℝ) :
    A (y - x) (AffineMap.lineMap u v τ - x) =
      (1 - τ) * A (y - x) (u - x) + τ * A (y - x) (v - x) := by
  rw [lineMap_sub_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The orientation `A (y - x) (z - x)` is affine in `y`. -/
private lemma alt_lineMap_sub_left (z x u v : E) (τ : ℝ) :
    A (AffineMap.lineMap u v τ - x) (z - x) =
      (1 - τ) * A (u - x) (z - x) + τ * A (v - x) (z - x) := by
  rw [lineMap_sub_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The orientation `A (y - x) (z - x)` is affine in the base point `x`, by rotation. -/
private lemma alt_sub_lineMap_base (hA : ∀ u, A u u = 0) (y z u v : E) (τ : ℝ) :
    A (y - AffineMap.lineMap u v τ) (z - AffineMap.lineMap u v τ) =
      (1 - τ) * A (y - u) (z - u) + τ * A (y - v) (z - v) := by
  rw [alt_sub_sub_rotate A hA (AffineMap.lineMap u v τ) y z, alt_sub_lineMap_right,
    alt_sub_sub_rotate A hA u y z, alt_sub_sub_rotate A hA v y z]

/-- **Grouping two points of one segment**: for `x = lineMap u v τ` and
`x' = lineMap u v τ'`, `A (x' - x) (z - x) = (τ' - τ) · A (v - u) (z - u)`. -/
private lemma alt_lineMap_sub_lineMap (hA : ∀ u, A u u = 0) (u v z : E) (τ τ' : ℝ) :
    A (AffineMap.lineMap u v τ' - AffineMap.lineMap u v τ) (z - AffineMap.lineMap u v τ) =
      (τ' - τ) * A (v - u) (z - u) := by
  have h₁ : AffineMap.lineMap u v τ' - AffineMap.lineMap u v τ = (τ' - τ) • (v - u) := by
    simp only [AffineMap.lineMap_apply_module]
    module
  have h₂ : z - AffineMap.lineMap u v τ = (z - u) - τ • (v - u) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [h₁, h₂, map_smul, LinearMap.smul_apply, map_sub, map_smul, hA, smul_zero, sub_zero,
    smul_eq_mul]

/-- Three points of one segment have orientation zero. -/
private lemma alt_eq_zero_of_mem_segment (hA : ∀ u, A u u = 0) {u v x y z : E}
    (hx : x ∈ segment ℝ u v) (hy : y ∈ segment ℝ u v) (hz : z ∈ segment ℝ u v) :
    A (y - x) (z - x) = 0 := by
  rw [segment_eq_image_lineMap] at hx hy hz
  obtain ⟨θx, -, rfl⟩ := hx
  obtain ⟨θy, -, rfl⟩ := hy
  obtain ⟨θz, -, rfl⟩ := hz
  have h : AffineMap.lineMap u v θz - u = θz • (v - u) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [alt_lineMap_sub_lineMap hA, h, map_smul, smul_eq_mul, hA, mul_zero, mul_zero]

private lemma comb_nonneg {X Y τ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hτ : 0 ≤ τ ∧ τ < 1) :
    0 ≤ (1 - τ) * X + τ * Y :=
  add_nonneg (mul_nonneg (by linarith [hτ.2]) hX) (mul_nonneg hτ.1 hY)

private lemma comb_pos {X Y τ : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hτ : 0 ≤ τ ∧ τ < 1) :
    0 < (1 - τ) * X + τ * Y :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith [hτ.2]) hX) (mul_nonneg hτ.1 hY)

end Expansion

/-! ### Indices modulo `n + 3` -/

private lemma fin_val_add_one (n : ℕ) (i : Fin (n + 3)) :
    (i + 1).val = if i.val = n + 2 then 0 else i.val + 1 := by
  rw [Fin.val_add_one]
  simp [Fin.ext_iff]

private lemma fin_self_ne_add_one {n : ℕ} (i : Fin (n + 3)) : i ≠ i + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [fin_val_add_one] at this
  split_ifs at this <;> omega

private lemma fin_add_one_add_one_ne {n : ℕ} (i : Fin (n + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have := congrArg Fin.val h
  have h₁ := fin_val_add_one n i
  have h₂ := fin_val_add_one n (i + 1)
  have := i.isLt
  split_ifs at h₁ h₂ <;> omega

/-- If `x < y < z`, a triple of indices taken from the sides `x`, `y`, `z` (each index being the
side or its successor) is weakly cyclically ordered. -/
private lemma weak_cyclic_of_lt {n : ℕ} {x y z i j l : Fin (n + 3)} (hxy : x < y) (hyz : y < z)
    (hi : i = x ∨ i = x + 1) (hj : j = y ∨ j = y + 1) (hl : l = z ∨ l = z + 1) :
    (i ≤ j ∧ j ≤ l) ∨ (j ≤ l ∧ l ≤ i) ∨ (l ≤ i ∧ i ≤ j) := by
  have hx := fin_val_add_one n x
  have hy := fin_val_add_one n y
  have hz := fin_val_add_one n z
  have := x.isLt
  have := y.isLt
  have := z.isLt
  rw [Fin.lt_def] at hxy hyz
  simp only [Fin.le_def]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
    split_ifs at hx hy hz <;> omega

/-! ### Orientation of vertex triples -/

section Vertices

variable {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {n : ℕ} {q : Fin (n + 3) → E}

private lemma alt_vertex_nonneg_of_le (hA : ∀ u, A u u = 0)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i))
    {i j l : Fin (n + 3)} (hij : i ≤ j) (hjl : j ≤ l) :
    0 ≤ A (q j - q i) (q l - q i) ∧ (i ≠ j → j ≠ l → 0 < A (q j - q i) (q l - q i)) := by
  rcases hij.lt_or_eq with hij | rfl
  · rcases hjl.lt_or_eq with hjl | rfl
    · exact ⟨(hpos i j l hij hjl).le, fun _ _ ↦ hpos i j l hij hjl⟩
    · exact ⟨(hA _).ge, fun _ h ↦ (h rfl).elim⟩
  · simp

/-- A weakly cyclically ordered vertex triple has nonnegative orientation, positive if the three
indices are distinct. -/
private lemma alt_vertex_nonneg (hA : ∀ u, A u u = 0)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i))
    {i j l : Fin (n + 3)} (h : (i ≤ j ∧ j ≤ l) ∨ (j ≤ l ∧ l ≤ i) ∨ (l ≤ i ∧ i ≤ j)) :
    0 ≤ A (q j - q i) (q l - q i) ∧
      (i ≠ j → j ≠ l → l ≠ i → 0 < A (q j - q i) (q l - q i)) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨h, h'⟩ := alt_vertex_nonneg_of_le hA hpos h₁ h₂
    exact ⟨h, fun hij hjl _ ↦ h' hij hjl⟩
  · obtain ⟨h, h'⟩ := alt_vertex_nonneg_of_le hA hpos h₁ h₂
    rw [alt_sub_sub_rotate A hA (q i) (q j) (q l)]
    exact ⟨h, fun _ hjl hli ↦ h' hjl hli⟩
  · obtain ⟨h, h'⟩ := alt_vertex_nonneg_of_le hA hpos h₁ h₂
    rw [← alt_sub_sub_rotate A hA (q l) (q i) (q j)]
    exact ⟨h, fun hij _ hli ↦ h' hli hij⟩

/-- For a side `[q s, q (s + 1)]` and any vertex `q l`, `A (q (s + 1) - q s) (q l - q s) ≥ 0`, with
strict inequality unless `l ∈ {s, s + 1}`; this includes the wrap-around side `s = n + 2`. -/
private lemma alt_consec_nonneg (hA : ∀ u, A u u = 0)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i))
    (s l : Fin (n + 3)) :
    0 ≤ A (q (s + 1) - q s) (q l - q s) ∧
      (l ≠ s → l ≠ s + 1 → 0 < A (q (s + 1) - q s) (q l - q s)) := by
  have hw : (s ≤ s + 1 ∧ s + 1 ≤ l) ∨ (s + 1 ≤ l ∧ l ≤ s) ∨ (l ≤ s ∧ s ≤ s + 1) := by
    have hv := fin_val_add_one n s
    have := s.isLt
    have := l.isLt
    simp only [Fin.le_def]
    split_ifs at hv <;> omega
  obtain ⟨h, h'⟩ := alt_vertex_nonneg hA hpos hw
  exact ⟨h, fun hls hls' ↦ h' (fin_self_ne_add_one s) (Ne.symm hls') hls⟩

/-- **Support of a boundary point.** For a side `[q s, q (s + 1)]` and a boundary point
`x = lineMap (q r) (q (r + 1)) τ`, `τ ∈ [0, 1)`, the orientation `A (q (s + 1) - q s) (x - q s)` is
nonnegative, and it vanishes only if `x` lies on the side `[q s, q (s + 1)]`. -/
private lemma alt_consec_lineMap (hA : ∀ u, A u u = 0)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i))
    (s r : Fin (n + 3)) {τ : ℝ} (hτ : 0 ≤ τ ∧ τ < 1) :
    0 ≤ A (q (s + 1) - q s) (AffineMap.lineMap (q r) (q (r + 1)) τ - q s) ∧
      (A (q (s + 1) - q s) (AffineMap.lineMap (q r) (q (r + 1)) τ - q s) = 0 →
        AffineMap.lineMap (q r) (q (r + 1)) τ ∈ segment ℝ (q s) (q (s + 1))) := by
  rw [alt_sub_lineMap_right]
  obtain ⟨h₀, h₀'⟩ := alt_consec_nonneg hA hpos s r
  obtain ⟨h₁, h₁'⟩ := alt_consec_nonneg hA hpos s (r + 1)
  refine ⟨comb_nonneg h₀ h₁ hτ, fun h0 ↦ ?_⟩
  by_cases hrs : r = s
  · subst hrs
    rw [segment_eq_image_lineMap]
    exact ⟨τ, ⟨hτ.1, hτ.2.le⟩, rfl⟩
  by_cases hrs' : r = s + 1
  · subst hrs'
    rcases hτ.1.lt_or_eq with hτ0 | rfl
    · have hY := h₁' (fin_add_one_add_one_ne s) (fin_self_ne_add_one (s + 1)).symm
      exact absurd h0 (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hτ.2]) h₀)
        (mul_pos hτ0 hY)).ne'
    · rw [AffineMap.lineMap_apply_zero]
      exact right_mem_segment ℝ _ _
  · exact absurd h0 (comb_pos (h₀' hrs hrs') h₁ hτ).ne'

end Vertices

/-! ### Boundary points in boundary order -/

/-- The case analysis behind the boundary-order orientation: `T(p a, p b, p c) ≥ 0`, and if it
vanishes, the three points lie on one side. -/
private theorem alt_boundary_order_aux (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) {n : ℕ}
    {q : Fin (n + 3) → E}
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i)) {m : ℕ}
    (σ : Fin m → Fin (n + 3)) (t : Fin m → ℝ) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hmono : StrictMono fun a => toLex (σ a, t a)) (p : Fin m → E)
    (hp : ∀ a, p a = AffineMap.lineMap (q (σ a)) (q (σ a + 1)) (t a)) {a b c : Fin m}
    (hab : a < b) (hbc : b < c) :
    0 ≤ A (p b - p a) (p c - p a) ∧
      (A (p b - p a) (p c - p a) = 0 → ∃ s : Fin (n + 3), p a ∈ segment ℝ (q s) (q (s + 1)) ∧
        p b ∈ segment ℝ (q s) (q (s + 1)) ∧ p c ∈ segment ℝ (q s) (q (s + 1))) := by
  have hseg : ∀ d, p d ∈ segment ℝ (q (σ d)) (q (σ d + 1)) := fun d ↦ by
    rw [hp d, segment_eq_image_lineMap]
    exact ⟨t d, ⟨(ht d).1, (ht d).2.le⟩, rfl⟩
  have hab' : σ a < σ b ∨ σ a = σ b ∧ t a < t b := Prod.Lex.toLex_lt_toLex.1 (hmono hab)
  have hbc' : σ b < σ c ∨ σ b = σ c ∧ t b < t c := Prod.Lex.toLex_lt_toLex.1 (hmono hbc)
  rcases hab' with hab' | ⟨hσab, htab⟩
  · rcases hbc' with hbc' | ⟨hσbc, htbc⟩
    · -- Case (2): pairwise different sides. Every term of the full expansion is `≥ 0`, and the
      -- term `(σ a, σ b, σ c)` is `> 0`.
      have hleaf : ∀ i, (i = σ a ∨ i = σ a + 1) → ∀ j, (j = σ b ∨ j = σ b + 1) →
          ∀ l, (l = σ c ∨ l = σ c + 1) → 0 ≤ A (q j - q i) (q l - q i) :=
        fun i hi j hj l hl ↦ (alt_vertex_nonneg hA hpos (weak_cyclic_of_lt hab' hbc' hi hj hl)).1
      have h₃ : ∀ i, (i = σ a ∨ i = σ a + 1) → ∀ j, (j = σ b ∨ j = σ b + 1) →
          0 ≤ A (q j - q i) (p c - q i) := fun i hi j hj ↦ by
        rw [hp c, alt_sub_lineMap_right]
        exact comb_nonneg (hleaf i hi j hj _ (Or.inl rfl)) (hleaf i hi j hj _ (Or.inr rfl)) (ht c)
      have h₂ : ∀ i, (i = σ a ∨ i = σ a + 1) → 0 ≤ A (p b - q i) (p c - q i) := fun i hi ↦ by
        rw [hp b, alt_lineMap_sub_left]
        exact comb_nonneg (h₃ i hi _ (Or.inl rfl)) (h₃ i hi _ (Or.inr rfl)) (ht b)
      have s₃ : 0 < A (q (σ b) - q (σ a)) (p c - q (σ a)) := by
        rw [hp c, alt_sub_lineMap_right]
        exact comb_pos (hpos _ _ _ hab' hbc')
          (hleaf _ (Or.inl rfl) _ (Or.inl rfl) _ (Or.inr rfl)) (ht c)
      have s₂ : 0 < A (p b - q (σ a)) (p c - q (σ a)) := by
        rw [hp b, alt_lineMap_sub_left]
        exact comb_pos s₃ (h₃ _ (Or.inl rfl) _ (Or.inr rfl)) (ht b)
      have hT : 0 < A (p b - p a) (p c - p a) := by
        rw [hp a, alt_sub_lineMap_base hA]
        exact comb_pos s₂ (h₂ _ (Or.inr rfl)) (ht a)
      exact ⟨hT.le, fun h ↦ absurd h hT.ne'⟩
    · -- Case (3), second form: `p b, p c` on side `σ b`; rotate, then group the pair.
      have key : A (p b - p a) (p c - p a) =
          (t c - t b) * A (q (σ b + 1) - q (σ b)) (p a - q (σ b)) := by
        rw [alt_sub_sub_rotate A hA (p a) (p b) (p c), hp b, hp c, ← hσbc,
          alt_lineMap_sub_lineMap hA]
      obtain ⟨h0, h0'⟩ := alt_consec_lineMap hA hpos (σ b) (σ a) (ht a)
      rw [← hp a] at h0 h0'
      refine ⟨key ▸ mul_nonneg (by linarith) h0, fun h ↦ ⟨σ b, h0' ?_, hseg b, hσbc ▸ hseg c⟩⟩
      rw [key] at h
      exact (mul_eq_zero.1 h).resolve_left (by linarith)
  · -- Case (3), first form, and case (1): `p a, p b` on side `σ a`; group the pair.
    have key : A (p b - p a) (p c - p a) =
        (t b - t a) * A (q (σ a + 1) - q (σ a)) (p c - q (σ a)) := by
      rw [hp a, hp b, ← hσab, alt_lineMap_sub_lineMap hA]
    obtain ⟨h0, h0'⟩ := alt_consec_lineMap hA hpos (σ a) (σ c) (ht c)
    rw [← hp c] at h0 h0'
    refine ⟨key ▸ mul_nonneg (by linarith) h0, fun h ↦ ⟨σ a, hseg a, hσab ▸ hseg b, h0' ?_⟩⟩
    rw [key] at h
    exact (mul_eq_zero.1 h).resolve_left (by linarith)

/-- **Clause (a) of the boundary-order orientation.** Let `q 0, …, q (n + 2)` be listed with
`A (q j - q i) (q l - q i) > 0` for `i < j < l`, and let
`p a = lineMap (q (σ a)) (q (σ a + 1)) (t a)` be points on the sides `[q s, q (s + 1)]` (indices
modulo `n + 3`), with `t a ∈ [0, 1)` and `(σ a, t a)` lexicographically increasing. Then
`A (p b - p a) (p c - p a) ≥ 0` for `a < b < c`. No polytope hypothesis is needed. -/
theorem alt_nonneg_of_boundary_order (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) {n : ℕ}
    {q : Fin (n + 3) → E}
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i)) {m : ℕ}
    (σ : Fin m → Fin (n + 3)) (t : Fin m → ℝ) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hmono : StrictMono fun a => toLex (σ a, t a)) (p : Fin m → E)
    (hp : ∀ a, p a = AffineMap.lineMap (q (σ a)) (q (σ a + 1)) (t a)) {a b c : Fin m}
    (hab : a < b) (hbc : b < c) :
    0 ≤ A (p b - p a) (p c - p a) :=
  (alt_boundary_order_aux A hA hpos σ t ht hmono p hp hab hbc).1

/-- **Clause (b) of the boundary-order orientation.** Under the hypotheses of
`alt_nonneg_of_boundary_order`, `A (p b - p a) (p c - p a) = 0` if and only if `p a, p b, p c` lie
on one side `[q s, q (s + 1)]`, indices modulo `n + 3`. No polytope hypothesis is needed. -/
theorem alt_eq_zero_iff_of_boundary_order (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hA : ∀ u, A u u = 0) {n : ℕ}
    {q : Fin (n + 3) → E}
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i)) {m : ℕ}
    (σ : Fin m → Fin (n + 3)) (t : Fin m → ℝ) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hmono : StrictMono fun a => toLex (σ a, t a)) (p : Fin m → E)
    (hp : ∀ a, p a = AffineMap.lineMap (q (σ a)) (q (σ a + 1)) (t a)) {a b c : Fin m}
    (hab : a < b) (hbc : b < c) :
    A (p b - p a) (p c - p a) = 0 ↔ ∃ s : Fin (n + 3), p a ∈ segment ℝ (q s) (q (s + 1)) ∧
      p b ∈ segment ℝ (q s) (q (s + 1)) ∧ p c ∈ segment ℝ (q s) (q (s + 1)) := by
  refine ⟨(alt_boundary_order_aux A hA hpos σ t ht hmono p hp hab hbc).2, ?_⟩
  rintro ⟨s, ha, hb, hc⟩
  exact alt_eq_zero_of_mem_segment hA ha hb hc

/-- **Clause (b) of the boundary-order orientation, edge form.** Let `Q` be a polytope with
two-dimensional vector span whose vertices are listed without repetition by `q`, with
`A (q j - q i) (q l - q i) > 0` for `i < j < l`, and let `p a` be boundary points in boundary order
as in `alt_nonneg_of_boundary_order`. Then `A (p b - p a) (p c - p a) = 0` if and only if
`p a, p b, p c` lie on one edge of `Q`. -/
theorem PolytopeSet.alt_eq_zero_iff_of_boundary_order {Q : Set E} (hQ : PolytopeSet Q)
    (h2 : Module.finrank ℝ (vectorSpan ℝ Q) = 2) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ u, A u u = 0) {n : ℕ} {q : Fin (n + 3) → E} (hinj : Function.Injective q)
    (hrange : Set.range q = Set.extremePoints ℝ Q)
    (hpos : ∀ i j l : Fin (n + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i)) {m : ℕ}
    (σ : Fin m → Fin (n + 3)) (t : Fin m → ℝ) (ht : ∀ a, 0 ≤ t a ∧ t a < 1)
    (hmono : StrictMono fun a => toLex (σ a, t a)) (p : Fin m → E)
    (hp : ∀ a, p a = AffineMap.lineMap (q (σ a)) (q (σ a + 1)) (t a)) {a b c : Fin m}
    (hab : a < b) (hbc : b < c) :
    A (p b - p a) (p c - p a) = 0 ↔ ∃ v w, IsEdge Q v w ∧ p a ∈ segment ℝ v w ∧
      p b ∈ segment ℝ v w ∧ p c ∈ segment ℝ v w := by
  have hedge := fun y z ↦ hQ.isEdge_iff_of_oriented_listing h2 A hA hinj hrange hpos (y := y) (z
    := z)
  rw [KalaiD5.alt_eq_zero_iff_of_boundary_order A hA hpos σ t ht hmono p hp hab hbc]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨q s, q (s + 1), (hedge _ _).2 ⟨s, Or.inl ⟨rfl, rfl⟩⟩, hs⟩
  · rintro ⟨v, w, hvw, hs⟩
    obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hedge v w).1 hvw
    · exact ⟨s, hs⟩
    · rw [segment_symm ℝ (q (s + 1))] at hs
      exact ⟨s, hs⟩

end KalaiD5
