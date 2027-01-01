/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.DehnCount

/-!
# The face list of a `2`-face at a vertex

* `PolytopeSet.exists_faceBarList`: for a `2`-face `C` (rank `3`) of a polytope `X` in a real
  vector space (no finite-dimension assumption) with apex `c = a.apex C`, a point `x ∈ C`, and the
  two edges `[x, w]`, `[x, w']` of `C` at `x`, the other endpoints of the bars of `B_X` at `x` in
  `C` are listed without repetition from `w` to `w'`; inner entries are not neighbours of `x`,
  consecutive pairs give each fan triangle of `C` at `x` exactly once, and the list is positively
  oriented from `x` for every alternating form `A` with `A (w - x) (w' - x) > 0`.

The list is `(z₁, …, z_r)`, all vertices of `C` other than `x` in polygon order, if `x = c`;
`(w, c, w')` if `c ∉ {x, w, w'}`; and `(w, w')` if `c ∈ {w, w'}`. The polygon order is that of
`PolytopeSet.exists_oriented_listing` started at `x`, for a form `A₀` with
`A₀ (w - x) (w' - x) > 0`; then `z₁ = w` and `z_r = w'`
(`PolytopeSet.isEdge_iff_of_oriented_listing`). On the plane `W_C` every alternating form is
proportional to `A₀` (`alt_mul_eq_mul_alt`, from `cramer_identity`), and the pair `(w, w')` fixes
the sign of the factor.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Alternating forms on a plane -/

/-- Two alternating forms on a plane are proportional: if `W` is two-dimensional,
`u, v, p, q ∈ W` and `B u v ≠ 0`, then `B u v * A p q = A u v * B p q`. Apply `A` and `B` to the
Cramer identities of `B` for `(u, v, p)` and `(u, v, q)`. -/
private lemma alt_mul_eq_mul_alt {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    {A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : ∀ u, A u u = 0) (hB : ∀ u, B u u = 0) {u v p q : E}
    (hu : u ∈ W) (hv : v ∈ W) (hp : p ∈ W) (hq : q ∈ W) (huv : B u v ≠ 0) :
    B u v * A p q = A u v * B p q := by
  have hp' := cramer_identity hW B hB hu hv hp
  have hq' := cramer_identity hW B hB hu hv hq
  have h₁ := congrArg (fun r ↦ A r q) hp'
  have h₁' := congrArg (fun r ↦ B r q) hp'
  have h₂ := congrArg (fun r ↦ A u r) hq'
  have h₃ := congrArg (fun r ↦ A v r) hq'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply, hA] at h₁ h₁' h₂ h₃
  have sA := LinearMap.IsAlt.neg hA v u
  have sB := LinearMap.IsAlt.neg hB q u
  refine mul_left_cancel₀ huv ?_
  linear_combination (B u v) * h₁ - (B v p) * h₂ - (B p u) * h₃ - (B v p * A u v) * sB
    - (B p u * B v q) * sA - (A u v) * h₁'

/-- If `B` and `A` are both positive on `(u, v)` in the plane `W`, then `A` is positive wherever
`B` is (`alt_mul_eq_mul_alt`). -/
private lemma alt_pos_of_alt_pos {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 2)
    {A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : ∀ u, A u u = 0) (hB : ∀ u, B u u = 0) {u v p q : E}
    (hu : u ∈ W) (hv : v ∈ W) (hp : p ∈ W) (hq : q ∈ W) (hBuv : 0 < B u v) (hAuv : 0 < A u v)
    (hBpq : 0 < B p q) : 0 < A p q := by
  have h := alt_mul_eq_mul_alt hW hA hB hu hv hp hq hBuv.ne'
  exact pos_of_mul_pos_right (h ▸ mul_pos hAuv hBpq) hBuv.le

/-- A set with two-dimensional vector span carries an alternating form that is nonzero on its
vector span: extend the two coordinate functionals `φ₁, φ₂` of a basis of the plane to `E` and take
`φ₁ ⊗ φ₂ - φ₂ ⊗ φ₁`. The private lemmas of the same name in `KalaiD5.Geometry.PolygonEdges` and
`KalaiD5.Geometry.VertexStarCyclic` state the same fact. -/
private lemma exists_alt_ne_zero {C : Set E} (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) :
    ∃ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) ∧
      ∃ u ∈ vectorSpan ℝ C, ∃ w ∈ vectorSpan ℝ C, A u w ≠ 0 := by
  have : Module.Finite ℝ (vectorSpan ℝ C) := Module.finite_of_finrank_eq_succ h2
  let b := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ C) h2
  obtain ⟨φ₁, hφ₁⟩ := LinearMap.exists_extend (b.coord 0)
  obtain ⟨φ₂, hφ₂⟩ := LinearMap.exists_extend (b.coord 1)
  have h₁ := fun i ↦ LinearMap.congr_fun hφ₁ (b i)
  have h₂ := fun i ↦ LinearMap.congr_fun hφ₂ (b i)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self] at h₁ h₂
  refine ⟨φ₁.smulRight φ₂ - φ₂.smulRight φ₁, fun u ↦ by simp [mul_comm], b 0, (b 0).property, b 1,
    (b 1).property, ?_⟩
  simp [h₁, h₂]

/-! ### The polygon order at a vertex -/

/-- If the edges of `C` are the consecutive pairs of a listing `z` (indices modulo `m + 3`), the
neighbours of `z 0` are `z 1` and `z (Fin.last _)`. -/
private lemma isEdge_zero_iff {C : Set E} {m : ℕ} {z : Fin (m + 3) → E}
    (hinj : Function.Injective z)
    (hedge : ∀ y y', IsEdge C y y' ↔
      ∃ i : Fin (m + 3), (y = z i ∧ y' = z (i + 1)) ∨ (y = z (i + 1) ∧ y' = z i)) {y : E} :
    IsEdge C (z 0) y ↔ y = z 1 ∨ y = z (Fin.last (m + 2)) := by
  rw [hedge]
  constructor
  · rintro ⟨i, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · exact Or.inl (by rw [← hinj h, zero_add])
    · have : i = Fin.last (m + 2) :=
        add_right_cancel ((hinj h).symm.trans (Fin.last_add_one (m + 2)).symm)
      exact Or.inr (by rw [this])
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl ⟨rfl, by rw [zero_add]⟩⟩
    · exact ⟨Fin.last (m + 2), Or.inr ⟨by rw [Fin.last_add_one], rfl⟩⟩

/-- **The polygon order at a vertex.** Let `C` be a polygon, `x` a vertex of `C`, and `[x, w]`,
`[x, w']` with `w ≠ w'` edges of `C`. The vertices of `C` can be listed without repetition as
`z 0 = x, z 1 = w, …, z (m + 2) = w'` so that the edges of `C` are the consecutive pairs (indices
modulo `m + 3`) and, for every alternating form `A` with `A (w - x) (w' - x) > 0`,
`A (z i - x) (z j - x) > 0` for `0 < i < j`.

The listing is that of `PolytopeSet.exists_oriented_listing` started at `x`, for a form `A₀` with
`A₀ (w - x) (w' - x) > 0` (`A₁` or `-A₁` for any form `A₁` nonzero on the plane); the neighbours
of `x` are then `z 1` and `z (m + 2)`, in this order. -/
private lemma exists_listing_at {C : Set E} (hC : PolytopeSet C)
    (h2 : Module.finrank ℝ (vectorSpan ℝ C) = 2) {x w w' : E} (hx : x ∈ Set.extremePoints ℝ C)
    (hw : IsEdge C x w) (hw' : IsEdge C x w') (hne : w ≠ w') :
    ∃ (m : ℕ) (z : Fin (m + 3) → E), Function.Injective z ∧ Set.range z = Set.extremePoints ℝ C ∧
      z 0 = x ∧ z 1 = w ∧ z (Fin.last (m + 2)) = w' ∧
      (∀ y y', IsEdge C y y' ↔
        ∃ i : Fin (m + 3), (y = z i ∧ y' = z (i + 1)) ∨ (y = z (i + 1) ∧ y' = z i)) ∧
      ∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
        ∀ i j : Fin (m + 3), 0 < i → i < j → 0 < A (z i - x) (z j - x) := by
  -- For any form nonzero on the plane, the listing from `x` starts and ends with the neighbours.
  have key : ∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) →
      (∃ u ∈ vectorSpan ℝ C, ∃ v ∈ vectorSpan ℝ C, A u v ≠ 0) →
      ∃ (m : ℕ) (z : Fin (m + 3) → E), Function.Injective z ∧
        Set.range z = Set.extremePoints ℝ C ∧ z 0 = x ∧
        (∀ y y', IsEdge C y y' ↔
          ∃ i : Fin (m + 3), (y = z i ∧ y' = z (i + 1)) ∨ (y = z (i + 1) ∧ y' = z i)) ∧
        (∀ i j l : Fin (m + 3), i < j → j < l → 0 < A (z j - z i) (z l - z i)) ∧
        ((z 1 = w ∧ z (Fin.last (m + 2)) = w') ∨ (z 1 = w' ∧ z (Fin.last (m + 2)) = w)) := by
    intro A hA hAne
    obtain ⟨m, z, hinj, hrange, hz0, hpos⟩ := hC.exists_oriented_listing h2 A hA hAne hx
    have hedge := fun y y' ↦ hC.isEdge_iff_of_oriented_listing h2 A hA hinj hrange hpos (y := y)
      (z := y')
    have hnb : ∀ y, IsEdge C x y → y = z 1 ∨ y = z (Fin.last (m + 2)) := fun y hy ↦
      (isEdge_zero_iff hinj hedge).1 (hz0 ▸ hy)
    refine ⟨m, z, hinj, hrange, hz0, hedge, hpos, ?_⟩
    rcases hnb w hw with h | h <;> rcases hnb w' hw' with h' | h'
    exacts [absurd (h.trans h'.symm) hne, Or.inl ⟨h.symm, h'.symm⟩, Or.inr ⟨h'.symm, h.symm⟩,
      absurd (h.trans h'.symm) hne]
  have hwx : w - x ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ (IsEdge.mem_and_mem hw).2 hx.1
  have hw'x : w' - x ∈ vectorSpan ℝ C := vsub_mem_vectorSpan ℝ (IsEdge.mem_and_mem hw').2 hx.1
  -- A form `A₀` with `A₀ (w - x) (w' - x) > 0`.
  obtain ⟨A₀, hA₀, hA₀pos⟩ : ∃ A₀ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A₀ u u = 0) ∧
      0 < A₀ (w - x) (w' - x) := by
    obtain ⟨A₁, hA₁, hA₁ne⟩ := exists_alt_ne_zero h2
    obtain ⟨m, z, -, -, hz0, -, hpos, hends⟩ := key A₁ hA₁ hA₁ne
    have h := hpos 0 1 (Fin.last (m + 2)) (by simp) Fin.one_lt_last
    rw [hz0] at h
    rcases hends with ⟨h1, hl⟩ | ⟨h1, hl⟩
    · exact ⟨A₁, hA₁, by rwa [h1, hl] at h⟩
    · refine ⟨-A₁, fun u ↦ by simp [hA₁], ?_⟩
      rw [h1, hl, ← LinearMap.IsAlt.neg hA₁] at h
      simpa using h
  obtain ⟨m, z, hinj, hrange, hz0, hedge, hpos, hends⟩ :=
    key A₀ hA₀ ⟨_, hwx, _, hw'x, hA₀pos.ne'⟩
  have hends' : z 1 = w ∧ z (Fin.last (m + 2)) = w' := by
    refine hends.resolve_right fun ⟨h1, hl⟩ ↦ ?_
    have h := hpos 0 1 (Fin.last (m + 2)) (by simp) Fin.one_lt_last
    rw [hz0, h1, hl, ← LinearMap.IsAlt.neg hA₀] at h
    linarith
  refine ⟨m, z, hinj, hrange, hz0, hends'.1, hends'.2, hedge, fun A hA hAww i j hi hij ↦ ?_⟩
  have hzC : ∀ k, z k ∈ C := fun k ↦ extremePoints_subset (hrange ▸ mem_range_self k)
  have h := hpos 0 i j hi hij
  rw [hz0] at h
  exact alt_pos_of_alt_pos h2 hA hA₀ hwx hw'x (vsub_mem_vectorSpan ℝ (hzC i) hx.1)
    (vsub_mem_vectorSpan ℝ (hzC j) hx.1) hA₀pos hAww h

/-! ### Short lists -/

open Classical in
/-- In an injective list `ℓ` avoiding `x`, distinct consecutive pairs give distinct triangles
`{x, ℓ j, ℓ (j + 1)}`. -/
private lemma eq_of_triangle_eq {α : Type*} {n : ℕ} {ℓ : Fin (n + 2) → α}
    (hinj : Function.Injective ℓ) {x : α} (hx : ∀ j, ℓ j ≠ x) {j k : Fin (n + 1)}
    (h : ({x, ℓ j.castSucc, ℓ j.succ} : Finset α) = {x, ℓ k.castSucc, ℓ k.succ}) : j = k := by
  have h₁ : ℓ j.castSucc ∈ ({x, ℓ k.castSucc, ℓ k.succ} : Finset α) := h ▸ by simp
  have h₂ : ℓ k.castSucc ∈ ({x, ℓ j.castSucc, ℓ j.succ} : Finset α) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | h₁ | h₁
  · exact absurd h₁ (hx _)
  · exact Fin.castSucc_injective _ (hinj h₁)
  rcases h₂ with h₂ | h₂ | h₂
  · exact absurd h₂ (hx _)
  · exact (Fin.castSucc_injective _ (hinj h₂)).symm
  have e₁ := congrArg Fin.val (hinj h₁)
  have e₂ := congrArg Fin.val (hinj h₂)
  simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
  omega

/-- An index `i : Fin (m + 3)` with `i ≠ 0` and `i + 1 ≠ 0` is `j + 1` for some `j : Fin (m + 1)`,
and then `i + 1 = j + 2`. -/
private lemma exists_eq_succ_castSucc {m : ℕ} {i : Fin (m + 3)} (h0 : i ≠ 0) (h1 : i + 1 ≠ 0) :
    ∃ j : Fin (m + 1), i = j.succ.castSucc ∧ i + 1 = j.succ.succ := by
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 h0
  have hl : i' ≠ Fin.last (m + 1) := by
    rintro rfl
    exact h1 (by rw [Fin.succ_last, Fin.last_add_one])
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
  exact ⟨j, Fin.succ_castSucc j, by rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ]⟩

private lemma triple_rotate {α : Type*} [DecidableEq α] (p q r : α) :
    ({p, q, r} : Finset α) = {q, r, p} := by
  rw [Finset.insert_comm, Finset.pair_comm]

/-! ### Bars and fan triangles at `x` -/

section AtVertex

variable {X : Set E} {a : ApexChoice X} {C : Face X} {x w w' : E}

/-- The bars of `B_X` at a vertex `x` of the `2`-face `C` with other endpoint in `C` are the edges
`[x, w]`, `[x, w']` of `C` at `x` and the fan diagonals of `C` at `x`: the pairs `{x, y}` with `y`
a vertex of `C`, `[x, y]` not an edge, and `x` or `y` the apex of `C`. A fan diagonal of a
`2`-face `C'` with both endpoints in `C` is one of `C` (`Face.eq_of_not_isEdge`). -/
private lemma mem_twoSkeleton_and_mem_iff (hX : PolytopeSet X) (hC : C.rank = 3)
    (hx : x ∈ Set.extremePoints ℝ (C : Set E)) (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E))
    (hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w') (y : E) :
    (s(x, y) ∈ twoSkeleton X a ∧ y ∈ (C : Set E)) ↔ y = w ∨ y = w' ∨
      (y ∈ Set.extremePoints ℝ (C : Set E) ∧ y ≠ x ∧ ¬ IsEdge X x y ∧
        (x = a.apex C ∨ y = a.apex C)) := by
  have hCext : Set.extremePoints ℝ (C : Set E) = (C : Set E) ∩ Set.extremePoints ℝ X :=
    C.isFaceOf.isExtreme.extremePoints_eq
  constructor
  · rintro ⟨⟨p, q, hpq, he | ⟨C', hC', rfl, hq, hqp, hnot⟩⟩, hyC⟩
    · have hxy : IsEdge X x y := by
        rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [he, he.symm]
      exact ((hnbr y hyC).1 hxy).elim Or.inl (Or.inr ∘ Or.inl)
    · have hC'ext : Set.extremePoints ℝ (C' : Set E) = (C' : Set E) ∩ Set.extremePoints ℝ X :=
        C'.isFaceOf.isExtreme.extremePoints_eq
      have hc' := a.apex_mem C' hC'
      have hyX : y ∈ Set.extremePoints ℝ X := by
        rcases Sym2.eq_iff.1 hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [(hC'ext ▸ hq).2, (hC'ext ▸ hc').2]
      have hy : y ∈ Set.extremePoints ℝ (C : Set E) := hCext.symm ▸ ⟨hyC, hyX⟩
      refine Or.inr (Or.inr ?_)
      rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl := Face.eq_of_not_isEdge hX hC' hC hc' hq hx hy hqp.symm hnot
        exact ⟨hy, hqp, hnot, Or.inl rfl⟩
      · obtain rfl := Face.eq_of_not_isEdge hX hC' hC hc' hq hy hx hqp.symm hnot
        exact ⟨hy, hqp.symm, fun h ↦ hnot h.symm, Or.inr rfl⟩
  · rintro (rfl | rfl | ⟨hy, hyx, hnot, hc | hc⟩)
    · exact ⟨⟨x, _, rfl, Or.inl ((hnbr _ hwC).2 (Or.inl rfl))⟩, hwC⟩
    · exact ⟨⟨x, _, rfl, Or.inl ((hnbr _ hw'C).2 (Or.inr rfl))⟩, hw'C⟩
    · exact ⟨⟨x, y, rfl, Or.inr ⟨C, hC, hc, hy, hyx, hnot⟩⟩, hy.1⟩
    · exact ⟨⟨y, x, Sym2.eq_swap, Or.inr ⟨C, hC, hc, hx, hyx.symm, fun h ↦ hnot h.symm⟩⟩, hy.1⟩

open Classical in
/-- If `x` is not the apex `c` of `C`, the fan triangles of `C` containing `x` are the sets
`{c, x, y}` with `y ∈ {w, w'}`, `y ≠ c`: `x` lies on the edge `[y, z]` of `C` missing `c`, which is
then `[x, w]` or `[x, w']`. -/
private lemma mem_faceFanTriangles_and_mem_iff (hxC : x ∈ (C : Set E)) (hxc : x ≠ a.apex C)
    (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E))
    (hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w') (t : Finset E) :
    (t ∈ faceFanTriangles X a C ∧ x ∈ t) ↔
      ∃ y, (y = w ∨ y = w') ∧ a.apex C ≠ y ∧ t = {a.apex C, x, y} := by
  constructor
  · rintro ⟨⟨y, z, hyC, hzC, he, hcy, hcz, rfl⟩, hxt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with h | rfl | rfl
    · exact absurd h hxc
    · exact ⟨z, (hnbr z hzC).1 he, hcz, rfl⟩
    · exact ⟨y, (hnbr y hyC).1 he.symm, hcy, by rw [Finset.pair_comm]⟩
  · rintro ⟨y, hy, hcy, rfl⟩
    have hyC : y ∈ (C : Set E) := by rcases hy with rfl | rfl <;> assumption
    exact ⟨⟨x, y, hxC, hyC, (hnbr y hyC).2 hy, Ne.symm hxc, hcy, rfl⟩, by simp⟩

/-! ### The three cases of step (3) -/

open Classical in
/-- The clauses of `PolytopeSet.exists_faceBarList` for a list `ℓ`, verbatim: an abbreviation used
only to state the three cases of the proof. -/
private abbrev IsFaceBarList (X : Set E) (a : ApexChoice X) (C : Face X) (x w w' : E) {n : ℕ}
    (ℓ : Fin (n + 2) → E) : Prop :=
  Function.Injective ℓ ∧ ℓ 0 = w ∧ ℓ (Fin.last (n + 1)) = w' ∧
    (∀ y, (s(x, y) ∈ twoSkeleton X a ∧ y ∈ (C : Set E)) ↔ y ∈ Set.range ℓ) ∧
    (∀ j : Fin (n + 2), j ≠ 0 → j ≠ Fin.last (n + 1) → ¬ IsEdge X x (ℓ j)) ∧
    (∀ j : Fin (n + 1), ({x, ℓ j.castSucc, ℓ j.succ} : Finset E) ∈ faceFanTriangles X a C) ∧
    (∀ t ∈ faceFanTriangles X a C, x ∈ t →
      ∃! j : Fin (n + 1), t = {x, ℓ j.castSucc, ℓ j.succ}) ∧
    (∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
      ∀ i j : Fin (n + 2), i < j → 0 < A (ℓ i - x) (ℓ j - x))

open Classical in
/-- Step (3) when `x` is the apex of `C`: the list is `z 1, …, z (m + 2)`, all vertices of `C`
other than `x` in the polygon order from `x`, and the fan triangles at `x` are the
`{x, z i, z (i + 1)}`, `0 < i < m + 2`. -/
private lemma exists_faceBarList_of_eq_apex (hX : PolytopeSet X) (hC : C.rank = 3)
    (hx : x ∈ Set.extremePoints ℝ (C : Set E)) (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E))
    (hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w') (hxc : x = a.apex C) {m : ℕ}
    {z : Fin (m + 3) → E} (hinj : Function.Injective z)
    (hrange : Set.range z = Set.extremePoints ℝ (C : Set E)) (hz0 : z 0 = x) (hz1 : z 1 = w)
    (hzl : z (Fin.last (m + 2)) = w')
    (hedge : ∀ y y', IsEdge (C : Set E) y y' ↔
      ∃ i : Fin (m + 3), (y = z i ∧ y' = z (i + 1)) ∨ (y = z (i + 1) ∧ y' = z i))
    (hpos : ∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
      ∀ i j : Fin (m + 3), 0 < i → i < j → 0 < A (z i - x) (z j - x)) :
    ∃ (n : ℕ) (ℓ : Fin (n + 2) → E), IsFaceBarList X a C x w w' ℓ := by
  have hzC : ∀ k, z k ∈ (C : Set E) := fun k ↦ extremePoints_subset (hrange ▸ mem_range_self k)
  have hzx : ∀ k : Fin (m + 2), z k.succ ≠ x := fun k h ↦
    Fin.succ_ne_zero k (hinj (h.trans hz0.symm))
  -- the edges `[z i, z (i + 1)]` of `C` missing `x`, `0 < i < m + 2`
  have hcons : ∀ j : Fin (m + 1), IsEdge X (z j.castSucc.succ) (z j.succ.succ) := fun j ↦ by
    rw [Fin.succ_castSucc]
    exact (isEdge_face_iff C (hzC _) (hzC _)).1
      ((hedge _ _).2 ⟨j.succ.castSucc, Or.inl ⟨rfl, by rw [Fin.coeSucc_eq_succ]⟩⟩)
  refine ⟨m, fun j ↦ z j.succ, hinj.comp (Fin.succ_injective _), ?_, ?_, fun y ↦ ?_,
    fun j hj0 hjl he ↦ ?_, fun j ↦ ?_, fun t ht _ ↦ ?_, fun A hA hAww i j hij ↦ ?_⟩
  · exact (congrArg z Fin.succ_zero_eq_one).trans hz1
  · exact (congrArg z (Fin.succ_last _)).trans hzl
  · rw [mem_twoSkeleton_and_mem_iff hX hC hx hwC hw'C hnbr]
    constructor
    · rintro (rfl | rfl | ⟨hy, hyx, -, -⟩)
      · exact ⟨0, (congrArg z Fin.succ_zero_eq_one).trans hz1⟩
      · exact ⟨Fin.last (m + 1), (congrArg z (Fin.succ_last _)).trans hzl⟩
      · obtain ⟨i, rfl⟩ : y ∈ Set.range z := hrange ▸ hy
        obtain ⟨j, rfl⟩ := (Fin.exists_succ_eq (x := i)).2 fun h ↦ hyx (by rw [h, hz0])
        exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases he : IsEdge X x (z j.succ)
      · exact ((hnbr _ (hzC _)).1 he).elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr ⟨hrange ▸ mem_range_self _, hzx j, he, Or.inl hxc⟩)
  · rcases (hnbr _ (hzC _)).1 he with h | h
    · rw [← hz1, ← Fin.succ_zero_eq_one] at h
      exact hj0 (Fin.succ_injective _ (hinj h))
    · rw [← hzl, ← Fin.succ_last] at h
      exact hjl (Fin.succ_injective _ (hinj h))
  · refine ⟨_, _, hzC _, hzC _, hcons j, ?_, ?_, by rw [hxc]⟩ <;> rw [← hxc] <;>
      exact (hzx _).symm
  · obtain ⟨y, y', hyC, hy'C, he, hcy, hcy', rfl⟩ := ht
    have key : ∀ i : Fin (m + 3), z i ≠ a.apex C → z (i + 1) ≠ a.apex C →
        ∃ j : Fin (m + 1), z i = z j.castSucc.succ ∧ z (i + 1) = z j.succ.succ := by
      intro i hi hi'
      obtain ⟨j, h, h'⟩ := exists_eq_succ_castSucc (m := m) (i := i)
        (fun h ↦ hi (by rw [h, hz0, hxc])) (fun h ↦ hi' (by rw [h, hz0, hxc]))
      exact ⟨j, by rw [h, Fin.succ_castSucc], by rw [h']⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 1),
        ({a.apex C, y, y'} : Finset E) = {x, z j.castSucc.succ, z j.succ.succ} := by
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        (hedge y y').1 ((isEdge_face_iff C hyC hy'C).2 he)
      · obtain ⟨j, h, h'⟩ := key i (Ne.symm hcy) (Ne.symm hcy')
        exact ⟨j, by rw [← hxc, h, h']⟩
      · obtain ⟨j, h, h'⟩ := key i (Ne.symm hcy') (Ne.symm hcy)
        exact ⟨j, by rw [← hxc, h, h', Finset.pair_comm]⟩
    exact ⟨j, hj, fun k hk ↦ eq_of_triangle_eq (hinj.comp (Fin.succ_injective _)) hzx
      (hk.symm.trans hj)⟩
  · exact hpos A hA hAww i.succ j.succ (Fin.succ_pos i) (Fin.succ_lt_succ_iff.2 hij)

open Classical in
/-- Step (3) when the apex `c` of `C` is `w` or `w'`: the list is `(w, w')`, there is no fan
diagonal at `x` (`[x, c]` is an edge), and `{x, w, w'}` is the only fan triangle of `C` at `x`. -/
private lemma exists_faceBarList_of_apex_mem_pair (hX : PolytopeSet X) (hC : C.rank = 3)
    (hxC : x ∈ (C : Set E)) (hx : x ∈ Set.extremePoints ℝ (C : Set E))
    (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E)) (hne : w ≠ w')
    (hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w')
    (hc : a.apex C = w ∨ a.apex C = w') :
    ∃ (n : ℕ) (ℓ : Fin (n + 2) → E), IsFaceBarList X a C x w w' ℓ := by
  have hxw : x ≠ w := (isEdge_iff_isFaceOf_segment.1 ((hnbr w hwC).2 (Or.inl rfl))).1
  have hxw' : x ≠ w' := (isEdge_iff_isFaceOf_segment.1 ((hnbr w' hw'C).2 (Or.inr rfl))).1
  have hxc : x ≠ a.apex C := by
    rcases hc with h | h <;> rw [h] <;> assumption
  have htri : ∀ t : Finset E, (t ∈ faceFanTriangles X a C ∧ x ∈ t) ↔ t = {x, w, w'} := fun t ↦ by
    rw [mem_faceFanTriangles_and_mem_iff hxC hxc hwC hw'C hnbr]
    constructor
    · rintro ⟨y, hy, hcy, rfl⟩
      rcases hc with hc | hc <;> rcases hy with rfl | rfl <;> rw [hc] at hcy ⊢
      exacts [absurd rfl hcy, Finset.insert_comm _ _ _, triple_rotate _ _ _, absurd rfl hcy]
    · rintro rfl
      rcases hc with hc | hc <;> rw [hc]
      exacts [⟨w', Or.inr rfl, hne, Finset.insert_comm _ _ _⟩,
        ⟨w, Or.inl rfl, hne.symm, (triple_rotate _ _ _).symm⟩]
  refine ⟨0, ![w, w'], Matrix.injective_pair_iff_ne.2 hne, rfl, rfl, fun y ↦ ?_, fun j hj0 hjl ↦ ?_,
    fun j ↦ ?_, fun t ht hxt ↦ ?_, fun A hA hAww i j hij ↦ ?_⟩
  · have hr : y ∈ Set.range ![w, w'] ↔ y = w ∨ y = w' := by
      simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [eq_comm]
    rw [mem_twoSkeleton_and_mem_iff hX hC hx hwC hw'C hnbr, hr]
    constructor
    · rintro (h | h | ⟨hy, -, hnot, h | rfl⟩)
      exacts [Or.inl h, Or.inr h, absurd h hxc, absurd ((hnbr _ hy.1).2 hc) hnot]
    · rintro (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h)]
  · fin_cases j
    exacts [absurd rfl hj0, absurd rfl hjl]
  · fin_cases j
    exact ((htri _).2 rfl).1
  · exact ⟨0, (htri t).1 ⟨ht, hxt⟩, fun j _ ↦ Fin.fin_one_eq_zero j⟩
  · fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | exact hAww

open Classical in
/-- Step (3) when the apex `c` of `C` is neither `x` nor a neighbour of `x`: the list is
`(w, c, w')`, `{x, c}` is the only fan diagonal at `x`, and the fan triangles of `C` at `x` are
`{x, w, c}` and `{x, c, w'}`. The orientation uses the position of `c` strictly between `w` and
`w'` in the polygon order from `x`. -/
private lemma exists_faceBarList_of_apex_not_mem (hX : PolytopeSet X) (hC : C.rank = 3)
    (hxC : x ∈ (C : Set E)) (hx : x ∈ Set.extremePoints ℝ (C : Set E))
    (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E)) (hne : w ≠ w')
    (hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w') (hxc : x ≠ a.apex C)
    (hc : ¬ (a.apex C = w ∨ a.apex C = w')) {m : ℕ} {z : Fin (m + 3) → E}
    (hrange : Set.range z = Set.extremePoints ℝ (C : Set E)) (hz0 : z 0 = x) (hz1 : z 1 = w)
    (hzl : z (Fin.last (m + 2)) = w')
    (hpos : ∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
      ∀ i j : Fin (m + 3), 0 < i → i < j → 0 < A (z i - x) (z j - x)) :
    ∃ (n : ℕ) (ℓ : Fin (n + 2) → E), IsFaceBarList X a C x w w' ℓ := by
  have hcC : a.apex C ∈ Set.extremePoints ℝ (C : Set E) := a.apex_mem C hC
  have hcw : a.apex C ≠ w := fun h ↦ hc (Or.inl h)
  have hcw' : a.apex C ≠ w' := fun h ↦ hc (Or.inr h)
  have hnotc : ¬ IsEdge X x (a.apex C) := fun h ↦ hc ((hnbr _ hcC.1).1 h)
  have hxw : x ≠ w := (isEdge_iff_isFaceOf_segment.1 ((hnbr w hwC).2 (Or.inl rfl))).1
  have hxw' : x ≠ w' := (isEdge_iff_isFaceOf_segment.1 ((hnbr w' hw'C).2 (Or.inr rfl))).1
  -- the position `k` of the apex in the polygon order from `x`: `1 < k < m + 2`
  obtain ⟨k, hk⟩ : a.apex C ∈ Set.range z := hrange ▸ hcC
  have hk0 : k ≠ 0 := fun h ↦ hxc (by rw [← hz0, ← h, hk])
  have hk1 : k ≠ 1 := fun h ↦ hcw (by rw [← hk, h, hz1])
  have hkl : k < Fin.last (m + 2) :=
    Fin.lt_last_iff_ne_last.2 fun h ↦ hcw' (by rw [← hk, h, hzl])
  have h1k : 1 < k := (Fin.one_le_of_ne_zero hk0).lt_of_ne' hk1
  have htri : ∀ t : Finset E, (t ∈ faceFanTriangles X a C ∧ x ∈ t) ↔
      t = {x, w, a.apex C} ∨ t = {x, a.apex C, w'} := fun t ↦ by
    rw [mem_faceFanTriangles_and_mem_iff hxC hxc hwC hw'C hnbr]
    constructor
    · rintro ⟨y, rfl | rfl, -, rfl⟩
      exacts [Or.inl (triple_rotate _ _ _), Or.inr (Finset.insert_comm _ _ _)]
    · rintro (rfl | rfl)
      exacts [⟨w, Or.inl rfl, hcw, (triple_rotate _ _ _).symm⟩,
        ⟨w', Or.inr rfl, hcw', Finset.insert_comm _ _ _⟩]
  have hinj : Function.Injective ![w, a.apex C, w'] :=
    Fin.cons_injective_iff.2 ⟨by simp [hcw.symm, hne], Matrix.injective_pair_iff_ne.2 hcw'⟩
  have hℓx : ∀ j, ![w, a.apex C, w'] j ≠ x := fun j ↦ by
    fin_cases j
    exacts [hxw.symm, hxc.symm, hxw'.symm]
  refine ⟨1, ![w, a.apex C, w'], hinj, rfl, rfl, fun y ↦ ?_, fun j hj0 hjl ↦ ?_, fun j ↦ ?_,
    fun t ht hxt ↦ ?_, fun A hA hAww i j hij ↦ ?_⟩
  · have hr : y ∈ Set.range ![w, a.apex C, w'] ↔ y = w ∨ y = a.apex C ∨ y = w' := by
      simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      simp [eq_comm]
    rw [mem_twoSkeleton_and_mem_iff hX hC hx hwC hw'C hnbr, hr]
    constructor
    · rintro (h | h | ⟨-, -, -, h | h⟩)
      exacts [Or.inl h, Or.inr (Or.inr h), absurd h hxc, Or.inr (Or.inl h)]
    · rintro (h | rfl | h)
      exacts [Or.inl h, Or.inr (Or.inr ⟨hcC, Ne.symm hxc, hnotc, Or.inr rfl⟩), Or.inr (Or.inl h)]
  · fin_cases j
    exacts [absurd rfl hj0, hnotc, absurd rfl hjl]
  · fin_cases j
    exacts [((htri _).2 (Or.inl rfl)).1, ((htri _).2 (Or.inr rfl)).1]
  · rcases (htri t).1 ⟨ht, hxt⟩ with rfl | rfl
    · exact ⟨0, rfl, fun j hj ↦ eq_of_triangle_eq hinj hℓx (k := 0) hj.symm⟩
    · exact ⟨1, rfl, fun j hj ↦ eq_of_triangle_eq hinj hℓx (k := 1) hj.symm⟩
  · have h₁ := hpos A hA hAww 1 k (by simp) h1k
    have h₂ := hpos A hA hAww k (Fin.last (m + 2)) (Fin.pos_iff_ne_zero.2 hk0) hkl
    rw [hz1, hk] at h₁
    rw [hk, hzl] at h₂
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | exact h₁ | exact hAww | exact h₂

end AtVertex

/-! ### The face list -/

open Classical in
/-- **The face list of a `2`-face at a vertex** (step (3) of the proof of the
vertex-link lemma). Let `X` be a polytope with an apex choice `a`, `C` a `2`-face of `X` (a face of
rank `3`), `x ∈ C`, and `[x, w]`, `[x, w']` with `w ≠ w'` edges of `X` in `C`. Then the other
endpoints of the bars of `B_X` at `x` that lie in `C` can be listed without repetition as
`ℓ 0 = w, ℓ 1, …, ℓ (n + 1) = w'` so that:
* the inner entries `ℓ j`, `0 < j < n + 1`, are not neighbours of `x` (they span fan diagonals);
* the fan triangles of `C` containing `x` are exactly the `{x, ℓ j, ℓ (j + 1)}`, each for exactly
  one `j`;
* for every alternating bilinear form `A` with `A (w - x) (w' - x) > 0`, the list is positively
  oriented from `x`: `A (ℓ i - x) (ℓ j - x) > 0` for `i < j`.

With `c = a.apex C`, the list is all vertices of `C` other than `x` in polygon order if `x = c`,
`(w, c, w')` if `c ∉ {x, w, w'}`, and `(w, w')` if `c ∈ {w, w'}`. The polygon order is that of
`PolytopeSet.exists_oriented_listing` from `x` for a form `A₀` with `A₀ (w - x) (w' - x) > 0`, in
which `w` comes first and `w'` last (`PolytopeSet.isEdge_iff_of_oriented_listing`); on the plane
`W_C` every alternating form is proportional to `A₀`, which gives the orientation clause. -/
theorem PolytopeSet.exists_faceBarList {X : Set E} (hX : PolytopeSet X) (a : ApexChoice X)
    (C : Face X) (hC : C.rank = 3) {x w w' : E} (hxC : x ∈ (C : Set E)) (hw : IsEdge X x w)
    (hw' : IsEdge X x w') (hwC : w ∈ (C : Set E)) (hw'C : w' ∈ (C : Set E)) (hne : w ≠ w') :
    ∃ (n : ℕ) (ℓ : Fin (n + 2) → E), Function.Injective ℓ ∧ ℓ 0 = w ∧
      ℓ (Fin.last (n + 1)) = w' ∧
      (∀ y, (s(x, y) ∈ twoSkeleton X a ∧ y ∈ (C : Set E)) ↔ y ∈ Set.range ℓ) ∧
      (∀ j : Fin (n + 2), j ≠ 0 → j ≠ Fin.last (n + 1) → ¬ IsEdge X x (ℓ j)) ∧
      (∀ j : Fin (n + 1), ({x, ℓ j.castSucc, ℓ j.succ} : Finset E) ∈ faceFanTriangles X a C) ∧
      (∀ t ∈ faceFanTriangles X a C, x ∈ t →
        ∃! j : Fin (n + 1), t = {x, ℓ j.castSucc, ℓ j.succ}) ∧
      (∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
        ∀ i j : Fin (n + 2), i < j → 0 < A (ℓ i - x) (ℓ j - x)) := by
  have h2 : Module.finrank ℝ (vectorSpan ℝ (C : Set E)) = 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one C ⟨x, hxC⟩
    omega
  have hx : x ∈ Set.extremePoints ℝ (C : Set E) := C.isFaceOf.isExtreme.extremePoints_eq.symm ▸
    ⟨hxC, hw.symm.mem_extremePoints_right⟩
  obtain ⟨m, z, hinj, hrange, hz0, hz1, hzl, hedge, hpos⟩ :=
    exists_listing_at (C := (C : Set E)) (C.isFaceOf.polytopeSet hX) h2 hx
      ((isEdge_face_iff C hxC hwC).2 hw) ((isEdge_face_iff C hxC hw'C).2 hw') hne
  have hnbr : ∀ y ∈ (C : Set E), IsEdge X x y ↔ y = w ∨ y = w' := fun y hy ↦ by
    rw [← isEdge_face_iff C hxC hy, ← hz0, isEdge_zero_iff hinj hedge, hz1, hzl]
  by_cases hxc : x = a.apex C
  · exact exists_faceBarList_of_eq_apex hX hC hx hwC hw'C hnbr hxc hinj hrange hz0 hz1 hzl
      hedge hpos
  by_cases hc : a.apex C = w ∨ a.apex C = w'
  · exact exists_faceBarList_of_apex_mem_pair hX hC hxC hx hwC hw'C hne hnbr hc
  · exact exists_faceBarList_of_apex_not_mem hX hC hxC hx hwC hw'C hne hnbr hxc hc hrange hz0
      hz1 hzl hpos

end KalaiD5
