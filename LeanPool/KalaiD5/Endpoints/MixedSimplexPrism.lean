/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.Slack
public import LeanPool.KalaiD5.Counting.StressGap
public import LeanPool.KalaiD5.Geometry.PolarFlags
public import LeanPool.KalaiD5.LocalGeometry.ProductTypeFaces

/-!
# The two-sided simplex–prism obstruction

The faces of the types `A = Δ₃ × Δ₁` and `S = Δ₄` are given by `CombEquiv.typeA_faces`,
`signature_typeA` and `signature_simplex`.

Let `X` be a five-polytope with core point `0` and `Q = polar X`. Face numbers are
`f[Y, k] = Nat.card {K : Face Y // K.rank = k}` (so `f_i = f[Y, i + 1]`) and flag numbers
`fl[Y, a, b]`, as in `Counting/Coupling.lean`; `f₀ K = (extremePoints ℝ K).ncard`.

* (a) `PolytopeSet.not_forall_combEquiv_prism`: not every facet of `X` and of `Q` has type `A`.
  - Steps 1-2. Step 1 is used summed over the vertices `w`: the flags `(w, H)` of `X` with
    `rk H = k` correspond to the flags `(H^◇, G_w)` of `Q` with `rk H^◇ = 6 - k`
    (`natCard_flag_pair_polar`, which is `polarFaceEquiv` with `rank_add_rank_polarFaceEquiv`),
    and these are counted facet by facet of `Q` (`natCard_flag_pair_eq_finsum`), through the faces
    of the type-`A` facet `G_w` (`typeA_faces`, in `flags_of_typeA`). With
    `natCard_flag_vertex_edge`, `natCard_flag_ridge_facet` and `euler_five`:
    `f_{04} = 8n = 8m`, `f_1 = 3n`, `f_3 = 3m`, `f_{02} = 14n`, `f_2 = 4n + 2`.
  - A face of a facet `F` is a face of `X` contained in `F`, with the same set and rank
    (`IsFaceOf.of_subset`, `Face.ofFace`); this is how `typeA_faces`,
    stated for the faces of the polytope `F`, is read on the faces of `X` in Steps 3-5.
  - Step 3 (`natCard_triangles_add_flag`): a `2`-face lies in a facet
    (`three_le_natCard_facets_ge_twoFace`), where it is a face of rank `3`, so it has `3` or `4`
    vertices; hence `t + f_{02} = 4 f_2` for the number `t` of triangles.
  - Step 4 (`natCard_facets_ge_triangle_eq`): for a triangle `C`, the pairs `(R, F)` with `R` a
    ridge with four vertices and `C ⊆ R ⊆ F` a facet are counted by `F` (one each, `typeA_faces`)
    and by `R` (two each, `natCard_facets_ge_ridge`), so `φ(C)` is even, hence `φ(C) ≥ 4`.
  - Step 5 (`finsum_natCard_facets_ge_triangle`): `∑_C φ(C) = 8m` over the triangles.
* (b) `CentralAt.not_forall_combEquiv_simplex_or_prism`: for a centred centrally symmetric `X`, not
  every facet of `X` and of `Q` has type `S` or `A`. Every facet has `g = 0` and `5` or `8`
  vertices (`facet_simplex_or_prism`), so the stress sums (`two_mul_finsum_toricG2_facets` and its
  `_polar` form) and the coupling identity (`two_mul_natCard_flag_vertex_facet_eq`) give
  `(8m - f_{04}) + (8n - f_{04}) = 16 - 4 τ(X)`, with both summands in `3 ℕ` and `τ(X) ∈ 2 ℕ`
  (`exists_toricTau_eq_two_mul`). So both vanish, every facet has `8` vertices and type `A`, and
  (a) applies.

No hypothesis on face numbers. All counts are in `ℕ` or `ℤ`, with no natural subtraction; facets
are counted, never antipodal pairs.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {X : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

/-! ### Double counting on finite types -/

/-- A finite sum of a constant. -/
private theorem finsum_const_eq {α M : Type*} [Finite α] [AddCommMonoid M] (c : M) :
    ∑ᶠ _ : α, c = Nat.card α • c := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Double counting of a relation `r` between two finite types: both sides count the pairs
`(a, b)` with `r a b`. -/
private theorem finsum_natCard_comm {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop) :
    ∑ᶠ a, Nat.card {b // r a b} = ∑ᶠ b, Nat.card {a // r a b} := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Nat.card_sigma, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨p.2.val, p.1, p.2.property⟩
      invFun := fun p ↦ ⟨p.2.val, p.1, p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Double counting with constant fibres: if every `a` is related to `p` elements and every `b`
to `q` elements, then `|α| p = |β| q`. -/
private theorem natCard_mul_eq_mul {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop)
    {p q : ℕ} (hp : ∀ a, Nat.card {b // r a b} = p) (hq : ∀ b, Nat.card {a // r a b} = q) :
    Nat.card α * p = Nat.card β * q := by
  have h := finsum_natCard_comm r
  rw [finsum_congr hp, finsum_congr hq, finsum_const_eq, finsum_const_eq] at h
  simpa using h

/-- If `f` takes only the values `3` and `4`, then `#{f = 3} + ∑ f = 4 |α|`. -/
private theorem natCard_eq_three_add_finsum {α : Type*} [Finite α] (f : α → ℕ)
    (hf : ∀ a, f a = 3 ∨ f a = 4) : Nat.card {a // f a = 3} + ∑ᶠ a, f a = 4 * Nat.card α := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases hf a with h | h <;> simp [h]

/-- If `f` takes only the values `0` and `3`, then `∑ f ∈ 3 ℕ`, and `∑ f = 0` only if `f = 0`. -/
private theorem finsum_zero_or_three {α : Type*} [Finite α] (f : α → ℤ)
    (hf : ∀ a, f a = 0 ∨ f a = 3) :
    (∃ k : ℕ, ∑ᶠ a, f a = 3 * k) ∧ (∑ᶠ a, f a = 0 → ∀ a, f a = 0) := by
  have := Fintype.ofFinite α
  have h0 : ∀ a ∈ Finset.univ, 0 ≤ f a := fun a _ ↦ by rcases hf a with h | h <;> omega
  rw [finsum_eq_sum_of_fintype]
  refine ⟨?_, fun h a ↦ (Finset.sum_eq_zero_iff_of_nonneg h0).1 h a (Finset.mem_univ a)⟩
  obtain ⟨k, hk⟩ : (3 : ℤ) ∣ ∑ a, f a := Finset.dvd_sum fun a _ ↦ by
    rcases hf a with h | h <;> simp [h]
  have := Finset.sum_nonneg h0
  exact ⟨k.toNat, by omega⟩

/-! ### Facets -/

/-- A face of rank `5` is a polytope of dimension `4`. -/
private theorem finrank_vectorSpan_facet (K : Face X) (hK : K.rank = 5) :
    finrank ℝ (vectorSpan ℝ (K : Set E)) = 4 := by
  have hne : (K : Set E).Nonempty := ne_empty_iff_nonempty.1 fun h ↦ by
    have := (Face.rank_eq_zero_iff K).2 h
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one K hne
  omega

/-! ### (a): every facet on both shores of type `A` -/

/-- The flag counts of a polytope all of whose facets have type `A`: each facet has `8` vertices,
`14` faces of rank `3` and `6` faces of rank `4` (product-type faces (b)), so
`f_{04} = 8 f_4`, `f_{24} = 14 f_4` and `f_{34} = 6 f_4`. -/
private theorem flags_of_typeA {Y : Set E'} (hY : PolytopeSet Y)
    (hA : ∀ F : Face Y, F.rank = 5 → CombEquiv (F : Set E') (simplexModel 3 ×ˢ simplexModel 1)) :
    fl[Y, 1, 5] = 8 * f[Y, 5] ∧ fl[Y, 3, 5] = 14 * f[Y, 5] ∧ fl[Y, 4, 5] = 6 * f[Y, 5] := by
  have := hY.finite_face
  have hc := fun F : {F : Face Y // F.rank = 5} ↦
    (CombEquiv.typeA_faces (F.val.isFaceOf.polytopeSet hY) (hA F.val F.property)).1
  have hm : ∀ c : ℕ, ∑ᶠ _ : {F : Face Y // F.rank = 5}, c = c * f[Y, 5] := fun c ↦ by
    rw [finsum_const_eq, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hY.natCard_flag_pair_eq_finsum 0 4]
    exact (finsum_congr fun F ↦ (hc F).1).trans (hm 8)
  · rw [hY.natCard_flag_pair_eq_finsum 2 4]
    exact (finsum_congr fun F ↦ (hc F).2.2.1).trans (hm 14)
  · rw [hY.natCard_flag_pair_eq_finsum 3 4]
    exact (finsum_congr fun F ↦ (hc F).2.2.2).trans (hm 6)

/-- **Step 4, parity at a triangle**: if every facet of the five-polytope `X` has type `A` and `C`
is a triangle, the facets `F ⊇ C` are twice as many as the ridges `R ⊇ C` with four vertices. Count
the pairs `(R, F)` with `C ⊆ R ⊆ F`: a facet `F ⊇ C` contains exactly one such `R`
(product-type faces (b)), and a ridge lies in exactly two facets (the diamond property). -/
private theorem natCard_facets_ge_triangle_eq (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : finrank ℝ E = 5)
    (hF : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (C : Face X) (hC : C.rank = 3) (hC3 : (extremePoints ℝ (C : Set E)).ncard = 3) :
    Nat.card {F : Face X // C ≤ F ∧ F.rank = 5} =
      2 * Nat.card {R : Face X // C ≤ R ∧ R.rank = 4 ∧
        (extremePoints ℝ (R : Set E)).ncard = 4} := by
  have := hX.finite_face
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  have h := natCard_mul_eq_mul (p := 2) (q := 1)
    (fun (R : {R : Face X // C ≤ R ∧ R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 4})
      (F : {F : Face X // C ≤ F ∧ F.rank = 5}) ↦ R.val ≤ F.val) (fun R ↦ ?_) (fun F ↦ ?_)
  · omega
  · -- the facets containing a ridge `R ⊇ C`
    refine (Nat.card_congr ?_).trans (hX.natCard_facets_ge_ridge (k := 3) hd R.val R.property.2.1)
    exact
      { toFun := fun F ↦ ⟨F.val.val, F.property, F.val.property.2⟩
        invFun := fun F ↦ ⟨⟨F.val, R.property.1.trans F.property.1, F.property.2⟩, F.property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  · -- the ridges with four vertices between `C` and a facet `F`, read in `F`
    have hA := CombEquiv.typeA_faces (F.val.isFaceOf.polytopeSet hX) (hF F.val F.property.2)
    refine (Nat.card_congr ?_).trans
      (hA.2.2.2.1 ⟨C, C.isFaceOf.of_subset F.val.isFaceOf F.property.1⟩ hC hC3)
    exact
      { toFun := fun R ↦ ⟨⟨R.val.val, R.val.val.isFaceOf.of_subset F.val.isFaceOf R.property⟩,
          R.val.property⟩
        invFun := fun R ↦ ⟨⟨F.val.ofFace R.val, R.property⟩, R.val.isFaceOf.isExtreme.subset⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- **Step 5**: if every facet of `X` has type `A`, summing `φ(C)` over the triangles `C` counts the
pairs (triangle, facet containing it), and each facet contains `8` triangles
(product-type faces (b)): `∑_C φ(C) = 8 f_4`. -/
private theorem finsum_natCard_facets_ge_triangle (hX : PolytopeSet X)
    (hF : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3},
        Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5} = 8 * f[X, 5] := by
  have := hX.finite_face
  have h := finsum_natCard_comm
    (fun (C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3})
      (F : {F : Face X // F.rank = 5}) ↦ C.val ≤ F.val)
  have h1 : ∀ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3},
      Nat.card {F : {F : Face X // F.rank = 5} // C.val ≤ F.val} =
        Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5} := fun C ↦
    Nat.card_congr
      { toFun := fun F ↦ ⟨F.val.val, F.property, F.val.property⟩
        invFun := fun F ↦ ⟨⟨F.val, F.property.2⟩, F.property.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 : ∀ F : {F : Face X // F.rank = 5},
      Nat.card {C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} //
        C.val ≤ F.val} = 8 := fun F ↦ by
    have hA := CombEquiv.typeA_faces (F.val.isFaceOf.polytopeSet hX) (hF F.val F.property)
    refine (Nat.card_congr ?_).trans hA.2.2.1.1
    exact
      { toFun := fun C ↦ ⟨⟨C.val.val, C.val.val.isFaceOf.of_subset F.val.isFaceOf C.property⟩,
          C.val.property⟩
        invFun := fun C ↦ ⟨⟨F.val.ofFace C.val, C.property⟩, C.val.isFaceOf.isExtreme.subset⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [finsum_congr h1, finsum_congr h2, finsum_const_eq, smul_eq_mul, mul_comm] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- **Step 3**: if every facet of the five-polytope `X` has type `A`, every `2`-face is a triangle
or a quadrilateral, since it is a face of rank `3` of a facet containing it. Hence the number `t`
of triangles satisfies `t + f_{02} = 4 f_2`. -/
private theorem natCard_triangles_add_flag (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : finrank ℝ E = 5)
    (hF : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} +
      fl[X, 1, 3] = 4 * f[X, 3] := by
  have := hX.finite_face
  have hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ (0 : E) + t • x ∈ X := by simpa using h0
  -- a `2`-face `C` has `3` or `4` vertices, as a face of rank `3` of a facet `F ⊇ C`
  have h34 : ∀ C : {C : Face X // C.rank = 3}, (extremePoints ℝ (C.val : Set E)).ncard = 3 ∨
      (extremePoints ℝ (C.val : Set E)).ncard = 4 := by
    intro C
    have h3 := hX.three_le_natCard_facets_ge_twoFace h5 hc C.val C.property
    obtain ⟨⟨F, hCF, hF5⟩⟩ : Nonempty {F : Face X // C.val ≤ F ∧ F.rank = 5} :=
      Nat.card_pos_iff.1 (by omega) |>.1
    exact (CombEquiv.typeA_faces (F.isFaceOf.polytopeSet hX) (hF F hF5)).2.1
      ⟨C.val, C.val.isFaceOf.of_subset F.isFaceOf hCF⟩ C.property
  have h := natCard_eq_three_add_finsum _ h34
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun C : Face X ↦ C.rank = 3)
    fun C ↦ (extremePoints ℝ (C : Set E)).ncard = 3)] at h
  rw [hX.natCard_flag_pair_eq_finsum 0 2]
  convert h using 2
  exact finsum_congr fun C ↦ (C.val.isFaceOf.polytopeSet hX).natCard_rank_eq_one

/-- **Mixed simplex-prism (a)**: no
five-polytope `X` with core point `0` has every facet of `X` and every facet of `X°` of type
`A = Δ₃ × Δ₁`. Facets are faces of rank `5`, and a type is a combinatorial equivalence with the
model `simplexModel 3 ×ˢ simplexModel 1`. No condition on the face numbers is assumed. -/
theorem PolytopeSet.not_forall_combEquiv_prism (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : finrank ℝ E = 5)
    (hF : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hG : ∀ G : Face (polar X), G.rank = 5 →
      CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1)) : False := by
  have := hX.finite_face
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by rw [vectorSpan_eq_top_of_core h0, finrank_top, h5]
  -- Steps 1-2: the flag counts by facets of `X` and of `X°`, matched through polarity
  obtain ⟨hX15, -, hX45⟩ := flags_of_typeA hX hF
  obtain ⟨hQ15, hQ35, hQ45⟩ := flags_of_typeA (hX.polytopeSet_polar h0) hG
  have p15 : fl[polar X, 1, 5] = fl[X, 1, 5] := natCard_flag_pair_polar hX h0 (by omega) (by omega)
  have p35 : fl[polar X, 3, 5] = fl[X, 1, 3] := natCard_flag_pair_polar hX h0 (by omega) (by omega)
  have p45 : fl[polar X, 4, 5] = fl[X, 1, 2] := natCard_flag_pair_polar hX h0 (by omega) (by omega)
  have hn : f[polar X, 5] = f[X, 1] := natCard_rank_polar hX h0 (by omega)
  have e12 : fl[X, 1, 2] = 2 * f[X, 2] := hX.natCard_flag_vertex_edge
  have e45 : fl[X, 4, 5] = 2 * f[X, 4] := hX.natCard_flag_ridge_facet (k := 3) hd
  have eu : (f[X, 1] : ℤ) - f[X, 2] + f[X, 3] - f[X, 4] + f[X, 5] = 2 := hX.euler_five hd
  -- Step 3: the triangles
  have ht := natCard_triangles_add_flag hX h0 h5 hF
  -- Steps 4-5: each triangle lies in at least four facets, and `∑_C φ(C) = 8 m`
  have hφ := finsum_natCard_facets_ge_triangle hX hF
  have h4 : 4 * Nat.card {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3} ≤
      ∑ᶠ C : {C : Face X // C.rank = 3 ∧ (extremePoints ℝ (C : Set E)).ncard = 3},
        Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5} := by
    rw [mul_comm, ← smul_eq_mul, ← finsum_const_eq]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun C ↦ ?_
    have h3 := hX.three_le_natCard_facets_ge_twoFace h5 (c :=
        0) (by simpa using h0) C.val C.property.1
    have h2 := natCard_facets_ge_triangle_eq hX h0 h5 hF C.val C.property.1 C.property.2
    change 4 ≤ Nat.card {F : Face X // C.val ≤ F ∧ F.rank = 5}
    omega
  omega

/-! ### (b): every facet on both shores of type `S` or `A` -/

omit [FiniteDimensional ℝ E] in
/-- A facet of type `S` or `A` has `g = 0`, and either `5` vertices, or `8` vertices and type `A`
(product-type faces (d), through the dimension `4` of a facet). -/
private theorem facet_simplex_or_prism {Y : Set E'} (hY : PolytopeSet Y) (K : Face Y)
    (hK : K.rank = 5)
    (h : CombEquiv (K : Set E') (simplexModel 4) ∨
      CombEquiv (K : Set E') (simplexModel 3 ×ˢ simplexModel 1)) :
    toricG2 (K : Set E') = 0 ∧ ((extremePoints ℝ (K : Set E')).ncard = 5 ∨
      ((extremePoints ℝ (K : Set E')).ncard = 8 ∧
        CombEquiv (K : Set E') (simplexModel 3 ×ˢ simplexModel 1))) := by
  have hK' := K.isFaceOf.polytopeSet hY
  have h4 := finrank_vectorSpan_facet K hK
  rcases h with hS | hA
  · obtain ⟨h5, -, -, -, -, hg⟩ := CombEquiv.signature_simplex hK' h4 hS
    exact ⟨hg, Or.inl h5⟩
  · obtain ⟨h8, -, -, -, -, hg⟩ := CombEquiv.signature_typeA hK' h4 hA
    exact ⟨hg, Or.inr ⟨h8, hA⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Counting the vertex–facet flags by facets: `∑_F (8 - f₀ F) = 8 f_4 - f_{04}`, in `ℤ`. -/
private theorem finsum_eight_sub_eq {Y : Set E'} (hY : PolytopeSet Y) :
    ∑ᶠ K : {K : Face Y // K.rank = 5}, (8 - ((extremePoints ℝ (K.val : Set E')).ncard : ℤ)) =
      8 * (f[Y, 5] : ℤ) - fl[Y, 1, 5] := by
  have := hY.finite_face
  have := Fintype.ofFinite {K : Face Y // K.rank = 5}
  have h : fl[Y, 1, 5] =
      ∑ᶠ K : {K : Face Y // K.rank = 5}, (extremePoints ℝ (K.val : Set E')).ncard :=
    (hY.natCard_flag_pair_eq_finsum 0 4).trans
      (finsum_congr fun K ↦ (K.val.isFaceOf.polytopeSet hY).natCard_rank_eq_one)
  rw [h, Nat.cast_finsum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  ring

omit [FiniteDimensional ℝ E] in
/-- If every facet of `Y` has `5` or `8` vertices, then `8 f_4 - f_{04} = ∑_F (8 - f₀ F)` is a
nonnegative multiple of `3` (three times the number of facets with five vertices), and it vanishes
only if every facet has `8` vertices. -/
private theorem eight_mul_sub_flag {Y : Set E'} (hY : PolytopeSet Y)
    (hv : ∀ K : {K : Face Y // K.rank = 5}, (extremePoints ℝ (K.val : Set E')).ncard = 5 ∨
      (extremePoints ℝ (K.val : Set E')).ncard = 8) :
    (∃ σ : ℕ, 8 * (f[Y, 5] : ℤ) - fl[Y, 1, 5] = 3 * σ) ∧
      (8 * (f[Y, 5] : ℤ) - fl[Y, 1, 5] = 0 →
        ∀ K : {K : Face Y // K.rank = 5}, (extremePoints ℝ (K.val : Set E')).ncard = 8) := by
  have := hY.finite_face
  rw [← finsum_eight_sub_eq hY]
  obtain ⟨h1, h2⟩ := finsum_zero_or_three
    (fun K : {K : Face Y // K.rank = 5} ↦ 8 - ((extremePoints ℝ (K.val : Set E')).ncard : ℤ))
    fun K ↦ by rcases hv K with h | h <;> rw [h] <;> norm_num
  exact ⟨h1, fun h K ↦ by have := h2 h K; omega⟩

/-- **Mixed simplex-prism (b)**: no
full-dimensional five-polytope `X` centred at `0` and centrally symmetric has every facet of `X`
and every facet of `X°` of type `S = Δ₄` or `A = Δ₃ × Δ₁`. Facets are faces of rank `5`, and a
type is a combinatorial equivalence with the model `simplexModel 4` or
`simplexModel 3 ×ˢ simplexModel 1`. No condition on the face numbers is assumed. -/
theorem CentralAt.not_forall_combEquiv_simplex_or_prism (hX : PolytopeSet X) (hfull : FullDim X)
    (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5)
    (hF : ∀ F : Face X, F.rank = 5 → CombEquiv (F : Set E) (simplexModel 4) ∨
      CombEquiv (F : Set E) (simplexModel 3 ×ˢ simplexModel 1))
    (hG : ∀ G : Face (polar X), G.rank = 5 →
      CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 4) ∨
        CombEquiv (G : Set (Module.Dual ℝ E)) (simplexModel 3 ×ˢ simplexModel 1)) : False := by
  have h0 := hc.core_zero hX hfull
  have hQ := hX.polytopeSet_polar h0
  have hFs := fun F : {F : Face X // F.rank = 5} ↦ facet_simplex_or_prism hX F.val F.property
      (hF F.val F.property)
  have hGs := fun G : {G : Face (polar X) // G.rank = 5} ↦
    facet_simplex_or_prism hQ G.val G.property (hG G.val G.property)
  -- Step 1: no local stress, so `τ(X) = τ(X°)` and `T = 10 + 4 τ(X)`
  have hgX := hc.two_mul_finsum_toricG2_facets hX hfull h5
  have hgQ := hc.two_mul_finsum_toricG2_facets_polar hX hfull h5
  rw [finsum_eq_zero_of_forall_eq_zero fun F ↦ (hFs F).1] at hgX
  rw [finsum_eq_zero_of_forall_eq_zero fun G ↦ (hGs G).1] at hgQ
  -- Step 2: `f_{04} = 8m - 3σ = 8n - 3σ°` and `2 f_{04} = 8N - 26 + T`
  have hI := hc.two_mul_natCard_flag_vertex_facet_eq hX hfull h5
  have p15 : fl[polar X, 1, 5] = fl[X, 1, 5] := natCard_flag_pair_polar hX h0 (by omega) (by omega)
  have hn : f[polar X, 5] = f[X, 1] := natCard_rank_polar hX h0 (by omega)
  obtain ⟨⟨σ, hσ⟩, hσ0⟩ := eight_mul_sub_flag hX fun F ↦ (hFs F).2.imp id And.left
  obtain ⟨⟨σ', hσ'⟩, hσ'0⟩ := eight_mul_sub_flag hQ fun G ↦ (hGs G).2.imp id And.left
  rw [p15, hn] at hσ' hσ'0
  -- Step 3: `3 (σ + σ°) = 16 - 4 τ` with `τ ∈ 2ℕ` forces `σ = σ° = 0`
  obtain ⟨a, ha⟩ := hc.exists_toricTau_eq_two_mul hX hfull h5
  have hX8 := hσ0 (by omega)
  have hQ8 := hσ'0 (by omega)
  -- every facet has `8` vertices, hence type `A`, contradicting (a)
  refine hX.not_forall_combEquiv_prism h0 h5 (fun F hF5 ↦ ?_) fun G hG5 ↦ ?_
  · rcases (hFs ⟨F, hF5⟩).2 with h | ⟨-, hA⟩
    · have := hX8 ⟨F, hF5⟩
      omega
    · exact hA
  · rcases (hGs ⟨G, hG5⟩).2 with h | ⟨-, hA⟩
    · have := hQ8 ⟨G, hG5⟩
      omega
    · exact hA

end KalaiD5
