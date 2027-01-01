/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.VertexStarCyclic
public import LeanPool.KalaiD5.Rigidity.VertexFaceList

/-!
# The cyclic bar list at a vertex of a three-polytope

Setting: `X` is a polytope with three-dimensional vector span in a real vector space `E` (no
finite-dimension assumption), `a` an apex choice, `x` a vertex of `X`, and `g w < δ < g x` for
every other vertex `w`. Write `Π = {z | g z = δ}` and
`q_y = lineMap x y ((g x - δ) / (g x - g y))` for the point where `[x, y]` crosses `Π`.

* `PolytopeSet.exists_cyclic_barList`: the other endpoints of the bars of `B_X` at `x` are listed
  cyclically and without repetition as `b 0, …, b (m + 2)`, so that the fan triangles containing
  `x` are exactly the `{x, b i, b (i + 1)}`, each once; and the crossing points `q_{b j}` are
  boundary points of the vertex figure in boundary order, in the form used by
  `alt_nonneg_of_boundary_order`: `q_{b j}` lies on side `σ j` of the positively listed vertex
  figure with parameter `t j ∈ [0, 1)`, and the pairs `(σ j, t j)` increase lexicographically.

Proof. Take the cyclic star `w, C, A` of `PolytopeSet.exists_cyclic_vertexStar`, with `q i` the
crossing point of `[x, w i]`, and the face list `ℓ i` of `C i` from `w i` to `w (i + 1)`
(`PolytopeSet.exists_faceBarList`). The crossing point of `[x, ℓ i j]` lies on the side
`[q i, q (i + 1)] = C i ∩ Π` with a parameter `θ i j` that is strictly increasing in `j`
(`exists_sideParam`, from the orientation clause of the face list). The list `b` enumerates the
pairs `(i, j)` with `j ≤ n i`, that is, the entries of the face lists other than their last, in
lexicographic order (`exists_lexEnumeration`, via `Finset.orderEmbOfFin`); its cyclic successor is
`(i, j + 1)`, or `(i + 1, 0)` after the last entry `j = n i`, so that the shared end entries
`w (i + 1)` are taken once. Every bar at `x` lies in some `C i`: an edge `[x, w i]` lies in `C i`,
and the 2-face of a fan diagonal at `x` contains `x`. Inner entries of distinct face lists differ,
since two 2-faces sharing two vertices that do not span an edge agree (`Face.eq_of_not_isEdge`,
the diagonal-smallest-face lemma).
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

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

/-- **Lexicographic enumeration.** For `n : Fin (k + 3) → ℕ`, the pairs `(i, j)` with `j ≤ n i`
are listed in lexicographic order as `(σ p, ι p)`, `p : Fin (m + 3)`, and the cyclic successor of
`(i, j)` is `(i, j + 1)` if `j < n i` and `(i + 1, 0)` if `j = n i`. -/
private lemma exists_lexEnumeration {k : ℕ} (n : Fin (k + 3) → ℕ) :
    ∃ (m : ℕ) (σ : Fin (m + 3) → Fin (k + 3)) (ι : Fin (m + 3) → ℕ),
      (∀ p, ι p ≤ n (σ p)) ∧ (∀ i j, j ≤ n i → ∃ p, σ p = i ∧ ι p = j) ∧
      StrictMono (fun p => toLex (σ p, ι p)) ∧
      (∀ p, ι p < n (σ p) → σ (p + 1) = σ p ∧ ι (p + 1) = ι p + 1) ∧
      (∀ p, ι p = n (σ p) → σ (p + 1) = σ p + 1 ∧ ι (p + 1) = 0) := by
  classical
  let T : Finset (Fin (k + 3) ×ₗ ℕ) :=
    Finset.univ.biUnion fun i => (Finset.range (n i + 1)).image fun j => toLex (i, j)
  have hT : ∀ i j, toLex (i, j) ∈ T ↔ j ≤ n i := by
    intro i j
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨i', j', hj', h⟩
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · exact fun h ↦ ⟨i, j, by omega, rfl⟩
  have hcard : k + 3 ≤ T.card := by
    have hsub : (Finset.univ.image fun i : Fin (k + 3) ↦ toLex (i, 0)) ⊆ T := fun y hy ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact (hT i 0).2 (Nat.zero_le _)
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ fun i i' h ↦ by simpa using h, Finset.card_univ,
      Fintype.card_fin] at this
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 3 := ⟨T.card - 3, by omega⟩
  let f := T.orderEmbOfFin hm
  have hfT : ∀ p, (ofLex (f p)).2 ≤ n (ofLex (f p)).1 := fun p ↦
    (hT _ _).1 (T.orderEmbOfFin_mem hm p)
  have hTf : ∀ i j, j ≤ n i → ∃ p, f p = toLex (i, j) := fun i j h ↦ by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact (hT i j).2 h
  -- The enumeration ends with `(last, n last)` and starts with `(0, 0)`.
  have hlast : f (Fin.last (m + 2)) = toLex (Fin.last (k + 2), n (Fin.last (k + 2))) := by
    obtain ⟨r, hr⟩ := hTf _ _ le_rfl
    refine le_antisymm ?_ (hr ▸ f.monotone (Fin.le_last r))
    rw [Prod.Lex.le_iff]
    have := hfT (Fin.last (m + 2))
    rcases (Fin.le_last (ofLex (f (Fin.last (m + 2)))).1).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [h] at this; exact this⟩
  have hzero : f 0 = toLex (0, 0) := by
    obtain ⟨r, hr⟩ := hTf 0 0 (Nat.zero_le _)
    refine le_antisymm (hr ▸ f.monotone (Fin.zero_le r)) ?_
    rw [Prod.Lex.le_iff]
    rcases (Fin.zero_le (ofLex (f 0)).1).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Nat.zero_le _⟩
  have hlast' : ∀ p, (ofLex (f p)).1 = Fin.last (k + 2) → (ofLex (f p)).2 = n (ofLex (f p)).1 →
      p = Fin.last (m + 2) := by
    intro p h h'
    have e : ofLex (f p) = (Fin.last (k + 2), n (Fin.last (k + 2))) := Prod.ext h (by rw [h', h])
    refine f.injective ?_
    rw [hlast, ← e, toLex_ofLex]
  -- Away from the last position, `f (p + 1)` is the least element of `T` above `f p`.
  have hsucc : ∀ p, p ≠ Fin.last (m + 2) → ∀ z, z ∈ T → f p < z →
      (∀ y ∈ T, f p < y → z ≤ y) → f (p + 1) = z := by
    intro p hp z hzT hpz hmin
    have hp1 : (p + 1).val = p.val + 1 :=
      Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last p) hp)
    obtain ⟨r, rfl⟩ : z ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hzT
    have hpr : p < r := f.lt_iff_lt.1 hpz
    refine le_antisymm (f.monotone ?_) (hmin _ (T.orderEmbOfFin_mem hm _) (f.strictMono ?_))
    · rw [Fin.le_iff_val_le_val, hp1]; exact hpr
    · rw [Fin.lt_def, hp1]; omega
  refine ⟨m, fun p ↦ (ofLex (f p)).1, fun p ↦ (ofLex (f p)).2, hfT, ?_, f.strictMono, ?_, ?_⟩
  · intro i j h
    obtain ⟨p, hp⟩ := hTf i j h
    exact ⟨p, by dsimp only; rw [hp]; rfl, by dsimp only; rw [hp]; rfl⟩
  · intro p hp
    dsimp only at hp ⊢
    have hpl : p ≠ Fin.last (m + 2) := by
      rintro rfl
      rw [hlast] at hp
      exact lt_irrefl _ hp
    have := hsucc p hpl (toLex ((ofLex (f p)).1, (ofLex (f p)).2 + 1)) ((hT _ _).2 hp)
      (by rw [Prod.Lex.lt_iff]; exact Or.inr ⟨rfl, by simp⟩) fun y _ hy ↦ by
        rw [Prod.Lex.lt_iff] at hy; rw [Prod.Lex.le_iff]; exact hy
    rw [this]
    exact ⟨rfl, rfl⟩
  · intro p hp
    dsimp only at hp ⊢
    by_cases hpl : p = Fin.last (m + 2)
    · subst hpl
      rw [Fin.last_add_one, hzero, hlast]
      exact ⟨(Fin.last_add_one _).symm, rfl⟩
    have hil : (ofLex (f p)).1 ≠ Fin.last (k + 2) := fun h ↦ hpl (hlast' p h hp)
    have hi1 : ((ofLex (f p)).1 + 1).val = (ofLex (f p)).1.val + 1 :=
      Fin.val_add_one_of_lt (lt_of_le_of_ne (Fin.le_last _) hil)
    have := hsucc p hpl (toLex ((ofLex (f p)).1 + 1, 0)) ((hT _ _).2 (Nat.zero_le _))
      (by
        rw [Prod.Lex.lt_iff]
        exact Or.inl (show (ofLex (f p)).1 < (ofLex (f p)).1 + 1 by rw [Fin.lt_def, hi1]; omega))
      fun y hyT hy ↦ by
        rw [Prod.Lex.lt_iff] at hy
        have := (hT (ofLex y).1 (ofLex y).2).1 hyT
        rw [Prod.Lex.le_iff]
        rcases hy with h | ⟨h, h'⟩
        · rcases (show (ofLex (f p)).1 + 1 ≤ (ofLex y).1 by
            rw [Fin.le_iff_val_le_val, hi1]; exact h).lt_or_eq with h₁ | h₁
          · exact Or.inl h₁
          · exact Or.inr ⟨h₁, Nat.zero_le _⟩
        · rw [← h, ← hp] at this
          omega
    rw [this]
    exact ⟨rfl, rfl⟩

open Classical in
/-- In an injective cyclic list `b` avoiding `x`, distinct positions give distinct triangles
`{x, b p, b (p + 1)}`. -/
private lemma eq_of_cyclic_triangle_eq {α : Type*} {m : ℕ} {b : Fin (m + 3) → α}
    (hinj : Function.Injective b) {x : α} (hx : ∀ p, b p ≠ x) {p p' : Fin (m + 3)}
    (h : ({x, b p, b (p + 1)} : Finset α) = {x, b p', b (p' + 1)}) : p = p' := by
  have hmem : ∀ r, b r ∈ ({x, b p', b (p' + 1)} : Finset α) → r = p' ∨ r = p' + 1 :=
    fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr
      exacts [absurd hr (hx r), Or.inl (hinj hr), Or.inr (hinj hr)]
  rcases hmem p (by rw [← h]; simp) with hp | hp
  · exact hp
  rcases hmem (p + 1) (by rw [← h]; simp) with hp1 | hp1
  · exact absurd (by rw [← hp, hp1]) (fin_add_one_add_one_ne p')
  · exact add_right_cancel hp1

/-! ### Linear algebra -/

/-- Two linearly independent vectors `u, v` carry an alternating form `A` with `A u v > 0`: extend
the coordinate functionals `φ₁, φ₂` of the basis `(u, v)` of their span to `E` and take
`φ₁ ⊗ φ₂ - φ₂ ⊗ φ₁`. -/
private lemma exists_alt_pos {u v : E} (h : LinearIndependent ℝ ![u, v]) :
    ∃ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ z, A z z = 0) ∧ 0 < A u v := by
  let b := Module.Basis.span h
  obtain ⟨φ₁, hφ₁⟩ := LinearMap.exists_extend (b.coord 0)
  obtain ⟨φ₂, hφ₂⟩ := LinearMap.exists_extend (b.coord 1)
  have hφ : ∀ (φ : E →ₗ[ℝ] ℝ) (i : Fin 2), φ ∘ₗ (Submodule.span ℝ (Set.range ![u, v])).subtype =
      b.coord i → ∀ j, φ (![u, v] j) = if j = i then 1 else 0 := fun φ i hi j ↦ by
    have := LinearMap.congr_fun hi (b j)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.span_apply] at this
    exact this.trans (by simp only [eq_comm])
  have h₁ := hφ φ₁ 0 hφ₁ 0
  have h₂ := hφ φ₂ 1 hφ₂ 0
  have h₃ := hφ φ₂ 1 hφ₂ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁ h₂ h₃
  refine ⟨φ₁.smulRight φ₂ - φ₂.smulRight φ₁, fun z ↦ by simp [mul_comm], ?_⟩
  simp [h₁, h₂, h₃]

/-- Three pairwise distinct vertices `x, y, z` of `X` give linearly independent vectors `y - x`,
`z - x`: the three are not collinear (`not_collinear_of_mem_extremePoints`). -/
private lemma linearIndependent_sub_of_mem_extremePoints {X : Set E} {x y z : E}
    (hx : x ∈ Set.extremePoints ℝ X) (hy : y ∈ Set.extremePoints ℝ X)
    (hz : z ∈ Set.extremePoints ℝ X) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent ℝ ![y - x, z - x] := by
  have hcol := not_collinear_of_mem_extremePoints hx hy hz hxy hxz hyz
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_contra hne
  refine hcol ((collinear_iff_of_mem (p₀ := x) (by simp)).2 ?_)
  by_cases hs : s = 0
  · subst hs
    have ht : t ≠ 0 := fun ht ↦ hne ⟨rfl, ht⟩
    rw [zero_smul, zero_add, smul_eq_zero] at hst
    exact absurd (sub_eq_zero.1 (hst.resolve_left ht)).symm hxz
  · refine ⟨z - x, fun p hp ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp <;> rw [hp]
    · exact ⟨0, by simp⟩
    · refine ⟨-t / s, ?_⟩
      have : y - x = (-t / s) • (z - x) := by
        rw [div_eq_inv_mul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hst,
          smul_smul, inv_mul_cancel₀ hs, one_smul]
      change y = (-t / s) • (z - x) + x
      rw [← this, sub_add_cancel]
    · exact ⟨1, by simp⟩

private lemma lineMap_sub_left (x y : E) (τ : ℝ) :
    AffineMap.lineMap x y τ - x = τ • (y - x) := by
  rw [AffineMap.lineMap_apply_module]
  module

/-- The orientation from `x` of two points of the segment `[q, q']`:
`A (lineMap q q' θ - x) (lineMap q q' θ' - x) = (θ' - θ) * A (q - x) (q' - x)`. -/
private lemma alt_lineMap_sub_lineMap {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hA : ∀ u, A u u = 0)
    (x q q' : E) (θ θ' : ℝ) :
    A (AffineMap.lineMap q q' θ - x) (AffineMap.lineMap q q' θ' - x) =
      (θ' - θ) * A (q - x) (q' - x) := by
  have e : ∀ τ : ℝ, AffineMap.lineMap q q' τ - x = (1 - τ) • (q - x) + τ • (q' - x) := fun τ ↦ by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [e, e]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA]
  rw [← LinearMap.IsAlt.neg hA (q - x) (q' - x)]
  ring

/-! ### Crossing points and side parameters -/

namespace PolytopeSet

variable {X : Set E} {x : E} {g : Module.Dual ℝ E} {δ : ℝ}

/-- Distinct vertices `y, z ≠ x` of `X` have distinct crossing points `q_y ≠ q_z`: otherwise
`τ_y (y - x) = τ_z (z - x)` with `τ_y > 0`, against `linearIndependent_sub_of_mem_extremePoints`. -/
private lemma eq_of_lineMap_cut_eq (hx : x ∈ Set.extremePoints ℝ X) (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) {y z : E}
    (hy : y ∈ Set.extremePoints ℝ X) (hz : z ∈ Set.extremePoints ℝ X) (hyx : y ≠ x)
    (hzx : z ≠ x)
    (h : AffineMap.lineMap x y ((g x - δ) / (g x - g y)) =
      AffineMap.lineMap x z ((g x - δ) / (g x - g z))) : y = z := by
  by_contra hyz
  have hli := linearIndependent_sub_of_mem_extremePoints hx hy hz (Ne.symm hyx) (Ne.symm hzx) hyz
  have h' : ((g x - δ) / (g x - g y)) • (y - x) + (-((g x - δ) / (g x - g z))) • (z - x) = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, ← lineMap_sub_left, ← lineMap_sub_left, h, sub_self]
  exact (cut_param_mem hδ (hW y hy hyx)).1.ne' (LinearIndependent.pair_iff.1 hli _ _ h').1

/-- **Side parameters of a face list** (step (5) of the proof of the vertex-link lemma). Let `K ∋ x`
be a face of `X` with section `K ∩ Π = [q_w, q_{w'}]` for vertices `w ≠ w'` other than `x`, and
let `ℓ 0 = w, …, ℓ (n + 1) = w'` be vertices of `X` in `K` other than `x`, positively oriented from
`x` for every alternating form positive on `(w - x, w' - x)`. Then `q_{ℓ j} = lineMap q_w q_{w'}
(θ j)` with `θ 0 = 0`, `θ (n + 1) = 1` and `θ` strictly increasing. For an alternating form `A`
with `A (w - x) (w' - x) > 0` (`exists_alt_pos`) and `j < j'`, the number
`A (q_{ℓ j} - x) (q_{ℓ j'} - x)` is a positive multiple of `A (ℓ j - x) (ℓ j' - x) > 0`, and it is
`(θ j' - θ j) * A (q_w - x) (q_{w'} - x)`, where the last factor is a positive multiple of
`A (w - x) (w' - x)`. -/
private lemma exists_sideParam (hx : x ∈ Set.extremePoints ℝ X) (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) {K : Set E} (hK : IsFaceOf K X)
    (hxK : x ∈ K) {w w' : E} (hw : w ∈ Set.extremePoints ℝ X) (hw' : w' ∈ Set.extremePoints ℝ X)
    (hwx : w ≠ x) (hw'x : w' ≠ x) (hne : w ≠ w')
    (hKsec : K ∩ {z | g z = δ} = segment ℝ (AffineMap.lineMap x w ((g x - δ) / (g x - g w)))
      (AffineMap.lineMap x w' ((g x - δ) / (g x - g w')))) {n : ℕ} {ℓ : Fin (n + 2) → E}
    (hℓ0 : ℓ 0 = w) (hℓl : ℓ (Fin.last (n + 1)) = w')
    (hℓ : ∀ j, ℓ j ∈ K ∧ ℓ j ∈ Set.extremePoints ℝ X ∧ ℓ j ≠ x)
    (hpos : ∀ A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ u, A u u = 0) → 0 < A (w - x) (w' - x) →
      ∀ i j : Fin (n + 2), i < j → 0 < A (ℓ i - x) (ℓ j - x)) :
    ∃ θ : Fin (n + 2) → ℝ, θ 0 = 0 ∧ θ (Fin.last (n + 1)) = 1 ∧ StrictMono θ ∧
      ∀ j, AffineMap.lineMap x (ℓ j) ((g x - δ) / (g x - g (ℓ j))) =
        AffineMap.lineMap (AffineMap.lineMap x w ((g x - δ) / (g x - g w)))
          (AffineMap.lineMap x w' ((g x - δ) / (g x - g w'))) (θ j) := by
  have hmem : ∀ j, AffineMap.lineMap x (ℓ j) ((g x - δ) / (g x - g (ℓ j))) ∈
      AffineMap.lineMap (AffineMap.lineMap x w ((g x - δ) / (g x - g w)))
        (AffineMap.lineMap x w' ((g x - δ) / (g x - g w'))) '' Set.Icc (0 : ℝ) 1 := fun j ↦ by
    obtain ⟨hK', hv, hne'⟩ := hℓ j
    obtain ⟨h0, h1⟩ := cut_param_mem hδ (hW _ hv hne')
    rw [← segment_eq_image_lineMap, ← hKsec]
    exact ⟨(hK.lineMap_mem_iff hxK (extremePoints_subset hv) h0 h1).2 hK',
      apply_lineMap_cut g δ ((hW _ hv hne').trans hδ).ne⟩
  choose θ _ hθ using hmem
  have hinj := AffineMap.lineMap_injective ℝ fun h ↦ hne (eq_of_lineMap_cut_eq hx hδ hW hw hw'
    hwx hw'x h)
  refine ⟨θ, hinj ?_, hinj ?_, fun j j' hjj' ↦ ?_, fun j ↦ (hθ j).symm⟩
  · rw [hθ 0, hℓ0, AffineMap.lineMap_apply_zero]
  · rw [hθ (Fin.last (n + 1)), hℓl, AffineMap.lineMap_apply_one]
  obtain ⟨A, hA, hApos⟩ :=
    exists_alt_pos (linearIndependent_sub_of_mem_extremePoints hx hw hw' (Ne.symm hwx)
      (Ne.symm hw'x) hne)
  have hτ : ∀ y, y ∈ Set.extremePoints ℝ X → y ≠ x → 0 < (g x - δ) / (g x - g y) :=
    fun y hy hyx ↦ (cut_param_mem hδ (hW y hy hyx)).1
  have h₁ := hpos A hA hApos j j' hjj'
  have e₁ := alt_lineMap_sub_lineMap hA x (AffineMap.lineMap x w ((g x - δ) / (g x - g w)))
    (AffineMap.lineMap x w' ((g x - δ) / (g x - g w'))) (θ j) (θ j')
  rw [hθ, hθ, lineMap_sub_left, lineMap_sub_left, lineMap_sub_left, lineMap_sub_left] at e₁
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e₁
  have h₂ := mul_pos (mul_pos (hτ _ (hℓ j).2.1 (hℓ j).2.2) (hτ _ (hℓ j').2.1 (hℓ j').2.2)) h₁
  have h₃ := mul_pos (mul_pos (hτ _ hw hwx) (hτ _ hw' hw'x)) hApos
  rw [← sub_pos]
  nlinarith

end PolytopeSet

/-! ### The cyclic bar list -/

open Classical in
/-- **The cyclic bar list at a vertex** (the vertex-bar-cycle lemma, steps (4)–(5) of the proof of
the vertex-link lemma). Let `X` be a polytope with three-dimensional vector span, `a` an apex
choice, `x` a vertex of `X`, and `g w < δ < g x` for every other vertex `w` of `X`; write
`q_y = lineMap x y ((g x - δ) / (g x - g y))`. There are `m` and a list `b 0, …, b (m + 2)`
without repetition such that, with indices modulo `m + 3`:
* the `b j` are exactly the other endpoints of the bars of `B_X` at `x`;
* each `{x, b j, b (j + 1)}` is a fan triangle, and every fan triangle containing `x` is one of
  them for exactly one `j`;
* the crossing points are in boundary order on the vertex figure: there are a positive listing
  `q 0, …, q (k + 2)` (for an alternating form `A`) of the vertex figure, whose sides
  `[q i, q (i + 1)]` are the sections `C i ∩ {g = δ}` of 2-faces `C i ∋ x`, and `σ j`, `t j` with
  `q_{b j} = lineMap (q (σ j)) (q (σ j + 1)) (t j)`, `t j ∈ [0, 1)` and `(σ j, t j)`
  lexicographically increasing.

The list concatenates the face lists of the 2-faces `C i` (`PolytopeSet.exists_faceBarList`)
around the cyclic star of `x` (`PolytopeSet.exists_cyclic_vertexStar`), taking each shared end
entry once; the clauses on `q`, `σ`, `t` are the hypotheses of `alt_nonneg_of_boundary_order`. -/
theorem PolytopeSet.exists_cyclic_barList {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) {x : E}
    (hx : x ∈ Set.extremePoints ℝ X) {g : Module.Dual ℝ E} {δ : ℝ} (hδ : δ < g x)
    (hW : ∀ w ∈ Set.extremePoints ℝ X, w ≠ x → g w < δ) :
    ∃ (m : ℕ) (b : Fin (m + 3) → E), Function.Injective b ∧
      (∀ y, s(x, y) ∈ twoSkeleton X a ↔ y ∈ Set.range b) ∧
      (∀ i, ({x, b i, b (i + 1)} : Finset E) ∈ fanTriangles X a) ∧
      (∀ t ∈ fanTriangles X a, x ∈ t → ∃! i, t = {x, b i, b (i + 1)}) ∧
      ∃ (k : ℕ) (q : Fin (k + 3) → E) (C : Fin (k + 3) → Face X) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
        (σ : Fin (m + 3) → Fin (k + 3)) (t : Fin (m + 3) → ℝ),
        (∀ u, A u u = 0) ∧
        (∀ i, (C i).rank = 3 ∧ x ∈ (C i : Set E) ∧
          (C i : Set E) ∩ {z | g z = δ} = segment ℝ (q i) (q (i + 1))) ∧
        (∀ i j l : Fin (k + 3), i < j → j < l → 0 < A (q j - q i) (q l - q i)) ∧
        (∀ j, 0 ≤ t j ∧ t j < 1) ∧
        StrictMono (fun j => toLex (σ j, t j)) ∧
        (∀ j, AffineMap.lineMap x (b j) ((g x - δ) / (g x - g (b j))) =
          AffineMap.lineMap (q (σ j)) (q (σ j + 1)) (t j)) := by
  -- (1)–(2) The cyclic star of `x`.
  obtain ⟨k, w, C, A, hA, hwinj, hCinj, hwrange, hCrange, hC, hmem, hsec, hpos⟩ :=
    hX.exists_cyclic_vertexStar h3 hx hδ hW
  have hwe : ∀ i, IsEdge X x (w i) := fun i ↦ (hwrange _).2 ⟨i, rfl⟩
  have hwC : ∀ i, w i ∈ (C i : Set E) := fun i ↦ (hmem i _ (hwe i)).2 (Or.inl rfl)
  have hwC' : ∀ i, w (i + 1) ∈ (C i : Set E) := fun i ↦ (hmem i _ (hwe (i + 1))).2 (Or.inr rfl)
  have hwne : ∀ i, w i ≠ w (i + 1) := fun i h ↦ fin_self_ne_add_one i (hwinj h)
  have hwv : ∀ i, w i ∈ Set.extremePoints ℝ X ∧ w i ≠ x := fun i ↦
    ⟨(hwe i).mem_extremePoints_right, fun h ↦ (isEdge_iff_isFaceOf_segment.1 (hwe i)).1 h.symm⟩
  have hext : ∀ i z, z ∈ (C i : Set E) → z ∈ Set.extremePoints ℝ X →
      z ∈ Set.extremePoints ℝ (C i : Set E) := fun i z h₁ h₂ ↦ by
    have hCext : Set.extremePoints ℝ (C i : Set E) = (C i : Set E) ∩ Set.extremePoints ℝ X :=
      (C i).isFaceOf.isExtreme.extremePoints_eq
    rw [hCext]
    exact ⟨h₁, h₂⟩
  -- (3) The face lists `ℓ i` of the faces `C i`, from `w i` to `w (i + 1)`.
  choose n ℓ hℓinj hℓ0 hℓl hℓbar hℓinner hℓfan hℓuniq hℓpos using fun i ↦
    hX.exists_faceBarList a (C i) (hC i).1 (hC i).2 (hwe i) (hwe (i + 1)) (hwC i) (hwC' i)
      (hwne i)
  have hℓv : ∀ i j, ℓ i j ∈ (C i : Set E) ∧ ℓ i j ∈ Set.extremePoints ℝ X ∧ ℓ i j ≠ x := by
    intro i j
    obtain ⟨hB, hCij⟩ := (hℓbar i (ℓ i j)).2 ⟨j, rfl⟩
    exact ⟨hCij, mem_extremePoints_of_mem_twoSkeleton hB (Sym2.mem_mk_right _ _),
      fun h ↦ not_isDiag_of_mem_twoSkeleton hB (Sym2.mk_isDiag_iff.2 h.symm)⟩
  have hL : ∀ {i i' : Fin (k + 3)} (j : Fin (n i + 2)) (j' : Fin (n i' + 2)), i = i' →
      j.val = j'.val → ℓ i j = ℓ i' j' := by
    rintro i i' j j' rfl h
    rw [Fin.ext h]
  -- (5) The crossing points of the face list of `C i` lie on the side `[q i, q (i + 1)]`.
  choose θ hθ0 hθl hθmono hθeq using fun i ↦
    exists_sideParam hx hδ hW (C i).isFaceOf (hC i).2 (hwv i).1 (hwv (i + 1)).1 (hwv i).2
      (hwv (i + 1)).2 (hwne i) (hsec i) (hℓ0 i) (hℓl i) (hℓv i) (hℓpos i)
  -- (4) Concatenate: enumerate the entries `(i, j)`, `j ≤ n i`, lexicographically.
  obtain ⟨m, σ, ι, hι, hsurj, hmono, hsucc, hsucc'⟩ := exists_lexEnumeration n
  have hιlt : ∀ p, ι p < n (σ p) + 2 := fun p ↦ by have := hι p; omega
  obtain ⟨b, hb⟩ : ∃ b : Fin (m + 3) → E, ∀ p, b p = ℓ (σ p) ⟨ι p, hιlt p⟩ := ⟨_, fun _ ↦ rfl⟩
  have hnext : ∀ p, b (p + 1) = ℓ (σ p) ⟨ι p + 1, by have := hι p; omega⟩ := by
    intro p
    rw [hb]
    rcases (hι p).lt_or_eq with h | h
    · obtain ⟨h₁, h₂⟩ := hsucc p h
      exact hL _ _ h₁ h₂
    · obtain ⟨h₁, h₂⟩ := hsucc' p h
      rw [hL _ 0 h₁ (by simpa using h₂), hℓ0, ← hℓl (σ p)]
      exact hL _ _ rfl (by simp [h])
  have hbx : ∀ p, b p ≠ x := fun p ↦ by rw [hb]; exact (hℓv _ _).2.2
  -- No entry occurs twice.
  have hinj : Function.Injective b := by
    intro p p' h
    have hnot : ∀ r, ι r ≠ 0 → ¬ IsEdge X x (b r) := fun r hr ↦ by
      rw [hb]
      refine hℓinner (σ r) ⟨ι r, hιlt r⟩ (fun h ↦ hr (by simpa using congrArg Fin.val h))
        fun h ↦ by have := hι r; have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
    have hedge : ∀ r, ι r = 0 → b r = w (σ r) := fun r hr ↦ by
      rw [hb, ← hℓ0]
      exact hL _ _ rfl (by simpa using hr)
    have key : σ p = σ p' ∧ ι p = ι p' := by
      by_cases h0 : ι p = 0 <;> by_cases h0' : ι p' = 0
      · exact ⟨hwinj ((hedge p h0).symm.trans (h.trans (hedge p' h0'))), h0.trans h0'.symm⟩
      · exact absurd (by rw [← h, hedge p h0]; exact hwe _) (hnot p' h0')
      · exact absurd (by rw [h, hedge p' h0']; exact hwe _) (hnot p h0)
      · -- Both are inner entries, so `{x, b p}` is a fan diagonal of `C (σ p)` and `C (σ p')`.
        have hv : ∀ r, b r ∈ Set.extremePoints ℝ (C (σ r) : Set E) := fun r ↦ by
          rw [hb]
          exact hext _ _ (hℓv _ _).1 (hℓv _ _).2.1
        have hσ : σ p = σ p' := hCinj (Face.eq_of_not_isEdge hX (hC _).1 (hC _).1
          (hext _ _ (hC _).2 hx) (hv p) (hext _ _ (hC _).2 hx) (by rw [h]; exact hv p')
          (hbx p).symm (hnot p h0))
        refine ⟨hσ, ?_⟩
        rw [hb, hb] at h
        have hlt' : ι p < n (σ p') + 2 := hσ ▸ hιlt p
        have := hℓinj (σ p') ((hL ⟨ι p, hlt'⟩ ⟨ι p, hιlt p⟩ hσ.symm rfl).trans h)
        simpa using congrArg Fin.val this
    exact hmono.injective (show toLex (σ p, ι p) = toLex (σ p', ι p') by rw [key.1, key.2])
  -- Every bar at `x` occurs: it lies in some `C i`.
  have hrange : ∀ y, s(x, y) ∈ twoSkeleton X a ↔ y ∈ Set.range b := by
    intro y
    refine ⟨fun hy ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨i, hyi⟩ : ∃ i, y ∈ (C i : Set E) := by
        obtain ⟨u, v, huv, he | ⟨D, hD, hu, hv, -, -⟩⟩ := hy
        · have hxy : IsEdge X x y := by
            rcases Sym2.eq_iff.1 huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
            exacts [he, he.symm]
          obtain ⟨i, rfl⟩ := (hwrange y).1 hxy
          exact ⟨i, hwC i⟩
        · have hD' : ∀ z ∈ s(x, y), z ∈ (D : Set E) := fun z hz ↦ by
            rw [huv, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · rw [hu]; exact (a.apex_mem D hD).1
            · exact hv.1
          obtain ⟨i, rfl⟩ := hCrange D hD (hD' x (Sym2.mem_mk_left _ _))
          exact ⟨i, hD' y (Sym2.mem_mk_right _ _)⟩
      obtain ⟨j, rfl⟩ := (hℓbar i y).1 ⟨hy, hyi⟩
      by_cases hj : j.val ≤ n i
      · obtain ⟨p, hpi, hpj⟩ := hsurj i j hj
        exact ⟨p, (hb p).trans (hL _ _ hpi hpj)⟩
      · obtain ⟨p, hpi, hpj⟩ := hsurj (i + 1) 0 (Nat.zero_le _)
        refine ⟨p, (hb p).trans ?_⟩
        rw [hL _ 0 hpi (by simpa using hpj), hℓ0, ← hℓl i]
        exact hL _ _ rfl (by simp only [Fin.val_last]; omega)
    · rw [← hp, hb]
      exact ((hℓbar (σ p) _).2 ⟨_, rfl⟩).1
  -- The consecutive pairs of `b` are those of the face lists.
  have hfan : ∀ p, ({x, b p, b (p + 1)} : Finset E) ∈ fanTriangles X a := by
    intro p
    have hj : ι p < n (σ p) + 1 := by have := hι p; omega
    rw [hb, hnext]
    exact ⟨C (σ p), (hC _).1, hℓfan (σ p) ⟨ι p, hj⟩⟩
  -- A fan triangle containing `x` determines its 2-face, which is some `C i`.
  have huniq : ∀ T ∈ fanTriangles X a, x ∈ T → ∃! p, T = {x, b p, b (p + 1)} := by
    intro T hT hxT
    obtain ⟨D, hD, hTD⟩ := hT
    have hxD : x ∈ (D : Set E) := by
      obtain ⟨y, z, hyD, hzD, -, -, -, rfl⟩ := hTD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with h | h | h <;> rw [h]
      exacts [(a.apex_mem D hD).1, hyD, hzD]
    obtain ⟨i, rfl⟩ := hCrange D hD hxD
    obtain ⟨j, hj, -⟩ := hℓuniq i T hTD hxT
    obtain ⟨p, hpi, hpj⟩ := hsurj i j (by omega)
    have hTp : T = {x, b p, b (p + 1)} := by
      rw [hj, hb, hnext, hL _ j.castSucc hpi (by simp [hpj]), hL _ j.succ hpi (by simp [hpj])]
    exact ⟨p, hTp, fun p' hp' ↦ eq_of_cyclic_triangle_eq hinj hbx (hp'.symm.trans hTp)⟩
  -- (5) The crossing points in boundary order.
  obtain ⟨t, ht⟩ : ∃ t : Fin (m + 3) → ℝ, ∀ p, t p = θ (σ p) ⟨ι p, hιlt p⟩ := ⟨_, fun _ ↦ rfl⟩
  refine ⟨m, b, hinj, hrange, hfan, huniq, k,
    fun i ↦ AffineMap.lineMap x (w i) ((g x - δ) / (g x - g (w i))), C, A, σ, t, hA,
    fun i ↦ ⟨(hC i).1, (hC i).2, hsec i⟩, hpos, fun p ↦ ?_, fun p p' hpp' ↦ ?_, fun p ↦ ?_⟩
  · have hlt : (⟨ι p, hιlt p⟩ : Fin (n (σ p) + 2)) < Fin.last (n (σ p) + 1) := by
      rw [Fin.lt_def, Fin.val_last]
      exact Nat.lt_succ_of_le (hι p)
    rw [ht]
    exact ⟨hθ0 (σ p) ▸ (hθmono (σ p)).monotone (Fin.zero_le _), hθl (σ p) ▸ hθmono (σ p) hlt⟩
  · have hθlt : ∀ {i i' : Fin (k + 3)} (j : Fin (n i + 2)) (j' : Fin (n i' + 2)), i = i' →
        j.val < j'.val → θ i j < θ i' j' := by
      rintro i i' j j' rfl hjj'
      exact hθmono i hjj'
    have h := hmono hpp'
    change toLex (σ p, ι p) < toLex (σ p', ι p') at h
    change toLex (σ p, t p) < toLex (σ p', t p')
    rw [Prod.Lex.toLex_lt_toLex] at h
    rw [Prod.Lex.toLex_lt_toLex, ht, ht]
    exact h.imp id fun h ↦ ⟨h.1, hθlt _ _ h.1 h.2⟩
  · beta_reduce
    rw [hb, ht]
    exact hθeq (σ p) _

end KalaiD5
