/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Flags
public import LeanPool.KalaiD5.Counting.LocalCharge
public import LeanPool.KalaiD5.Counting.SlackBudget

/-!
# The local signature of a four-polytope and its polar-free identities

Write `f_k = Nat.card {G : Face X // G.rank = k + 1}` and `f_{ij}` for the number of pairs
`G₁ ≤ G₂` of ranks `(i + 1, j + 1)`. For a four-polytope the local signature is
`v = f_0 - 5` (`vertexSurplus`), `u = f_1 - 2 f_0` (`charge`), `e = f_3 - 5` (`facetSurplus`),
`z = f_{03} - 2 f_0 - f_1` (`flagDefect`) and `g = g₂^tor` (`toricG2`), with
`Δ₂ = ∑_C (f_0(C) - 3)` over the `2`-faces (`twoFaceExcess`). The definitions take any `Set E`;
their intended reading needs dimension `4`. Vertex counts are `ncard`s of extreme points; all
arithmetic is in `ℤ`.

* `toricG2_eq_twoFaceExcess`: `toricG2` written through `twoFaceExcess` (definitional).
* (b) `PolytopeSet.natCard_flag_one_three_eq_of_finrank_eq_four` (`f_{13} = f_{03} + 2 f_1 - 2 f_0`,
  summing `euler_three` over the facets) and `natCard_flag_zero_two_eq_of_finrank_eq_four`
  (`f_{02} = 2 f_1 + f_{03} - 2 f_0`, summing `finsum_Icc_neg_one_pow_rank` on `[{w}, X]`, in the
  form
  `euler_vertex_facet` with the top face, over the vertices `w`).
* (c) `PolytopeSet.twoFaceExcess_eq_of_finrank_eq_four`, `toricG2_eq_of_finrank_eq_four`,
  `toricG2_eq_flag_of_finrank_eq_four`.
* (d) `PolytopeSet.toricG2_emod_three_of_finrank_eq_four`, `toricG2_pos_of_three_dvd`.
* (f) `PolytopeSet.vertexSurplus_nonneg` and `flagDefect_nonneg` (the vertex-figure degree count
  `2 f_1(X/w) ≥ 3 f_0(X/w)` summed over the vertices; no polar).

Clause (a) is `PolytopeSet.euler_four`; the nonnegativity of `u` and `g` is
`charge_nonneg_of_finrank_eq_four` and `toricG2_nonneg`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- `f[X, k]` is the number of faces of rank `k` of `X`. -/
local notation "f[" X "," k "]" => Nat.card {K : Face X // Face.rank K = k}

/-- `fl[X, a, b]` is the number of flags `G₁ ≤ G₂` of `X` with ranks `a` and `b`. -/
local notation "fl[" X "," a "," b "]" =>
  Nat.card {p : Face X × Face X //
    Face.rank (Prod.fst p) = a ∧ Face.rank (Prod.snd p) = b ∧ Prod.fst p ≤ Prod.snd p}

/-! ### The local signature -/

/-- **The vertex surplus** `v(X) = f_0(X) - 5`, in `ℤ`, with `f_0(X)` the
number of extreme points. The intended reading needs `X` to be a polytope of dimension `4`, where
it is the surplus of vertices over a simplex. -/
noncomputable def vertexSurplus (X : Set E) : ℤ :=
  ((extremePoints ℝ X).ncard : ℤ) - 5

/-- **The facet surplus** `e(X) = f_3(X) - 5`, in `ℤ`, with `f_3(X)` the
number of faces of rank `4`. The intended reading needs `X` to be a polytope of dimension `4`,
where these are its facets. -/
noncomputable def facetSurplus (X : Set E) : ℤ :=
  (Nat.card {G : Face X // G.rank = 4} : ℤ) - 5

/-- **The flag defect** `z(X) = f_{03}(X) - 2 f_0(X) - f_1(X)`, in `ℤ`:
the number of pairs `G₁ ≤ G₂` of ranks `(1, 4)`, minus twice the number of extreme points, minus
the number of faces of rank `2`. The intended reading needs `X` to be a polytope of dimension `4`;
this flag form needs no polar. -/
noncomputable def flagDefect (X : Set E) : ℤ :=
  (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) -
    2 * (extremePoints ℝ X).ncard - Nat.card {G : Face X // G.rank = 2}

/-- **The two-face excess** `Δ₂(X) = ∑_C (f_0(C) - 3)`, in `ℤ`, over the
faces `C` of rank `3`, with `f_0(C)` the number of extreme points of `C`. The intended reading needs
`X` to be a polytope of dimension `4`, where the `C` are its `2`-faces. -/
noncomputable def twoFaceExcess (X : Set E) : ℤ :=
  ∑ᶠ C : {C : Face X // C.rank = 3}, (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3)

/-- `toricG2` through `twoFaceExcess`: `g₂^tor(X) = f_1 + Δ₂ - d f_0 + C(d + 1, 2)` with
`d = finrank ℝ (vectorSpan ℝ X)`. -/
theorem toricG2_eq_twoFaceExcess (X : Set E) :
    toricG2 X = (Nat.card {G : Face X // G.rank = 2} : ℤ) + twoFaceExcess X -
      (finrank ℝ (vectorSpan ℝ X) : ℤ) * ((extremePoints ℝ X).ncard : ℤ) +
      ((finrank ℝ (vectorSpan ℝ X) + 1).choose 2 : ℤ) :=
  rfl

namespace PolytopeSet

/-! ### Counting helpers -/

/-- The cardinality of a finite type is the sum of the cardinalities of the fibres of a map. -/
private theorem natCard_eq_finsum_fiber {α β : Type*} [Finite α] [Finite β] (f : α → β) :
    Nat.card α = ∑ᶠ b : β, Nat.card {a // f a = b} := by
  have := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

/-- Pairs `(v, H)` with `v` a vertex, grouped by `v`, as an integer sum over the vertices: the
fibre over `v` is the set of faces of rank `k` above `v`. -/
private theorem natCard_flag_vertex_eq_sum (hX : PolytopeSet X) (k : ℕ)
    [Fintype {v : Face X // v.rank = 1}] :
    (fl[X, 1, k] : ℤ) =
      ∑ v : {v : Face X // v.rank = 1}, (Nat.card {H : Face X // v.val ≤ H ∧ H.rank = k} : ℤ) := by
  have := hX.finite_face
  let f : {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = k ∧ p.1 ≤ p.2} →
      {v : Face X // v.rank = 1} := fun p ↦ ⟨p.val.1, p.property.1⟩
  rw [natCard_eq_finsum_fiber f, Nat.cast_finsum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg _ (Nat.card_congr ?_)
  exact
    { toFun := fun p ↦ ⟨p.val.val.2,
        (congrArg Subtype.val p.property).symm.trans_le p.val.property.2.2, p.val.property.2.1⟩
      invFun := fun H ↦ ⟨⟨(v.val, H.val), v.property, H.property.2, H.property.1⟩, rfl⟩
      left_inv := fun ⟨⟨⟨v', H⟩, hp⟩, hv⟩ ↦ by subst hv; rfl
      right_inv := fun _ ↦ rfl }

/-- `f_{i3}(X) = ∑_G f_i(G)` over the faces `G` of rank `4`, as an integer sum. -/
private theorem natCard_flag_rank_four_eq_sum (hX : PolytopeSet X) (i : ℕ)
    [Fintype {G : Face X // G.rank = 4}] :
    (fl[X, i + 1, 4] : ℤ) =
      ∑ G : {G : Face X // G.rank = 4}, (Nat.card {H : Face (G : Set E) // H.rank = i + 1} : ℤ)
        := by
  have := hX.finite_face
  rw [natCard_flag_pair_eq_finsum hX i 3, Nat.cast_finsum, finsum_eq_sum_of_fintype]

/-- `f_0 = #vert X`: the faces of rank `1` are counted by the extreme points. -/
private theorem natCard_rank_one_cast (hX : PolytopeSet X) :
    (f[X, 1] : ℤ) = (extremePoints ℝ X).ncard := by
  exact_mod_cast hX.natCard_rank_eq_one

/-! ### (b) The flag identities -/

/-- **First identity**: for a four-polytope,
`f_{13} = f_{03} + 2 f_1 - 2 f_0`, in `ℤ`; here `f_{13}` and `f_{03}` count the pairs of ranks
`(2, 4)` and `(1, 4)`, `f_1` the faces of rank `2` and `f_0` those of rank `1`. It sums
`euler_three`
over the faces of rank `4` (`natCard_flag_pair_eq_finsum`), uses `natCard_flag_ridge_facet`
(`f_{23} = 2 f_2`) and `euler_four`. -/
theorem natCard_flag_one_three_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (fl[X, 2, 4] : ℤ) = fl[X, 1, 4] + 2 * f[X, 2] - 2 * f[X, 1] := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4}
  have hsum : ∑ G : {G : Face X // G.rank = 4},
      ((Nat.card {K : Face (G : Set E) // K.rank = 1} : ℤ) -
        Nat.card {K : Face (G : Set E) // K.rank = 2} +
        Nat.card {K : Face (G : Set E) // K.rank = 3}) = ∑ _G : {G : Face X // G.rank = 4}, 2 :=
    Finset.sum_congr rfl fun G _ ↦
      euler_three (G.val.isFaceOf.polytopeSet hX) (G.val.finrank_vectorSpan_of_rank_eq_add_one
          G.property)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hsum
  have h0 := natCard_flag_rank_four_eq_sum hX 0
  have h1 := natCard_flag_rank_four_eq_sum hX 1
  have h2 := natCard_flag_rank_four_eq_sum hX 2
  have hridge : (fl[X, 3, 4] : ℤ) = 2 * f[X, 3] := by
    exact_mod_cast natCard_flag_ridge_facet hX (k := 2) h4
  have he := hX.euler_four h4
  linarith

/-- **Euler's relation on `[{v}, X]`** for a vertex `v` of a four-polytope: if `a_k` is the number
of faces of rank `k` above `v`, then `a_2 - a_3 + a_4 = 2`. This is `euler_vertex_facet` for the top
face `X`, which has rank `5`. -/
private theorem euler_vertex_top (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (v : Face X) (hv : v.rank = 1) :
    (Nat.card {H : Face X // v ≤ H ∧ H.rank = 2} : ℤ) -
      Nat.card {H : Face X // v ≤ H ∧ H.rank = 3} +
      Nat.card {H : Face X // v ≤ H ∧ H.rank = 4} = 2 := by
  obtain ⟨w, hw, hvw⟩ := (Face.rank_eq_one_iff hX v).1 hv
  let T : Face X := ⟨X, IsFaceOf.self hX.convex⟩
  have hT : T.rank = 5 := by
    rw [Face.rank_eq_finrank_vectorSpan_add_one _ ⟨w, hw.1⟩]
    exact congrArg (· + 1) h4
  have h := euler_vertex_facet hX hT hw hw.1
  have hcard : ∀ j, Nat.card {H : Face X // v ≤ H ∧ H.rank = j} =
      Nat.card {H : Face X // w ∈ (H : Set E) ∧ (H : Set E) ⊆ T ∧ H.rank = j} := fun j ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by
      change (v : Set E) ⊆ H ∧ _ ↔ _
      rw [hvw, singleton_subset_iff]
      exact ⟨fun h ↦ ⟨h.1, H.isFaceOf.isExtreme.subset, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩)
  rw [hcard 2, hcard 3, hcard 4]
  exact h

/-- **Second identity**: for a four-polytope,
`f_{02} = 2 f_1 + f_{03} - 2 f_0`, in `ℤ`; here `f_{02}` and `f_{03}` count the pairs of ranks
`(1, 3)` and `(1, 4)`, `f_1` the faces of rank `2` and `f_0` those of rank `1`. It sums the Euler
relation on `[{v}, X]` (`finsum_Icc_neg_one_pow_rank`, through `euler_vertex_facet` with the top
face) over the vertices `v`, and uses
`natCard_flag_vertex_edge` (`f_{01} = 2 f_1`). -/
theorem natCard_flag_zero_two_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    (fl[X, 1, 3] : ℤ) = 2 * f[X, 2] + fl[X, 1, 4] - 2 * f[X, 1] := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {v : Face X // v.rank = 1}
  have hsum : ∑ v : {v : Face X // v.rank = 1},
      ((Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 2} : ℤ) -
        Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 3} +
        Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 4}) = ∑ _v : {v : Face X // v.rank = 1}, 2 :=
    Finset.sum_congr rfl fun v _ ↦ euler_vertex_top hX h4 v.val v.property
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hsum
  have k2 := natCard_flag_vertex_eq_sum hX 2
  have k3 := natCard_flag_vertex_eq_sum hX 3
  have k4 := natCard_flag_vertex_eq_sum hX 4
  have e1 : (fl[X, 1, 2] : ℤ) = 2 * f[X, 2] := by exact_mod_cast natCard_flag_vertex_edge hX
  linarith

/-! ### (c) `Δ₂` and `g` -/

/-- `Δ₂(X) = f_{02} - 3 f_2`: the flag-fibre count for `(i, j) = (0, 2)`. -/
private theorem twoFaceExcess_eq_flag (hX : PolytopeSet X) :
    twoFaceExcess X = fl[X, 1, 3] - 3 * f[X, 3] := by
  have := hX.finite_face
  have := Fintype.ofFinite {C : Face X // C.rank = 3}
  rw [twoFaceExcess, finsum_sub_distrib (Set.toFinite _) (Set.toFinite _),
    natCard_flag_vertex_twoFace_eq_finsum hX, Nat.cast_finsum]
  congr 1
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_comm]

/-- **First identity**: for a four-polytope, `Δ₂ = 3 v - 3 e + z`. -/
theorem twoFaceExcess_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    twoFaceExcess X = 3 * vertexSurplus X - 3 * facetSurplus X + flagDefect X := by
  have h02 := hX.natCard_flag_zero_two_eq_of_finrank_eq_four h4
  have he := hX.euler_four h4
  have hv := natCard_rank_one_cast hX
  rw [twoFaceExcess_eq_flag hX, vertexSurplus, facetSurplus, flagDefect]
  linarith

/-- **Second identity**: for a four-polytope, `g = v - 3 e + z + u`,
with `u = charge X`. -/
theorem toricG2_eq_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    toricG2 X = vertexSurplus X - 3 * facetSurplus X + flagDefect X + charge X := by
  have h := hX.twoFaceExcess_eq_of_finrank_eq_four h4
  rw [toricG2_eq_twoFaceExcess, h, h4, vertexSurplus, facetSurplus, flagDefect, charge]
  norm_num [Nat.choose]
  ring

/-- **Third identity**: for a four-polytope,
`g = f_{03} - 3 f_0 - 3 f_3 + 10`, with `f_{03}` the pairs of ranks `(1, 4)`, `f_0` the extreme
points and `f_3` the faces of rank `4`. -/
theorem toricG2_eq_flag_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    toricG2 X = fl[X, 1, 4] - 3 * ((extremePoints ℝ X).ncard : ℤ) - 3 * f[X, 4] + 10 := by
  have h := hX.twoFaceExcess_eq_of_finrank_eq_four h4
  rw [toricG2_eq_twoFaceExcess, h, h4, vertexSurplus, facetSurplus, flagDefect]
  norm_num [Nat.choose]
  ring

/-! ### (d) Facets with `3 ∣ f_0` -/

/-- If every face `G` of rank `4` of a four-polytope has a number
of vertices divisible by `3`, then `g ≡ 1 (mod 3)`. By `f_{03} = ∑_G f_0(G)` and (c). -/
theorem toricG2_emod_three_of_finrank_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h3 : ∀ G : Face X, G.rank = 4 → 3 ∣ (extremePoints ℝ (G : Set E)).ncard) :
    toricG2 X % 3 = 1 := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {G : Face X // G.rank = 4}
  have hdvd : (3 : ℤ) ∣ fl[X, 1, 4] := by
    rw [natCard_flag_rank_four_eq_sum hX 0]
    refine Finset.dvd_sum fun ⟨G, hG⟩ _ ↦ ?_
    have h := (G.isFaceOf.polytopeSet hX).natCard_rank_eq_one
    exact_mod_cast h ▸ h3 G hG
  rw [hX.toricG2_eq_flag_of_finrank_eq_four h4]
  omega

/-- Under the hypothesis of
`toricG2_emod_three_of_finrank_eq_four`, `g > 0`, since `g ≥ 0` (`toricG2_nonneg`) and
`g ≢ 0 (mod 3)`. -/
theorem toricG2_pos_of_three_dvd (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h3 : ∀ G : Face X, G.rank = 4 → 3 ∣ (extremePoints ℝ (G : Set E)).ncard) :
    0 < toricG2 X := by
  have hmod := hX.toricG2_emod_three_of_finrank_eq_four h4 h3
  have hnn := hX.toricG2_nonneg (by omega)
  omega

/-! ### (f) Nonnegativity of `v` and `z` -/

/-- A four-polytope has at least `5` vertices. -/
theorem vertexSurplus_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    0 ≤ vertexSurplus X := by
  have hne : X.Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦ by
    rw [h0, vectorSpan_empty, finrank_bot] at h4
    omega
  have := hX.finrank_vectorSpan_add_one_le_ncard hne
  rw [vertexSurplus]
  omega

/-- **The degree count at a vertex** (the vertex-degree bound for the vertex figure): a vertex `v`
of a four-polytope has `3 a_2 ≤ 2 a_3`, where `a_k` is the number of faces of rank `k` above `v`.
These are the vertices and edges of the three-dimensional vertex figure `X/v`
(`exists_vertexFigure_card`), and `3 f_0 ≤ 2 f_1` there (`finrank_mul_ncard_le_two_mul_natCard`). -/
private theorem three_mul_natCard_le_vertex (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (v : Face X) (hv : v.rank = 1) :
    3 * Nat.card {H : Face X // v ≤ H ∧ H.rank = 2} ≤
      2 * Nat.card {H : Face X // v ≤ H ∧ H.rank = 3} := by
  obtain ⟨w, hw, hvw⟩ := (Face.rank_eq_one_iff hX v).1 hv
  obtain ⟨Y, hY, hdY, hcard⟩ := hX.exists_vertexFigure_card hw (d := 3) h4
  have hmem : ∀ k, Nat.card {H : Face X // v ≤ H ∧ H.rank = k} =
      Nat.card {K : Face X // K.rank = k ∧ w ∈ (K : Set E)} := fun k ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ by
      change (v : Set E) ⊆ H ∧ _ ↔ _
      rw [hvw, singleton_subset_iff, and_comm])
  rw [hmem 2, hmem 3, hcard 1, hcard 2]
  have := hY.finrank_mul_ncard_le_two_mul_natCard
  rwa [hdY, ← hY.natCard_rank_eq_one] at this

/-- `z ≥ 0` for a four-polytope. By (b),
`z = f_{02} - 3 f_1`; summing `3 a_2(w) ≤ 2 a_3(w)` (the degree count of the vertex figure `X/w`)
over the vertices `w` gives `6 f_1 = 3 f_{01} ≤ 2 f_{02}`. No polar is used. -/
theorem flagDefect_nonneg (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    0 ≤ flagDefect X := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {v : Face X // v.rank = 1}
  have hle : ∑ v : {v : Face X // v.rank = 1},
      (3 * (Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 2} : ℤ)) ≤
      ∑ v : {v : Face X // v.rank = 1}, 2 * (Nat.card {H : Face X // v.val ≤ H ∧ H.rank = 3} : ℤ) :=
    Finset.sum_le_sum fun v _ ↦ by exact_mod_cast three_mul_natCard_le_vertex hX h4 v.val v.property
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← natCard_flag_vertex_eq_sum hX 2,
    ← natCard_flag_vertex_eq_sum hX 3] at hle
  have e1 : (fl[X, 1, 2] : ℤ) = 2 * f[X, 2] := by exact_mod_cast natCard_flag_vertex_edge hX
  have h02 := hX.natCard_flag_zero_two_eq_of_finrank_eq_four h4
  have hv := natCard_rank_one_cast hX
  rw [flagDefect]
  linarith

end PolytopeSet

end KalaiD5
