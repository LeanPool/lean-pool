/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarDualFaces

/-!
# Flags of the polar and dual faces for a general core point

Flags get no new definition (as in `KalaiD5/Counting/FlagFibres.lean`): a flag of
rank type `(a, b)` is an element of
`{p : Face X × Face X // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2}` and a flag of rank type
`(a, b, e)` an element of the analogous subtype of `Face X × Face X × Face X`.

* An order-reversing bijection `Face X ≃o (Face Y)ᵒᵈ` with `rk G + rk G^◇ = n` carries flags of type
  `(a, b)` of `Y` onto flags of type `(n - b, n - a)` of `X` by `(G₁, G₂) ↦ (G₂^◇, G₁^◇)`; the same
  for triples (`natCard_flag_pair_of_antiEquiv`, `natCard_flag_triple_of_antiEquiv`).
* (1), (2): this for `polarFaceEquiv` (core point `0`).
* (3), (4): for a general core point `c`, composing with the translation `Face.mapAffineEquiv` of
  `y ↦ y - c` (`polarSubEquiv`).
* (5)–(8): the dual face `G^◇` of `G` in `(X - c)°` has rank `d + 1 - rk G`, its vertices are the
  facets containing `G`, the facets containing it are the vertices of `G`, and for `d = 5` the
  edges of `v^◇` are the `3`-faces through the vertex `v`. These are the statements of
  `PolarDualFaces.lean` transported along the translation.

Everything here is general polyhedral geometry, except that (8) assumes `d = 5`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Flags under an order-reversing bijection of face lattices -/

section AntiEquiv

variable {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {Y : Set E'}

/-- An order-reversing bijection `e : Face X ≃o (Face Y)ᵒᵈ` with `rk G + rk (e G) = n` carries the
flags of type `(a, b)` of `Y` onto the flags of type `(b', a')` of `X`, where `a + a' = b + b' = n`,
by `(G₁, G₂) ↦ (e⁻¹ G₂, e⁻¹ G₁)`. -/
private theorem natCard_flag_pair_of_antiEquiv {n a b a' b' : ℕ} (e : Face X ≃o (Face Y)ᵒᵈ)
    (hr : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = n) (ha : a + a' = n) (hb : b + b' = n) :
    Nat.card {p : Face Y × Face Y // p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = b' ∧ p.2.rank = a' ∧ p.1 ≤ p.2} := by
  set f : Face X ≃ Face Y := e.toEquiv.trans OrderDual.ofDual
  refine (Nat.card_congr (((Equiv.prodComm _ _).trans (Equiv.prodCongr f f)).subtypeEquiv
    fun p ↦ ?_)).symm
  have h1 := hr p.1
  have h2 := hr p.2
  change _ ↔ (OrderDual.ofDual (e p.2)).rank = a ∧ (OrderDual.ofDual (e p.1)).rank = b ∧
    OrderDual.ofDual (e p.2) ≤ OrderDual.ofDual (e p.1)
  rw [OrderDual.ofDual_le_ofDual, e.le_iff_le]
  constructor <;> rintro ⟨h3, h4, h5⟩ <;> exact ⟨by omega, by omega, h5⟩

/-- The triple version of `natCard_flag_pair_of_antiEquiv`: flags of type `(a, b, e)` of `Y` and
flags of type `(e', b', a')` of `X`, with `a + a' = b + b' = e + e' = n`, by
`(G₁, G₂, G₃) ↦ (e⁻¹ G₃, e⁻¹ G₂, e⁻¹ G₁)`. -/
private theorem natCard_flag_triple_of_antiEquiv {n a b c a' b' c' : ℕ} (e : Face X ≃o (Face Y)ᵒᵈ)
    (hr : ∀ G, G.rank + (OrderDual.ofDual (e G)).rank = n) (ha : a + a' = n) (hb : b + b' = n)
    (hc : c + c' = n) :
    Nat.card {t : Face Y × Face Y × Face Y // t.1.rank = a ∧ t.2.1.rank = b ∧ t.2.2.rank = c ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      Nat.card {t : Face X × Face X × Face X // t.1.rank = c' ∧ t.2.1.rank = b' ∧
        t.2.2.rank = a' ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} := by
  set f : Face X ≃ Face Y := e.toEquiv.trans OrderDual.ofDual
  let g : Face X × Face X × Face X ≃ Face Y × Face Y × Face Y :=
    { toFun := fun t ↦ (f t.2.2, f t.2.1, f t.1)
      invFun := fun t ↦ (f.symm t.2.2, f.symm t.2.1, f.symm t.1)
      left_inv := fun t ↦ by simp
      right_inv := fun t ↦ by simp }
  refine (Nat.card_congr (g.subtypeEquiv fun t ↦ ?_)).symm
  have h1 := hr t.1
  have h2 := hr t.2.1
  have h3 := hr t.2.2
  change _ ↔ (OrderDual.ofDual (e t.2.2)).rank = a ∧ (OrderDual.ofDual (e t.2.1)).rank = b ∧
    (OrderDual.ofDual (e t.1)).rank = c ∧ OrderDual.ofDual (e t.2.2) ≤ OrderDual.ofDual (e t.2.1) ∧
    OrderDual.ofDual (e t.2.1) ≤ OrderDual.ofDual (e t.1)
  rw [OrderDual.ofDual_le_ofDual, OrderDual.ofDual_le_ofDual, e.le_iff_le, e.le_iff_le]
  constructor <;> rintro ⟨h4, h5, h6, h7, h8⟩ <;> exact ⟨by omega, by omega, by omega, h8, h7⟩

end AntiEquiv

variable [FiniteDimensional ℝ E]

/-! ### (1), (2): the core point `0` -/

/-- Flag pairs, for core point `0`: `(G₁, G₂) ↦ (G₂^◇, G₁^◇)` is a bijection
from the flags of type `(b', a')` of `X` onto the flags of type `(a, b)` of `X°`, where
`a + a' = b + b' = d + 1`. -/
theorem natCard_flag_pair_polar (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {a b a' b' : ℕ}
    (ha : a + a' = finrank ℝ E + 1) (hb : b + b' = finrank ℝ E + 1) :
    Nat.card {p : Face (polar X) × Face (polar X) //
        p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = b' ∧ p.2.rank = a' ∧ p.1 ≤ p.2} :=
  natCard_flag_pair_of_antiEquiv (polarFaceEquiv hX h0) (rank_add_rank_polarFaceEquiv hX h0) ha hb

/-- Flag triples, for core point `0`: `(G₁, G₂, G₃) ↦ (G₃^◇, G₂^◇, G₁^◇)` is a
bijection from the flags of type `(e', b', a')` of `X` onto the flags of type `(a, b, e)` of `X°`,
where `a + a' = b + b' = e + e' = d + 1`. -/
theorem natCard_flag_triple_polar (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {a b e a' b' e' : ℕ}
    (ha : a + a' = finrank ℝ E + 1) (hb : b + b' = finrank ℝ E + 1)
    (he : e + e' = finrank ℝ E + 1) :
    Nat.card {t : Face (polar X) × Face (polar X) × Face (polar X) //
        t.1.rank = a ∧ t.2.1.rank = b ∧ t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      Nat.card {t : Face X × Face X × Face X // t.1.rank = e' ∧ t.2.1.rank = b' ∧
        t.2.2.rank = a' ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} :=
  natCard_flag_triple_of_antiEquiv (polarFaceEquiv hX h0) (rank_add_rank_polarFaceEquiv hX h0)
    ha hb he

/-! ### The translation `X ↦ X - c` -/

/-- The face lattice of `X` is order-isomorphic to that of the translate `X - c`, `G ↦ G - c`. -/
private noncomputable def subEquiv (X : Set E) (c : E) :
    Face X ≃o Face ((fun y ↦ y - c) '' X) :=
  Face.mapAffineEquiv (P := X) (AffineEquiv.vaddConst ℝ c).symm

omit [FiniteDimensional ℝ E] in
private theorem coe_subEquiv (c : E) (G : Face X) :
    ((subEquiv X c G : Face ((fun y ↦ y - c) '' X)) : Set E) = (fun y ↦ y - c) '' (G : Set E) :=
  rfl

omit [FiniteDimensional ℝ E] in
private theorem rank_subEquiv (c : E) (G : Face X) : (subEquiv X c G).rank = G.rank :=
  Face.rank_mapAffineEquiv (AffineEquiv.vaddConst ℝ c).symm G

omit [FiniteDimensional ℝ E] in
private theorem polytopeSet_sub (hX : PolytopeSet X) (c : E) :
    PolytopeSet ((fun y ↦ y - c) '' X) :=
  hX.image (AffineEquiv.vaddConst ℝ c).symm.toAffineMap

/-- The anti-isomorphism `Face X ≃o (Face (X - c)°)ᵒᵈ`, the translation followed by
`polarFaceEquiv`. -/
private noncomputable def polarSubEquiv (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) :
    Face X ≃o (Face (polar ((fun y ↦ y - c) '' X)))ᵒᵈ :=
  (subEquiv X c).trans (polarFaceEquiv (polytopeSet_sub hX c) (core_image_sub hc))

private theorem rank_add_rank_polarSubEquiv (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) (G : Face X) :
    G.rank + (OrderDual.ofDual (polarSubEquiv hX hc G)).rank = finrank ℝ E + 1 := by
  have h := rank_add_rank_polarFaceEquiv (polytopeSet_sub hX c) (core_image_sub hc) (subEquiv X c G)
  rw [rank_subEquiv] at h
  exact h

/-! ### (3), (4): flags for a general core point -/

/-- Flag pairs, for a general core point `c`: the flags of type `(a, b)` of
`(X - c)°` are as many as the flags of type `(b', a')` of `X`, where `a + a' = b + b' = d + 1`. -/
theorem natCard_flag_pair_polar_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) {a b a' b' : ℕ}
    (ha : a + a' = finrank ℝ E + 1) (hb : b + b' = finrank ℝ E + 1) :
    Nat.card {p : Face (polar ((fun y ↦ y - c) '' X)) × Face (polar ((fun y ↦ y - c) '' X)) //
        p.1.rank = a ∧ p.2.rank = b ∧ p.1 ≤ p.2} =
      Nat.card {p : Face X × Face X // p.1.rank = b' ∧ p.2.rank = a' ∧ p.1 ≤ p.2} :=
  natCard_flag_pair_of_antiEquiv (polarSubEquiv hX hc) (rank_add_rank_polarSubEquiv hX hc) ha hb

/-- Flag triples, for a general core point `c`: the flags of type
`(a, b, e)` of `(X - c)°` are as many as the flags of type `(e', b', a')` of `X`, where
`a + a' = b + b' = e + e' = d + 1`. -/
theorem natCard_flag_triple_polar_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) {a b e a' b' e' : ℕ}
    (ha : a + a' = finrank ℝ E + 1) (hb : b + b' = finrank ℝ E + 1)
    (he : e + e' = finrank ℝ E + 1) :
    Nat.card {t : Face (polar ((fun y ↦ y - c) '' X)) × Face (polar ((fun y ↦ y - c) '' X)) ×
        Face (polar ((fun y ↦ y - c) '' X)) //
        t.1.rank = a ∧ t.2.1.rank = b ∧ t.2.2.rank = e ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      Nat.card {t : Face X × Face X × Face X // t.1.rank = e' ∧ t.2.1.rank = b' ∧
        t.2.2.rank = a' ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} :=
  natCard_flag_triple_of_antiEquiv (polarSubEquiv hX hc) (rank_add_rank_polarSubEquiv hX hc)
    ha hb he

/-! ### (5)–(8): dual faces for a general core point -/

/-- Rank duality for a general core point `c`: the dual face
`G^◇ = {ℓ ∈ (X - c)° | ℓ = 1 on G - c}` of a face `G` of `X` has rank `d + 1 - rk G`. -/
theorem rank_polarFace_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) (G : Face X) :
    G.rank + (⟨polarFace ((fun y ↦ y - c) '' X) ((fun y ↦ y - c) '' (G : Set E)),
      isFaceOf_polarFace (Set.image_mono G.isFaceOf.isExtreme.subset)⟩ :
        Face (polar ((fun y ↦ y - c) '' X))).rank = finrank ℝ E + 1 :=
  rank_add_rank_polarSubEquiv hX hc G

omit [FiniteDimensional ℝ E] in
/-- Faces of rank `n` above `G` in `X` and above `G - c` in `X - c` correspond. -/
private theorem natCard_ge_subEquiv (c : E) (G : Face X) (n : ℕ) :
    Nat.card {K : Face ((fun y ↦ y - c) '' X) // subEquiv X c G ≤ K ∧ K.rank = n} =
      Nat.card {K : Face X // G ≤ K ∧ K.rank = n} :=
  Nat.card_congr ((subEquiv X c).symm.toEquiv.subtypeEquiv fun K ↦ by
    simp [← rank_subEquiv c ((subEquiv X c).symm K), OrderIso.le_symm_apply])

/-- For a general core point `c`: the vertices of the dual face of `G`
are the facets of `X` containing `G`. -/
theorem ncard_extremePoints_polarFace_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) (G : Face X) :
    (Set.extremePoints ℝ (polarFace ((fun y ↦ y - c) '' X) ((fun y ↦ y - c) '' (G : Set
      E)))).ncard =
      Nat.card {K : Face X // G ≤ K ∧ K.rank = finrank ℝ E} :=
  (ncard_extremePoints_polarFace (polytopeSet_sub hX c) (core_image_sub hc)
    (subEquiv X c G)).trans (natCard_ge_subEquiv c G _)

/-- For a general core point `c`: the facets of `(X - c)°` containing
the dual face of `G` are as many as the vertices of `G`. -/
theorem natCard_facets_supset_polarFace_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) (G : Face X) :
    Nat.card {H : Face (polar ((fun y ↦ y - c) '' X)) //
        polarFace ((fun y ↦ y - c) '' X) ((fun y ↦ y - c) '' (G : Set E)) ⊆
          (H : Set (Module.Dual ℝ E)) ∧ H.rank = finrank ℝ E} =
      (Set.extremePoints ℝ (G : Set E)).ncard := by
  refine (natCard_facets_supset_polarFace (polytopeSet_sub hX c) (core_image_sub hc)
    (subEquiv X c G)).trans ?_
  change (Set.extremePoints ℝ ((AffineEquiv.vaddConst ℝ c).symm.toAffineMap '' (G : Set E))).ncard =
    _
  have hinj : Function.Injective (AffineEquiv.vaddConst ℝ c).symm.toAffineMap :=
    (AffineEquiv.vaddConst ℝ c).symm.injective
  rw [extremePoints_image_of_injective _ hinj, Set.ncard_image_of_injective _ hinj]

/-- For a general core point `c` and `d = 5`: the edges (faces of rank
`2`) of `(X - c)°` inside the facet `(v - c)^◇` correspond to the `3`-faces (faces of rank `4`) of
`X` through the vertex `v`. -/
theorem natCard_rank_two_subset_polarFace_singleton_sub (hX : PolytopeSet X) {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ X) (h5 : finrank ℝ E = 5) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) :
    Nat.card {H : Face (polar ((fun y ↦ y - c) '' X)) //
        (H : Set (Module.Dual ℝ E)) ⊆ polarFace ((fun y ↦ y - c) '' X) {v - c} ∧ H.rank = 2} =
      Nat.card {K : Face X // v ∈ (K : Set E) ∧ K.rank = 4} := by
  have hv' : v - c ∈ Set.extremePoints ℝ ((fun y ↦ y - c) '' X) := by
    have := extremePoints_image_of_injective (AffineEquiv.vaddConst ℝ c).symm.toAffineMap
      (AffineEquiv.vaddConst ℝ c).symm.injective X
    exact this ▸ ⟨v, hv, rfl⟩
  refine (natCard_rank_two_subset_polarFace_singleton (polytopeSet_sub hX c) (core_image_sub hc)
    h5 hv').trans ?_
  refine Nat.card_congr ((subEquiv X c).symm.toEquiv.subtypeEquiv fun K ↦ ?_)
  have h := rank_subEquiv c ((subEquiv X c).symm K)
  rw [OrderIso.apply_symm_apply] at h
  change v - c ∈ (K : Set E) ∧ K.rank = 4 ↔
    v ∈ ((subEquiv X c).symm K : Set E) ∧ ((subEquiv X c).symm K).rank = 4
  rw [← h]
  rfl

end KalaiD5
