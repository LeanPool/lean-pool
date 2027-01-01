/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Facet
public import LeanPool.KalaiD5.Geometry.FaceInterval
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv

/-!
# Combinatorial equivalence and the models

`X` and `Y` are combinatorially equivalent (`CombEquiv X Y`) if their face posets, geometric faces
including `∅` and the set itself, are order isomorphic. The models are actual sets in concrete
spaces: `simplexModel n`, `pyrModel h B`, `triangleModel` and `bipyrModel`; products are mathlib's
`×ˢ` with no new definition.

* (a) `CombEquiv.refl`, `CombEquiv.symm`, `CombEquiv.trans`.
* (b) `Face.rank_orderIso_apply`: an order isomorphism of face posets of polytopes preserves rank.
  For polytopes, `G ⋖ H` iff `G < H` and `rk H = rk G + 1` (`Face.covBy_iff_rank_eq_add_one`):
  ranks increase strictly (`Face.rank_strictMono`), and if `rk H ≥ rk G + 2` a facet of `H` above
  `G` (`Face.exists_le_rank_eq_finrank`) lies strictly between. The empty face is the bottom, so
  induction on rank, going down to a facet, proves the claim. Hence
  `CombEquiv.natCard_rank_eq`.
* (c) `combEquiv_image_of_injective`: an injective affine map `φ` gives `Face X ≃o Face (φ '' X)`,
  `G ↦ φ '' G` (`Face.mapOfInjective`).
* (e) `combEquiv_polar_iff` and `CombEquiv.polar_iff`, from `polarFaceEquiv` and `OrderIso.dual`.

Also the bridge `simplexModel_eq_closedInterior` to mathlib's `Affine.Simplex`.

Everything here is general: no reference to the dimension-five ambient space.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `X` and `Y` are combinatorially equivalent: their face posets are order isomorphic. -/
def CombEquiv {F : Type*} [AddCommGroup F] [Module ℝ F] (X : Set E) (Y : Set F) : Prop :=
  Nonempty (Face X ≃o Face Y)

/-- The standard `n`-simplex `conv {e₀, …, eₙ}` in `Fin (n + 1) → ℝ`. -/
noncomputable def simplexModel (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ (Set.range fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ))

/-- The `h`-fold pyramid over `B ⊆ V`: `B × {0}` and the `h` apices `(0, e_j)`. -/
noncomputable def pyrModel {V : Type*} [AddCommGroup V] [Module ℝ V] (h : ℕ) (B : Set V) :
    Set (V × (Fin h → ℝ)) :=
  convexHull ℝ ((fun x ↦ (x, (0 : Fin h → ℝ))) '' B ∪
    Set.range fun j : Fin h ↦ ((0 : V), (Pi.single j 1 : Fin h → ℝ)))

/-- The centred triangle in `Fin 2 → ℝ`. -/
noncomputable def triangleModel : Set (Fin 2 → ℝ) :=
  convexHull ℝ {![1, 0], ![0, 1], ![-1, -1]}

/-- The triangular bipyramid: the free sum of the centred triangle and `[-1, 1]`. -/
noncomputable def bipyrModel : Set ((Fin 2 → ℝ) × ℝ) :=
  convexHull ℝ ((triangleModel ×ˢ {0}) ∪ ({0} ×ˢ Icc (-1) 1))

end Defs

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-! ### (a) An equivalence relation -/

namespace CombEquiv

/-- Combinatorial equivalence is reflexive. -/
theorem refl (X : Set E) : CombEquiv X X :=
  ⟨OrderIso.refl _⟩

/-- Combinatorial equivalence is symmetric. -/
theorem symm {X : Set E} {Y : Set F} (h : CombEquiv X Y) : CombEquiv Y X :=
  h.map OrderIso.symm

/-- Combinatorial equivalence is transitive. -/
theorem trans {X : Set E} {Y : Set F} {Z : Set G} (h₁ : CombEquiv X Y) (h₂ : CombEquiv Y Z) :
    CombEquiv X Z :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

end CombEquiv

/-! ### (b) Rank preservation -/

namespace Face

/-- In the face poset of a polytope, `H` covers `G` iff `G < H` and `rk H = rk G + 1`. -/
theorem covBy_iff_rank_eq_add_one {X : Set E} (hX : PolytopeSet X) {K L : Face X} :
    K ⋖ L ↔ K < L ∧ L.rank = K.rank + 1 := by
  have hmono := rank_strictMono hX
  refine ⟨fun h ↦ ⟨h.lt, ?_⟩, fun ⟨hlt, hrk⟩ ↦ ⟨hlt, fun M hKM hML ↦ ?_⟩⟩
  · have hlt := hmono h.lt
    by_contra hne
    -- A facet of `L` containing `K` lies strictly between `K` and `L`.
    have hL : PolytopeSet (L : Set E) := L.isFaceOf.polytopeSet hX
    have hLne : (L : Set E).Nonempty := by
      rw [← ne_empty_iff_nonempty, Ne, ← rank_eq_zero_iff]
      omega
    obtain ⟨M', hKM', hM'⟩ := exists_le_rank_eq_finrank hL
      ⟨K, K.isFaceOf.of_subset L.isFaceOf h.lt.le⟩ fun hKL ↦ h.lt.ne (SetLike.coe_injective hKL)
    set M : Face X := L.ofFace M'
    have hLrk := rank_eq_finrank_vectorSpan_add_one L hLne
    have hMrk : M.rank = M'.rank := rank_eq_of_coe_eq rfl
    have hKM : K ≤ M := hKM'
    have hML : M ≤ L := M'.isFaceOf.isExtreme.subset
    have hKM'' : K < M := lt_of_le_of_ne hKM fun hKM ↦ by rw [← hKM] at hMrk; omega
    have hML' : M < L := lt_of_le_of_ne hML fun hML ↦ by rw [hML] at hMrk; omega
    exact h.2 hKM'' hML'
  · have := hmono hKM
    have := hmono hML
    omega

/-- In a polytope, every nonempty face `L` covers a face of rank `rk L - 1`: a facet of `L`. -/
theorem exists_covBy_rank_add_one {X : Set E} (hX : PolytopeSet X) {L : Face X} {n : ℕ}
    (hL : L.rank = n + 1) : ∃ K : Face X, K ⋖ L ∧ K.rank = n := by
  have hLne : (L : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← rank_eq_zero_iff]
    omega
  have hL : PolytopeSet (L : Set E) := L.isFaceOf.polytopeSet hX
  obtain ⟨K', -, hK'⟩ := exists_le_rank_eq_finrank hL ⟨∅, IsFaceOf.empty⟩
    fun h ↦ hLne.ne_empty h.symm
  set K : Face X := L.ofFace K'
  have hKrk : K.rank = n := by
    rw [rank_eq_of_coe_eq (show (K : Set E) = K' from rfl), hK']
    have := rank_eq_finrank_vectorSpan_add_one L hLne
    omega
  have hKL : K ≤ L := K'.isFaceOf.isExtreme.subset
  refine ⟨K, (covBy_iff_rank_eq_add_one hX).2 ⟨lt_of_le_of_ne hKL fun h ↦ ?_, by omega⟩, hKrk⟩
  rw [h] at hKrk
  omega

/-- An order isomorphism between the face posets of two polytopes
preserves rank. -/
theorem rank_orderIso_apply {X : Set E} {Y : Set F} (hX : PolytopeSet X) (hY : PolytopeSet Y)
    (e : Face X ≃o Face Y) (G : Face X) : (e G).rank = G.rank := by
  induction hn : G.rank generalizing G with
  | zero =>
    -- The empty face is the bottom of both face posets.
    rw [rank_eq_zero_iff] at hn ⊢
    have hle : G ≤ e.symm ⟨∅, IsFaceOf.empty⟩ := show (G : Set E) ⊆ _ by
      rw [hn]
      exact empty_subset _
    have := e.monotone hle
    rw [e.apply_symm_apply] at this
    exact subset_empty_iff.1 this
  | succ n ih =>
    obtain ⟨K, hKG, hK⟩ := exists_covBy_rank_add_one hX hn
    have h := (covBy_iff_rank_eq_add_one hY).1 ((apply_covBy_apply_iff e).2 hKG)
    rw [h.2, ih K hK]

end Face

/-- Combinatorially equivalent polytopes have the same number of faces
of each rank. -/
theorem CombEquiv.natCard_rank_eq {X : Set E} {Y : Set F} (hX : PolytopeSet X)
    (hY : PolytopeSet Y) (h : CombEquiv X Y) (k : ℕ) :
    Nat.card {G : Face X // G.rank = k} = Nat.card {G : Face Y // G.rank = k} := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun G ↦ by
    rw [← Face.rank_orderIso_apply hX hY e G]
    rfl)

/-! ### (c) Transport under injective affine maps -/

/-- The order isomorphism `Face X ≃o Face (φ '' X)`, `G ↦ φ '' G`, for an injective affine map
`φ`; its inverse is `H ↦ φ ⁻¹' H`. -/
def Face.mapOfInjective (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) (X : Set E) :
    Face X ≃o Face (φ '' X) where
  toFun G := ⟨φ '' (G : Set E), (isFaceOf_image_iff_of_injective φ hφ).2 G.isFaceOf⟩
  invFun H := ⟨φ ⁻¹' (H : Set F), (IsFaceOf.preimage_of_injective φ hφ H.isFaceOf).1⟩
  left_inv G := SetLike.coe_injective (hφ.preimage_image _)
  right_inv H := SetLike.coe_injective (IsFaceOf.preimage_of_injective φ hφ H.isFaceOf).2
  map_rel_iff' {G H} := by
    change φ '' (G : Set E) ⊆ φ '' (H : Set E) ↔ (G : Set E) ⊆ H
    exact image_subset_image_iff hφ

/-- The carrier of `Face.mapOfInjective φ hφ X G` is `φ '' G`. -/
@[simp]
theorem Face.coe_mapOfInjective (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) (X : Set E)
    (G : Face X) : ((Face.mapOfInjective φ hφ X G : Face (φ '' X)) : Set F) = φ '' (G : Set E) :=
  rfl

/-- The image of `X` under an injective affine map is combinatorially
equivalent to `X`. This covers affine equivalences and translations. -/
theorem combEquiv_image_of_injective (φ : E →ᵃ[ℝ] F) (hφ : Function.Injective φ) (X : Set E) :
    CombEquiv X (φ '' X) :=
  ⟨Face.mapOfInjective φ hφ X⟩

/-- For the point reflection `x ↦ -x`: if `G` has type `M`, so has
`-G`. Negation is an injective linear map. -/
theorem combEquiv_neg {G : Set E} {M : Set F} (h : CombEquiv G M) : CombEquiv (-G) M := by
  rw [← Set.image_neg_eq_neg]
  exact (combEquiv_image_of_injective (LinearEquiv.neg ℝ (M := E)).toLinearMap.toAffineMap
    neg_injective _).symm.trans h

/-! ### The standard simplex as an `Affine.Simplex` -/

/-- The bridge to mathlib's `Affine.Simplex`: `simplexModel n` is the closed interior of the
simplex whose points are the standard basis vectors. -/
theorem simplexModel_eq_closedInterior (n : ℕ) :
    ∃ s : Affine.Simplex ℝ (Fin (n + 1) → ℝ) n, simplexModel n = s.closedInterior := by
  refine ⟨⟨fun i ↦ Pi.single i 1, ?_⟩, ?_⟩
  · convert (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent ℝ using 1
    ext i : 1
    exact (Pi.basisFun_apply ℝ (Fin (n + 1)) i).symm
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    rfl

/-! ### (e) Polar form -/

/-- For a polytope `X` with core point `0` in a finite-dimensional
space, `X°` has type `M` iff `Face X` is order isomorphic to the order dual of `Face M`. -/
theorem combEquiv_polar_iff [FiniteDimensional ℝ E] {X : Set E} {M : Set F} (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) :
    CombEquiv (polar X) M ↔ Nonempty (Face X ≃o (Face M)ᵒᵈ) :=
  ⟨fun ⟨e⟩ ↦ ⟨(polarFaceEquiv hX h0).trans (OrderIso.dual e)⟩,
    fun ⟨e⟩ ↦ ⟨(OrderIso.dualDual _).trans <|
      (OrderIso.dual ((polarFaceEquiv hX h0).symm.trans e)).trans (OrderIso.dualDual _).symm⟩⟩

/-- Polytopes with core point `0` in finite-dimensional spaces are
combinatorially equivalent iff their polars are. -/
theorem CombEquiv.polar_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {X : Set E}
    {Y : Set F} (hX : PolytopeSet X) (hX0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X)
    (hY : PolytopeSet Y) (hY0 : ∀ y : F, ∃ t : ℝ, 0 < t ∧ t • y ∈ Y) :
    CombEquiv (polar X) (polar Y) ↔ CombEquiv X Y := by
  rw [combEquiv_polar_iff hX hX0]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans (polarFaceEquiv hY hY0).symm⟩,
    fun ⟨e⟩ ↦ ⟨e.trans (polarFaceEquiv hY hY0)⟩⟩

end KalaiD5
