/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.IncidenceLabels
public import LeanPool.KalaiD5.Geometry.Stacking.CombEquiv
public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarPolytope
public import LeanPool.KalaiD5.Counting.LowDimEuler

/-!
# The vertex facets of a polytope of polar type

Let `X` be a polytope of dimension `4` and `Y` a polytope with core point `0` in a
finite-dimensional real vector space `V` such that `X` is combinatorially equivalent to the polar
`Y°` (`CombEquiv X (polar Y)`). Given an order isomorphism `ψ : Face X ≃o Face (Y°)`, the map
`D K = (polarFaceEquiv hY h0).symm (toDual (ψ K))` is an inclusion-reversing bijection
`Face X → Face Y` with `rk K + rk (D K) = 5`. The proof of
`KalaiD5/LocalGeometry/IntrinsicPolarFacets.lean`, with `D` in place of the polar face map,
then gives:

* `PolytopeSet.exists_vertexFacets_of_combEquiv_polar`: `finrank ℝ (vectorSpan ℝ Y) = 4`
  (a conclusion), `f_0(Y) = f_3(X)`, `f_1(Y) = f_2(X)`; `w ↦ Φ w` is a bijection from the vertices
  of `X` onto the facets of `Y`; and `(f_0, f_1, f_2)(Φ w) = (β_w + 4, α_w + β_w + 6, α_w + 4)`.

The existential is over `Φ` only (a choice of `D`); the statement holds for every `Y`, `hY`, `h0`,
`hXY`. The face lattices are compared through the bijection `D`; the faces of the face `Φ w` come
from `Face.natCard_rank_eq`, its vertices from `natCard_rank_eq_one`, and the faces of
rank `3` through `w` from `natCard_twoFaces_mem_eq`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- **the vertex facets of a polytope of polar type.** Let `X` be a
polytope of dimension `4` and `Y` a polytope with core point `0` in a finite-dimensional real vector
space `V`, with `X` combinatorially equivalent to the polar `Y°`. Then `Y` has dimension `4`;
`f_0(Y) = f_3(X)` and `f_1(Y) = f_2(X)`; and there is a map `Φ` from the vertices of `X` onto the
facets (faces of rank `4`) of `Y`, injective on the vertices, such that for a vertex `w` the facet
`Φ w` has `β_w + 4` vertices, `α_w + β_w + 6` faces of rank `2`, and `α_w + 4` faces of rank `3`.

The map is `Φ w = D {w}` for the inclusion-reversing bijection `D K = (polarFaceEquiv hY h0).symm
(toDual (ψ K))`, `ψ` being the order isomorphism of `hXY`, and `Φ w = ∅` for `w` not a vertex. -/
theorem exists_vertexFacets_of_combEquiv_polar (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Y : Set V} (hY : PolytopeSet Y)
    (h0 : ∀ ℓ : V, ∃ t : ℝ, 0 < t ∧ t • ℓ ∈ Y) (hXY : CombEquiv X (polar Y)) :
    ∃ Φ : E → Face Y,
      finrank ℝ (vectorSpan ℝ Y) = 4
      ∧ (extremePoints ℝ Y).ncard = Nat.card {K : Face X // K.rank = 4}
      ∧ Nat.card {K : Face Y // K.rank = 2} = Nat.card {K : Face X // K.rank = 3}
      ∧ (∀ G : Face Y, G.rank = 4 → ∃ w ∈ extremePoints ℝ X, Φ w = G)
      ∧ (∀ w ∈ extremePoints ℝ X, ∀ w' ∈ extremePoints ℝ X, Φ w = Φ w' → w = w')
      ∧ ∀ w ∈ extremePoints ℝ X,
          (Φ w).rank = 4
          ∧ ((extremePoints ℝ (Φ w : Set V)).ncard : ℤ) = facetExcess X w + 4
          ∧ (Nat.card {K : Face (Φ w : Set V) // K.rank = 2} : ℤ) =
              degreeExcess X w + facetExcess X w + 6
          ∧ (Nat.card {K : Face (Φ w : Set V) // K.rank = 3} : ℤ) =
              degreeExcess X w + 4 := by
  classical
  obtain ⟨ψ⟩ := hXY
  have hpolY : PolytopeSet (polar Y) := hY.polytopeSet_polar h0
  -- the dimensions
  have hV : finrank ℝ V = 4 := by
    have h := (finrank_vectorSpan_eq_of_orderIso hX hpolY ⟨0, zero_mem_polar Y⟩ ψ).2
    rw [vectorSpan_eq_top_of_core hY.core_polar, finrank_top, Subspace.dual_finrank_eq, h4] at h
    exact h.symm
  set P := polarFaceEquiv hY h0 with hP
  -- the inclusion-reversing bijection `D : Face X → Face Y`
  let Dequiv : Face X ≃ Face Y :=
    ψ.toEquiv.trans (OrderDual.toDual.trans P.symm.toEquiv)
  let D : Face X → Face Y := Dequiv
  have hDle : ∀ K L : Face X, D K ≤ D L ↔ L ≤ K := fun K L ↦ by
    change P.symm (OrderDual.toDual (ψ K)) ≤ P.symm (OrderDual.toDual (ψ L)) ↔ _
    rw [P.symm.le_iff_le, OrderDual.toDual_le_toDual, ψ.le_iff_le]
  have hDrank : ∀ K, (D K).rank + K.rank = 5 := fun K ↦ by
    have h := rank_add_rank_polarFaceEquiv hY h0 (D K)
    have hψ : P (D K) = OrderDual.toDual (ψ K) := P.apply_symm_apply _
    rw [hψ, OrderDual.ofDual_toDual, Face.rank_orderIso_apply hX hpolY ψ K] at h
    omega
  -- rank counts of the faces of `Y`
  have hrk : ∀ {j k : ℕ}, j + k = 5 →
      Nat.card {H : Face Y // H.rank = k} = Nat.card {G : Face X // G.rank = j} :=
    fun {j k} hjk ↦ (Nat.card_congr (Dequiv.subtypeEquiv fun G ↦ by
      have : (Dequiv G).rank + G.rank = 5 := hDrank G
      constructor <;> intro h <;> omega)).symm
  -- interval counts of `Y`, in terms of the faces of `X`
  have hint : ∀ (K₀ : Face X) {j k : ℕ}, j + k = 5 →
      Nat.card {H : Face Y // H ≤ D K₀ ∧ H.rank = k} =
        Nat.card {G : Face X // K₀ ≤ G ∧ G.rank = j} :=
    fun K₀ {j k} hjk ↦ (Nat.card_congr (Dequiv.subtypeEquiv fun G ↦ by
      have := hDrank G
      rw [show Dequiv G = D G from rfl, hDle]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩)).symm
  -- the faces of the face `D K₀`, counted inside `Y`
  have hfaces : ∀ (K₀ : Face X) (n : ℕ),
      Nat.card {K : Face (D K₀ : Set V) // K.rank = n} =
        Nat.card {H : Face Y // H ≤ D K₀ ∧ H.rank = n} := fun K₀ n ↦
    Face.natCard_rank_eq (D K₀) n
  -- vertices of `D K₀`
  have hverts : ∀ K₀ : Face X, (extremePoints ℝ (D K₀ : Set V)).ncard =
      Nat.card {G : Face X // K₀ ≤ G ∧ G.rank = 4} := fun K₀ ↦ by
    have hpol : PolytopeSet (D K₀ : Set V) := (D K₀).isFaceOf.polytopeSet hY
    rw [← hpol.natCard_rank_eq_one, hfaces]
    exact hint K₀ (j := 4) (k := 1) (by omega)
  -- the faces of rank `j` through the vertex `w`
  have hmem : ∀ (w : E) (hw : w ∈ extremePoints ℝ X) (j : ℕ),
      Nat.card {G : Face X // Face.ofExtremePoint hw ≤ G ∧ G.rank = j} =
        Nat.card {G : Face X // G.rank = j ∧ w ∈ (G : Set E)} := fun w hw j ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun G ↦ by
      rw [Face.ofExtremePoint_le_iff, and_comm])
  -- the vertex facet
  let Φ : E → Face Y := fun w ↦
    if hw : w ∈ extremePoints ℝ X then D (Face.ofExtremePoint hw) else ⟨∅, IsFaceOf.empty⟩
  have hΦ : ∀ (w : E) (hw : w ∈ extremePoints ℝ X), Φ w = D (Face.ofExtremePoint hw) :=
    fun w hw ↦ by simp [Φ, hw]
  have hvrank : ∀ (w : E) (hw : w ∈ extremePoints ℝ X), (Face.ofExtremePoint hw).rank = 1 :=
    fun w hw ↦ Face.rank_ofExtremePoint hw
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vectorSpan_eq_top_of_core h0, finrank_top, hV]
  · rw [← hY.natCard_rank_eq_one]
    exact hrk (j := 4) (k := 1) (by omega)
  · exact hrk (j := 3) (k := 2) (by omega)
  · intro H hH
    obtain ⟨K, rfl⟩ := Dequiv.surjective H
    have hK : K.rank = 1 := by
      have h := hDrank K
      have hH' : (D K).rank = 4 := hH
      omega
    obtain ⟨v, hv, hKv⟩ := (Face.rank_eq_one_iff hX K).1 hK
    refine ⟨v, hv, ?_⟩
    rw [hΦ v hv]
    congr 1
    exact SetLike.coe_injective hKv.symm
  · intro w hw w' hw' h
    rw [hΦ w hw, hΦ w' hw'] at h
    have := Dequiv.injective h
    exact singleton_eq_singleton_iff.1 (congrArg (fun G : Face X ↦ (G : Set E)) this)
  · intro w hw
    have hn : ∀ n, Nat.card {K : Face (Φ w : Set V) // K.rank = n} =
        Nat.card {H : Face Y // H ≤ D (Face.ofExtremePoint hw) ∧ H.rank = n} := by
      intro n
      rw [hΦ w hw]
      exact hfaces _ n
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hDrank (Face.ofExtremePoint hw)
      rw [hΦ w hw]
      have := hvrank w hw
      omega
    · rw [hΦ w hw, hverts, hmem w hw 4, facetExcess]
      ring
    · rw [hn 2, hint _ (j := 3) (k := 2) (by omega), hmem w hw 3,
        hX.natCard_twoFaces_mem_eq h4 hw]
    · rw [hn 3, hint _ (j := 2) (k := 3) (by omega), hmem w hw 2, degreeExcess]
      ring

end PolytopeSet

end KalaiD5
