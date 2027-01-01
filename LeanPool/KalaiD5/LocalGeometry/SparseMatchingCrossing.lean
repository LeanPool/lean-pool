/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LocalBounds
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Crossing pairs between two blocks of pairwise adjacent vertices

The assembly is `not_disjoint_of_natCard_facets_eq_nine` (`SparseMatchingNine.lean`); this file
holds the
crossing-pair arguments of Steps 3-6, split off to keep that file under the size limit.

A crossing pair of two disjoint vertex sets `VA`, `VB` is a pair `(x, y)` with `x ∈ VA`,
`y ∈ VB` and `[x, y]` an edge of `X`.
* `PolytopeSet.two_mul_ncard_crossing_add_le` (Step 4): if `VA`, `VB` are disjoint sets of four
  points, each set pairwise adjacent, they have `c` crossing pairs with `2 c + 24 ≤ 2 f₁(X)`. The
  ordered pairs of adjacent vertices number `2 f₁(X)` (`ncard_isEdge_pairs`); of these, the `12`
  ordered pairs of distinct points of `VA`, the `12` of `VB`, the crossing pairs and their
  reversals are pairwise different. With `f₁(X) = 20` this is the bound `c ≤ 8`; the
  equality `c = 8` (which also uses `V(X) = VA ∪ VB`) is not needed.
* `eight_lt_ncard_crossing` (Steps 3, 5 and 6): in the configuration of the case `r = 9` there are
  at least nine crossing pairs. Step 3 counts the sizes of `V(R) ∩ V(A)`, ..., so that the
  tetrahedra `R`, `S` give `7` crossing pairs; Step 5 adds the crossing pair `(y, b)` of the
  bipyramid `Z`; Step 6 shows that, with at most eight crossing pairs, one of `R`, `S` would have
  its four vertices in `Z`.

Steps 3-6 are proved in a symmetric form: the choice of `R` with `|V(R) ∩ V(A)| = 2`
is not made; the vertex `y ≠ a` of `Z` in `A` lies in one of `R`, `S`, and that one has its four
vertices in `Z`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- The ordered pairs of distinct points of a set of four points number `12`. -/
private theorem ncard_pairs_ne_of_ncard_eq_four {α : Type*} {S : Set α} (hS : S.ncard = 4) :
    {p : α × α | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}.ncard = 12 := by
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have h : {p : α × α | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} = S ×ˢ S \ (fun x ↦ (x, x)) '' S := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_sdiff, mem_prod, mem_image, Prod.mk.injEq, not_exists, not_and]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨⟨hx, hy⟩, fun z _ h1 h2 ↦ hxy (h1.symm.trans h2)⟩
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨hx, hy, fun hxy ↦ h x hx rfl hxy⟩
  have hadd := Set.ncard_sdiff_add_ncard_of_subset
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, hx⟩ : (fun x ↦ (x, x)) '' S ⊆ S ×ˢ S) (hfin.prod hfin)
  rw [Set.ncard_prod, Set.ncard_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), hS] at hadd
  rw [h]
  omega

/-- **Crossing pairs** (case `r = 9`, Step 4): let `VA`, `VB` be
disjoint sets of four points, any two distinct points of `VA` and any two distinct points of `VB`
spanning an edge of the polytope `X` (the vertex sets of two disjoint tetrahedral facets). The
crossing pairs `(x, y)` with `x ∈ VA`, `y ∈ VB` and `[x, y]` an edge of `X` number `c` with
`2 c + 24 ≤ 2 f₁(X)`: of the `2 f₁(X)` ordered pairs of adjacent vertices (`ncard_isEdge_pairs`),
`12` lie in `VA × VA`, `12` in `VB × VB`, and the crossing pairs and their reversals are `2 c`
more. -/
theorem two_mul_ncard_crossing_add_le (hX : PolytopeSet X) {VA VB : Set E} (hd : Disjoint VA VB)
    (hA : VA.ncard = 4) (hB : VB.ncard = 4) (hAe : ∀ x ∈ VA, ∀ y ∈ VA, x ≠ y → IsEdge X x y)
    (hBe : ∀ x ∈ VB, ∀ y ∈ VB, x ≠ y → IsEdge X x y) :
    2 * {p : E × E | p.1 ∈ VA ∧ p.2 ∈ VB ∧ IsEdge X p.1 p.2}.ncard + 24 ≤
      2 * Nat.card {K : Face X // K.rank = 2} := by
  set C := {p : E × E | p.1 ∈ VA ∧ p.2 ∈ VB ∧ IsEdge X p.1 p.2}
  set C' := {p : E × E | p.1 ∈ VB ∧ p.2 ∈ VA ∧ IsEdge X p.1 p.2}
  set OA := {p : E × E | p.1 ∈ VA ∧ p.2 ∈ VA ∧ p.1 ≠ p.2}
  set OB := {p : E × E | p.1 ∈ VB ∧ p.2 ∈ VB ∧ p.1 ≠ p.2}
  have hfA : VA.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hfB : VB.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hfC : C.Finite := (hfA.prod hfB).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hfC' : C'.Finite := (hfB.prod hfA).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hfOA : OA.Finite := (hfA.prod hfA).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hfOB : OB.Finite := (hfB.prod hfB).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hfE : {p : E × E | IsEdge X p.1 p.2}.Finite :=
    (hX.extremePoints_finite.prod hX.extremePoints_finite).subset fun p hp ↦
      ⟨hp.symm.mem_extremePoints_right, hp.mem_extremePoints_right⟩
  have hCC' : C'.ncard = C.ncard := by
    have : C' = Prod.swap '' C := by
      rw [Set.image_swap_eq_preimage_swap]
      ext ⟨x, y⟩
      exact ⟨fun ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩, fun ⟨hy, hx, h⟩ ↦ ⟨hx, hy, h.symm⟩⟩
    rw [this, Set.ncard_image_of_injective _ Prod.swap_injective]
  have hdA : ∀ {x}, x ∈ VA → x ∉ VB := fun hx hx' ↦ Set.disjoint_left.1 hd hx hx'
  have hsub : OA ∪ OB ∪ C ∪ C' ⊆ {p : E × E | IsEdge X p.1 p.2} := by
    rintro ⟨x, y⟩ (((⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩) | ⟨-, -, h⟩) | ⟨-, -, h⟩)
    exacts [hAe x hx y hy hxy, hBe x hx y hy hxy, h, h]
  have hle := Set.ncard_le_ncard hsub hfE
  rw [Set.ncard_union_eq _ ((hfOA.union hfOB).union hfC) hfC',
    Set.ncard_union_eq _ (hfOA.union hfOB) hfC, Set.ncard_union_eq _ hfOA hfOB,
    ncard_pairs_ne_of_ncard_eq_four hA, ncard_pairs_ne_of_ncard_eq_four hB, hCC',
    hX.ncard_isEdge_pairs] at hle
  · omega
  · exact Set.disjoint_left.2 fun p h1 h2 ↦ hdA h1.1 h2.1
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_left.2 fun p h1 h2 ↦ hdA h1.2.1 h2.2.1,
      Set.disjoint_left.2 fun p h1 h2 ↦ hdA h2.1 h1.1⟩
  · exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_left.2
      ⟨Set.disjoint_left.2 fun p h1 h2 ↦ hdA h1.1 h2.1,
        Set.disjoint_left.2 fun p h1 h2 ↦ hdA h2.2.1 h1.2.1⟩,
      Set.disjoint_left.2 fun p h1 h2 ↦ hdA h1.1 h2.1⟩

end PolytopeSet

/-- **Crossing pairs of the bipyramid** (case `r = 9`, Steps 3, 5
and 6, on vertex sets). Let `VX = VA ⊔ VB` (the vertex sets of the disjoint tetrahedra `A ∋ a`,
`B ∋ b`), `VR`, `VS` sets of four points of `VX` (the other two tetrahedra), each pairwise adjacent,
with `VR ∩ VS = {a}` and `b ∉ VR ∪ VS` and every point other than `a`, `b` in exactly one of them
(`hRS`), and `VZ ∋ a, b` a set of five points of `VX` (the bipyramid) whose pairs of distinct
points other than `{a, b}` are edges (`hZe`). If `VA ⊄ VR`, `VA ⊄ VS` and `VB, VR, VS ⊄ VZ` (for
distinct facets), there are more than eight crossing pairs `(x, y)`,
`x ∈ VA`, `y ∈ VB`.
Step 3: `|VR ∩ VA| + |VS ∩ VA| = 5` and `|VR ∩ VB| + |VS ∩ VB| = 3`, with `|VR ∩ VA|,
|VS ∩ VA| ≤ 3`; so the pairs in `(VR ∩ VA) × (VR ∩ VB)` and `(VS ∩ VA) × (VS ∩ VB)` are `7`
crossing pairs `P`. Step 5: `|VZ ∩ VB| ≤ 3`, and every `y ∈ VZ ∩ VA` other than `a` gives a
crossing pair `(y, b) ∉ P`; with at most eight, `VZ ∩ VA = {a, y}`. Step 6: then every crossing
pair `(y, y')` with `y' ∈ VZ ∩ VB`, `y' ≠ b` lies in `P`, so the one of `VR`, `VS` through `y`
contains `VZ \ {b}` and lies in `VZ`. -/
theorem eight_lt_ncard_crossing {VX VA VB VR VS VZ : Set E} {a b : E} (hfin : VX.Finite)
    (hU : VA ∪ VB = VX) (hd : Disjoint VA VB) (hA4 : VA.ncard = 4) (hB4 : VB.ncard = 4)
    (hR : VR ⊆ VX) (hS : VS ⊆ VX) (hZ : VZ ⊆ VX) (hR4 : VR.ncard = 4) (hS4 : VS.ncard = 4)
    (hZ5 : VZ.ncard = 5) (haA : a ∈ VA) (hbB : b ∈ VB) (haR : a ∈ VR) (haS : a ∈ VS)
    (hbR : b ∉ VR) (hbS : b ∉ VS) (haZ : a ∈ VZ) (hbZ : b ∈ VZ)
    (hRS : ∀ w ∈ VX, w ≠ a → w ≠ b → (w ∈ VR ↔ w ∉ VS))
    (hRe : ∀ x ∈ VR, ∀ y ∈ VR, x ≠ y → IsEdge X x y)
    (hSe : ∀ x ∈ VS, ∀ y ∈ VS, x ≠ y → IsEdge X x y)
    (hZe : ∀ x ∈ VZ, ∀ y ∈ VZ, x ≠ y → x ≠ a → x ≠ b → IsEdge X x y)
    (hAR : ¬ VA ⊆ VR) (hAS : ¬ VA ⊆ VS) (hBZ : ¬ VB ⊆ VZ) (hRZ : ¬ VR ⊆ VZ)
    (hSZ : ¬ VS ⊆ VZ) : 8 < {p : E × E | p.1 ∈ VA ∧ p.2 ∈ VB ∧ IsEdge X p.1 p.2}.ncard := by
  by_contra hc
  rw [not_lt] at hc
  set C := {p : E × E | p.1 ∈ VA ∧ p.2 ∈ VB ∧ IsEdge X p.1 p.2}
  have hfA : VA.Finite := hfin.subset (hU ▸ subset_union_left)
  have hfB : VB.Finite := hfin.subset (hU ▸ subset_union_right)
  have hfC : C.Finite := (hfA.prod hfB).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩
  have hfR := hfin.subset hR
  have hfS := hfin.subset hS
  have hdA : ∀ {x}, x ∈ VA → x ∉ VB := fun hx hx' ↦ Set.disjoint_left.1 hd hx hx'
  have hsplit : ∀ {T : Set E}, T ⊆ VX → (T ∩ VA).ncard + (T ∩ VB).ncard = T.ncard := by
    intro T hT
    rw [← Set.ncard_union_eq (hd.mono inter_subset_right inter_subset_right)
      ((hfin.subset hT).subset inter_subset_left) ((hfin.subset hT).subset inter_subset_left),
      ← Set.inter_union_distrib_left, Set.inter_eq_left.2 (hU ▸ hT)]
  have hRS1 : ∀ {w}, w ∈ VR → w ∈ VS → w = a := fun {w} hwR hwS ↦ by
    by_contra hwa
    exact (hRS w (hR hwR) hwa (fun h ↦ hbR (h ▸ hwR))).1 hwR hwS
  -- Step 3 (sizes)
  have hRsp := hsplit hR
  have hSsp := hsplit hS
  have hA5 : (VR ∩ VA).ncard + (VS ∩ VA).ncard ≤ 5 := by
    have h1 := Set.ncard_union_add_ncard_inter (VR ∩ VA) (VS ∩ VA)
      (hfR.subset inter_subset_left) (hfS.subset inter_subset_left)
    have h2 : (VR ∩ VA ∪ VS ∩ VA).ncard ≤ 4 :=
      hA4 ▸ Set.ncard_le_ncard (union_subset inter_subset_right inter_subset_right) hfA
    have h3 : (VR ∩ VA ∩ (VS ∩ VA)).ncard ≤ 1 := by
      have hsub : VR ∩ VA ∩ (VS ∩ VA) ⊆ {a} := fun w ⟨⟨hwR, _⟩, hwS, _⟩ ↦ hRS1 hwR hwS
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton a)).trans (Set.ncard_singleton a).le
    omega
  have hB3 : (VR ∩ VB).ncard + (VS ∩ VB).ncard ≤ 3 := by
    have hdisj : Disjoint (VR ∩ VB) (VS ∩ VB) :=
      Set.disjoint_left.2 fun w ⟨hwR, hwB⟩ ⟨hwS, _⟩ ↦ hdA (hRS1 hwR hwS ▸ haA) hwB
    rw [← Set.ncard_union_eq hdisj (hfR.subset inter_subset_left) (hfS.subset inter_subset_left)]
    have hsub : VR ∩ VB ∪ VS ∩ VB ⊆ VB \ {b} := union_subset
      (fun w ⟨hwR, hwB⟩ ↦ ⟨hwB, fun h ↦ hbR ((Set.mem_singleton_iff.1 h) ▸ hwR)⟩)
      (fun w ⟨hwS, hwB⟩ ↦ ⟨hwB, fun h ↦ hbS ((Set.mem_singleton_iff.1 h) ▸ hwS)⟩)
    have h := Set.ncard_le_ncard hsub (hfB.subset sdiff_subset)
    have h' := Set.ncard_sdiff_singleton_add_one hbB hfB
    omega
  have hleA : ∀ {T : Set E}, ¬ VA ⊆ T → (T ∩ VA).ncard ≤ 3 := fun {T} hT ↦ by
    by_contra h
    exact hT ((Set.eq_of_subset_of_ncard_le (inter_subset_right : T ∩ VA ⊆ VA) (by omega)
      hfA) ▸ inter_subset_left)
  have hRA := hleA hAR
  have hSA := hleA hAS
  -- the edges of `R` and of `S` give seven crossing pairs
  set P := (VR ∩ VA) ×ˢ (VR ∩ VB) ∪ (VS ∩ VA) ×ˢ (VS ∩ VB)
  have hfP : P.Finite := ((hfR.subset inter_subset_left).prod (hfR.subset inter_subset_left)).union
    ((hfS.subset inter_subset_left).prod (hfS.subset inter_subset_left))
  have hP7 : P.ncard = 7 := by
    have hdisj : Disjoint ((VR ∩ VA) ×ˢ (VR ∩ VB)) ((VS ∩ VA) ×ˢ (VS ∩ VB)) :=
      Set.disjoint_left.2 fun p ⟨_, hR', hB'⟩ ⟨_, hS', _⟩ ↦ hdA (hRS1 hR' hS' ▸ haA) hB'
    rw [Set.ncard_union_eq hdisj
      ((hfR.subset inter_subset_left).prod (hfR.subset inter_subset_left))
      ((hfS.subset inter_subset_left).prod (hfS.subset inter_subset_left)),
      Set.ncard_prod, Set.ncard_prod]
    rcases (by omega : ((VR ∩ VA).ncard = 2 ∧ (VR ∩ VB).ncard = 2 ∧ (VS ∩ VA).ncard = 3 ∧
        (VS ∩ VB).ncard = 1) ∨ ((VR ∩ VA).ncard = 3 ∧ (VR ∩ VB).ncard = 1 ∧
        (VS ∩ VA).ncard = 2 ∧ (VS ∩ VB).ncard = 2)) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rw [h1, h2, h3, h4]
  have hPC : P ⊆ C := by
    rintro ⟨x, y⟩ (⟨⟨hxR, hxA⟩, hyR, hyB⟩ | ⟨⟨hxS, hxA⟩, hyS, hyB⟩)
    · exact ⟨hxA, hyB, hRe x hxR y hyR fun h ↦ hdA hxA (h ▸ hyB)⟩
    · exact ⟨hxA, hyB, hSe x hxS y hyS fun h ↦ hdA hxA (h ▸ hyB)⟩
  -- Step 5 (the bipyramid): the crossing pairs `(y, b)`
  have hZsp := hsplit hZ
  have hZB : (VZ ∩ VB).ncard ≤ 3 := by
    by_contra h
    exact hBZ ((Set.eq_of_subset_of_ncard_le (inter_subset_right : VZ ∩ VB ⊆ VB) (by omega)
      hfB) ▸ inter_subset_left)
  set D := ((VZ ∩ VA) \ {a}) ×ˢ ({b} : Set E)
  have hfD : D.Finite := ((hfin.subset hZ).subset (sdiff_subset.trans inter_subset_left)).prod
    (Set.finite_singleton b)
  have haZA : a ∈ VZ ∩ VA := ⟨haZ, haA⟩
  have hfZA : (VZ ∩ VA).Finite := (hfin.subset hZ).subset inter_subset_left
  have hD : D.ncard + 1 = (VZ ∩ VA).ncard := by
    rw [Set.ncard_prod, Set.ncard_singleton, mul_one, Set.ncard_sdiff_singleton_add_one haZA hfZA]
  have hDC : D ⊆ C := by
    rintro ⟨y, b'⟩ ⟨⟨⟨hyZ, hyA⟩, hya⟩, hb'⟩
    rw [Set.mem_singleton_iff] at hb'
    subst hb'
    exact ⟨hyA, hbB, hZe y hyZ b' hbZ (fun h ↦ hdA hyA (h ▸ hbB)) hya
      (fun h ↦ hdA hyA (h ▸ hbB))⟩
  have hPD : Disjoint P D := Set.disjoint_left.2 fun p hp hpD ↦ by
    have hp2 : p.2 = b := hpD.2
    rcases hp with ⟨_, hR', _⟩ | ⟨_, hS', _⟩
    · exact hbR (hp2 ▸ hR')
    · exact hbS (hp2 ▸ hS')
  have hPDc := Set.ncard_le_ncard (union_subset hPC hDC) hfC
  rw [Set.ncard_union_eq hPD hfP hfD, hP7] at hPDc
  obtain ⟨y, hy⟩ : ∃ y, (VZ ∩ VA) \ {a} = {y} :=
    Set.ncard_eq_one.1 (by have := Set.ncard_sdiff_singleton_add_one haZA hfZA; omega)
  obtain ⟨⟨hyZ, hyA⟩, hya⟩ : y ∈ (VZ ∩ VA) \ {a} := by rw [hy]; exact Set.mem_singleton y
  have hyb : y ≠ b := fun h ↦ hdA hyA (h ▸ hbB)
  -- Step 6 (conclusion): the crossing pairs `(y, y')` lie in `P`
  have hyP : ∀ y' ∈ VZ, y' ∈ VB → y' ≠ b → (y, y') ∈ P := by
    intro y' hy'Z hy'B hy'b
    by_contra hn
    have hsub : insert (y, y') (P ∪ D) ⊆ C := insert_subset
      ⟨hyA, hy'B, hZe y hyZ y' hy'Z (fun h ↦ hdA hyA (h ▸ hy'B)) hya hyb⟩ (union_subset hPC hDC)
    have := Set.ncard_le_ncard hsub hfC
    rw [Set.ncard_insert_of_notMem (s := P ∪ D) (fun h ↦ h.elim hn fun h ↦ hy'b h.2)
      (hfP.union hfD),
      Set.ncard_union_eq hPD hfP hfD, hP7] at this
    omega
  have key : ∀ {T : Set E}, T.ncard = 4 → a ∈ T → y ∈ T →
      (∀ y' ∈ VZ, y' ∈ VB → y' ≠ b → y' ∈ T) → T ⊆ VZ := by
    intro T hT4 haT hyT hT
    have hsub : VZ \ {b} ⊆ T := by
      rintro w ⟨hwZ, hwb⟩
      rcases (hU ▸ hZ hwZ : w ∈ VA ∪ VB) with hwA | hwB
      · by_cases hwa : w = a
        · exact hwa ▸ haT
        · have hw : w ∈ (VZ ∩ VA) \ {a} := ⟨⟨hwZ, hwA⟩, hwa⟩
          rw [hy, Set.mem_singleton_iff] at hw
          exact hw ▸ hyT
      · exact hT w hwZ hwB hwb
    have heq := Set.eq_of_subset_of_ncard_le hsub
      (by have := Set.ncard_sdiff_singleton_add_one hbZ (hfin.subset hZ); omega)
      (Set.finite_of_ncard_ne_zero (by omega))
    exact heq ▸ sdiff_subset
  have hyX : y ∈ VX := hZ hyZ
  by_cases hyR : y ∈ VR
  · have hyS : y ∉ VS := (hRS y hyX hya hyb).1 hyR
    refine hRZ (key hR4 haR hyR fun y' hy'Z hy'B hy'b ↦ ?_)
    rcases hyP y' hy'Z hy'B hy'b with ⟨_, hy'R, _⟩ | ⟨⟨hyS', _⟩, _⟩
    · exact hy'R
    · exact absurd hyS' hyS
  · have hyS : y ∈ VS := by have := hRS y hyX hya hyb; tauto
    refine hSZ (key hS4 haS hyS fun y' hy'Z hy'B hy'b ↦ ?_)
    rcases hyP y' hy'Z hy'B hy'b with ⟨⟨hyR', _⟩, _⟩ | ⟨_, hy'S, _⟩
    · exact absurd hyR' hyR
    · exact hy'S

end KalaiD5
