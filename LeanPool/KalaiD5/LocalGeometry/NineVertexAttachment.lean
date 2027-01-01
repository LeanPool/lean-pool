/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.LowDimEuler
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.Geometry.CombModelCounts
public import LeanPool.KalaiD5.Geometry.DPlusTwo
public import LeanPool.KalaiD5.Geometry.SimplexProductType
public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.UnstackFacets
public import LeanPool.KalaiD5.LocalGeometry.SimpleTetrahedron
public import LeanPool.KalaiD5.LocalGeometry.TypeARidges

/-!
# The nine-vertex attachment

Let `X` be a four-polytope with `f_0(X) = 9`, `u = charge X = 2` and `z = flagDefect X = 6`.
* `PolytopeSet.signature_of_nine_of_flagDefect_eq_six` (a): `(v, e, g) = (4, 4, 0)`, the signature
  `H₆`.
* `PolytopeSet.exists_isStacking_typeA_of_nine` (b): `X` is a stacking (`IsStacking`) on a polytope
  `Y` of type `A = Δ₃ × Δ₁`.
* `PolytopeSet.natCard_facets_of_nine`, `natCard_tetrahedra_of_nine`, `natCard_prisms_of_nine`
  (c): `X` has `9` facets, `5` of type `Δ₃` and `4` of type `Δ₂ × Δ₁`.
* `CombEquiv.combEquiv_prism_of_typeA` (d): a facet with six vertices of a polytope of type `A` has
  type `Δ₂ × Δ₁`.

Route (Steps 1-5). The cut `(g, δ)` of the charge two cut theorem has two simple pieces with a
tetrahedral facet, so each is `Δ₄` or `A` with `5` or `8` vertices;
the vertex counts add up to `13`, so after replacing `(g, δ)` by `(-g, -δ)` the pieces are `Δ₄`
(above) and `A` (below). Signature additivity gives (a). The unique vertex `w` above `{g = δ}`
is simple and every facet through it is a simplex, so `isStacking_of_simple_vertex` unstacks it,
onto `conv (V(X) \ {w}) = X ∩ {g ≤ δ}`, of type `A` (b). The facet census (c) uses only the
stacking and the type: the facets of the stacking are those of `Y` other than `G` and simplices
through `w` (`IsStacking.rank_eq_finrank_iff`, `IsStacking.exists_simplex_of_facet_mem`). The
helper (d) is the argument of the packing theorem (f): Euler's relation and the incidence count for
the
`3`-polytope `R` give five facets, and the d plus two lemma with the vertex count gives `Δ₂ × Δ₁`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-! ### Helpers -/

/-- Combinatorially equivalent polytopes have the same number of vertices. -/
private theorem ncard_extremePoints_eq_of_combEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {Y : Set F} (hX : PolytopeSet X) (hY : PolytopeSet Y) (h : CombEquiv X Y) :
    (extremePoints ℝ X).ncard = (extremePoints ℝ Y).ncard := by
  rw [← hX.natCard_rank_eq_one, ← hY.natCard_rank_eq_one]
  exact h.natCard_rank_eq hX hY 1

/-- An affine `m`-simplex has dimension `m`. -/
private theorem finrank_vectorSpan_closedInterior {m : ℕ} (s : Affine.Simplex ℝ E m) :
    finrank ℝ (vectorSpan ℝ s.closedInterior) = m := by
  rw [← s.convexHull_eq_closedInterior, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin _)]

/-- An affine `m`-simplex has `m + 1` vertices. -/
private theorem ncard_extremePoints_closedInterior {m : ℕ} (s : Affine.Simplex ℝ E m) :
    (extremePoints ℝ s.closedInterior).ncard = m + 1 := by
  have hfr := finrank_vectorSpan_closedInterior s
  have hge := (polytopeSet_closedInterior s).finrank_vectorSpan_add_one_le_ncard
    ⟨s.points 0, s.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  rw [hfr] at hge
  refine le_antisymm ?_ hge
  calc (extremePoints ℝ s.closedInterior).ncard ≤ (range s.points).ncard :=
        ncard_le_ncard (s.convexHull_eq_closedInterior ▸ extremePoints_convexHull_subset)
          (finite_range _)
    _ = m + 1 := by
        rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective s.independent.injective,
          Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The simplex `Δ_n` has `n + 1` vertices. -/
private theorem ncard_extremePoints_simplexModel (n : ℕ) :
    (extremePoints ℝ (simplexModel n)).ncard = n + 1 := by
  obtain ⟨s, hs⟩ := simplexModel_eq_closedInterior n
  rw [hs, ncard_extremePoints_closedInterior]

/-- The faces of a face `R` of `P` with a property `q` are the faces of `P` inside `R` with
`q` (the counting-in-faces lemma (c), for a general property). -/
private theorem natCard_ofFace {P : Set E} (R : Face P) (q : Face P → Prop) :
    Nat.card {K : Face (R : Set E) // q (R.ofFace K)} =
      Nat.card {K : Face P // (K : Set E) ⊆ R ∧ q K} := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun K ↦ ⟨R.ofFace K.val, K.val.isFaceOf.isExtreme.subset, K.property⟩) ⟨?_, ?_⟩)
  · exact fun K L h ↦ Subtype.ext (Face.ofFace_injective R (congrArg Subtype.val h))
  · rintro ⟨K, hK, hq⟩
    obtain ⟨K', hK'⟩ := Face.exists_ofFace_eq R K hK
    exact ⟨⟨K', by rw [hK']; exact hq⟩, Subtype.ext hK'⟩

/-- A polytope of type `A` has dimension `4`. -/
private theorem finrank_of_typeA {Y : Set E} (hY : PolytopeSet Y)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) : finrank ℝ (vectorSpan ℝ Y) = 4 :=
  (hY.exists_facetEquiv_of_combEquiv_simplexModel_prod (by norm_num) (by norm_num) hA).1

/-- The elements of `r` split into those satisfying `p` and those satisfying `q`. -/
private theorem natCard_split {α : Type*} [Finite α] (r p q : α → Prop)
    (h : ∀ a, r a → p a ∨ q a) (hd : ∀ a, ¬ (p a ∧ q a)) :
    Nat.card {a // r a} = Nat.card {a // r a ∧ p a} + Nat.card {a // r a ∧ q a} := by
  have e : ∀ s : α → Prop, Nat.card {a // s a} = {a | s a}.ncard := fun s ↦
    Nat.card_coe_set_eq {a | s a}
  rw [e, e, e, ← Set.ncard_union_eq]
  · congr 1
    ext a
    simp only [mem_ofPred_eq, mem_union]
    exact ⟨fun ha ↦ (h a ha).imp (fun hp ↦ ⟨ha, hp⟩) fun hq ↦ ⟨ha, hq⟩,
      fun ha ↦ ha.elim (·.1) (·.1)⟩
  · exact disjoint_left.2 fun a ha hb ↦ hd a ⟨ha.2, hb.2⟩

/-- A face of rank `4` is a polytope of dimension `3`. -/
private theorem finrank_of_rank_eq_four {P : Set E} (F : Face P) (hF : F.rank = 4) :
    finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 := by
  have hne : (F : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    have := (Face.rank_eq_zero_iff F).2 h
    omega
  have := Face.rank_eq_finrank_vectorSpan_add_one F hne
  omega

/-- A polytope of dimension `3` has the type of `Δ₃` iff it has four vertices. -/
private theorem combEquiv_simplexModel_iff {F : Set E} (hF : PolytopeSet F)
    (h3 : finrank ℝ (vectorSpan ℝ F) = 3) :
    CombEquiv F (simplexModel 3) ↔ (extremePoints ℝ F).ncard = 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ncard_extremePoints_eq_of_combEquiv hF (polytopeSet_simplexModel 3) h,
      ncard_extremePoints_simplexModel]
  · obtain ⟨s, -, hs⟩ := hF.exists_affineSimplex_of_ncard_extremePoints_eq (by omega)
    have := combEquiv_closedInterior_simplexModel (s := s)
    rw [hs, h3] at this
    exact this

/-! ### (d): the facets with six vertices of a polytope of type `A` -/

namespace CombEquiv

/-- **Part (c), the prism step**: a facet `R` of a polytope `Y` of type `A = Δ₃ × Δ₁` with six
vertices has type `Δ₂ × Δ₁`. `R` is a `3`-polytope; its `2`-faces are the faces of rank `3` of `Y`
inside `R`, each with `3` or `4` vertices, exactly three with `4` (`CombEquiv.typeA_ridges`).
Euler's
relation and the incidence count give `f_1(R) = 9` and `f_2(R) = 5 = 3 + 2`; the d plus two lemma
and the
vertex count `6` leave `Δ₂ × Δ₁`, up to exchanging the factors. -/
theorem combEquiv_prism_of_typeA {Y : Set E} (hY : PolytopeSet Y)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) (R : Face Y) (hR : R.rank = 4)
    (h6 : (extremePoints ℝ (R : Set E)).ncard = 6) :
    CombEquiv (R : Set E) (simplexModel 2 ×ˢ simplexModel 1) := by
  classical
  have hRne : (R : Set E).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    have := (Face.rank_eq_zero_iff R).2 h
    omega
  have hRP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hY
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one R hRne
    omega
  obtain ⟨-, hface3, -, -⟩ := typeA_faces hY hA
  obtain ⟨-, -, -, hquad⟩ := typeA_ridges hY hA
  have hq3 := hquad R hR h6
  -- the quadrilaterals of `R`
  have hcount : Nat.card {C : Face (R : Set E) // C.rank = 3 ∧
      (extremePoints ℝ (C : Set E)).ncard = 4} = 3 := by
    refine Eq.trans ?_ hq3
    refine (natCard_ofFace R fun K ↦ K.rank = 3 ∧ (extremePoints ℝ (K : Set E)).ncard = 4).trans ?_
    refine Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)
    exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩
  -- the excess of the `2`-faces of `R`
  have hexc : ∑ᶠ C : {C : Face (R : Set E) // C.rank = 3},
      (((extremePoints ℝ (C : Set E)).ncard : ℤ) - 3) = 3 := by
    have := hRP.finite_face
    have := Fintype.ofFinite (Face (R : Set E))
    have hterm : ∀ C : {C : Face (R : Set E) // C.rank = 3},
        (((extremePoints ℝ (C.val : Set E)).ncard : ℤ) - 3) =
          if (extremePoints ℝ (C.val : Set E)).ncard = 4 then 1 else 0 := by
      rintro ⟨C, hC⟩
      have hC' : (R.ofFace C).rank = 3 := by
        rw [Face.rank_eq_of_coe_eq (show ((R.ofFace C : Face Y) : Set E) = C from rfl)]
        exact hC
      rcases hface3 _ hC' with h | h
      · have h' : (extremePoints ℝ (C : Set E)).ncard = 3 := h
        simp [h']
      · have h' : (extremePoints ℝ (C : Set E)).ncard = 4 := h
        simp [h']
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun C _ ↦ hterm C, Finset.sum_boole]
    have : (Finset.univ.filter fun C : {C : Face (R : Set E) // C.rank = 3} ↦
        (extremePoints ℝ (C.val : Set E)).ncard = 4).card = 3 := by
      refine Eq.trans ?_ hcount
      rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun C : Face (R : Set E) ↦ C.rank = 3)
        (fun C ↦ (extremePoints ℝ (C : Set E)).ncard = 4)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [this]
  have hE := hRP.edges_add_finsum_excess_twoFaces h3
  rw [hexc, h6] at hE
  have hEu := hRP.euler_three h3
  rw [hRP.natCard_rank_eq_one, h6] at hEu
  have hf2 : Nat.card {G : Face (R : Set E) // G.rank = 3} = 3 + 2 := by
    push_cast at hE hEu
    omega
  obtain ⟨p, q, h, hp, hq, hs, hc⟩ := hRP.exists_combEquiv_pyrModel_of_natCard_facets h3 hf2
  have hpyr : PolytopeSet (KalaiD5.pyrModel h (simplexModel p ×ˢ simplexModel q)) :=
    polytopeSet_pyrModel ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)) h
  have hv := ncard_extremePoints_eq_of_combEquiv hRP hpyr hc
  rw [ncard_extremePoints_pyrModel_simplexModel_prod, h6] at hv
  have hp3 : p ≤ 2 := by omega
  have hq3 : q ≤ 2 := by omega
  have hpqk : h = 0 ∧ ((p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1)) := by
    interval_cases p <;> interval_cases q <;> omega
  obtain ⟨rfl, hpq⟩ := hpqk
  have hc' := hc.trans (combEquiv_pyrModel_zero
    ((polytopeSet_simplexModel p).prod (polytopeSet_simplexModel q)))
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc'.trans (combEquiv_prod_comm _ _)
  · exact hc'

end CombEquiv

/-! ### (c): the facets of a stacking on a polytope of type `A` -/

namespace IsStacking

variable {Y G : Set E} {w : E}

/-- A facet of a stacking on a polytope of type `A` is a facet of `Y` other than `G`, or a simplex
through `w` with four vertices. -/
private theorem facet_cases (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) (F : Face X) (hF : F.rank = 4) :
    (∃ K : Face Y, K.rank = 4 ∧ (K : Set E) ≠ G ∧ (F : Set E) = K) ∨
      (extremePoints ℝ (F : Set E)).ncard = 4 := by
  have hd := finrank_of_typeA h.polytopeSet hA
  rcases (h.rank_eq_finrank_iff F).1 (by rw [hd]; exact hF) with ⟨K, hK, hKG, hFK⟩ | ⟨R, -, hFR⟩
  · exact Or.inl ⟨K, by rwa [hd] at hK, hKG, hFK⟩
  · have hw : w ∈ (F : Set E) := by
      rw [hFR]
      exact subset_convexHull ℝ _ (mem_insert _ _)
    obtain ⟨m, s, hs⟩ := h.exists_simplex_of_facet_mem F (by
      rwa [h.finrank_vectorSpan_eq, hd]) hw
    have h1 := ncard_extremePoints_closedInterior s
    have h2 := finrank_vectorSpan_closedInterior s
    have h3 := Face.rank_eq_finrank_vectorSpan_add_one F ⟨w, hw⟩
    rw [← hs] at h1 h2
    exact Or.inr (by omega)

/-- The facets with six vertices of a stacking on `Y` of type `A` are the facets of `Y` with six
vertices (the prisms of `Y`): `G` has four vertices and the other facets through `w` are
simplices. -/
private theorem natCard_six_vertices (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {F : Face X // F.rank = 4 ∧ (extremePoints ℝ (F : Set E)).ncard = 6} = 4 := by
  have hd := finrank_of_typeA h.polytopeSet hA
  obtain ⟨-, hY6, -⟩ := CombEquiv.typeA_ridges h.polytopeSet hA
  refine Eq.trans ?_ hY6
  have hG4 : (extremePoints ℝ G).ncard = 4 := by rw [h.ncard_extremePoints_facet, hd]
  have hface : ∀ R : {R : Face Y // R.rank = 4 ∧ (extremePoints ℝ (R : Set E)).ncard = 6},
      IsFaceOf (R.val : Set E) X := fun R ↦
    h.isFaceOf_of_rank_eq R.val (by rw [hd]; exact R.property.1) fun e ↦ by
      have := R.property.2
      rw [e, hG4] at this
      omega
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun R ↦ ⟨⟨R.val, hface R⟩, (Face.rank_eq_of_coe_eq (K := (⟨R.val, hface R⟩ : Face X))
      (L := R.val) rfl).trans R.property.1, R.property.2⟩)
    ⟨fun R R' e ↦ Subtype.ext (SetLike.coe_injective (congrArg (fun F : {F : Face X // _} ↦
      (F.val : Set E)) e)), fun F ↦ ?_⟩)
  rcases h.facet_cases hA F.val F.property.1 with ⟨K, hK, -, hFK⟩ | h4
  · refine ⟨⟨K, hK, ?_⟩, Subtype.ext (SetLike.coe_injective hFK.symm)⟩
    rw [← hFK]
    exact F.property.2
  · exact absurd (h4.symm.trans F.property.2) (by norm_num)

/-- Every facet of a stacking on a polytope of type `A` has four or six vertices. -/
private theorem ncard_facet (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) (F : Face X) (hF : F.rank = 4) :
    (extremePoints ℝ (F : Set E)).ncard = 4 ∨ (extremePoints ℝ (F : Set E)).ncard = 6 := by
  rcases h.facet_cases hA F hF with ⟨K, hK, -, hFK⟩ | h4
  · rw [hFK]
    exact (CombEquiv.typeA_ridges h.polytopeSet hA).1 K hK
  · exact Or.inl h4

/-- **Part (c)**: a stacking on a polytope of type `A` has nine facets. The facets of `Y` are
`6` and the number of facets of a stacking is `6 + 4 - 1`, as `G` is replaced by the four joins
of `w` with the ridges of the simplex `G` (`IsStacking.natCard_rank_eq`). -/
theorem natCard_facets_of_typeA (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {F : Face X // F.rank = 4} = 9 := by
  have hd := finrank_of_typeA h.polytopeSet hA
  obtain ⟨⟨-, -, -, h6⟩, -⟩ := CombEquiv.typeA_faces h.polytopeSet hA
  have hc := h.natCard_rank_eq 4
  rw [hd, h6] at hc
  norm_num [Nat.choose] at hc
  omega

/-- **Part (c)**: a stacking on a polytope of type `A` has exactly four prism facets, the
four facets of `Y` with six vertices (`natCard_six_vertices`, and a facet of `Y` with six
vertices has type `Δ₂ × Δ₁` by `CombEquiv.combEquiv_prism_of_typeA`). -/
theorem natCard_prisms_of_typeA (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {F : Face X // F.rank = 4 ∧
      CombEquiv (F : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = 4 := by
  refine Eq.trans ?_ (h.natCard_six_vertices hA)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ and_congr_right fun hF ↦ ?_)
  have hP : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet h.polytopeSet_self
  have hpr : PolytopeSet (simplexModel 2 ×ˢ simplexModel 1) :=
    (polytopeSet_simplexModel 2).prod (polytopeSet_simplexModel 1)
  constructor
  · intro hc
    rw [ncard_extremePoints_eq_of_combEquiv hP hpr hc,
      ← ncard_extremePoints_eq_of_combEquiv (polytopeSet_pyrModel hpr 0) hpr
        (combEquiv_pyrModel_zero hpr), ncard_extremePoints_pyrModel_simplexModel_prod]
  · intro h6
    rcases h.facet_cases hA F hF with ⟨K, hK, -, hFK⟩ | h4
    · have := CombEquiv.combEquiv_prism_of_typeA h.polytopeSet hA K hK (hFK ▸ h6)
      rwa [← hFK] at this
    · omega

/-- **Part (c)**: a stacking on a polytope of type `A` has exactly five tetrahedral facets:
nine facets, each with four or six vertices (`ncard_facet`), four with six
(`natCard_six_vertices`); a facet has type `Δ₃` iff it has four vertices. -/
theorem natCard_tetrahedra_of_typeA (h : IsStacking X Y G w)
    (hA : CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1)) :
    Nat.card {F : Face X // F.rank = 4 ∧ CombEquiv (F : Set E) (simplexModel 3)} = 5 := by
  have := h.polytopeSet_self.finite_face
  have hsplit := natCard_split (α := Face X) (fun F ↦ F.rank = 4)
    (fun F ↦ (extremePoints ℝ (F : Set E)).ncard = 4)
    (fun F ↦ (extremePoints ℝ (F : Set E)).ncard = 6) (fun F hF ↦ h.ncard_facet hA F hF)
    fun F hF ↦ by omega
  have hf := h.natCard_facets_of_typeA hA
  have h6 := h.natCard_six_vertices hA
  rw [hf, h6] at hsplit
  have : Nat.card {F : Face X // F.rank = 4 ∧ CombEquiv (F : Set E) (simplexModel 3)} =
      Nat.card {F : Face X // F.rank = 4 ∧ (extremePoints ℝ (F : Set E)).ncard = 4} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ and_congr_right fun hF ↦
      combEquiv_simplexModel_iff (F.isFaceOf.polytopeSet h.polytopeSet_self)
        (finrank_of_rank_eq_four F hF))
  omega

end IsStacking

/-! ### (a), (b): the pieces of the cut -/

namespace PolytopeSet

/-- The halfspace `{-δ ≤ (-g) x}` is `{g ≤ δ}`: the lower piece is the upper piece at `(-g, -δ)`. -/
private theorem setOf_neg_le_neg (g : Module.Dual ℝ E) (δ : ℝ) :
    {x | -δ ≤ (-g) x} = {x | g x ≤ δ} := by
  ext x
  simp

/-- The halfspace `{(-g) x ≤ -δ}` is `{δ ≤ g}`. -/
private theorem setOf_neg_le_neg' (g : Module.Dual ℝ E) (δ : ℝ) :
    {x | (-g) x ≤ -δ} = {x | δ ≤ g x} := by
  ext x
  simp

/-- The hypotheses on the cut at `(-g, -δ)`. -/
private theorem neg_cut {g : Module.Dual ℝ E} {δ : ℝ}
    (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ)
    (hgX : ∃ x ∈ X, g x ≠ δ) :
    (∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, (-g) w = -δ) ∧
      ∃ x ∈ X, (-g) x ≠ -δ := by
  refine ⟨fun w hw ↦ by simp [hgN w hw], ?_⟩
  obtain ⟨x, hx, h⟩ := hgX
  exact ⟨x, hx, by simpa using h⟩

section Cut

variable {g : Module.Dual ℝ E} {δ : ℝ} (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (hu : charge X = 2) (hz : flagDefect X = 6)
  (hgN : ∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ) (hgX : ∃ x ∈ X, g x ≠ δ)

include hX h4 hu hz hgN hgX

/-- The tetrahedral facet `conv N` of the upper piece has four vertices. -/
private theorem exists_tetrahedral_facet_cut :
    ∃ K : Face (X ∩ {x | δ ≤ g x}), K.rank = 4 ∧ (extremePoints ℝ (K : Set E)).ncard = 4 := by
  obtain ⟨K, hK, hKN⟩ := exists_facet_cut_eq_convexHull hX h4 hu hz hgN hgX
  refine ⟨K, hK, ?_⟩
  rw [hKN, extremePoints_convexHull_nonsimple hX, ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz]

/-- The upper piece has at least five vertices. -/
private theorem five_le_ncard_cut : 5 ≤ (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard := by
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hne : (X ∩ {x | δ ≤ g x}).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h
    rw [h, vectorSpan_empty, finrank_bot] at h41
    omega
  have := hX1.finrank_vectorSpan_add_one_le_ncard hne
  omega

/-- **The H0 corollary, Step 2**: an upper piece with at most ten vertices is simple, has a
tetrahedral
facet, and so is `Δ₄` or of type `A`. -/
private theorem combEquiv_cut (h10 : (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard ≤ 10) :
    CombEquiv (X ∩ {x | δ ≤ g x}) (simplexModel 4) ∨
      CombEquiv (X ∩ {x | δ ≤ g x}) (simplexModel 3 ×ˢ simplexModel 1) :=
  (polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX).combEquiv_of_tetrahedral_facet
    (finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX)
    (charge_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX) h10
    (exists_tetrahedral_facet_cut hX h4 hu hz hgN hgX)

end Cut

section Oriented

variable (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
  (h9 : (extremePoints ℝ X).ncard = 9) (hu : charge X = 2) (hz : flagDefect X = 6)

include hX h4 h9 hu hz

/-- **The H0 corollary, Steps 1-2**: a cut `(g, δ)` of the charge two cut theorem whose upper piece
is a simplex
and whose lower piece has type `A`. The two pieces are `Δ₄` or `A` with `5` or `8` vertices, and
their vertex counts add up to `9 + 4 = 13`; replacing `(g, δ)` by `(-g, -δ)` if necessary puts the
simplex above. -/
private theorem exists_oriented_cut :
    ∃ (g : Module.Dual ℝ E) (δ : ℝ),
      (∀ w ∈ {w ∈ extremePoints ℝ X | degreeExcess X w ≠ 0}, g w = δ) ∧ (∃ x ∈ X, g x ≠ δ) ∧
      CombEquiv (X ∩ {x | δ ≤ g x}) (simplexModel 4) ∧
      CombEquiv (X ∩ {x | g x ≤ δ}) (simplexModel 3 ×ˢ simplexModel 1) := by
  obtain ⟨g, δ, hgN, hgX⟩ := exists_cut_of_flagDefect_eq_six hX h4 hu hz
  have hset := setOf_neg_le_neg g δ
  have hset' := setOf_neg_le_neg' g δ
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have hadd := ncard_extremePoints_cut_add hX h4 hu hz hgN hgX
  rw [h9] at hadd
  have l1 := five_le_ncard_cut hX h4 hu hz hgN hgX
  have l2 := five_le_ncard_cut hX h4 hu hz hgN' hgX'
  rw [hset] at l2
  have c1 := combEquiv_cut hX h4 hu hz hgN hgX (by omega)
  have c2 := combEquiv_cut hX h4 hu hz hgN' hgX' (by rw [hset]; omega)
  rw [hset] at c2
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hX2 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  have h42 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [hset] at hX2 h42
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · have := (CombEquiv.signature_simplex hX1 h41 c1).1
    have := (CombEquiv.signature_simplex hX2 h42 c2).1
    omega
  · exact ⟨g, δ, hgN, hgX, c1, c2⟩
  · exact ⟨-g, -δ, hgN', hgX', by rw [hset]; exact c2, by rw [hset']; exact c1⟩
  · have := (CombEquiv.signature_typeA hX1 h41 c1).1
    have := (CombEquiv.signature_typeA hX2 h42 c2).1
    omega

/-- **Part (a)**: a four-polytope with nine vertices, `u = 2` and `z = 6` has the signature
`H₆`: `(v, e, g) = (4, 4, 0)`. By additivity over the cut, `v = 0 + 3 + 1`,
`e = 0 + 1 + 3` and `g = 0 + 0`, with the signatures of `Δ₄` and of type `A`. -/
theorem signature_of_nine_of_flagDefect_eq_six :
    vertexSurplus X = 4 ∧ facetSurplus X = 4 ∧ toricG2 X = 0 := by
  obtain ⟨g, δ, hgN, hgX, hS, hA⟩ := exists_oriented_cut hX h4 h9 hu hz
  have hset := setOf_neg_le_neg g δ
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hX2 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  have h42 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [hset] at hX2 h42
  obtain ⟨-, hv1, -, -, he1, hg1⟩ := CombEquiv.signature_simplex hX1 h41 hS
  obtain ⟨-, hv2, -, -, he2, hg2⟩ := CombEquiv.signature_typeA hX2 h42 hA
  have hv := vertexSurplus_eq_cut_add hX h4 hu hz hgN hgX
  have he := facetSurplus_eq_cut_add hX h4 hu hz hgN hgX
  have hg := toricG2_eq_cut_add hX h4 hu hz hgN hgX
  refine ⟨by omega, by omega, by omega⟩

/-- **Part (b)**: a four-polytope with nine vertices, `u = 2` and `z = 6` is a stacking on a
polytope of type `A = Δ₃ × Δ₁`. With the cut oriented as in `exists_oriented_cut`, the vertices
of `X` above `{g = δ}` number `5 - 4 = 1`, say `w`, and `V(X) \ {w} = V(X ∩ {g ≤ δ})`. The vertex
`w` is simple (it is not in the core) and every facet through it is a facet of the simplex
`X ∩ {δ ≤ g}`, hence a simplex, so `isStacking_of_simple_vertex` unstacks `w` onto
`conv (V(X) \ {w}) = X ∩ {g ≤ δ}`, of type `A`. -/
theorem exists_isStacking_typeA_of_nine :
    ∃ (Y G : Set E) (w : E), IsStacking X Y G w ∧
      CombEquiv Y (simplexModel 3 ×ˢ simplexModel 1) := by
  obtain ⟨g, δ, hgN, hgX, hS, hA⟩ := exists_oriented_cut hX h4 h9 hu hz
  have hset := setOf_neg_le_neg g δ
  obtain ⟨hgN', hgX'⟩ := neg_cut hgN hgX
  have hX1 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have h41 := finrank_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hX2 := polytopeSet_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [hset] at hX2
  have hV1 := extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN hgX
  have hV2 := extremePoints_cut_of_flagDefect_eq_six hX h4 hu hz hgN' hgX'
  rw [hset] at hV2
  have h5 : (extremePoints ℝ X ∩ {x | δ ≤ g x}).ncard = 5 := by
    rw [← hV1]
    exact (CombEquiv.signature_simplex hX1 h41 hS).1
  have hN4 : (extremePoints ℝ X ∩ {x | g x = δ}).ncard = 4 := by
    rw [extremePoints_inter_hyperplane_of_flagDefect_eq_six hX h4 hu hz hgN hgX]
    exact ncard_nonsimple_of_flagDefect_eq_six hX h4 hu hz
  -- the unique vertex above the hyperplane
  have hfin : (extremePoints ℝ X).Finite := hX.extremePoints_finite
  have hunion : extremePoints ℝ X ∩ {x | δ ≤ g x} =
      (extremePoints ℝ X ∩ {x | g x = δ}) ∪ (extremePoints ℝ X ∩ {x | δ < g x}) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, le_iff_eq_or_lt, eq_comm (a := δ)]
    tauto
  have hone : (extremePoints ℝ X ∩ {x | δ < g x}).ncard = 1 := by
    have := Set.ncard_union_eq (s := extremePoints ℝ X ∩ {x | g x = δ})
      (t := extremePoints ℝ X ∩ {x | δ < g x}) (disjoint_left.2 fun x hx hx' ↦ by
        have h1 : g x = δ := hx.2
        have h2 : δ < g x := hx'.2
        exact h2.ne' h1)
      (hfin.subset inter_subset_left) (hfin.subset inter_subset_left)
    rw [← hunion, h5, hN4] at this
    omega
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 hone
  have hwV : w ∈ extremePoints ℝ X ∧ δ < g w := by
    have : w ∈ ({w} : Set E) := rfl
    rwa [← hw] at this
  have hVw : extremePoints ℝ X \ {w} = extremePoints ℝ X ∩ {x | g x ≤ δ} := by
    ext x
    constructor
    · rintro ⟨hx, hxw⟩
      refine ⟨hx, ?_⟩
      by_contra hlt
      have : x ∈ extremePoints ℝ X ∩ {x | δ < g x} := ⟨hx, (not_le.1 hlt : δ < g x)⟩
      rw [hw] at this
      exact hxw this
    · rintro ⟨hx, hle⟩
      refine ⟨hx, fun hxw ↦ ?_⟩
      rw [mem_singleton_iff] at hxw
      subst hxw
      exact absurd hwV.2 (not_lt.2 hle)
  have hYeq : convexHull ℝ (extremePoints ℝ X \ {w}) = X ∩ {x | g x ≤ δ} := by
    rw [hVw, ← hV2]
    exact hX2.convexHull_extremePoints
  -- `w` is simple
  have hdeg : degreeExcess X w = 0 := by
    by_contra hne
    exact (hwV.2).ne' (hgN w ⟨hwV.1, hne⟩)
  have hsimple : Nat.card {G : Face X // G.rank = 2 ∧ w ∈ (G : Set E)} =
      finrank ℝ (vectorSpan ℝ X) := by
    rw [degreeExcess] at hdeg
    rw [h4]
    omega
  -- every facet through `w` is a simplex
  have hn : (extremePoints ℝ (X ∩ {x | δ ≤ g x})).ncard =
      finrank ℝ (vectorSpan ℝ (X ∩ {x | δ ≤ g x})) + 1 := by
    rw [h41]
    exact (CombEquiv.signature_simplex hX1 h41 hS).1
  have hstar : ∀ K : Face X, K.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (K : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (K : Set E) = s.closedInterior := by
    intro K hK hwK
    rw [h4] at hK
    have hsub : (K : Set E) ⊆ {x | δ ≤ g x} := by
      rcases facet_subset_or_subset_of_flagDefect_eq_six hX h4 hu hz hgN hgX K hK with h | h
      · exact h
      · exact absurd (h hwK) (not_le.2 hwV.2)
    have hKX1 : (K : Set E) ⊆ X ∩ {x | δ ≤ g x} :=
      fun x hx ↦ ⟨K.isFaceOf.isExtreme.subset hx, hsub hx⟩
    have hface : IsFaceOf (K : Set E) (X ∩ {x | δ ≤ g x}) := by
      have := K.isFaceOf.inter_of_subset hX1.convex (inter_subset_left : X ∩ {x | δ ≤ g x} ⊆ X)
      have e : K.carrier ∩ (X ∩ {x | δ ≤ g x}) = K.carrier := inter_eq_left.2 hKX1
      rw [e] at this
      exact this
    let K' : Face (X ∩ {x | δ ≤ g x}) := ⟨K, hface⟩
    have hrk : K'.rank = 4 := (Face.rank_eq_of_coe_eq (K := K') (L := K) rfl).trans hK
    have hV := hX1.ncard_extremePoints_face_eq_rank hn K'
    rw [hrk] at hV
    have h3 := finrank_of_rank_eq_four K hK
    obtain ⟨s, -, hs⟩ := (K.isFaceOf.polytopeSet hX).exists_affineSimplex_of_ncard_extremePoints_eq
      (by
        change (extremePoints ℝ (K : Set E)).ncard = finrank ℝ (vectorSpan ℝ (K : Set E)) + 1
        rw [h3]
        exact hV)
    exact ⟨_, s, hs.symm⟩
  have hst := isStacking_of_simple_vertex hX (by rw [h4, h9]; omega) hwV.1 hsimple hstar
  exact ⟨_, _, w, hst, hYeq ▸ hA⟩

/-- **Part (c)**: a four-polytope with nine vertices, `u = 2` and `z = 6` has nine facets. -/
theorem natCard_facets_of_nine : Nat.card {K : Face X // K.rank = 4} = 9 := by
  obtain ⟨_, _, _, hs, hA⟩ := exists_isStacking_typeA_of_nine hX h4 h9 hu hz
  exact hs.natCard_facets_of_typeA hA

/-- **Part (c)**: exactly five facets have type `Δ₃` (tetrahedra). -/
theorem natCard_tetrahedra_of_nine :
    Nat.card {K : Face X // K.rank = 4 ∧ CombEquiv (K : Set E) (simplexModel 3)} = 5 := by
  obtain ⟨_, _, _, hs, hA⟩ := exists_isStacking_typeA_of_nine hX h4 h9 hu hz
  exact hs.natCard_tetrahedra_of_typeA hA

/-- **Part (c)**: exactly four facets have type `Δ₂ × Δ₁` (triangular prisms). -/
theorem natCard_prisms_of_nine :
    Nat.card {K : Face X // K.rank = 4 ∧
      CombEquiv (K : Set E) (simplexModel 2 ×ˢ simplexModel 1)} = 4 := by
  obtain ⟨_, _, _, hs, hA⟩ := exists_isStacking_typeA_of_nine hX h4 h9 hu hz
  exact hs.natCard_prisms_of_typeA hA

end Oriented

end PolytopeSet

end KalaiD5
