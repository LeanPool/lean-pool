/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Endpoints.Ledger
public import LeanPool.KalaiD5.LocalGeometry.SignedIntersections

/-!
# Complementary tetrahedra in a facet with eight vertices

* `CentralAt.exists_complementary_tetrahedra`: for a facet `F` with eight vertices of a centrally
  symmetric five-polytope `X`, a family `M` of ordered pairs of facets of `F` (the doubled target
  pairs: the ridge with neighbour `G` and the ridge with neighbour `-G`), no facet of `F` used
  twice, whose two members are tetrahedra with complementary vertex sets in `V(F)`, and
  `2 (r - |M|) + 2 ≤ f₄(X)`, `r` the number of facets of `F`.

Each ridge of `F` is sent to its
neighbour across it (`CentralAt.existsUnique_ridge_neighbour`), which gives a map into the antipodal
pairs of facets other than `{F, -F}` whose fibres have at most two elements; `M` consists of the
fibres with two elements. `M` is a disjoint-facet matching (the bridge to that definition is not
stated here).
-/

@[expose] public section

open Set Module Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Two disjoint ridges of a polytope `Y` with eight vertices are complementary tetrahedra: each
has four vertices, and their vertex sets partition the vertex set of `Y`. -/
private theorem ncard_extremePoints_eq_four_of_disjoint {Y : Set E} (hY : PolytopeSet Y)
    {R R' : Face Y} (hR : R.rank = 4) (hR' : R'.rank = 4) (hd : Disjoint (R : Set E) R')
    (h8 : (extremePoints ℝ Y).ncard = 8) :
    (extremePoints ℝ (R : Set E)).ncard = 4 ∧ (extremePoints ℝ (R' : Set E)).ncard = 4 ∧
      Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (R' : Set E)) ∧
      extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E) = extremePoints ℝ Y := by
  have hfin := hY.extremePoints_finite
  have hsub : ∀ K : Face Y, extremePoints ℝ (K : Set E) ⊆ extremePoints ℝ Y := fun K x hx ↦
    ((Set.ext_iff.1 K.isFaceOf.extremePoints_eq x).1 hx).2
  have hge : ∀ K : Face Y, K.rank = 4 → 4 ≤ (extremePoints ℝ (K : Set E)).ncard := fun K hK ↦ by
    have : finrank ℝ (vectorSpan ℝ (K : Set E)) + 1 ≤ (extremePoints ℝ (K : Set E)).ncard :=
      (K.isFaceOf.polytopeSet hY).finrank_vectorSpan_add_one_le_ncard
        (Face.nonempty_of_rank_eq_add_one K (k := 3) hK)
    have h := Face.rank_eq_finrank_vectorSpan_add_one K
      (Face.nonempty_of_rank_eq_add_one K (k := 3) hK)
    omega
  have hdisj : Disjoint (extremePoints ℝ (R : Set E)) (extremePoints ℝ (R' : Set E)) :=
    hd.mono extremePoints_subset extremePoints_subset
  have hfA := hfin.subset (hsub R)
  have hfB := hfin.subset (hsub R')
  have hu : (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E)).ncard =
      (extremePoints ℝ (R : Set E)).ncard + (extremePoints ℝ (R' : Set E)).ncard :=
    Set.ncard_union_eq hdisj hfA hfB
  have hle : (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (R' : Set E)).ncard ≤ 8 :=
    h8 ▸ Set.ncard_le_ncard (Set.union_subset (hsub R) (hsub R')) hfin
  have h1 := hge R hR
  have h2 := hge R' hR'
  exact ⟨by omega, by omega, hdisj, Set.eq_of_subset_of_ncard_le
    (Set.union_subset (hsub R) (hsub R')) (by omega) hfin⟩

-- The `FiniteDimensional` instance is kept in the statement; `h5` already implies it.
omit [FiniteDimensional ℝ E] in
/-- **The complementary tetrahedra lemma**: in a centrally symmetric five-polytope `X` with centre
`0`, a facet `F` with eight vertices carries a finite family `M` of ordered pairs `(T, T')` of its
facets, no facet of `F` occurring in two pairs, such that `T ⊆ G` and `T' ⊆ -G` for a facet
`G ≠ F` of `X`, `T` and `T'` are tetrahedra, and their vertex sets partition `V(F)`; moreover
`2 (r - |M|) + 2 ≤ f₄(X)` for the number `r` of facets of `F`. -/
theorem CentralAt.exists_complementary_tetrahedra {X : Set E} (hX : PolytopeSet X)
    (hfull : FullDim X) (hc : CentralAt 0 X) (h5 : finrank ℝ E = 5) {F : Face X}
    (hF : F.rank = 5) (h8 : (extremePoints ℝ (F : Set E)).ncard = 8) :
    ∃ M : Finset (Face (F : Set E) × Face (F : Set E)),
      2 * ((Nat.card {R : Face (F : Set E) // R.rank = 4} : ℤ) - M.card) + 2 ≤ fv X 5 ∧
      (∀ p ∈ M, p.1.rank = 4 ∧ p.2.rank = 4 ∧
        (∃ G : Face X, G.rank = 5 ∧ G ≠ F ∧ (p.1 : Set E) ⊆ (G : Set E) ∧
          (p.2 : Set E) ⊆ -(G : Set E)) ∧
        (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧ (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
        Disjoint (extremePoints ℝ (p.1 : Set E)) (extremePoints ℝ (p.2 : Set E)) ∧
        extremePoints ℝ (p.1 : Set E) ∪ extremePoints ℝ (p.2 : Set E) =
          extremePoints ℝ (F : Set E)) ∧
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  classical
  have hd : finrank ℝ (vectorSpan ℝ X) = 5 := by
    rw [← direction_affineSpan, hfull, AffineSubspace.direction_top, finrank_top, h5]
  have hFX : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hdisj : ∀ G : Face X, G.rank = 5 → (G : Set E) ∩ -(G : Set E) = ∅ := fun G hG ↦
    hc.inter_neg_eq_empty G.isFaceOf (G.coe_ne_of_rank_eq_finrank (hG.trans hd.symm) (by omega))
  -- the neighbour `ν_F(R)` of `F` across each ridge `R` of `F`
  have hnb : ∀ R : {R : Face (F : Set E) // R.rank = 4},
      ∃! G : Face X, G.rank = finrank ℝ E ∧ F.ofFace R.val ≤ G ∧ G ≠ F := fun R ↦
    CentralAt.existsUnique_ridge_neighbour hX hfull (by omega) (by rw [h5]; exact hF)
      (by rw [Face.rank_ofFace, R.property, h5]) (fun x hx ↦ R.val.isFaceOf.isExtreme.subset hx)
  choose nu hrk hle hne using fun R ↦ (hnb R).exists
  have hrk5 : ∀ R, (nu R).rank = 5 := fun R ↦ (hrk R).trans h5
  -- `F ∩ ν_F(R) = R`, so `ν_F` is injective
  have hinter : ∀ R, (F : Set E) ∩ (nu R : Set E) = (R.val : Set E) := fun R ↦
    Face.coe_inter_eq_of_rank_eq_add_one hX (A := F.ofFace R.val) (R₁ := F) (R₂ := nu R)
      (fun x hx ↦ R.val.isFaceOf.isExtreme.subset hx) (hle R)
      (by rw [Face.rank_ofFace, R.property, hF]) (by rw [Face.rank_ofFace, R.property,
                                                       hrk5]) (hne R).symm
  have hinj : ∀ R R', nu R = nu R' → R = R' := fun R R' h ↦ by
    refine Subtype.ext (SetLike.coe_injective ?_)
    rw [← hinter R, ← hinter R', h]
  -- the antipodal pair receiving a ridge
  let cls : {R : Face (F : Set E) // R.rank = 4} → AntipodalPairs X 5 := fun R ↦
    Quotient.mk (antipodalSetoid X 5) ⟨nu R, hrk5 R⟩
  let Fcls : AntipodalPairs X 5 := Quotient.mk (antipodalSetoid X 5) ⟨F, hF⟩
  have hkey : ∀ R R', cls R = cls R' → R ≠ R' → (nu R' : Set E) = -(nu R : Set E) :=
    fun R R' h hRR' ↦ by
      have h' : (nu R' : Set E) = nu R ∨ (nu R' : Set E) = -(nu R : Set E) := Quotient.exact h
      rcases h' with h' | h'
      · exact absurd (hinj R R' (SetLike.coe_injective h').symm) hRR'
      · exact h'
  have hFcls : ∀ R, cls R ≠ Fcls := fun R h ↦ by
    have h' : (F : Set E) = nu R ∨ (F : Set E) = -(nu R : Set E) := Quotient.exact h
    rcases h' with h' | h'
    · exact hne R (SetLike.coe_injective h').symm
    · obtain ⟨x, hx⟩ := Face.nonempty_of_rank_eq_add_one R.val (k := 3) R.property
      have : x ∈ (nu R : Set E) ∩ -(nu R : Set E) :=
        ⟨hle R hx, h' ▸ R.val.isFaceOf.isExtreme.subset hx⟩
      rw [hdisj _ (hrk5 R)] at this
      exact this
  -- the fibres of `cls` have at most two elements
  have : Finite {R : Face (F : Set E) // R.rank = 4} := by
    have := hFX.finite_face
    infer_instance
  let _ : Fintype {R : Face (F : Set E) // R.rank = 4} := Fintype.ofFinite _
  have : Finite (AntipodalPairs X 5) := by
    have := hX.finite_face
    exact Quotient.finite (antipodalSetoid X 5)
  let _ : Fintype (AntipodalPairs X 5) := Fintype.ofFinite _
  let fib : AntipodalPairs X 5 → Finset {R : Face (F : Set E) // R.rank = 4} := fun π ↦
    Finset.univ.filter fun R ↦ cls R = π
  have hfib : ∀ π, (fib π).card ≤ 2 := fun π ↦ by
    by_contra hlt
    obtain ⟨a, ha, b, hb, c, hc3, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc3
    have h1 := hkey a b (ha.trans hb.symm) hab
    have h2 := hkey a c (ha.trans hc3.symm) hac
    exact hbc (hinj b c (SetLike.coe_injective (h1.trans h2.symm)))
  -- counting the ridges by the pair receiving them
  let D : Finset (AntipodalPairs X 5) := Finset.univ.filter fun π ↦ (fib π).card = 2
  have hsum : Fintype.card {R : Face (F : Set E) // R.rank = 4} = ∑ π, (fib π).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hpt : ∀ π, (fib π).card + (if π = Fcls then 1 else 0) ≤
      1 + (if (fib π).card = 2 then 1 else 0) := fun π ↦ by
    by_cases h : π = Fcls
    · have : (fib π).card = 0 := Finset.card_eq_zero.2
        (Finset.filter_eq_empty_iff.2 fun R _ hR ↦ hFcls R (hR.trans h))
      split_ifs <;> omega
    · have := hfib π
      split_ifs <;> omega
  have htot : Fintype.card {R : Face (F : Set E) // R.rank = 4} + 1 ≤
      Fintype.card (AntipodalPairs X 5) + D.card := by
    have h := Finset.sum_le_sum (fun π (_ : π ∈ Finset.univ) ↦ hpt π)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsum] at h
    have e1 : ∑ π : AntipodalPairs X 5, (if π = Fcls then 1 else 0) = 1 := by
      simp
    have e2 : ∑ π : AntipodalPairs X 5, (if (fib π).card = 2 then 1 else 0) = D.card :=
      (Finset.card_filter _ _).symm
    have e3 : ∑ _π : AntipodalPairs X 5, 1 = Fintype.card (AntipodalPairs X 5) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  -- the doubled pairs
  have hex : ∀ π : {π // π ∈ D}, ∃ p : {R : Face (F : Set E) // R.rank = 4} ×
      {R : Face (F : Set E) // R.rank = 4}, cls p.1 = π.val ∧ cls p.2 = π.val ∧ p.1 ≠ p.2 :=
    fun ⟨π, hπ⟩ ↦ by
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 hπ).2
      have hx : x ∈ fib π := by rw [hs]; simp
      have hy : y ∈ fib π := by rw [hs]; simp
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact ⟨(x, y), hx, hy, hxy⟩
  choose P hP1 hP2 hP3 using hex
  let f : {π // π ∈ D} → Face (F : Set E) × Face (F : Set E) := fun π ↦ ((P π).1.val, (P π).2.val)
  have hf : Function.Injective f := fun π π' h ↦ by
    have : (P π).1 = (P π').1 := Subtype.ext (congrArg Prod.fst h)
    exact Subtype.ext ((hP1 π).symm.trans ((congrArg cls this).trans (hP1 π')))
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · have h2 := CentralAt.natCard_eq_two_mul_natCard_antipodalPairs hX hc (k := 5) (by norm_num)
      hd.ge
    have hN : fv X 5 = 2 * (Fintype.card (AntipodalPairs X 5) : ℤ) := by
      unfold fv
      rw [h2, Nat.card_eq_fintype_card]
      push_cast
      ring
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe,
      Nat.card_eq_fintype_card, hN]
    omega
  · intro p hp
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hp
    have hneg := hkey (P π).1 (P π).2 (by rw [hP1, hP2]) (hP3 π)
    have hdj : Disjoint ((P π).1.val : Set E) (P π).2.val := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have h2 : z ∈ (nu (P π).2 : Set E) := hle _ hz2
      rw [hneg] at h2
      have : z ∈ (nu (P π).1 : Set E) ∩ -(nu (P π).1 : Set E) := ⟨hle _ hz1, h2⟩
      rw [hdisj _ (hrk5 _)] at this
      exact this
    obtain ⟨h1, h2, h3, h4⟩ :=
      ncard_extremePoints_eq_four_of_disjoint hFX (P π).1.property (P π).2.property hdj h8
    refine ⟨(P π).1.property, (P π).2.property, ⟨nu (P π).1, hrk5 _, hne _, fun z hz ↦ hle _ hz,
      fun z hz ↦ ?_⟩, h1, h2, h3, h4⟩
    have : z ∈ (nu (P π).2 : Set E) := hle _ hz
    rwa [hneg] at this
  · intro p hp q hq hpq
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨π', -, rfl⟩ := Finset.mem_image.1 hq
    have hne' : π ≠ π' := fun h ↦ hpq (by rw [h])
    have key : ∀ a b : {R : Face (F : Set E) // R.rank = 4}, cls a = π.val → cls b = π'.val →
        a.val ≠ b.val := fun a b ha hb h ↦
      hne' (Subtype.ext (ha.symm.trans ((congrArg cls (Subtype.ext h)).trans hb)))
    exact ⟨key _ _ (hP1 π) (hP1 π'), key _ _ (hP1 π) (hP2 π'), key _ _ (hP2 π) (hP1 π'),
      key _ _ (hP2 π) (hP2 π')⟩

end KalaiD5
