/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.Euler
public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.PairCount
public import LeanPool.KalaiD5.Geometry.PolarFlags

/-!
# Pairs of facets: polarity and the dual alternating formula

As there, pairs are ordered, so every count appears doubled and no division occurs, and signs are
written `(-1) ^ rank` without natural-number subtraction.

* `natCard_rank_two_subset_polarFace_sub` (clause (d), `f₁(Y^◇) = ρ_H(Y)`): for a polytope `H` with
  `finrank ℝ E = k + 2` and a core point `c`, the edges of `Q = (H - c)°` inside the dual face of a
  face `G` are the faces of `H` of rank `k + 1` above `G`. The vertex part `f₀(Y^◇) = φ_H(Y)` is
  `ncard_extremePoints_polarFace_sub`.
* `natCard_disjoint_facets_eq_ncard_noncofacial_polar_sub` (clause (d), `d(H) = d₀(Q)`): the ordered
  pairs of disjoint facets of `H` are in bijection with the ordered pairs of distinct vertices of
  `Q` lying in no common proper face. The bijection is `K ↦ K^◇` (`polarFaceEquiv`, translated by
  `Face.mapAffineEquiv`), which reverses inclusion, sends facets (rank `k + 2`) to vertices
  (rank `1`) by `rank_add_rank_polarFaceEquiv`, and sends `∅` to `Q`; two facets are disjoint iff
  the face `K ∩ K'` is `∅` iff its dual is `Q`.
* `PolytopeSet.natCard_disjoint_facets_eq_finsum` (clause (e), the dual form): the ordered pairs of
  disjoint facets number `∑ (-1) ^ rk Y (φ Y (φ Y - 1) - 2 ρ Y)`, over the faces `Y` of rank at
  most `k`. This follows the direct order-dual proof: `φ (φ - 1) - 2 ρ` counts the
  ordered pairs of distinct facets `K, K'` containing `Y` whose intersection `K ∩ K'` is not a
  ridge (`natCard_facets_ge_ridge`: a ridge lies in two facets), and the signed count of the faces
  `Y` below `K ∩ K'` is `1` if `K ∩ K' = ∅` and `0` otherwise
  (`PolytopeSet.finsum_Icc_neg_one_pow_rank`).
* `PolytopeSet.natCard_disjoint_facets_eq_of_finrank_eq_four`: the case `dim H = 4`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Set E}

/-! ### Clause (d): polarity -/

/-- The anti-isomorphism `G ↦ G^◇` of faces of `H` onto faces of `Q = (H - c)°`, for a core point
`c`, as an equivalence with its inclusion reversal, rank duality and carrier. -/
private theorem exists_antiEquiv_polar_sub (hH : PolytopeSet H) [FiniteDimensional ℝ E] {c : E}
    (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ H) :
    ∃ f : Face H ≃ Face (polar ((fun y ↦ y - c) '' H)),
      (∀ K, K.rank + (f K).rank = finrank ℝ E + 1) ∧ (∀ K K', f K ≤ f K' ↔ K' ≤ K) ∧
        ∀ K, ((f K : Face (polar ((fun y ↦ y - c) '' H))) : Set (Module.Dual ℝ E)) =
          polarFace ((fun y ↦ y - c) '' H) ((fun y ↦ y - c) '' (K : Set E)) := by
  have hH' : PolytopeSet ((fun y ↦ y - c) '' H) :=
    hH.image (AffineEquiv.vaddConst ℝ c).symm.toAffineMap
  have h0' := core_image_sub hc
  let e : Face H ≃o Face ((fun y ↦ y - c) '' H) :=
    Face.mapAffineEquiv (P := H) (AffineEquiv.vaddConst ℝ c).symm
  refine ⟨(e.trans (polarFaceEquiv hH' h0')).toEquiv.trans OrderDual.ofDual, fun K ↦ ?_,
    fun K K' ↦ ?_, fun K ↦ rfl⟩
  · have h1 := rank_add_rank_polarFaceEquiv hH' h0' (e K)
    have h2 := Face.rank_mapAffineEquiv (AffineEquiv.vaddConst ℝ c).symm K
    exact h2 ▸ h1
  · change OrderDual.ofDual (polarFaceEquiv hH' h0' (e K)) ≤
      OrderDual.ofDual (polarFaceEquiv hH' h0' (e K')) ↔ K' ≤ K
    rw [OrderDual.ofDual_le_ofDual, (polarFaceEquiv hH' h0').le_iff_le, e.le_iff_le]

/-- `f₁(Y^◇) = ρ_H(Y)`: for a polytope `H` with `finrank ℝ E = k + 2` and a
core point `c`, the edges (faces of rank `2`) of `Q = (H - c)°` inside the dual face `G^◇` of a face
`G` of `H` are as many as the faces of rank `k + 1` (ridges) of `H` containing `G`. -/
theorem natCard_rank_two_subset_polarFace_sub (hH : PolytopeSet H) {k : ℕ}
    (hk : finrank ℝ E = k + 2) {c : E} (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ H)
    (G : Face H) :
    Nat.card {K : Face (polar ((fun y ↦ y - c) '' H)) //
        (K : Set (Module.Dual ℝ E)) ⊆
          polarFace ((fun y ↦ y - c) '' H) ((fun y ↦ y - c) '' (G : Set E)) ∧ K.rank = 2} =
      Nat.card {K : Face H // G ≤ K ∧ K.rank = k + 1} := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨f, hr, hle, hcoe⟩ := exists_antiEquiv_polar_sub hH hc
  -- the edges inside `G^◇` are the `f K` with `G ≤ K` and `rk K = k + 1`
  refine Nat.card_congr (f.symm.subtypeEquiv fun K ↦ ?_)
  have h1 := hr (f.symm K)
  rw [f.apply_symm_apply] at h1
  have h2 : (K : Set (Module.Dual ℝ E)) ⊆
      polarFace ((fun y ↦ y - c) '' H) ((fun y ↦ y - c) '' (G : Set E)) ↔ K ≤ f G := by
    rw [← hcoe G]
    exact Iff.rfl
  rw [h2, ← f.apply_symm_apply K, hle, f.apply_symm_apply]
  refine and_congr_right fun _ ↦ ?_
  omega

/-- `d(H) = d₀(Q)`, with ordered pairs: for a polytope `H` with
`finrank ℝ E = k + 2` and a core point `c`, the ordered pairs of disjoint facets of `H` are as many
as the ordered pairs of distinct vertices of `Q = (H - c)°` lying in no common proper face of `Q`.
The bijection is `K ↦ K^◇`. -/
theorem natCard_disjoint_facets_eq_ncard_noncofacial_polar_sub (hH : PolytopeSet H) {k : ℕ}
    (hk : finrank ℝ E = k + 2) {c : E} (hc : ∀ x : E, ∃ t : ℝ, 0 < t ∧ c + t • x ∈ H) :
    Nat.card {p : Face H × Face H // p.1.rank = k + 2 ∧ p.2.rank = k + 2 ∧
        Disjoint (p.1 : Set E) (p.2 : Set E)} =
      {p : Module.Dual ℝ E × Module.Dual ℝ E |
        p.1 ∈ extremePoints ℝ (polar ((fun y ↦ y - c) '' H)) ∧
        p.2 ∈ extremePoints ℝ (polar ((fun y ↦ y - c) '' H)) ∧ p.1 ≠ p.2 ∧
        ∀ G : Face (polar ((fun y ↦ y - c) '' H)), p.1 ∈ (G : Set (Module.Dual ℝ E)) →
          p.2 ∈ (G : Set (Module.Dual ℝ E)) →
          (G : Set (Module.Dual ℝ E)) = polar ((fun y ↦ y - c) '' H)}.ncard := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hH' : PolytopeSet ((fun y ↦ y - c) '' H) :=
    hH.image (AffineEquiv.vaddConst ℝ c).symm.toAffineMap
  have hQ := hH'.polytopeSet_polar (core_image_sub hc)
  obtain ⟨f, hr, hle, hcoe⟩ := exists_antiEquiv_polar_sub hH hc
  let w := hQ.extremePointsEquivRankOne.symm
  have hw := hQ.coe_extremePointsEquivRankOne_symm_apply
  -- the facets of `H` correspond to the vertices of `Q`
  let F : {K : Face H // K.rank = k + 2} ≃ extremePoints ℝ (polar ((fun y ↦ y - c) '' H)) :=
    (f.subtypeEquiv fun K ↦ by have := hr K; omega).trans w
  have hF : ∀ K : {K : Face H // K.rank = k + 2},
      ((f K.val : Face (polar ((fun y ↦ y - c) '' H))) : Set (Module.Dual ℝ E)) = {(F K).val} :=
    fun K ↦ hw ⟨f K.val, by have := hr K.val; have := K.property; omega⟩
  have hmem : ∀ (K : {K : Face H // K.rank = k + 2})
      (G : Face (polar ((fun y ↦ y - c) '' H))),
      (F K).val ∈ (G : Set (Module.Dual ℝ E)) ↔ f K.val ≤ G := fun K G ↦ by
    rw [← singleton_subset_iff, ← hF K]
    exact Iff.rfl
  have hbot : ((f ⟨∅, IsFaceOf.empty⟩ : Face (polar ((fun y ↦ y - c) '' H))) :
      Set (Module.Dual ℝ E)) = polar ((fun y ↦ y - c) '' H) := by
    rw [hcoe]
    change polarFace _ ((fun y ↦ y - c) '' (∅ : Set E)) = _
    rw [Set.image_empty, polarFace_empty]
  have hne : ∀ K : {K : Face H // K.rank = k + 2}, (K.val : Set E).Nonempty := fun K ↦
    ne_empty_iff_nonempty.1 fun h0 ↦ by
      have h1 := (Face.rank_eq_zero_iff K.val).2 h0
      have h2 := K.property
      omega
  -- two facets are disjoint iff their dual vertices lie in no common proper face
  have key : ∀ K K' : {K : Face H // K.rank = k + 2},
      Disjoint (K.val : Set E) (K'.val : Set E) ↔
        ((F K).val ≠ (F K').val ∧ ∀ G : Face (polar ((fun y ↦ y - c) '' H)),
          (F K).val ∈ (G : Set (Module.Dual ℝ E)) → (F K').val ∈ (G : Set (Module.Dual ℝ E)) →
          (G : Set (Module.Dual ℝ E)) = polar ((fun y ↦ y - c) '' H)) := by
    intro K K'
    constructor
    · intro hd
      refine ⟨fun h ↦ ?_, fun G h1 h2 ↦ ?_⟩
      · have hKK : K = K' := F.injective (Subtype.ext h)
        subst hKK
        obtain ⟨x, hx⟩ := hne K
        exact Set.disjoint_left.1 hd hx hx
      · rw [hmem, ← f.apply_symm_apply G, hle] at h1 h2
        have h0 : ((f.symm G : Face H) : Set E) = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ Set.disjoint_left.1 hd (h1 hx) (h2 hx)
        rw [← f.apply_symm_apply G, hcoe, h0]
        simp [polarFace_empty]
    · rintro ⟨-, hG⟩
      set G0 : Face H := ⟨(K.val : Set E) ∩ K'.val, K.val.isFaceOf.inter K'.val.isFaceOf⟩ with hG0
      have h1 : f K.val ≤ f G0 := (hle _ _).2 Set.inter_subset_left
      have h2 : f K'.val ≤ f G0 := (hle _ _).2 Set.inter_subset_right
      have h3 := hG (f G0) ((hmem K _).2 h1) ((hmem K' _).2 h2)
      have h4 : G0 = ⟨∅, IsFaceOf.empty⟩ :=
        f.injective (SetLike.coe_injective (h3.trans hbot.symm))
      rw [Set.disjoint_iff_inter_eq_empty]
      exact congrArg (fun G : Face H ↦ (G : Set E)) h4
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨((F ⟨p.val.1, p.property.1⟩).val, (F ⟨p.val.2, p.property.2.1⟩).val),
        (F _).property, (F _).property,
        ((key ⟨p.val.1, p.property.1⟩ ⟨p.val.2, p.property.2.1⟩).1 p.property.2.2).1,
        ((key ⟨p.val.1, p.property.1⟩ ⟨p.val.2, p.property.2.1⟩).1 p.property.2.2).2⟩
      invFun := fun s ↦ ⟨((F.symm ⟨s.val.1, s.property.1⟩).val, (F.symm ⟨s.val.2,
          s.property.2.1⟩).val),
        (F.symm _).property, (F.symm _).property, ?_⟩
      left_inv := fun p ↦ ?_
      right_inv := fun s ↦ ?_ }
  · have := (key (F.symm ⟨s.val.1, s.property.1⟩) (F.symm ⟨s.val.2, s.property.2.1⟩)).2
    simp only [Equiv.apply_symm_apply] at this
    exact this ⟨s.property.2.2.1, s.property.2.2.2⟩
  · simp
  · simp

/-! ### Clause (e): the dual alternating formula -/

namespace PolytopeSet

/-- Two faces of a polytope have an intersection which is a face. -/
private theorem exists_inf_face (K K' : Face H) : ∃ J : Face H, (J : Set E) = (K : Set E) ∩ K' :=
  ⟨⟨_, K.isFaceOf.inter K'.isFaceOf⟩, rfl⟩

/-- A face of rank `k + 2` of a polytope is nonempty. -/
private theorem nonempty_of_rank_eq {K : Face H} {k : ℕ} (h : K.rank = k + 2) :
    (K : Set E).Nonempty :=
  ne_empty_iff_nonempty.1 fun h0 ↦ by
    have := (Face.rank_eq_zero_iff K).2 h0
    omega

open Classical in
/-- The dual form, with ordered pairs: for a polytope `H` with
`dim H = k + 2`, the ordered pairs of disjoint facets (faces of rank `k + 2`) number
`∑ (-1) ^ rk Y (φ Y (φ Y - 1) - 2 ρ Y)`, summed over the faces `Y` of rank at most `k` (including
`Y = ∅`), where `φ Y` and `ρ Y` are the numbers of facets and of ridges (faces of rank `k + 1`)
containing `Y`. This is the order dual of `ncard_noncofacial_eq_finsum`: `φ (φ - 1) - 2 ρ` counts
the
ordered pairs of distinct facets `K, K'` through `Y` with `K ∩ K'` not a ridge, as a ridge lies in
exactly two facets (`natCard_facets_ge_ridge`); a pair with `K ∩ K' = J` is counted
`∑_{Y ≤ J} (-1) ^ rk Y` times, which is `1` if `J = ∅` and `0` otherwise
(`finsum_Icc_neg_one_pow_rank`). -/
theorem natCard_disjoint_facets_eq_finsum (hH : PolytopeSet H) {k : ℕ}
    (hk : finrank ℝ (vectorSpan ℝ H) = k + 2) :
    (Nat.card {p : Face H × Face H // p.1.rank = k + 2 ∧ p.2.rank = k + 2 ∧
        Disjoint (p.1 : Set E) (p.2 : Set E)} : ℤ) =
      ∑ᶠ Y : {Y : Face H // Y.rank ≤ k}, (-1 : ℤ) ^ Y.val.rank *
        ((Nat.card {K : Face H // K.rank = k + 2 ∧ Y.val ≤ K} : ℤ) *
            ((Nat.card {K : Face H // K.rank = k + 2 ∧ Y.val ≤ K} : ℤ) - 1) -
          2 * (Nat.card {K : Face H // K.rank = k + 1 ∧ Y.val ≤ K} : ℤ)) := by
  have := hH.finite_face
  have := Fintype.ofFinite (Face H)
  choose J hJ using exists_inf_face (H := H)
  set bot : Face H := ⟨∅, IsFaceOf.empty⟩ with hbot
  have hbotle : ∀ Y : Face H, bot ≤ Y := fun Y z hz ↦ hz.elim
  have hbotrank : bot.rank = 0 := (Face.rank_eq_zero_iff bot).2 rfl
  have hJle : ∀ K K' Y : Face H, Y ≤ J K K' ↔ Y ≤ K ∧ Y ≤ K' := fun K K' Y ↦ by
    simp only [← SetLike.coe_subset_coe, hJ, Set.subset_inter_iff]
  have hJK : ∀ K K' : Face H, J K K' ≤ K := fun K K' ↦ ((hJle K K' _).1 le_rfl).1
  have hJK' : ∀ K K' : Face H, J K K' ≤ K' := fun K K' ↦ ((hJle K K' _).1 le_rfl).2
  -- the intersection of two distinct facets has rank at most `k + 1`
  have hJrank : ∀ K K' : Face H, K.rank = k + 2 → K'.rank = k + 2 → K ≠ K' →
      (J K K').rank ≤ k + 1 := by
    intro K K' hK hK' hne
    have hlt : J K K' < K := by
      refine lt_of_le_of_ne (hJK K K') fun h ↦ hne ?_
      have hKK' : K ≤ K' := h ▸ hJK' K K'
      by_contra hne'
      have := Face.rank_strictMono hH (lt_of_le_of_ne hKK' hne')
      omega
    have := Face.rank_strictMono hH hlt
    omega
  -- the ordered pairs of distinct facets whose intersection is not a ridge
  obtain ⟨N, hN⟩ : ∃ N : Finset (Face H × Face H), ∀ p, p ∈ N ↔ (p.1.rank = k + 2 ∧
      p.2.rank = k + 2 ∧ p.1 ≠ p.2 ∧ (J p.1 p.2).rank ≠ k + 1) :=
    ⟨Finset.univ.filter fun p ↦ p.1.rank = k + 2 ∧ p.2.rank = k + 2 ∧ p.1 ≠ p.2 ∧
      (J p.1 p.2).rank ≠ k + 1, by simp⟩
  -- a ridge lies in exactly two facets
  have hridge : ∀ R : Face H, R.rank = k + 1 →
      (Finset.univ.filter fun K : Face H ↦ K.rank = k + 2 ∧ R ≤ K).card = 2 := by
    intro R hR
    have h := natCard_facets_ge_ridge hH hk R hR
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun K _ ↦ and_comm)) h
  -- (1) `φ (φ - 1) - 2 ρ` counts the pairs of `N` above `Y`
  have hstep1 : ∀ Y : Face H,
      (Nat.card {K : Face H // K.rank = k + 2 ∧ Y ≤ K} : ℤ) *
          ((Nat.card {K : Face H // K.rank = k + 2 ∧ Y ≤ K} : ℤ) - 1) -
        2 * (Nat.card {K : Face H // K.rank = k + 1 ∧ Y ≤ K} : ℤ) =
      ((N.filter fun p ↦ Y ≤ J p.1 p.2).card : ℤ) := by
    intro Y
    set FY : Finset (Face H) := Finset.univ.filter fun K ↦ K.rank = k + 2 ∧ Y ≤ K with hFY
    set RY : Finset (Face H) := Finset.univ.filter fun K ↦ K.rank = k + 1 ∧ Y ≤ K with hRY
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hFY, ← hRY]
    have hoff : (FY.offDiag.card : ℤ) = FY.card * (FY.card - 1) := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self FY.card)]
      push_cast
      ring
    -- the pairs of distinct facets through `Y`, by the rank of the intersection
    have hsplit := Finset.card_filter_add_card_filter_not (s := FY.offDiag)
      (fun p : Face H × Face H ↦ (J p.1 p.2).rank = k + 1)
    have hNeq : N.filter (fun p ↦ Y ≤ J p.1 p.2) =
        FY.offDiag.filter fun p ↦ ¬ (J p.1 p.2).rank = k + 1 := by
      ext ⟨K, K'⟩
      simp only [Finset.mem_filter, hN, Finset.mem_offDiag, hFY, Finset.mem_univ, true_and,
        hJle]
      tauto
    -- the pairs with ridge intersection: two for each ridge through `Y`
    have hR : (FY.offDiag.filter fun p ↦ (J p.1 p.2).rank = k + 1).card = 2 * RY.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Face H × Face H ↦ J p.1 p.2) (t := RY)
        ?_]
      · rw [Finset.sum_const_nat (m := 2), mul_comm]
        intro R hR
        obtain ⟨-, hRr, hYR⟩ := Finset.mem_filter.1 hR
        have hfib : (FY.offDiag.filter fun p ↦ (J p.1 p.2).rank = k + 1).filter
            (fun a ↦ J a.1 a.2 = R) =
            (Finset.univ.filter fun K : Face H ↦ K.rank = k + 2 ∧ R ≤ K).offDiag := by
          ext ⟨K, K'⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, hFY, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨⟨⟨hK, hYK⟩, ⟨hK', hYK'⟩, hne⟩, hr1⟩, hJR⟩
            exact ⟨⟨hK, hJR ▸ hJK K K'⟩, ⟨hK', hJR ▸ hJK' K K'⟩, hne⟩
          · rintro ⟨⟨hK, hRK⟩, ⟨hK', hRK'⟩, hne⟩
            have hRJ : R ≤ J K K' := (hJle K K' R).2 ⟨hRK, hRK'⟩
            have h1 := hJrank K K' hK hK' hne
            have h2 : R = J K K' := by
              by_contra hne2
              have := Face.rank_strictMono hH (lt_of_le_of_ne hRJ hne2)
              omega
            exact ⟨⟨⟨⟨hK, hYR.trans hRK⟩, ⟨hK', hYR.trans hRK'⟩, hne⟩, h2 ▸ hRr⟩, h2.symm⟩
        rw [hfib, Finset.offDiag_card, hridge R hRr]
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp
        obtain ⟨⟨h1, h2, -⟩, hr1⟩ := hp
        rw [Finset.mem_coe, hRY, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hr1, (hJle _ _ _).2 ⟨(Finset.mem_filter.1 h1).2.2,
          (Finset.mem_filter.1 h2).2.2⟩⟩
    rw [hNeq]
    have h2 := congrArg (Nat.cast : ℕ → ℤ) hsplit
    push_cast at h2
    rw [hR] at h2
    push_cast at h2
    linarith
  -- (2) the pairs of `N` with `K ∩ K' = ∅` are the ordered pairs of disjoint facets
  have hA : (Nat.card {p : Face H × Face H // p.1.rank = k + 2 ∧ p.2.rank = k + 2 ∧
      Disjoint (p.1 : Set E) (p.2 : Set E)} : ℤ) =
      ((N.filter fun p ↦ J p.1 p.2 = bot).card : ℤ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg (Nat.cast : ℕ → ℤ) (congrArg Finset.card (Finset.ext ?_))
    rintro ⟨K, K'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hN]
    constructor
    · rintro ⟨hK, hK', hd⟩
      have hne : K ≠ K' := by
        rintro rfl
        obtain ⟨x, hx⟩ := nonempty_of_rank_eq hK
        exact Set.disjoint_left.1 hd hx hx
      have hJ0 : J K K' = bot :=
        SetLike.coe_injective (by rw [hJ]; exact Set.disjoint_iff_inter_eq_empty.1 hd)
      refine ⟨⟨hK, hK', hne, ?_⟩, hJ0⟩
      rw [hJ0, hbotrank]
      omega
    · rintro ⟨⟨hK, hK', -, -⟩, hJ0⟩
      refine ⟨hK, hK', ?_⟩
      rw [Set.disjoint_iff_inter_eq_empty, ← hJ, hJ0]
      rfl
  -- (3) the signed count of the faces `Y ≤ J` of rank at most `k` is `[J = ∅]`
  obtain ⟨Ys, hYs⟩ : ∃ Ys : Finset (Face H), ∀ Y, Y ∈ Ys ↔ Y.rank ≤ k :=
    ⟨Finset.univ.filter fun Y ↦ Y.rank ≤ k, by simp⟩
  have hstep3 : ∀ p ∈ N, ∑ Y ∈ Ys, (-1 : ℤ) ^ Y.rank * (if Y ≤ J p.1 p.2 then 1 else 0) =
      if J p.1 p.2 = bot then 1 else 0 := by
    intro p hp
    obtain ⟨hK, hK', hne, hr1⟩ := (hN p).1 hp
    have hJk : (J p.1 p.2).rank ≤ k := by
      have := hJrank _ _ hK hK' hne
      omega
    set J0 := J p.1 p.2 with hJ0def
    have e1 : ∑ Y ∈ Ys, (-1 : ℤ) ^ Y.rank * (if Y ≤ J0 then 1 else 0) =
        ∑ Y : Face H, (-1 : ℤ) ^ Y.rank * (if Y ≤ J0 then 1 else 0) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun Y _ hY ↦ ?_
      have : ¬ Y ≤ J0 := fun h ↦
        hY ((hYs Y).2 (((Face.rank_strictMono hH).monotone h).trans hJk))
      simp [this]
    have e2 : ∑ Y : Face H, (-1 : ℤ) ^ Y.rank * (if Y ≤ J0 then 1 else 0) =
        ∑ᶠ (Y : Face H) (_ : Y ∈ Set.Icc bot J0), (-1 : ℤ) ^ Y.rank := by
      rw [finsum_cond_eq_sum_of_cond_iff _
        (t := Finset.univ.filter fun Y : Face H ↦ Y ∈ Set.Icc bot J0) (fun {_} _ ↦ by simp),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hI : Y ∈ Set.Icc bot J0 ↔ Y ≤ J0 := ⟨fun h ↦ h.2, fun h ↦ ⟨hbotle Y, h⟩⟩
      by_cases h : Y ≤ J0
      · simp [h, hI]
      · simp [h, hI]
    rw [e1, e2]
    by_cases hJ0 : J0 = bot
    · simp only [hJ0, ↓reduceIte, Set.Icc_self, finsum_mem_singleton, hbotrank, pow_zero]
    · rw [hH.finsum_Icc_neg_one_pow_rank (lt_of_le_of_ne (hbotle J0) (Ne.symm hJ0))]
      simp [hJ0]
  -- (4) exchange the order of summation
  have hfin : ∀ g : Face H → ℤ, ∑ᶠ Y : {Y : Face H // Y.rank ≤ k}, g Y.val = ∑ Y ∈ Ys, g Y := by
    intro g
    rw [finsum_subtype_eq_finsum_cond (f := g) (fun Y : Face H ↦ Y.rank ≤ k),
      finsum_cond_eq_sum_of_cond_iff _ (t := Ys) (fun {Y} _ ↦ (hYs Y).symm)]
  rw [hA, hfin fun Y : Face H ↦ (-1 : ℤ) ^ Y.rank *
    ((Nat.card {K : Face H // K.rank = k + 2 ∧ Y ≤ K} : ℤ) *
      ((Nat.card {K : Face H // K.rank = k + 2 ∧ Y ≤ K} : ℤ) - 1) -
        2 * (Nat.card {K : Face H // K.rank = k + 1 ∧ Y ≤ K} : ℤ))]
  simp only [hstep1]
  symm
  calc ∑ Y ∈ Ys, (-1 : ℤ) ^ Y.rank * ((N.filter fun p ↦ Y ≤ J p.1 p.2).card : ℤ)
      = ∑ Y ∈ Ys, ∑ p ∈ N, (-1 : ℤ) ^ Y.rank * (if Y ≤ J p.1 p.2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ p ∈ N, ∑ Y ∈ Ys, (-1 : ℤ) ^ Y.rank * (if Y ≤ J p.1 p.2 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ N, if J p.1 p.2 = bot then (1 : ℤ) else 0 := Finset.sum_congr rfl hstep3
    _ = ((N.filter fun p ↦ J p.1 p.2 = bot).card : ℤ) := by
        rw [Finset.card_filter]
        push_cast
        rfl

open Classical in
/-- Dimension four, with ordered pairs: for a `4`-polytope `H`, the ordered
pairs of disjoint facets (faces of rank `4`) number
`(f₃ (f₃ - 1) - 2 f₂) - ∑_x (φ x (φ x - 1) - 2 ρ x) + ∑_e (φ e (φ e - 1) - 2 ρ e)`, where `f₃` and
`f₂` are the numbers of faces of rank `4` and `3`, the sums run over the vertices `x` (rank `1`) and
the edges `e` (rank `2`), and `φ`, `ρ` are the numbers of faces of rank `4` and `3` containing the
face. -/
theorem natCard_disjoint_facets_eq_of_finrank_eq_four (hH : PolytopeSet H)
    (h4 : finrank ℝ (vectorSpan ℝ H) = 4) :
    (Nat.card {p : Face H × Face H // p.1.rank = 4 ∧ p.2.rank = 4 ∧
        Disjoint (p.1 : Set E) (p.2 : Set E)} : ℤ) =
      ((Nat.card {K : Face H // K.rank = 4} : ℤ) * ((Nat.card {K : Face H // K.rank = 4} : ℤ) - 1) -
          2 * (Nat.card {K : Face H // K.rank = 3} : ℤ)) -
        ∑ᶠ Y : {Y : Face H // Y.rank = 1},
          ((Nat.card {K : Face H // K.rank = 4 ∧ Y.val ≤ K} : ℤ) *
              ((Nat.card {K : Face H // K.rank = 4 ∧ Y.val ≤ K} : ℤ) - 1) -
            2 * (Nat.card {K : Face H // K.rank = 3 ∧ Y.val ≤ K} : ℤ)) +
        ∑ᶠ Y : {Y : Face H // Y.rank = 2},
          ((Nat.card {K : Face H // K.rank = 4 ∧ Y.val ≤ K} : ℤ) *
              ((Nat.card {K : Face H // K.rank = 4 ∧ Y.val ≤ K} : ℤ) - 1) -
            2 * (Nat.card {K : Face H // K.rank = 3 ∧ Y.val ≤ K} : ℤ)) := by
  have := hH.finite_face
  have := Fintype.ofFinite (Face H)
  rw [hH.natCard_disjoint_facets_eq_finsum (k := 2) (by omega)]
  set G : Face H → ℤ := fun Y ↦ ((Nat.card {K : Face H // K.rank = 2 + 2 ∧ Y ≤ K} : ℕ) : ℤ) *
      (((Nat.card {K : Face H // K.rank = 2 + 2 ∧ Y ≤ K} : ℕ) : ℤ) - 1) -
        2 * ((Nat.card {K : Face H // K.rank = 2 + 1 ∧ Y ≤ K} : ℕ) : ℤ) with hG
  set bot : Face H := ⟨∅, IsFaceOf.empty⟩ with hbot
  have hbotle : ∀ Y : Face H, bot ≤ Y := fun Y z hz ↦ hz.elim
  have h0 : ∀ Y : Face H, Y.rank = 0 ↔ Y = bot := fun Y ↦ by
    rw [Face.rank_eq_zero_iff]
    exact ⟨fun h ↦ SetLike.coe_injective h, fun h ↦ h ▸ rfl⟩
  -- split the sum over the faces of rank at most `2` by rank
  have hsplit : ∑ᶠ Y : {Y : Face H // Y.rank ≤ 2}, (-1 : ℤ) ^ Y.val.rank * G Y.val =
      (∑ᶠ Y : {Y : Face H // Y.rank = 0}, G Y.val) - ∑ᶠ Y : {Y : Face H // Y.rank = 1}, G Y.val +
        ∑ᶠ Y : {Y : Face H // Y.rank = 2}, G Y.val := by
    rw [finsum_subtype_eq_finsum_cond (f := fun Y : Face H ↦ (-1 : ℤ) ^ Y.rank * G Y)
      (fun Y : Face H ↦ Y.rank ≤ 2), finsum_subtype_eq_finsum_cond (f := G)
      (fun Y : Face H ↦ Y.rank = 0), finsum_subtype_eq_finsum_cond (f := G)
      (fun Y : Face H ↦ Y.rank = 1), finsum_subtype_eq_finsum_cond (f := G)
      (fun Y : Face H ↦ Y.rank = 2)]
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun Y : Face H ↦ Y.rank ≤ 2)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun Y : Face H ↦ Y.rank = 0)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun Y : Face H ↦ Y.rank = 1)
        (fun {_} _ ↦ by simp),
      finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter fun Y : Face H ↦ Y.rank = 2)
        (fun {_} _ ↦ by simp)]
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY0 : Y.rank = 0
    · simp [hY0]
    by_cases hY1 : Y.rank = 1
    · simp [hY1]
    by_cases hY2 : Y.rank = 2
    · simp [hY2]
    have : ¬ Y.rank ≤ 2 := by omega
    simp [hY0, hY1, hY2, this]
  rw [hsplit]
  have h0' : ∑ᶠ Y : {Y : Face H // Y.rank = 0}, G Y.val = G bot := by
    rw [finsum_eq_single _ ⟨bot, (h0 bot).2 rfl⟩]
    rintro ⟨Y, hY⟩ hne
    exact absurd (Subtype.ext ((h0 Y).1 hY)) hne
  rw [h0']
  have hfour : ∀ n : ℕ, Nat.card {K : Face H // K.rank = n ∧ bot ≤ K} =
      Nat.card {K : Face H // K.rank = n} := fun n ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbotle K⟩⟩)
  simp only [hG, hfour]

end PolytopeSet

end KalaiD5
