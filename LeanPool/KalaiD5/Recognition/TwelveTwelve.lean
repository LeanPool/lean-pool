/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.LocalSignature
public import LeanPool.KalaiD5.Counting.VertexDegree
public import LeanPool.KalaiD5.LocalGeometry.StrictPartners
public import LeanPool.KalaiD5.Rigidity.SymmetricToricG2

/-!
# Dimension four with twelve vertices and twelve facets

A full-dimensional centred centrally symmetric polytope `X` in a four-dimensional space with
twelve vertices and twelve facets has more than `81` nonempty faces
(`CentralAt.eighty_one_lt_faceCount_of_ncard_eq_twelve_of_natCard_facets_eq_twelve`).

Suppose `s(X) ≤ 81` and write `f₀₃`, `f₁₃` for the vertex-facet and edge-facet flag counts.
1. `s = 25 + 2 f₁` gives `f₁ ≤ 28`; the charge bound `g ≤ 4 f₁ - 110` and `g ≥ 2` force `f₁ = 28`
   and `g = 2`, so `f₀₃ = 64` and `f₁₃ = 96`. As facet sums,
   `∑_F f₀(F) = 64` and `∑_F (2 f₁(F) - 3 f₀(F)) = 0`; the summands are nonnegative, so every
   facet is simple.
2. A facet contains no pair `±x`, so it has at most six vertices, and some facet `F` has six.
   It is full, with `f₁(F) = 9` and five facets (Euler).
3. `F` has at least `12` ordered strictly antipodal pairs, so the full-facet
   identity gives `f₁(X) = 2 f₁(F) + 12 ≥ 30`, a contradiction.

All differences are taken in `ℤ`.
-/

@[expose] public section

open Set Module

open scoped Pointwise

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The two facet sums of step 1, as flag counts (`natCard_flag_pair_eq_finsum`):
`∑_F f₀(F) = f₀₃` and `∑_F (2 f₁(F) - 3 f₀(F)) = 2 f₁₃ - 3 f₀₃`. -/
private theorem finsum_facets_eq_flag {X : Set E} (hX : PolytopeSet X) :
    (∑ᶠ F : {F : Face X // F.rank = 4}, ((extremePoints ℝ (F : Set E)).ncard : ℤ)) =
        Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} ∧
      (∑ᶠ F : {F : Face X // F.rank = 4},
          (2 * (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) -
            3 * (extremePoints ℝ (F : Set E)).ncard)) =
        2 * (Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) -
          3 * Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} := by
  have := hX.finite_face
  have hv : ∀ F : {F : Face X // F.rank = 4},
      ((extremePoints ℝ ((F : Face X) : Set E)).ncard : ℤ) =
        Nat.card {H : Face ((F : Face X) : Set E) // H.rank = 0 + 1} := fun F ↦ by
    exact_mod_cast (F.1.isFaceOf.polytopeSet hX).natCard_rank_eq_one.symm
  have h0 : (∑ᶠ F : {F : Face X // F.rank = 4}, ((extremePoints ℝ (F : Set E)).ncard : ℤ)) =
      Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} := by
    rw [finsum_congr hv, ← Nat.cast_finsum, ← hX.natCard_flag_pair_eq_finsum 0 3]
  refine ⟨h0, ?_⟩
  have h1 : (∑ᶠ F : {F : Face X // F.rank = 4},
      (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ)) =
      Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} := by
    rw [← Nat.cast_finsum, ← hX.natCard_flag_pair_eq_finsum 1 3]
  rw [finsum_sub_distrib (Set.toFinite _) (Set.toFinite _), ← mul_finsum, ← mul_finsum, h0, h1]

/-- A facet of a centred centrally symmetric four-polytope is a three-polytope whose vertices are
vertices of `X` and contain no antipodal pair; so it has at most half the vertices of `X`. -/
private theorem facet_facts {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (F : Face X) (hF : F.rank = 4) :
    PolytopeSet (F : Set E) ∧ finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 ∧
      extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X ∧
      Disjoint (extremePoints ℝ (F : Set E)) (-extremePoints ℝ (F : Set E)) ∧
      2 * (extremePoints ℝ (F : Set E)).ncard ≤ (extremePoints ℝ X).ncard := by
  have hne : (F : Set E).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, ← Face.rank_eq_zero_iff, hF]; omega
  have hpoly : PolytopeSet (F : Set E) := F.isFaceOf.polytopeSet hX
  have hdim : finrank ℝ (vectorSpan ℝ (F : Set E)) = 3 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one F hne; omega
  have hFX : (F : Set E) ≠ X := by
    intro h
    have : finrank ℝ (vectorSpan ℝ (F : Set E)) = 4 := by rw [h]; exact h4
    omega
  have hdisj : (F : Set E) ∩ -(F : Set E) = ∅ := hc.inter_neg_eq_empty F.isFaceOf hFX
  have hV : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ X :=
    F.isFaceOf.extremePoints_eq
  have hsub1 : extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := by
    rw [hV]; exact inter_subset_right
  have hsub2 : -extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := by
    rw [← hc.neg_extremePoints]; exact neg_subset_neg.2 hsub1
  have hdisj' : Disjoint (extremePoints ℝ (F : Set E)) (-extremePoints ℝ (F : Set E)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h1 : x ∈ (F : Set E) := (hV ▸ hx.1).1
    have h2 : -x ∈ (F : Set E) := (hV ▸ (show -x ∈ extremePoints ℝ (F : Set E) from hx.2)).1
    have : x ∈ (F : Set E) ∩ -(F : Set E) := ⟨h1, by simpa using h2⟩
    rw [hdisj] at this; exact this
  have hfinX := hX.extremePoints_finite
  have hfinF : (extremePoints ℝ (F : Set E)).Finite := hfinX.subset hsub1
  have hcardneg : (-extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ (F : Set E)).ncard := by
    rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective _ neg_injective]
  refine ⟨hpoly, hdim, hsub1, hdisj', ?_⟩
  calc 2 * (extremePoints ℝ (F : Set E)).ncard
      = (extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E)).ncard := by
        rw [Set.ncard_union_eq hdisj' hfinF (hfinF.neg), hcardneg]; ring
    _ ≤ (extremePoints ℝ X).ncard := Set.ncard_le_ncard (union_subset hsub1 hsub2) hfinX

/-- Step 1 to step 2: if the twelve facets carry `64` vertex incidences and the simplicity
slacks `2 f₁(F) - 3 f₀(F)` sum to `0`, then some facet is simple with at least six vertices. -/
private theorem exists_simple_facet {X : Set E} (hX : PolytopeSet X) (hc : CentralAt 0 X)
    (hvs : finrank ℝ (vectorSpan ℝ X) = 4) (hm : Nat.card {G : Face X // G.rank = 4} = 12)
    (hsum : (∑ᶠ F : {F : Face X // F.rank = 4}, ((extremePoints ℝ (F : Set E)).ncard : ℤ)) = 64)
    (hslack : (∑ᶠ F : {F : Face X // F.rank = 4},
        (2 * (Nat.card {K : Face (F : Set E) // K.rank = 2} : ℤ) -
          3 * (extremePoints ℝ (F : Set E)).ncard)) = 0) :
    ∃ F : Face X, F.rank = 4 ∧ 6 ≤ (extremePoints ℝ (F : Set E)).ncard ∧
      2 * Nat.card {K : Face (F : Set E) // K.rank = 2} =
        3 * (extremePoints ℝ (F : Set E)).ncard := by
  classical
  have := hX.finite_face
  have := Fintype.ofFinite {F : Face X // F.rank = 4}
  rw [finsum_eq_sum_of_fintype] at hsum hslack
  have hnonneg : ∀ F ∈ (Finset.univ : Finset {F : Face X // F.rank = 4}),
      (0 : ℤ) ≤ 2 * (Nat.card {K : Face ((F : Face X) : Set E) // K.rank = 2} : ℤ) -
          3 * (extremePoints ℝ ((F : Face X) : Set E)).ncard := by
    intro F _
    obtain ⟨hpoly, hdim, -⟩ := facet_facts hX hc hvs F.1 F.2
    have := hpoly.finrank_mul_ncard_le_two_mul_natCard
    rw [hdim] at this
    have : (3 * (extremePoints ℝ ((F : Face X) : Set E)).ncard : ℤ) ≤
        2 * Nat.card {K : Face ((F : Face X) : Set E) // K.rank = 2} := by exact_mod_cast this
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hslack
  by_contra hcon
  push Not at hcon
  have hle : ∀ F ∈ (Finset.univ : Finset {F : Face X // F.rank = 4}),
      ((extremePoints ℝ ((F : Face X) : Set E)).ncard : ℤ) ≤ 5 := by
    intro F hF
    by_contra h5
    push Not at h5
    have h6 : 6 ≤ (extremePoints ℝ ((F : Face X) : Set E)).ncard := by omega
    have := hzero F hF
    exact (hcon F.1 F.2 h6 (by omega)).elim
  have := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hm] at this
  norm_num at this
  linarith

/-- Steps 2 and 3: a simple facet with six vertices of a centred centrally symmetric four-polytope
with twelve vertices is full and forces at least thirty edges. -/
private theorem thirty_le_natCard_edges [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hn : (extremePoints ℝ X).ncard = 12) (F : Face X) (hF : F.rank = 4)
    (h6 : 6 ≤ (extremePoints ℝ (F : Set E)).ncard)
    (hsimple : 2 * Nat.card {K : Face (F : Set E) // K.rank = 2} =
      3 * (extremePoints ℝ (F : Set E)).ncard) :
    30 ≤ Nat.card {K : Face X // K.rank = 2} := by
  classical
  have hvs : finrank ℝ (vectorSpan ℝ X) = 4 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h4]
  obtain ⟨hpoly, hdim, hsub1, hdisj, h2le⟩ := facet_facts hX hc hvs F hF
  have hF6 : (extremePoints ℝ (F : Set E)).ncard = 6 := by omega
  have hfinX := hX.extremePoints_finite
  have hfinF : (extremePoints ℝ (F : Set E)).Finite := hfinX.subset hsub1
  have hsub2 : -extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := by
    rw [← hc.neg_extremePoints]; exact neg_subset_neg.2 hsub1
  have hcardneg : (-extremePoints ℝ (F : Set E)).ncard = (extremePoints ℝ (F : Set E)).ncard := by
    rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective _ neg_injective]
  -- the six vertices of `F` and their negatives are all twelve vertices of `X`
  have hunion : extremePoints ℝ (F : Set E) ∪ -extremePoints ℝ (F : Set E) =
      extremePoints ℝ X := by
    refine Set.eq_of_subset_of_ncard_le (union_subset hsub1 hsub2) ?_ hfinX
    rw [Set.ncard_union_eq hdisj hfinF hfinF.neg, hcardneg, hF6, hn]
  have hfullF : IsFullFacet F := by
    refine ⟨by rw [hF, h4], ?_⟩
    rw [← hunion]
    exact union_subset_union (extremePoints_subset) (neg_subset_neg.2 extremePoints_subset)
  -- `f₁(F) = 9` and, by Euler, `F` has five facets
  have hE3 := hpoly.euler_three hdim
  rw [hpoly.natCard_rank_eq_one, hF6] at hE3
  have hf1F : Nat.card {K : Face (F : Set E) // K.rank = 2} = 9 := by omega
  have hf2F : Nat.card {K : Face (F : Set E) // K.rank = 3} ≤ 5 := by
    rw [hf1F] at hE3; push_cast at hE3; omega
  have ha := hpoly.two_mul_ncard_le_natCard_isStrictlyAntipodal hdim hf2F
  rw [hF6] at ha
  have hedges := hc.natCard_edges_of_isFullFacet hX hfull hfullF (by omega)
  rw [hf1F] at hedges
  omega

/-- **Twelve vertices and twelve facets in dimension four.** A full-dimensional centred centrally
symmetric polytope in a four-dimensional space with twelve vertices and twelve facets has more
than `81` nonempty faces. -/
theorem CentralAt.eighty_one_lt_faceCount_of_ncard_eq_twelve_of_natCard_facets_eq_twelve
    [FiniteDimensional ℝ E] {X : Set E}
    (hX : PolytopeSet X) (hfull : FullDim X) (hc : CentralAt 0 X) (h4 : finrank ℝ E = 4)
    (hn : (extremePoints ℝ X).ncard = 12) (hm : Nat.card {G : Face X // G.rank = 4} = 12) :
    81 < faceCount X := by
  classical
  have hvs : finrank ℝ (vectorSpan ℝ X) = 4 := by
    rw [vectorSpan_eq_top_of_core (hc.core_zero hX hfull), finrank_top, h4]
  by_contra hle
  have hle' : (faceCount X : ℤ) ≤ 81 := by exact_mod_cast not_lt.mp hle
  have hs := hX.faceCount_eq_of_finrank_eq_four hvs
  have hg := hc.choose_two_sub_finrank_le_toricG2 hX (by omega)
  rw [hvs] at hg
  norm_num [Nat.choose] at hg
  have hgle := hX.toricG2_le_of_finrank_eq_four hvs
  -- the local flag identities in dimension four
  have hg03 := hX.toricG2_eq_flag_of_finrank_eq_four hvs
  have h13 := hX.natCard_flag_one_three_eq_of_finrank_eq_four hvs
  rw [hX.natCard_rank_eq_one] at h13
  rw [hn] at hgle hg03 h13
  rw [hm] at hgle hg03 hs
  push_cast at hgle hg03 hs h13
  -- `f₁ = 28` and `g₂ = 2`, hence `f₀₃ = 64` and `f₁₃ = 96`
  have hf1 : (Nat.card {K : Face X // K.rank = 2} : ℤ) = 28 := by omega
  have h03 : (Nat.card {p : Face X × Face X // p.1.rank = 1 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
      64 := by omega
  have h13' : (Nat.card {p : Face X × Face X // p.1.rank = 2 ∧ p.2.rank = 4 ∧ p.1 ≤ p.2} : ℤ) =
      96 := by omega
  -- so the facets carry `64` vertex incidences and every facet is simple
  obtain ⟨hsum, hslack⟩ := finsum_facets_eq_flag hX
  rw [h03] at hsum
  rw [h03, h13'] at hslack
  norm_num at hslack
  obtain ⟨F, hF, h6, hsimple⟩ := exists_simple_facet hX hc hvs hm hsum hslack
  have := thirty_le_natCard_edges hX hfull hc h4 hn F hF h6 hsimple
  omega

end KalaiD5
