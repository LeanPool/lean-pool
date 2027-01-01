/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Counting.FlagFibres
public import LeanPool.KalaiD5.Counting.SimplexFaces
public import LeanPool.KalaiD5.LocalGeometry.CoverMoment
public import LeanPool.KalaiD5.LocalGeometry.EdgeDefect

/-!
# The cover moment of a seven-vertex four-polytope: tetrahedral adjacencies and the cover count

Let `X` be a four-polytope with seven vertices (`hX`, `h4`, `h7`) all of whose facets (faces of
rank `4`) have at most five vertices (`hcap`). With `V(S) = extremePoints ℝ S`, `#T` the number of
facets with four vertices, `#S`, `#Z` those with five vertices and `8`, `9` edges, `#L = #S + #Z`
those with five vertices, and `#F = #T + #L` all facets:
* `natCard_adjacent_tetrahedra` (c): the number of ordered pairs of adjacent tetrahedra (`2 A_TT`;
  facets `R, S` are adjacent if `R ∩ S` is a face of rank `3`) is
  `4 #T - 5 #S - 6 #Z + #L (#L - 1)`. The `2`-faces of a facet `R` biject with the facets adjacent
  to `R` (F5, `natCard_adj_eq`), and `f₂ = 4, 5, 6` for `T, S, Z`; two facets with five vertices are
  adjacent (F6, `adj_of_five`). So the neighbours of a facet with five vertices split as `#L - 1`
  large ones and `f₂ - (#L - 1)` tetrahedra, and the ordered pairs (tetrahedron, large facet) are
  counted from both sides (`card_adjacent_abstract`).
* `coverFacetPairs_eq` (d): the number `2 N` of ordered covering pairs of facets is
  `2 (#F - 1) (#F + #L) + 4 #T - 5 #S - 6 #Z + #L (#L - 1) - ∑_w k_w (k_w - 1)` with
  `k_w = facetExcess X w + 4` the number of facets through `w`. For distinct facets the indicator
  of a covering pair is `1 - δ + [δ = 2]`, where `δ` is the number of vertices in neither facet
  (`δ ∈ {0, 1, 2}` and `δ = 2` exactly for adjacent tetrahedra); then
  `∑_{R ≠ S} δ = ∑_w (#F - k_w)(#F - k_w - 1)` and `∑_w k_w = 4 #T + 5 #L`
  (`card_cover_abstract`).

The double counts are proved for abstract finite data (facets, vertices, incidence, adjacency) and
then specialised to the geometric facets and vertices.
-/

@[expose] public section

open Set Module Finset

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

section Abstract

variable {F : Type*} [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- The count of adjacent pairs of tetrahedra, in terms of abstract data: `v R` is the number of
vertices of the facet `R`, `f2 R` its number of `2`-faces, `e R` its number of edges and
`adj R S` the adjacency. -/
private theorem card_adjacent_abstract (v f2 e : F → ℕ) (adj : F → F → Prop) [DecidableRel adj]
    (hsymm : ∀ R S, adj R S → adj S R) (hirr : ∀ R, ¬ adj R R)
    (hv : ∀ R, v R = 4 ∨ v R = 5)
    (hnbr : ∀ R, (univ.filter (adj R)).card = f2 R)
    (h4 : ∀ R, v R = 4 → f2 R = 4)
    (h5 : ∀ R, v R = 5 → (e R = 8 ∧ f2 R = 5) ∨ (e R = 9 ∧ f2 R = 6))
    (hL : ∀ R S, R ≠ S → v R = 5 → v S = 5 → adj R S) :
    ((univ.filter fun p : F × F => v p.1 = 4 ∧ v p.2 = 4 ∧ adj p.1 p.2).card : ℤ) =
      4 * (univ.filter fun R => v R = 4).card
        - 5 * (univ.filter fun R => v R = 5 ∧ e R = 8).card
        - 6 * (univ.filter fun R => v R = 5 ∧ e R = 9).card
        + (univ.filter fun R => v R = 5).card * (((univ.filter fun R => v R = 5).card : ℤ) - 1)
          := by
  classical
  set L := (univ.filter fun R => v R = 5).card with hLdef
  have hrow : ∀ R, (f2 R : ℤ) = ∑ S, if adj R S then 1 else 0 := fun R ↦ by
    rw [← hnbr R, Finset.natCast_card_filter]
  have hrow45 : ∀ R, (f2 R : ℤ) = (∑ S, if v S = 4 ∧ adj R S then (1 : ℤ) else 0) +
      ∑ S, if v S = 5 ∧ adj R S then (1 : ℤ) else 0 := fun R ↦ by
    rw [hrow R, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rcases hv S with h | h <;> simp [h]
  have hrow5 : ∀ R, v R = 5 →
      (∑ S, if v S = 5 ∧ adj R S then (1 : ℤ) else 0) = L - 1 := fun R hR ↦ by
    rw [← Finset.natCast_card_filter]
    have hset : (univ.filter fun S => v S = 5 ∧ adj R S) =
        (univ.filter fun S => v S = 5).erase R := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e ↦ hirr R (e ▸ h2), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, hL R S (Ne.symm h1) hR h2⟩
    have hpos : 1 ≤ L := Finset.card_pos.2 ⟨R, by simp [hR]⟩
    rw [hset, card_erase_of_mem (by simp [hR]), Nat.cast_sub hpos]
    simp
  have hA : ((univ.filter fun p : F × F => v p.1 = 4 ∧ v p.2 = 4 ∧ adj p.1 p.2).card : ℤ) =
      ∑ R, if v R = 4 then ∑ S, (if v S = 4 ∧ adj R S then (1 : ℤ) else 0) else 0 := by
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_congr rfl fun S _ ↦ by simp [h]
    · simp [h]
  have hB : ∑ R, (if v R = 4 then ∑ S, (if v S = 5 ∧ adj R S then (1 : ℤ) else 0) else 0) =
      ∑ S, if v S = 5 then ∑ R, (if v R = 4 ∧ adj S R then (1 : ℤ) else 0) else 0 := by
    calc _ = ∑ R, ∑ S, if v R = 4 ∧ v S = 5 ∧ adj R S then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun R _ ↦ ?_
          split_ifs with h
          · exact Finset.sum_congr rfl fun S _ ↦ by simp [h]
          · simp [h]
      _ = ∑ S, ∑ R, if v R = 4 ∧ v S = 5 ∧ adj R S then (1 : ℤ) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs with h
          · refine Finset.sum_congr rfl fun R _ ↦ ?_
            refine if_congr ?_ rfl rfl
            simp only [h, true_and]
            exact ⟨fun ⟨a, b⟩ ↦ ⟨a, hsymm _ _ b⟩, fun ⟨a, b⟩ ↦ ⟨a, hsymm _ _ b⟩⟩
          · simp [h]
  -- the tetrahedra: each has four neighbours
  have hT : ∑ R, (if v R = 4 then ∑ S, (if v S = 4 ∧ adj R S then (1 : ℤ) else 0) else 0) =
      4 * ((univ.filter fun R => v R = 4).card : ℤ) -
        ∑ R, (if v R = 4 then ∑ S, (if v S = 5 ∧ adj R S then (1 : ℤ) else 0) else 0) := by
    rw [Finset.natCast_card_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    split_ifs with h
    · have := hrow45 R
      rw [h4 R h] at this
      push_cast at this
      linarith
    · simp
  -- the facets with five vertices
  have hS : ∑ S, (if v S = 5 then ∑ R, (if v R = 4 ∧ adj S R then (1 : ℤ) else 0) else 0) =
      5 * ((univ.filter fun R => v R = 5 ∧ e R = 8).card : ℤ) +
        6 * ((univ.filter fun R => v R = 5 ∧ e R = 9).card : ℤ) - L * (L - 1) := by
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    have hLL : (L : ℤ) * (L - 1) = ∑ S, if v S = 5 then ((L : ℤ) - 1) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hLL, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : v S = 5
    · have h45 := hrow45 S
      have h5' := hrow5 S h
      have hnot : (∑ R, if v R = 4 ∧ adj S R then (1 : ℤ) else 0) = f2 S - (L - 1) := by
        linarith
      simp only [h, ↓reduceIte, hnot, true_and]
      rcases h5 S h with ⟨h8, h2⟩ | ⟨h9, h2⟩
      · simp [h8, h2]
      · simp [h9, h2]
    · simp [h]
  rw [hA, hT, hB, hS]
  ring

/-- For a `0/1`-valued `a`, the ordered pairs of distinct indices with `a = 1` number
`m² - m`, where `m = ∑ a`. -/
private theorem sum_sum_ne_mul (a : F → ℤ) (ha : ∀ R, a R = 0 ∨ a R = 1) :
    ∑ R, ∑ S, (if R ≠ S then a R * a S else 0) = (∑ R, a R) * (∑ R, a R) - ∑ R, a R := by
  have hrow : ∀ R, ∑ S, (if R ≠ S then a R * a S else 0) = a R * (∑ S, a S) - a R := fun R ↦ by
    have : ∀ S, (if R ≠ S then a R * a S else 0) = a R * a S - if R = S then a R * a S else 0 :=
      fun S ↦ by split_ifs <;> simp_all
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rcases ha R with h | h <;> simp [h]
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.sum_mul]

omit [DecidableEq F] in
/-- The cover count, in terms of abstract data: `W` is the set of vertices, `inc R w` says that the
facet `R` contains the vertex `w`, `v R` is the number of vertices of `R`, and `adj R S` is the
adjacency. -/
private theorem card_cover_abstract {ι : Type*} (W : Finset ι) (inc : F → ι → Prop)
    [∀ R, DecidablePred (inc R)] (v : F → ℕ) (adj : F → F → Prop) [DecidableRel adj]
    (hW : W.card = 7) (hv : ∀ R, v R = 4 ∨ v R = 5)
    (hvdef : ∀ R, v R = (W.filter (inc R)).card)
    (hdiag : ∀ R, ¬ ∀ w ∈ W, inc R w) (hirr : ∀ R, ¬ adj R R)
    (hunion : ∀ R S, R ≠ S → 5 ≤ (W.filter fun w => inc R w ∨ inc S w).card)
    (hunion5 : ∀ R S, R ≠ S →
      ((W.filter fun w => inc R w ∨ inc S w).card = 5 ↔ v R = 4 ∧ v S = 4 ∧ adj R S)) :
    ((univ.filter fun p : F × F => ∀ w ∈ W, inc p.1 w ∨ inc p.2 w).card : ℤ) =
      2 * ((Fintype.card F : ℤ) - 1) *
          ((Fintype.card F : ℤ) + (univ.filter fun R => v R = 5).card)
        + (univ.filter fun p : F × F => v p.1 = 4 ∧ v p.2 = 4 ∧ adj p.1 p.2).card
        - ∑ w ∈ W, ((univ.filter fun R => inc R w).card : ℤ) *
            (((univ.filter fun R => inc R w).card : ℤ) - 1) := by
  classical
  set f : ℤ := (Fintype.card F : ℤ) with hf
  set k : ι → ℤ := fun w ↦ ((univ.filter fun R => inc R w).card : ℤ) with hk
  set δ : F → F → ℤ := fun R S ↦ ∑ w ∈ W, if ¬ inc R w ∧ ¬ inc S w then 1 else 0 with hδ
  have hUδ : ∀ R S, ((W.filter fun w => inc R w ∨ inc S w).card : ℤ) + δ R S = 7 := by
    intro R S
    rw [Finset.natCast_card_filter, hδ, ← Finset.sum_add_distrib]
    have : ∀ w ∈ W, ((if inc R w ∨ inc S w then (1 : ℤ) else 0) +
        if ¬ inc R w ∧ ¬ inc S w then 1 else 0) = 1 := by
      intro w _
      by_cases h1 : inc R w <;> by_cases h2 : inc S w <;> simp [h1, h2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hW]
    simp
  have hcover : ∀ R S, (∀ w ∈ W, inc R w ∨ inc S w) ↔
      (W.filter fun w => inc R w ∨ inc S w).card = 7 := fun R S ↦ by
    rw [← hW]
    exact Finset.card_filter_eq_iff.symm
  have hpt : ∀ R S, (if ∀ w ∈ W, inc R w ∨ inc S w then (1 : ℤ) else 0) =
      (if R ≠ S then 1 - δ R S else 0) + if v R = 4 ∧ v S = 4 ∧ adj R S then 1 else 0 := by
    intro R S
    by_cases hne : R = S
    · subst hne
      simp [hdiag R, hirr R]
    · have hc := hcover R S
      have h5 := hunion5 R S hne
      have h5' := hunion R S hne
      have hU := hUδ R S
      have hle : (W.filter fun w => inc R w ∨ inc S w).card ≤ 7 := hW ▸ Finset.card_filter_le _ _
      simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
      by_cases hcv : ∀ w ∈ W, inc R w ∨ inc S w <;> by_cases ha : v R = 4 ∧ v S = 4 ∧ adj R S
      · have := hc.1 hcv
        have := h5.2 ha
        omega
      · have := hc.1 hcv
        have : ¬ (W.filter fun w => inc R w ∨ inc S w).card = 5 := fun h ↦ ha (h5.1 h)
        simp only [eq_true hcv, eq_false ha, ↓reduceIte]
        omega
      · have := h5.2 ha
        have : ¬ (W.filter fun w => inc R w ∨ inc S w).card = 7 := fun h ↦ hcv (hc.2 h)
        simp only [eq_false hcv, eq_true ha, ↓reduceIte]
        omega
      · have : ¬ (W.filter fun w => inc R w ∨ inc S w).card = 5 := fun h ↦ ha (h5.1 h)
        have : ¬ (W.filter fun w => inc R w ∨ inc S w).card = 7 := fun h ↦ hcv (hc.2 h)
        simp only [eq_false hcv, eq_false ha, ↓reduceIte]
        omega
  have hC : ((univ.filter fun p : F × F => ∀ w ∈ W, inc p.1 w ∨ inc p.2 w).card : ℤ) =
      ∑ R, ∑ S, ((if R ≠ S then 1 - δ R S else 0) +
        if v R = 4 ∧ v S = 4 ∧ adj R S then (1 : ℤ) else 0) := by
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun S _ ↦ hpt R S
  have hA : ((univ.filter fun p : F × F => v p.1 = 4 ∧ v p.2 = 4 ∧ adj p.1 p.2).card : ℤ) =
      ∑ R, ∑ S, if v R = 4 ∧ v S = 4 ∧ adj R S then (1 : ℤ) else 0 := by
    rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  -- the vertices lying in neither facet of a pair
  set a : ι → F → ℤ := fun w R ↦ if inc R w then 0 else 1 with ha
  have hsum_a : ∀ w, ∑ R, a w R = f - k w := fun w ↦ by
    have : ∀ R, a w R = 1 - if inc R w then 1 else 0 := fun R ↦ by
      by_cases h : inc R w <;> simp [ha, h]
    simp only [this, Finset.sum_sub_distrib, hk, hf]
    rw [Finset.natCast_card_filter]
    simp
  have hδsum : ∑ R, ∑ S, (if R ≠ S then δ R S else 0) =
      ∑ w ∈ W, ((f - k w) * (f - k w) - (f - k w)) := by
    have h1 : ∀ R S, (if R ≠ S then δ R S else 0) =
        ∑ w ∈ W, if R ≠ S then a w R * a w S else 0 := fun R S ↦ by
      by_cases h : R ≠ S
      · simp only [ne_eq] at h ⊢
        simp only [h, not_false_eq_true, ↓reduceIte, hδ, ha]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases h1 : inc R w <;> by_cases h2 : inc S w <;> simp [h1, h2]
      · simp [h]
    calc _ = ∑ R, ∑ S, ∑ w ∈ W, if R ≠ S then a w R * a w S else 0 := by simp only [h1]
      _ = ∑ R, ∑ w ∈ W, ∑ S, if R ≠ S then a w R * a w S else 0 :=
          Finset.sum_congr rfl fun R _ ↦ Finset.sum_comm
      _ = ∑ w ∈ W, ∑ R, ∑ S, if R ≠ S then a w R * a w S else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [sum_sum_ne_mul (a w) fun R ↦ by by_cases h : inc R w <;> simp [ha, h], hsum_a w]
  have hdist : ∑ R : F, ∑ S : F, (if R ≠ S then (1 : ℤ) else 0) = f * f - f := by
    have : ∀ R : F, ∑ S, (if R ≠ S then (1 : ℤ) else 0) = f - 1 := fun R ↦ by
      rw [← Finset.natCast_card_filter, Finset.filter_ne, Finset.card_erase_of_mem (mem_univ R),
        hf, Nat.cast_sub (Finset.card_pos.2 ⟨R, mem_univ R⟩)]
      simp
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  -- `∑_w k_w = 4 t + 5 l` and `f = t + l`
  have hsumk : ∑ w ∈ W, k w = 4 * ((univ.filter fun R => v R = 4).card : ℤ) +
      5 * ((univ.filter fun R => v R = 5).card : ℤ) := by
    have h1 : ∑ w ∈ W, k w = ∑ R, (v R : ℤ) := by
      simp only [hk, Finset.natCast_card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [hvdef R, Finset.natCast_card_filter]
    rw [h1, Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rcases hv R with h | h <;> simp [h]
  have hft : f = ((univ.filter fun R => v R = 4).card : ℤ) +
      ((univ.filter fun R => v R = 5).card : ℤ) := by
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_add_distrib, hf,
      ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rcases hv R with h | h <;> simp [h]
  have hexp : ∑ w ∈ W, ((f - k w) * (f - k w) - (f - k w)) =
      7 * (f * (f - 1)) - 2 * (f - 1) * ∑ w ∈ W, k w + ∑ w ∈ W, k w * (k w - 1) := by
    have : ∀ w, ((f - k w) * (f - k w) - (f - k w)) =
        f * (f - 1) - 2 * (f - 1) * k w + k w * (k w - 1) := fun w ↦ by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hW,
      ← Finset.mul_sum]
    simp
  have hsplit : ∀ R S : F, (if R ≠ S then 1 - δ R S else 0) =
      (if R ≠ S then (1 : ℤ) else 0) - if R ≠ S then δ R S else 0 := fun R S ↦ by
    split_ifs <;> simp
  rw [hC]
  simp only [Finset.sum_add_distrib, hsplit, Finset.sum_sub_distrib]
  rw [← hA, hdist, hδsum, hexp]
  linear_combination (2 * (f - 1)) * hsumk - 8 * (f - 1) * hft

end Abstract

section Facets

variable {X : Set E}

/-- Two faces of equal rank, one below the other, coincide. -/
private theorem face_eq_of_le_of_rank_le (hX : PolytopeSet X) {K L : Face X} (hKL : K ≤ L)
    (h : L.rank ≤ K.rank) : K = L := by
  by_contra hne
  have := Face.rank_strictMono hX (lt_of_le_of_ne hKL hne)
  omega

/-- The intersection of two faces, as a face. -/
private def faceInter (R S : Face X) : Face X :=
  ⟨(R : Set E) ∩ S, R.isFaceOf.inter S.isFaceOf⟩

private theorem coe_faceInter (R S : Face X) : (faceInter R S : Set E) = (R : Set E) ∩ S := rfl

/-- The adjacency of two faces of `X`: their intersection is a face of rank `3` (a `2`-face). -/
private def Adj (R S : Face X) : Prop :=
  ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (R : Set E) ∩ (S : Set E)

private theorem Adj.symm {R S : Face X} (h : Adj R S) : Adj S R := by
  obtain ⟨K, hK, e⟩ := h
  exact ⟨K, hK, by rw [e, inter_comm]⟩

private theorem Adj.rank_faceInter {R S : Face X} (h : Adj R S) : (faceInter R S).rank = 3 := by
  obtain ⟨K, hK, e⟩ := h
  rw [← hK]
  exact congrArg Face.rank (SetLike.coe_injective e).symm

private theorem Adj.ne {R S : Face X} (h : Adj R S) (hR : R.rank = 4) : R ≠ S := by
  rintro rfl
  have := h.rank_faceInter
  have e : faceInter R R = R := SetLike.coe_injective (inter_self _)
  rw [e] at this
  omega

private theorem not_adj_self {R : Face X} (hR : R.rank = 4) : ¬ Adj R R := fun h ↦ h.ne hR rfl

/-- Distinct facets meet in a proper face of the first. -/
private theorem faceInter_lt (hX : PolytopeSet X) {R S : Face X} (hRS : R.rank = S.rank)
    (hne : R ≠ S) : faceInter R S < R :=
  lt_of_le_of_ne inter_subset_left fun h ↦ hne <| face_eq_of_le_of_rank_le hX
    (show (R : Set E) ⊆ S from fun x hx ↦
      (show x ∈ (faceInter R S : Set E) by rw [h]; exact hx).2) hRS.ge

/-- A ridge (a face of rank `3`) of a four-polytope lies in exactly two facets, so inside a facet
`R` there is a unique other facet. -/
private theorem exists_unique_other_facet (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {K R : Face X} (hK : K.rank = 3) (hR : R.rank = 4)
    (hKR : K ≤ R) :
    ∃ S : Face X, S.rank = 4 ∧ K ≤ S ∧ S ≠ R ∧
      ∀ S' : Face X, S'.rank = 4 → K ≤ S' → S' ≠ R → S' = S := by
  have h2 := hX.natCard_facets_ge_ridge (k := 2) h4 K (by omega)
  obtain ⟨a, b, hab, hall⟩ := Nat.card_eq_two_iff.1 h2
  have hmem : ∀ z : {F : Face X // K ≤ F ∧ F.rank = 2 + 2}, z = a ∨ z = b := fun z ↦ by
    have : z ∈ ({a, b} : Set _) := hall ▸ mem_univ z
    simpa using this
  let r : {F : Face X // K ≤ F ∧ F.rank = 2 + 2} := ⟨R, hKR, by omega⟩
  obtain ⟨c, hcr, hc⟩ : ∃ c : {F : Face X // K ≤ F ∧ F.rank = 2 + 2}, c ≠ r ∧ ∀ z, z = r ∨ z = c
    := by
    rcases hmem r with hr | hr
    · refine ⟨b, hr ▸ hab.symm, fun z ↦ ?_⟩
      rcases hmem z with h | h
      · exact Or.inl (h.trans hr.symm)
      · exact Or.inr h
    · refine ⟨a, hr ▸ hab, fun z ↦ ?_⟩
      rcases hmem z with h | h
      · exact Or.inr h
      · exact Or.inl (h.trans hr.symm)
  refine ⟨c.val, by have := c.property.2; omega, c.property.1, fun h ↦ hcr (Subtype.ext h),
      fun S' hS' hKS'
    hne ↦ ?_⟩
  rcases hc ⟨S', hKS', by omega⟩ with h | h
  · exact absurd (congrArg Subtype.val h) hne
  · exact congrArg Subtype.val h

/-- **(F5)**: the `2`-faces of a facet `R` of a four-polytope biject with the facets adjacent to `R`
(`natCard_facets_ge_ridge`, `Face.natCard_rank_eq`). -/
private theorem natCard_adj_eq (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {R : Face X} (hR : R.rank = 4) :
    Nat.card {S : {G : Face X // G.rank = 4} // Adj R S.val} =
      Nat.card {K : Face (R : Set E) // K.rank = 3} := by
  rw [Face.natCard_rank_eq R 3]
  let f : {S : {G : Face X // G.rank = 4} // Adj R S.val} →
      {K : Face X // (K : Set E) ⊆ R ∧ K.rank = 3} := fun S ↦
    ⟨faceInter R S.val.val, inter_subset_left, S.property.rank_faceInter⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun S S' h ↦ ?_, fun K ↦ ?_⟩)
  · have hK : faceInter R S.val.val = faceInter R S'.val.val := congrArg Subtype.val h
    obtain ⟨T, -, -, -, hT⟩ := exists_unique_other_facet hX h4 S.property.rank_faceInter hR
      (show faceInter R S.val.val ≤ R from inter_subset_left)
    have e1 : S.val.val = T := hT _ S.val.property (show faceInter R S.val.val ≤
        S.val.val from inter_subset_right)
      (S.property.ne hR).symm
    have e2 : S'.val.val = T := hT _ S'.val.property
      (show faceInter R S.val.val ≤ S'.val.val by rw [hK]; exact inter_subset_right)
          (S'.property.ne hR).symm
    exact Subtype.ext (Subtype.ext (e1.trans e2.symm))
  · obtain ⟨K, hKR, hK3⟩ := K
    obtain ⟨T, hT4, hKT, hTR, -⟩ := exists_unique_other_facet hX h4 hK3 hR hKR
    have hlt := faceInter_lt hX (hR.trans hT4.symm) hTR.symm
    have hle : K ≤ faceInter R T := fun x hx ↦ ⟨hKR hx, hKT hx⟩
    have hrk := Face.rank_strictMono hX hlt
    have hKe : K = faceInter R T := face_eq_of_le_of_rank_le hX hle (by omega)
    have hadj : Adj R T := ⟨K, hK3, by rw [hKe]; rfl⟩
    exact ⟨⟨⟨T, hT4⟩, hadj⟩, Subtype.ext hKe.symm⟩

/-- A facet of a four-polytope has at least four vertices. -/
private theorem four_le_ncard_extremePoints_facet (hX : PolytopeSet X) {R : Face X}
    (hR : R.rank = 4) : 4 ≤ (extremePoints ℝ (R : Set E)).ncard := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h := hRp.finrank_vectorSpan_add_one_le_ncard
    (R.nonempty_of_rank_eq_add_one (k := 3) hR)
  rw [R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR] at h
  exact h

/-- **(F6)** Two distinct facets with five vertices each, of a polytope with seven vertices, are
adjacent: `|V(R) ∩ V(S)| ≥ 10 - 7 = 3`, and `R ∩ S` is a proper face of `R` with three vertices. -/
private theorem adj_of_five (hX : PolytopeSet X) (h7 : (extremePoints ℝ X).ncard = 7)
    {R S : Face X} (hR : R.rank = 4) (hS : S.rank = 4) (hne : R ≠ S)
    (h5R : (extremePoints ℝ (R : Set E)).ncard = 5)
    (h5S : (extremePoints ℝ (S : Set E)).ncard = 5) : Adj R S := by
  have hRp : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have hSp : PolytopeSet (S : Set E) := S.isFaceOf.polytopeSet hX
  have hsub : ∀ F : Face X, extremePoints ℝ (F : Set E) ⊆ extremePoints ℝ X := fun F x hx ↦ by
    have h : extremePoints ℝ (F : Set E) = (F : Set E) ∩ extremePoints ℝ X :=
      F.isFaceOf.extremePoints_eq
    rw [h] at hx
    exact hx.2
  have hU : (extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (S : Set E)).ncard ≤ 7 :=
    h7 ▸ ncard_le_ncard (union_subset (hsub R) (hsub S)) hX.extremePoints_finite
  have hcard := ncard_union_add_ncard_inter (extremePoints ℝ (R : Set E))
    (extremePoints ℝ (S : Set E)) hRp.extremePoints_finite hSp.extremePoints_finite
  have hV : extremePoints ℝ ((R : Set E) ∩ S) =
      extremePoints ℝ (R : Set E) ∩ extremePoints ℝ (S : Set E) :=
    R.isFaceOf.extremePoints_inter S.isFaceOf
  have hlt := Face.rank_strictMono hX (faceInter_lt hX (hR.trans hS.symm) hne)
  refine ⟨faceInter R S, ?_, rfl⟩
  by_contra hne3
  have := Face.ncard_extremePoints_le_two hX (faceInter R S) (by omega)
  rw [coe_faceInter, hV] at this
  omega

open scoped Classical in
/-- The vertices of a facet, as a `Finset` filter of the vertices of `X`. -/
private theorem extremePoints_face_eq_coe_filter (hX : PolytopeSet X) (R : Face X) :
    extremePoints ℝ (R : Set E) =
      ↑(hX.extremePoints_finite.toFinset.filter fun w ↦ w ∈ (R : Set E)) := by
  have h : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
    R.isFaceOf.extremePoints_eq
  rw [h]
  ext w
  simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff]
  tauto

open scoped Classical in
/-- The union of the vertices of two facets, as a `Finset` filter of the vertices of `X`. -/
private theorem union_extremePoints_eq_coe_filter (hX : PolytopeSet X) (R S : Face X) :
    extremePoints ℝ (R : Set E) ∪ extremePoints ℝ (S : Set E) =
      ↑(hX.extremePoints_finite.toFinset.filter fun w ↦ w ∈ (R : Set E) ∨ w ∈ (S : Set E)) := by
  have hR : extremePoints ℝ (R : Set E) = (R : Set E) ∩ extremePoints ℝ X :=
    R.isFaceOf.extremePoints_eq
  have hS : extremePoints ℝ (S : Set E) = (S : Set E) ∩ extremePoints ℝ X :=
    S.isFaceOf.extremePoints_eq
  rw [hR, hS]
  ext w
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_inter_iff]
  tauto

/-- The counts of a facet with four or five vertices: `f₂ = 4` for a tetrahedron, and
`(f₁, f₂) = (8, 5)` or `(9, 6)` for a facet with five vertices (`natCard_rank_eq_choose`,
`five_vertex_counts`). -/
private theorem facet_counts (hX : PolytopeSet X) {R : Face X} (hR : R.rank = 4) :
    ((extremePoints ℝ (R : Set E)).ncard = 4 →
      Nat.card {K : Face (R : Set E) // K.rank = 3} = 4) ∧
    ((extremePoints ℝ (R : Set E)).ncard = 5 →
      (Nat.card {K : Face (R : Set E) // K.rank = 2} = 8 ∧
          Nat.card {K : Face (R : Set E) // K.rank = 3} = 5) ∨
        (Nat.card {K : Face (R : Set E) // K.rank = 2} = 9 ∧
          Nat.card {K : Face (R : Set E) // K.rank = 3} = 6)) := by
  have hP : PolytopeSet (R : Set E) := R.isFaceOf.polytopeSet hX
  have h3 : finrank ℝ (vectorSpan ℝ (R : Set E)) = 3 :=
    R.finrank_vectorSpan_of_rank_eq_add_one (k := 3) hR
  refine ⟨fun h4 ↦ ?_, fun h5 ↦ (five_vertex_counts hP h3 h5).1⟩
  have h := hP.natCard_rank_eq_choose (by omega : (extremePoints ℝ (R : Set E)).ncard =
    finrank ℝ (vectorSpan ℝ (R : Set E)) + 1) 3
  rw [h3] at h
  norm_num [Nat.choose] at h
  exact h

end Facets

section Counts

variable {X : Set E} [Fintype {G : Face X // G.rank = 4}]

/-- The facets with a property `P`, counted as a `Finset` filter. -/
private theorem natCard_facets_and (P : Face X → Prop)
    [DecidablePred fun R : {G : Face X // G.rank = 4} ↦ P R.val] :
    Nat.card {G : Face X // G.rank = 4 ∧ P G} =
      (univ.filter fun R : {G : Face X // G.rank = 4} ↦ P R.val).card := by
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun G : Face X ↦ G.rank = 4) P),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The ordered pairs of facets with a property `Q`, counted as a `Finset` filter. -/
private theorem natCard_facet_pairs (Q : Face X → Face X → Prop)
    [DecidablePred fun p : {G : Face X // G.rank = 4} × {G : Face X // G.rank = 4} ↦ Q p.1.val
      p.2.val] :
    Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧ Q p.1 p.2} =
      (univ.filter fun p : {G : Face X // G.rank = 4} × {G : Face X // G.rank = 4} ↦
        Q p.1.val p.2.val).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun p ↦ ⟨(⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2.1⟩), p.property.2.2⟩
      invFun := fun q ↦ ⟨(q.val.1.val, q.val.2.val), q.val.1.property, q.val.2.property, q.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Counts

section Main

variable {X : Set E}

open scoped Classical in
/-- **Part (c)**: for a seven-vertex four-polytope with at most five vertices on
every facet, the number of ordered pairs of adjacent tetrahedra (`2 A_TT`) is
`4 #T - 5 #S - 6 #Z + #L (#L - 1)`. Here `#T`, `#S`, `#Z`, `#L` count the facets with four vertices,
with five vertices and eight edges, with five vertices and nine edges, and with five vertices.
Each facet `R` has `f₂(R)` adjacent facets (`natCard_adj_eq`), with `f₂ = 4, 5, 6` for the kinds
`T, S, Z` (`facet_counts`), and two facets with five vertices are adjacent (`adj_of_five`). -/
theorem natCard_adjacent_tetrahedra (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    (Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧
        (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧ (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
        ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (p.1 : Set E) ∩ (p.2 : Set E)} : ℤ) =
      4 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} : ℤ)
        - 5 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} : ℤ)
        - 6 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} : ℤ)
        + (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} : ℤ) *
          ((Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} : ℤ)
            - 1) := by
  have := hX.finite_face
  let _ : Fintype {G : Face X // G.rank = 4} := Fintype.ofFinite _
  have key := card_adjacent_abstract (F := {G : Face X // G.rank = 4})
    (fun R ↦ (extremePoints ℝ (R.val : Set E)).ncard)
    (fun R ↦ Nat.card {K : Face (R.val : Set E) // K.rank = 3})
    (fun R ↦ Nat.card {K : Face (R.val : Set E) // K.rank = 2}) (fun R S ↦ Adj R.val S.val)
    (fun _ _ h ↦ h.symm) (fun R ↦ not_adj_self R.property)
    (fun R ↦ by
      have := four_le_ncard_extremePoints_facet hX R.property
      have := hcap R.val R.property
      omega)
    (fun R ↦ by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact natCard_adj_eq hX h4 R.property)
    (fun R hR ↦ (facet_counts hX R.property).1 hR) (fun R hR ↦ (facet_counts hX R.property).2 hR)
    (fun R S hne h5R h5S ↦ adj_of_five hX h7 R.property S.property (fun e ↦ hne (Subtype.ext e)) h5R
        h5S)
  rw [natCard_facet_pairs (fun R S : Face X ↦ (extremePoints ℝ (R : Set E)).ncard = 4 ∧
      (extremePoints ℝ (S : Set E)).ncard = 4 ∧
      ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (R : Set E) ∩ (S : Set E)),
    natCard_facets_and (fun G : Face X ↦ (extremePoints ℝ (G : Set E)).ncard = 4),
    natCard_facets_and (fun G : Face X ↦ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8),
    natCard_facets_and (fun G : Face X ↦ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9),
    natCard_facets_and (fun G : Face X ↦ (extremePoints ℝ (G : Set E)).ncard = 5)]
  exact key

open scoped Classical in
/-- **Part (d)**, the cover moment: for a seven-vertex four-polytope with at most
five vertices on every facet, the number `2 N` of ordered pairs of facets covering `V(X)` is
`2 (#F - 1) (#F + #L) + 4 #T - 5 #S - 6 #Z + #L (#L - 1) - ∑_w k_w (k_w - 1)`, where
`k_w = β_w + 4` is the number of facets through the vertex `w`. The indicator of a covering pair is
`1 - δ + [δ = 2]`, with `δ(R, S)` the number of vertices in neither facet; `δ = 2` exactly for
adjacent tetrahedra (`(a)`), and `∑_{R ≠ S} δ(R, S) = ∑_w (#F - k_w)(#F - k_w - 1)`. -/
theorem coverFacetPairs_eq (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (hcap : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard ≤ 5) :
    (coverFacetPairs X : ℤ) =
      2 * ((Nat.card {G : Face X // G.rank = 4} : ℤ) - 1) *
          ((Nat.card {G : Face X // G.rank = 4} : ℤ) +
            Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5})
        + 4 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} : ℤ)
        - 5 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} : ℤ)
        - 6 * (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
          Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} : ℤ)
        + (Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} : ℤ) *
          ((Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} : ℤ)
            - 1)
        - ∑ w ∈ hX.extremePoints_finite.toFinset,
          (facetExcess X w + 4) * (facetExcess X w + 3) := by
  have hc := natCard_adjacent_tetrahedra hX h4 h7 hcap
  have := hX.finite_face
  let _ : Fintype {G : Face X // G.rank = 4} := Fintype.ofFinite _
  have hW : hX.extremePoints_finite.toFinset.card = 7 := by
    rw [← Set.ncard_eq_toFinset_card _ hX.extremePoints_finite]
    exact h7
  have hdiag : ∀ R : {G : Face X // G.rank = 4},
      ¬ ∀ w ∈ hX.extremePoints_finite.toFinset, w ∈ (R.val : Set E) := fun R h ↦ by
    have hsub : X ⊆ (R.val : Set E) := by
      have := convexHull_min (fun w hw ↦ h w (hX.extremePoints_finite.mem_toFinset.2 hw))
        R.val.isFaceOf.convex
      rwa [hX.convexHull_extremePoints] at this
    have e : (R.val : Set E) = X := subset_antisymm R.val.isFaceOf.isExtreme.subset hsub
    have h3 := R.val.finrank_vectorSpan_of_rank_eq_add_one (k := 3) R.property
    rw [e, h4] at h3
    omega
  have hcov := card_cover_abstract (F := {G : Face X // G.rank = 4})
    hX.extremePoints_finite.toFinset (fun R w ↦ w ∈ (R.val : Set E))
    (fun R ↦ (extremePoints ℝ (R.val : Set E)).ncard) (fun R S ↦ Adj R.val S.val) hW
    (fun R ↦ by
      have := four_le_ncard_extremePoints_facet hX R.property
      have := hcap R.val R.property
      omega)
    (fun R ↦ by rw [extremePoints_face_eq_coe_filter hX R.val, Set.ncard_coe_finset])
    hdiag (fun R ↦ not_adj_self R.property)
    (fun R S hne ↦ by
      have h := five_le_ncard_extremePoints_union hX h4 R.property S.property (fun e ↦ hne
          (Subtype.ext e))
      rwa [union_extremePoints_eq_coe_filter hX, Set.ncard_coe_finset] at h)
    (fun R S hne ↦ by
      have h := ncard_extremePoints_union_eq_five_iff hX h4 R.property S.property (fun e ↦ hne
          (Subtype.ext e))
      rw [union_extremePoints_eq_coe_filter hX, Set.ncard_coe_finset] at h
      exact h)
  have e0 : coverFacetPairs X = (univ.filter fun p : {G : Face X // G.rank = 4} ×
      {G : Face X // G.rank = 4} ↦ ∀ w ∈ hX.extremePoints_finite.toFinset,
        w ∈ (p.1.val : Set E) ∨ w ∈ (p.2.val : Set E)).card := by
    unfold coverFacetPairs
    rw [natCard_facet_pairs (fun R S : Face X ↦
      ∀ w ∈ extremePoints ℝ X, w ∈ (R : Set E) ∨ w ∈ (S : Set E))]
    refine congrArg Finset.card (Finset.filter_congr fun p _ ↦ ?_)
    simp only [Set.Finite.mem_toFinset]
  have eA : (univ.filter fun p : {G : Face X // G.rank = 4} × {G : Face X // G.rank = 4} ↦
      (extremePoints ℝ (p.1.val : Set E)).ncard = 4 ∧ (extremePoints ℝ (p.2.val : Set E)).ncard =
          4 ∧
        Adj p.1.val p.2.val).card =
      Nat.card {p : Face X × Face X // p.1.rank = 4 ∧ p.2.rank = 4 ∧
        (extremePoints ℝ (p.1 : Set E)).ncard = 4 ∧ (extremePoints ℝ (p.2 : Set E)).ncard = 4 ∧
        ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (p.1 : Set E) ∩ (p.2 : Set E)} :=
    (natCard_facet_pairs (fun R S : Face X ↦ (extremePoints ℝ (R : Set E)).ncard = 4 ∧
      (extremePoints ℝ (S : Set E)).ncard = 4 ∧
      ∃ K : Face X, K.rank = 3 ∧ (K : Set E) = (R : Set E) ∩ (S : Set E))).symm
  have eL : (univ.filter fun R : {G : Face X // G.rank = 4} ↦
      (extremePoints ℝ (R.val : Set E)).ncard = 5).card =
      Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5} :=
    (natCard_facets_and (fun G : Face X ↦ (extremePoints ℝ (G : Set E)).ncard = 5)).symm
  have eF : Fintype.card {G : Face X // G.rank = 4} = Nat.card {G : Face X // G.rank = 4} :=
    Nat.card_eq_fintype_card.symm
  have ek : ∀ w ∈ hX.extremePoints_finite.toFinset,
      ((univ.filter fun R : {G : Face X // G.rank = 4} ↦ w ∈ (R.val : Set E)).card : ℤ) *
        (((univ.filter fun R : {G : Face X // G.rank = 4} ↦ w ∈ (R.val : Set E)).card : ℤ) - 1) =
      (facetExcess X w + 4) * (facetExcess X w + 3) := fun w _ ↦ by
    rw [← natCard_facets_and (fun G : Face X ↦ w ∈ (G : Set E))]
    unfold facetExcess
    ring
  rw [e0, hcov, eA, eL, eF, Finset.sum_congr rfl ek, hc]
  ring

end Main

end PolytopeSet

end KalaiD5
