/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.TypeStar

/-!
# A finite first-moment count for biased edge colourings

The counting half of the biased probabilistic method.  An edge colouring is a function
`ω : Sym2 (Fin n) → Fin M`; the edge `e` is *red* if `ω e < a` and *blue* if `a ≤ ω e`, so a
uniformly random `ω` colours each edge red with probability `a / M`.  A union bound over all
`k`-subsets and `l`-subsets, phrased as a cardinality estimate on finsets of colourings, shows
that when the natural-number first-moment inequality holds, some colouring has in every
`k`-subset an edge that is not red and in every `l`-subset an edge that is not blue.

## Main declarations

* `SimpleGraph.exists_biased_coloring`: the existence of such a colouring.

## Implementation notes

The probability space is replaced by a finite counting space, so no measure theory is needed.
Real edge probabilities are handled in `CGMS.Ramsey.BiasedLowerBound` by rational approximation.
Counting is over `Sym2 (Fin n)`, which also contains the diagonal pairs; the diagonal never
enters a clique, and the proof only uses the off-diagonal pairs of each `k`-subset.

## Provenance

Supporting counting argument for `Ramsey_number_lower_gen` of L. C. Paulson's Archive of Formal
Proofs entry `Ramsey_Bounds`. See the file `NOTICE`.

## References

* [P. Erdős, *Some remarks on the theory of
  graphs*](https://doi.org/10.1090/S0002-9904-1947-08785-1)
* [L. C. Paulson, *Ramsey Number Bounds*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Ramsey_Bounds.html)
-/

public section

namespace SimpleGraph

/-- If the bad events together have fewer elements than the sample space, some outcome avoids
all of them. -/
private theorem exists_avoiding_of_sum_card_lt {Ω ι : Type*} [Fintype Ω]
    (s : Finset ι) (A : ι → Finset Ω) (h : ∑ i ∈ s, (A i).card < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i ∈ s, ω ∉ A i := by
  classical
  have hUnion : (s.biUnion A).card < (Finset.univ : Finset Ω).card := by
    simpa using lt_of_le_of_lt Finset.card_biUnion_le h
  obtain ⟨ω, -, hωbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnion
  exact ⟨ω, fun i hi hωi => hωbad (Finset.mem_biUnion.mpr ⟨i, hi, hωi⟩)⟩

/-- The edges of the complete graph on `s`: the non-diagonal elements of `s.sym2`. -/
private def cliqueEdges {α : Type*} [DecidableEq α] (s : Finset α) : Finset (Sym2 α) :=
  s.sym2.filter fun e => ¬ e.IsDiag

private theorem sym2_filter_isDiag {α : Type*} [DecidableEq α] (s : Finset α) :
    s.sym2.filter Sym2.IsDiag = s.image Sym2.diag := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨he, hdiag⟩
    refine ⟨e.diagElem hdiag, ?_, Sym2.diag_diagElem hdiag⟩
    rw [← Finset.diag_mem_sym2_iff, Sym2.diag_diagElem]
    exact he
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Finset.diag_mem_sym2_iff.mpr ha, Sym2.diag_isDiag a⟩

/-- A complete graph on `s` has `s.card.choose 2` edges. -/
private theorem card_cliqueEdges {α : Type*} [DecidableEq α] (s : Finset α) :
    (cliqueEdges s).card = s.card.choose 2 := by
  have hdiag_card : (s.sym2.filter Sym2.IsDiag).card = s.card := by
    rw [sym2_filter_isDiag, Finset.card_image_of_injective s Sym2.diag_injective]
  have hunion : s.sym2.filter Sym2.IsDiag ∪ cliqueEdges s = s.sym2 :=
    Finset.filter_union_filter_not_eq Sym2.IsDiag s.sym2
  have hdisj : Disjoint (s.sym2.filter Sym2.IsDiag) (cliqueEdges s) :=
    Finset.disjoint_filter_filter_not s.sym2 s.sym2 Sym2.IsDiag
  have hcardunion := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_sym2, hdiag_card] at hcardunion
  have hpascal : (s.card + 1).choose 2 = s.card.choose 1 + s.card.choose 2 :=
    Nat.choose_succ_succ s.card 1
  rw [Nat.choose_one_right] at hpascal
  omega

/-- Every edge of the complete graph on `s` joins two distinct members of `s`. -/
private theorem exists_pair_of_mem_cliqueEdges {α : Type*} [DecidableEq α] {s : Finset α}
    {e : Sym2 α} (he : e ∈ cliqueEdges s) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ e = s(x, y) := by
  simp only [cliqueEdges, Finset.mem_filter] at he
  obtain ⟨hmem, hnd⟩ := he
  induction e using Sym2.ind with
  | _ x y =>
    rw [Finset.mk_mem_sym2_iff] at hmem
    rw [Sym2.mk_isDiag_iff] at hnd
    exact ⟨x, hmem.1, y, hmem.2, hnd, rfl⟩

/-- The cardinality of a `Fintype.piFinset` whose constraint depends on membership in a fixed
set of coordinates splits as a product over the two parts. -/
private theorem card_piFinset_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (T : Finset ι) (s t : ∀ i, Finset (β i)) :
    (Fintype.piFinset (fun i => if i ∈ T then s i else t i)).card =
      (∏ i ∈ T, (s i).card) * (∏ i ∈ Finset.univ \ T, (t i).card) := by
  rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ T), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]

/-- The colour values counting as red: those strictly below the threshold `a`. -/
private def redSet (M a : ℕ) : Finset (Fin M) := Finset.univ.filter fun v => (v : ℕ) < a

/-- The colour values counting as blue: those at least `a`. -/
private def blueSet (M a : ℕ) : Finset (Fin M) := Finset.univ.filter fun v => a ≤ (v : ℕ)

private theorem redSet_card {M a : ℕ} (ha : a ≤ M) : (redSet M a).card = a := by
  rw [redSet, Fin.card_filter_val_lt]
  omega

private theorem blueSet_card {M a : ℕ} (ha : a ≤ M) : (blueSet M a).card = M - a := by
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (fun v : Fin M => (v : ℕ) < a)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have := redSet_card ha
  simp only [redSet, not_lt] at this hcard
  rw [blueSet]
  omega

/-- The bad event that all edges inside `S` get a colour value in `c`. -/
private def cliqueBadEvent {n : ℕ} (M : ℕ) (c : Finset (Fin M)) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n) → Fin M) :=
  Fintype.piFinset fun e => if e ∈ cliqueEdges S then c else Finset.univ

private theorem card_cliqueBadEvent {n : ℕ} (M : ℕ) (c : Finset (Fin M)) (S : Finset (Fin n)) :
    (cliqueBadEvent M c S).card =
      c.card ^ (S.card.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - S.card.choose 2) := by
  unfold cliqueBadEvent
  rw [card_piFinset_ite]
  congr 1
  · rw [Finset.prod_const, card_cliqueEdges]
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_cliqueEdges]

/-- A colouring avoiding the bad event of `S` has an edge inside `S` with a colour value
outside `c`. -/
private theorem exists_edge_of_not_mem_cliqueBadEvent {n M : ℕ} {c : Finset (Fin M)}
    {S : Finset (Fin n)} {ω : Sym2 (Fin n) → Fin M} (h : ω ∉ cliqueBadEvent M c S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ω s(x, y) ∉ c := by
  rw [cliqueBadEvent, Fintype.mem_piFinset] at h
  push Not at h
  obtain ⟨e, he⟩ := h
  by_cases hein : e ∈ cliqueEdges S
  · simp only [hein, ↓reduceIte] at he
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := exists_pair_of_mem_cliqueEdges hein
    exact ⟨x, hx, y, hy, hxy, he⟩
  · simp only [hein, ↓reduceIte] at he
    exact absurd (Finset.mem_univ (ω e)) he

/-- **A good biased colouring exists.**  If the natural-number first-moment bound holds for the
edge probability `a / M`, some colouring `ω : Sym2 (Fin n) → Fin M` has, in every `k`-subset, an
edge of value at least `a` (not red) and, in every `l`-subset, an edge of value below `a` (not
blue). -/
theorem exists_biased_coloring {n : ℕ} (k l M a : ℕ) (ha : a ≤ M)
    (hbound : n.choose k * a ^ (k.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) +
        n.choose l * (M - a) ^ (l.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) <
      M ^ Fintype.card (Sym2 (Fin n))) :
    ∃ ω : Sym2 (Fin n) → Fin M,
      (∀ S : Finset (Fin n), S.card = k → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a ≤ (ω s(x, y) : ℕ)) ∧
      (∀ S : Finset (Fin n), S.card = l → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ (ω s(x, y) : ℕ) < a) := by
  classical
  set ι := Finset (Fin n) ⊕ Finset (Fin n)
  set P : ℕ → Finset (Finset (Fin n)) := fun m => (Finset.univ : Finset (Fin n)).powersetCard m
  set s : Finset ι := (P k).image Sum.inl ∪ (P l).image Sum.inr with hsdef
  set A : ι → Finset (Sym2 (Fin n) → Fin M) :=
    Sum.elim (cliqueBadEvent M (redSet M a)) (cliqueBadEvent M (blueSet M a)) with hAdef
  have hred : ∀ S ∈ P k, (A (Sum.inl S)).card =
      a ^ (k.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    change (cliqueBadEvent M (redSet M a) S).card = _
    rw [card_cliqueBadEvent, redSet_card ha, hS.2]
  have hblue : ∀ S ∈ P l, (A (Sum.inr S)).card =
      (M - a) ^ (l.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    change (cliqueBadEvent M (blueSet M a) S).card = _
    rw [card_cliqueBadEvent, blueSet_card ha, hS.2]
  have hdisj : Disjoint ((P k).image (Sum.inl : _ → ι)) ((P l).image Sum.inr) := by
    rw [Finset.disjoint_left]
    rintro (S | S) hS1 hS2
    · obtain ⟨T, -, hT⟩ := Finset.mem_image.mp hS2
      exact absurd hT (by simp)
    · obtain ⟨T, -, hT⟩ := Finset.mem_image.mp hS1
      exact absurd hT (by simp)
  have hsum : ∑ i ∈ s, (A i).card =
      n.choose k * a ^ (k.choose 2) * M ^ (Fintype.card (Sym2 (Fin n)) - k.choose 2) +
        n.choose l * (M - a) ^ (l.choose 2) *
          M ^ (Fintype.card (Sym2 (Fin n)) - l.choose 2) := by
    rw [hsdef, Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => Sum.inl_injective h),
      Finset.sum_image (fun x _ y _ h => Sum.inr_injective h),
      Finset.sum_congr rfl hred, Finset.sum_congr rfl hblue, Finset.sum_const, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
  have hlt : ∑ i ∈ s, (A i).card < Fintype.card (Sym2 (Fin n) → Fin M) := by
    rw [hsum, Fintype.card_fun, Fintype.card_fin]
    exact hbound
  obtain ⟨ω, hω⟩ := exists_avoiding_of_sum_card_lt s A hlt
  refine ⟨ω, fun S hS => ?_, fun S hS => ?_⟩
  · have hmem : Sum.inl S ∈ s := Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩))
    obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_edge_of_not_mem_cliqueBadEvent (hω _ hmem)
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    simpa [redSet] using h
  · have hmem : Sum.inr S ∈ s := Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩))
    obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_edge_of_not_mem_cliqueBadEvent (hω _ hmem)
    refine ⟨x, hx, y, hy, hxy, ?_⟩
    simpa [blueSet] using h

end SimpleGraph
