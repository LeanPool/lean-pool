/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.TwentySevenLines.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Tritangent planes and skew triples

Three lines of a smooth cubic surface that pairwise meet lie in a plane, which cuts the surface in
exactly these three lines: the triangles of the intersection graph `meetGraph` are the tritangent
planes. A *skew triple* is a set of three pairwise skew lines.

## Main results

* `card_tritangentPlanes`: there are `45` tritangent planes;
* `card_skewTriples`: there are `720` skew triples;
* `exists_iso_skewTriple`: the automorphisms of the graph are transitive on skew triples;
* `card_levelSet`: for a skew triple `τ`, the numbers of lines outside `τ` meeting exactly
  `0, 1, 2, 3` lines of `τ` are `6, 9, 6, 3`.

## Implementation notes

Statements about all skew triples are checked by the kernel on `baseTriple = {a₀, a₁, a₂}` and
moved by automorphisms. Transitivity follows from the transitivity on ordered skew pairs: a line
skew to `a₀` and `a₁` lies in the orbit of `a₂` under the stabiliser of `(a₀, a₁)`.
-/

@[expose] public section

namespace LeanPool.TwentySevenLines

/-- The tritangent planes, as the triangles of the intersection graph. -/
def tritangentPlanes : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → meetGraph.Adj x y

/-- The skew triples: sets of three pairwise skew lines. -/
def skewTriples : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ meetGraph.Adj x y

/-- Counting the `n`-sets of lines satisfying a pairwise condition, through the list of sublists
of length `n` of `List.finRange 27`, on which the kernel computes cheaply. -/
theorem card_filter_powersetCard_univ (n : ℕ) (P : Finset (Fin 27) → Prop) [DecidablePred P]
    (b : Fin 27 → Fin 27 → Bool) (hb : ∀ s, P s ↔ ∀ x ∈ s, ∀ y ∈ s, b x y = true) :
    ((Finset.univ.powersetCard n).filter P).card =
      ((List.finRange 27).sublistsLen n).countP fun l => l.all fun x => l.all fun y => b x y := by
  rw [Finset.filter_congr fun s _ => hb s, Finset.card_def, Finset.filter_val,
    ← Multiset.countP_eq_card_filter]
  have e : ((Finset.univ.powersetCard n).val.countP fun s : Finset (Fin 27) =>
      ∀ x ∈ s, ∀ y ∈ s, b x y = true) =
      (((Finset.univ.powersetCard n).val.map Finset.val).countP fun m : Multiset (Fin 27) =>
        ∀ x ∈ m, ∀ y ∈ m, b x y = true) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    rfl
  rw [e, Finset.map_val_val_powersetCard]
  change Multiset.countP _ (Multiset.powersetCard n (List.finRange 27 : Multiset (Fin 27))) = _
  rw [Multiset.powersetCard_coe, Multiset.coe_countP, List.countP_map]
  refine List.countP_congr fun l _ => ?_
  simp [List.all_eq_true]

/-- **There are `45` tritangent planes.** -/
theorem card_tritangentPlanes : tritangentPlanes.card = 45 := by
  rw [tritangentPlanes, card_filter_powersetCard_univ 3 _ (fun x y => x == y || meetB x y)
    fun s => by simp [adj_iff, or_iff_not_imp_left]]
  decide +kernel

/-- **There are `720` skew triples.** -/
theorem card_skewTriples : skewTriples.card = 720 := by
  rw [skewTriples, card_filter_powersetCard_univ 3 _ (fun x y => !meetB x y)
    fun s => by simp [adj_iff]]
  decide +kernel

theorem mem_skewTriples {τ : Finset (Fin 27)} :
    τ ∈ skewTriples ↔ τ.card = 3 ∧ ∀ x ∈ τ, ∀ y ∈ τ, ¬ meetGraph.Adj x y := by
  simp [skewTriples, Finset.mem_powersetCard]

/-- The skew triple `{a₀, a₁, a₂}`. -/
def baseTriple : Finset (Fin 27) := {0, 1, 2}

theorem baseTriple_mem : baseTriple ∈ skewTriples :=
  mem_skewTriples.2 ⟨by decide, by decide +kernel⟩

/-- **The automorphisms are transitive on skew triples.** -/
theorem exists_iso_skewTriple {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    ∃ h : meetGraph ≃g meetGraph, τ = baseTriple.image h := by
  rw [mem_skewTriples] at hτ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hτ.1
  have hd := hτ.2
  have nab : ¬ meetGraph.Adj a b := hd a (by simp) b (by simp)
  have nac : ¬ meetGraph.Adj c a := hd c (by simp) a (by simp)
  have nbc : ¬ meetGraph.Adj c b := hd c (by simp) b (by simp)
  obtain ⟨f, hf0, hf1⟩ := exists_iso_of_skew ((SimpleGraph.compl_adj meetGraph a b).2 ⟨hab, nab⟩)
  have hc0 : ¬ meetGraph.Adj (f.symm c) 0 := fun h => nac (by
    rw [← f.apply_symm_apply c, ← hf0]
    exact f.map_adj_iff.2 h)
  have hc1 : ¬ meetGraph.Adj (f.symm c) 1 := fun h => nbc (by
    rw [← f.apply_symm_apply c, ← hf1]
    exact f.map_adj_iff.2 h)
  have hn0 : f.symm c ≠ 0 := fun h => hac (by rw [← hf0, ← h, f.apply_symm_apply])
  have hn1 : f.symm c ≠ 1 := fun h => hbc (by rw [← hf1, ← h, f.apply_symm_apply])
  have hs : sig 0 1 (f.symm c) = (false, false, false, false) := by
    rw [sig, beq_eq_false_iff_ne.2 hn0, beq_eq_false_iff_ne.2 hn1,
      Bool.eq_false_iff.2 fun h => hc0 ((adj_iff _ _).2 h),
      Bool.eq_false_iff.2 fun h => hc1 ((adj_iff _ _).2 h)]
  have e2 : cls 0 1 2 = 5 := by
    decide +kernel
  have e : cls 0 1 2 = cls 0 1 (f.symm c) := by
    rw [e2, cls, hs]
    rfl
  obtain ⟨g, hg0, hg1, hg2⟩ := (orbit_ordered ((SimpleGraph.compl_adj meetGraph 0 1).2
    ⟨by decide, by decide +kernel⟩) 2 (f.symm c)).2 e
  refine ⟨g.trans f, ?_⟩
  rw [baseTriple, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    iso_trans_apply, iso_trans_apply, iso_trans_apply, hg0, hg1, hg2, hf0, hf1,
    f.apply_symm_apply]

theorem image_image' (f g : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) :
    (X.image f).image g = X.image (f.trans g) := by
  rw [Finset.image_image]
  rfl

theorem image_symm (f : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) :
    (X.image f).image f.symm = X := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun x _ => f.symm_apply_apply x).trans Finset.image_id

theorem symm_image (f : meetGraph ≃g meetGraph) (X : Finset (Fin 27)) :
    (X.image f.symm).image f = X :=
  image_symm f.symm X

theorem image_mem_skewTriples (f : meetGraph ≃g meetGraph) {τ : Finset (Fin 27)}
    (h : τ ∈ skewTriples) : τ.image f ∈ skewTriples := by
  rw [mem_skewTriples] at h ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ f.injective, h.1], ?_⟩
  simp only [Finset.forall_mem_image, f.map_adj_iff]
  exact h.2

/-- Moving a set of lines by an automorphism does not change the number of members of an
invariant family containing it. -/
theorem card_filter_image (F : Finset (Finset (Fin 27)))
    (hF : ∀ (h : meetGraph ≃g meetGraph) X, X ∈ F → X.image h ∈ F)
    (h : meetGraph ≃g meetGraph) (τ : Finset (Fin 27)) :
    (F.filter (τ.image h ⊆ ·)).card = (F.filter (τ ⊆ ·)).card := by
  refine Finset.card_nbij' (fun X => X.image h.symm) (fun X => X.image h) ?_ ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter] at hX ⊢
    refine ⟨hF h.symm X hX.1, ?_⟩
    rw [← image_symm h τ]
    exact Finset.image_subset_image hX.2
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter] at hX ⊢
    exact ⟨hF h X hX.1, Finset.image_subset_image hX.2⟩
  · intro X _
    exact image_symm h.symm X
  · intro X _
    exact image_symm h X

/-! ## Lines meeting a given number of lines of a set -/

/-- The lines outside `τ` meeting exactly `k` lines of `τ`. -/
def levelSet (k : ℕ) (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ (τ.filter (meetGraph.Adj x)).card = k

theorem mem_levelSet {k : ℕ} {τ : Finset (Fin 27)} {x : Fin 27} :
    x ∈ levelSet k τ ↔ x ∉ τ ∧ (τ.filter (meetGraph.Adj x)).card = k := by
  rw [levelSet, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

theorem levelSet_image (h : meetGraph ≃g meetGraph) (k : ℕ) (τ : Finset (Fin 27)) :
    levelSet k (τ.image h) = (levelSet k τ).image h := by
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  have hf : (τ.image h).filter (meetGraph.Adj (h y)) =
      (τ.filter (meetGraph.Adj y)).image h := by
    rw [Finset.filter_image]
    exact congrArg (Finset.image h) (Finset.filter_congr fun z _ => h.map_adj_iff)
  rw [mem_levelSet, h.injective.mem_finset_image, h.injective.mem_finset_image, mem_levelSet, hf,
    Finset.card_image_of_injective _ h.injective]

/-- **The lines outside a skew triple `τ`.** The numbers of lines outside `τ` meeting exactly
`0, 1, 2, 3` lines of `τ` are `6, 9, 6, 3`. -/
theorem card_levelSet {τ : Finset (Fin 27)} (hτ : τ ∈ skewTriples) :
    (levelSet 0 τ).card = 6 ∧ (levelSet 1 τ).card = 9 ∧ (levelSet 2 τ).card = 6 ∧
      (levelSet 3 τ).card = 3 := by
  obtain ⟨h, rfl⟩ := exists_iso_skewTriple hτ
  simp only [levelSet_image, Finset.card_image_of_injective _ h.injective]
  decide +kernel

end LeanPool.TwentySevenLines
