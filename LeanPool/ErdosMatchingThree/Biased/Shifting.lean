/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.ErdosMatchingThree.Biased.BiasedMeasure

/-!
Shifting.lean — the shifting technique of Erdős–Ko–Rado and Frankl.

  `shift i j A` replaces j by i in every member of A for which this is possible (j ∈ X,
    i ∉ X) and gives a new set.

  * `shift_preserves_muP`   μ_p(shift i j A) = μ_p(A)
  * `shift_preserves_nu`    ν(shift i j A) ≤ ν(A)
  * `CrossDep.shift`        (A, A, A) cross-dependent ⟹ the same for shift i j A
  * `weight_shift_lt`       a shift with i < j that changes A decreases the total weight ∑_{X ∈ A}
    ∑_{x ∈ X} x
  * `exists_shifted`        (A, A, A) cross-dependent ⟹ there is a shifted up-set B with (B, B,
    B) cross-dependent, μ_p(A) ≤ μ_p(B)
  * `shifted_chain`         L¹¹ ⊇ L¹⁰ ⊇ L⁰¹ ⊇ L⁰⁰ for the four sections of a shifted up-set at its
    first two points
-/

@[expose] public section

open Finset

namespace FullEMC

variable {m : ℕ}

/-- Replace `j` by `i` in `X`, if `j ∈ X` and `i ∉ X`. -/
def shiftSet (i j : Fin m) (X : Finset (Fin m)) : Finset (Fin m) := if j ∈ X ∧ i ∉ X then insert i
    (X.erase j) else X

/-- **The `(i, j)`-shift**: every member `X` is replaced by `shiftSet i j X`,
  unless this set is already a member. -/
def shift (i j : Fin m) (A : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  A.filter (fun X => shiftSet i j X ∈ A) ∪ (A.filter fun X => shiftSet i j X ∉ A).image (shiftSet i
    j)

/-- `A` is shifted: replacing an element of a member by a smaller one gives a member. -/
def Shifted (A : Finset (Finset (Fin m))) : Prop :=
  ∀ X ∈ A, ∀ i j : Fin m, i < j → j ∈ X → i ∉ X → insert i (X.erase j) ∈ A

/-- The transposition of `i` and `j`, applied to a set. -/
def swapSet (i j : Fin m) (X : Finset (Fin m)) : Finset (Fin m) := X.map (Equiv.swap i
    j).toEmbedding

lemma mem_swapSet {i j x : Fin m} {X : Finset (Fin m)} : x ∈ swapSet i j X ↔ Equiv.swap i j x ∈ X
    := by
  rw [swapSet, mem_map_equiv, Equiv.symm_swap]

lemma card_swapSet (i j : Fin m) (X : Finset (Fin m)) : #(swapSet i j X) = #X := card_map _

lemma swapSet_injective (i j : Fin m) : Function.Injective (swapSet i j) := map_injective _

lemma disjoint_swapSet {i j : Fin m} {X Y : Finset (Fin m)} : Disjoint (swapSet i j X) (swapSet i j
    Y) ↔ Disjoint X Y :=
  disjoint_map _

lemma insert_erase_eq_swapSet {i j : Fin m} {X : Finset (Fin m)} (hj : j ∈ X) (hi : i ∉ X) :
    insert i (X.erase j) = swapSet i j X := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [mem_swapSet, mem_insert, mem_erase]
  rcases eq_or_ne x i with rfl | h1
  · simp [hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, h1]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma swapSet_of_notMem {i j : Fin m} {X : Finset (Fin m)} (hi : i ∉ X) (hj : j ∉ X) : swapSet i j
    X = X := by
  ext x
  rw [mem_swapSet]
  rcases eq_or_ne x i with rfl | h1
  · simp [hi, hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma shiftSet_of_pos {i j : Fin m} {X : Finset (Fin m)} (hj : j ∈ X) (hi : i ∉ X) : shiftSet i j X
    = swapSet i j X := by
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, insert_erase_eq_swapSet hj hi]

/-- A set that is replaced contains `j` and not `i`. -/
lemma moved {i j : Fin m} {A : Finset (Finset (Fin m))} {X : Finset (Fin m)} (hX : X ∈ A) (h :
    shiftSet i j X ∉ A) :
    j ∈ X ∧ i ∉ X := by
  by_contra hc
  rw [shiftSet, ite_eq_right hc] at h
  exact h hX

lemma shiftSet_injOn (i j : Fin m) (A : Finset (Finset (Fin m))) :
    Set.InjOn (shiftSet i j) (A.filter fun X => shiftSet i j X ∉ A : Finset (Finset (Fin m))) := by
  intro X hX Y hY h
  rw [mem_coe, mem_filter] at hX hY
  obtain ⟨a1, a2⟩ := moved hX.1 hX.2
  obtain ⟨b1, b2⟩ := moved hY.1 hY.2
  rw [shiftSet_of_pos a1 a2, shiftSet_of_pos b1 b2] at h
  exact swapSet_injective i j h

lemma mem_shift {i j : Fin m} {A : Finset (Finset (Fin m))} {Z : Finset (Fin m)} :
    Z ∈ shift i j A ↔ (Z ∈ A ∧ shiftSet i j Z ∈ A) ∨ ∃ X ∈ A, shiftSet i j X ∉ A ∧ shiftSet i j X =
      Z := by
  simp only [shift, mem_union, mem_filter, mem_image, and_assoc]

/-- Sums over the shifted family. -/
lemma sum_shift {M : Type*} [AddCommMonoid M] (i j : Fin m) (A : Finset (Finset (Fin m))) (f :
    Finset (Fin m) → M) :
    ∑ X ∈ shift i j A, f X =
      ∑ X ∈ A.filter (fun X => shiftSet i j X ∈ A), f X + ∑ X ∈ A.filter (fun X =>
        shiftSet i j X ∉ A), f (shiftSet i j X) := by
  rw [shift, sum_union, sum_image (shiftSet_injOn i j A)]
  rw [disjoint_left]
  intro Z h1 h2
  rw [mem_filter] at h1
  obtain ⟨X, hX, rfl⟩ := mem_image.mp h2
  exact (mem_filter.mp hX).2 h1.1

lemma card_shiftSet (i j : Fin m) (X : Finset (Fin m)) : #(shiftSet i j X) = #X := by
  by_cases h : j ∈ X ∧ i ∉ X
  · rw [shiftSet_of_pos h.1 h.2, card_swapSet]
  · rw [shiftSet, ite_eq_right h]

/-- **Shifting preserves the biased measure.** -/
theorem shift_preserves_muP (p : ℝ) (i j : Fin m) (A : Finset (Finset (Fin m))) : muP p (shift i j
    A) = muP p A := by
  unfold muP
  rw [sum_shift]
  simp only [card_shiftSet]
  exact sum_filter_add_sum_filter_not A _ _

/-- A member of `shift i j A` outside `A` contains `i` and not `j`, and the transposition brings it
  back to `A`. -/
lemma new_member {i j : Fin m} {A : Finset (Finset (Fin m))} {Z : Finset (Fin m)} (hZ : Z ∈ shift i
    j A) (hA : Z ∉ A) :
    i ∈ Z ∧ j ∉ Z ∧ swapSet i j Z ∈ A := by
  rcases mem_shift.mp hZ with h | ⟨X, hX, h1, rfl⟩
  · exact absurd h.1 hA
  · obtain ⟨a1, a2⟩ := moved hX h1
    rw [shiftSet_of_pos a1 a2]
    refine ⟨?_, ?_, ?_⟩
    · rwa [mem_swapSet, Equiv.swap_apply_left]
    · rwa [mem_swapSet, Equiv.swap_apply_right]
    · have : swapSet i j (swapSet i j X) = X := by
        ext x
        rw [mem_swapSet, mem_swapSet, Equiv.swap_apply_self]
      rwa [this]

/-- If `Z ∈ shift i j A` is not in `A` and `F ∈ shift i j A` is disjoint from `Z`,
  then the transposition maps `F` into `A`. -/
lemma swap_other {i j : Fin m} {A : Finset (Finset (Fin m))} {Z F : Finset (Fin m)} (hZ : Z ∈ shift
    i j A) (hA : Z ∉ A)
    (hF : F ∈ shift i j A) (hd : Disjoint Z F) : swapSet i j F ∈ A := by
  have hi : i ∉ F := disjoint_left.mp hd (new_member hZ hA).1
  have hFA : F ∈ A := by
    by_contra h
    exact hi (new_member hF h).1
  by_cases hj : j ∈ F
  · rcases mem_shift.mp hF with h | ⟨X, hX, h1, rfl⟩
    · rw [← shiftSet_of_pos hj hi]
      exact h.2
    · exact absurd hFA h1
  · rwa [swapSet_of_notMem hi hj]

/-- **Shifting does not increase the matching number.** -/
theorem shift_preserves_nu (i j : Fin m) (A : Finset (Finset (Fin m))) : nu (shift i j A) ≤ nu A
    := by
  obtain ⟨M, hM, hd, hc⟩ := exists_card_eq_nu (shift i j A)
  rw [← hc]
  by_cases h : M ⊆ A
  · exact card_le_nu h hd
  · obtain ⟨Z, hZ, hZA⟩ := not_subset.mp h
    rw [← card_image_of_injective M (swapSet_injective i j)]
    refine card_le_nu ?_ ?_
    · intro F' hF'
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
      rcases eq_or_ne Z F with rfl | hne
      · exact (new_member (hM hZ) hZA).2.2
      · exact swap_other (hM hZ) hZA (hM hF) (hd hZ hF hne)
    · intro F' hF' K' hK' hne
      rw [mem_coe] at hF' hK'
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hK'
      exact disjoint_swapSet.mpr (hd hF hK fun h => hne (by rw [h]))

/-- Shifting preserves cross-dependence of `(A, A, A)`. -/
lemma CrossDep.shift {A : Finset (Finset (Fin m))} (h : CrossDep A A A) (i j : Fin m) :
    CrossDep (shift i j A) (shift i j A) (shift i j A) := by
  -- the case in which the first set is new
  have key : ∀ X ∈ FullEMC.shift i j A, ∀ Y ∈ FullEMC.shift i j A, ∀ Z ∈ FullEMC.shift i j A,
    X ∉ A → Disjoint X Y → Disjoint X Z →
      Disjoint Y Z → False := fun X hX Y hY Z hZ hA d₁ d₂ d₃ =>
    h _ (new_member hX hA).2.2 _ (swap_other hX hA hY d₁) _ (swap_other hX hA hZ d₂)
      ⟨disjoint_swapSet.mpr d₁, disjoint_swapSet.mpr d₂, disjoint_swapSet.mpr d₃⟩
  rintro X hX Y hY Z hZ ⟨d₁, d₂, d₃⟩
  by_cases a : X ∈ A
  · by_cases b : Y ∈ A
    · by_cases c : Z ∈ A
      · exact h X a Y b Z c ⟨d₁, d₂, d₃⟩
      · exact key Z hZ X hX Y hY c d₂.symm d₃.symm d₁
    · exact key Y hY X hX Z hZ b d₁.symm d₃ d₂
  · exact key X hX Y hY Z hZ a d₁ d₂ d₃

/-! ### Termination -/

/-- The total weight `∑_{X ∈ A} ∑_{x ∈ X} x`. -/
def weight (A : Finset (Finset (Fin m))) : ℕ := ∑ X ∈ A, ∑ x ∈ X, (x : ℕ)

lemma sum_shiftSet_lt {i j : Fin m} (hij : i < j) {X : Finset (Fin m)} (hj : j ∈ X) (hi : i ∉ X) :
    ∑ x ∈ shiftSet i j X, (x : ℕ) < ∑ x ∈ X, (x : ℕ) := by
  have h1 : i ∉ X.erase j := fun h => hi (mem_of_mem_erase h)
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, sum_insert h1, ← add_sum_erase X (fun x => (x : ℕ)) hj]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hij) _

/-- If no member is replaced, the family does not change. -/
lemma exists_moved {i j : Fin m} {A : Finset (Finset (Fin m))} (h : shift i j A ≠ A) : ∃ X ∈ A,
    shiftSet i j X ∉ A := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [shift, filter_true_of_mem hc, filter_false_of_mem (fun X hX => not_not.mpr (hc X hX)),
    image_empty, union_empty]

/-- **A shift that changes the family decreases its weight.** -/
theorem weight_shift_lt {i j : Fin m} (hij : i < j) {A : Finset (Finset (Fin m))} (h : shift i j A
    ≠ A) :
    weight (shift i j A) < weight A := by
  obtain ⟨X, hX, h1⟩ := exists_moved h
  unfold weight
  rw [sum_shift, ← sum_filter_add_sum_filter_not A (fun X => shiftSet i j X ∈ A)]
  refine Nat.add_lt_add_left (sum_lt_sum_of_nonempty ⟨X, mem_filter.mpr ⟨hX, h1⟩⟩ fun Z hZ => ?_) _
  rw [mem_filter] at hZ
  obtain ⟨a1, a2⟩ := moved hZ.1 hZ.2
  exact sum_shiftSet_lt hij a1 a2

/-- A family that no shift changes is shifted. -/
lemma shifted_of_forall {A : Finset (Finset (Fin m))} (h : ∀ i j : Fin m,
    i < j → shift i j A = A) : Shifted A := by
  intro X hX i j hij hj hi
  by_contra hc
  have e : shiftSet i j X = insert i (X.erase j) := ite_eq_left ⟨hj, hi⟩
  rw [← e] at hc
  exact hc ((h i j hij) ▸ mem_shift.mpr (Or.inr ⟨X, hX, hc, rfl⟩))

lemma CrossDep.upClosure {A : Finset (Finset (Fin m))} (h : CrossDep A A A) :
    CrossDep (upClosure A) (upClosure A) (upClosure A) := by
  intro X hX Y hY Z hZ ⟨d₁, d₂, d₃⟩
  obtain ⟨X', hX', sX⟩ := mem_upClosure.mp hX
  obtain ⟨Y', hY', sY⟩ := mem_upClosure.mp hY
  obtain ⟨Z', hZ', sZ⟩ := mem_upClosure.mp hZ
  exact h X' hX' Y' hY' Z' hZ' ⟨disjoint_of_subset_left sX (disjoint_of_subset_right sY d₁),
    disjoint_of_subset_left sX (disjoint_of_subset_right sZ d₂), disjoint_of_subset_left sY
      (disjoint_of_subset_right sZ d₃)⟩

lemma isUpperSet_of_upClosure_eq {A : Finset (Finset (Fin m))} (h : upClosure A = A) : IsUpperSet
    (A : Set (Finset (Fin m))) := by
  rw [← h]
  exact isUpperSet_upClosure A

/-- **Reduction to shifted up-sets.**  Among the cross-dependent families with `μ_p ≥ μ_p(A)` take
  one with the largest number of
members and, among these, with the smallest weight. -/
theorem exists_shifted {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset (Finset (Fin m))} (h :
    CrossDep A A A) :
    ∃ B : Finset (Finset (Fin m)), CrossDep B B B ∧ IsUpperSet (B : Set (Finset (Fin m))) ∧ Shifted
      B ∧ muP p A ≤ muP p B := by
  classical
  obtain ⟨B, hB, hmin⟩ := exists_min_image
    ((univ : Finset (Finset (Finset (Fin m)))).filter fun B => CrossDep B B B ∧ muP p A ≤ muP p B)
    (fun B => toLex (#Bᶜ, weight B)) ⟨A, mem_filter.mpr ⟨mem_univ _, h, le_rfl⟩⟩
  rw [mem_filter] at hB
  obtain ⟨-, hB, hAB⟩ := hB
  have up : upClosure B = B := by
    by_contra hne
    have hss : B ⊂ upClosure B := (subset_upClosure B).ssubset_of_ne (Ne.symm hne)
    refine absurd (hmin (upClosure B) (mem_filter.mpr ⟨mem_univ _, hB.upClosure,
      hAB.trans (muP_mono hp0 hp1 hss.subset)⟩)) ?_
    rw [not_le, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (card_lt_card (compl_ssubset_compl.mpr hss))
  refine ⟨B, hB, isUpperSet_of_upClosure_eq up, shifted_of_forall fun i j hij => ?_, hAB⟩
  by_contra hne
  refine absurd (hmin (FullEMC.shift i j B) (mem_filter.mpr ⟨mem_univ _, hB.shift i j, ?_⟩)) ?_
  · rw [shift_preserves_muP]
    exact hAB
  · rw [not_le, Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨?_, weight_shift_lt hij hne⟩
    have : #(FullEMC.shift i j B) = #B := by
      rw [card_eq_sum_ones, sum_shift, card_eq_sum_ones]
      exact sum_filter_add_sum_filter_not B _ _
    rw [card_compl, card_compl, this]

/-! ### Sections of shifted families -/

lemma Shifted.sec0 {U : Finset (Finset (Fin (m + 1)))} (h : Shifted U) : Shifted (sec0 U) := by
  intro X hX i j hij hj hi
  rw [mem_sec0] at hX ⊢
  have := h _ hX i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (mem_map_of_mem (Fin.succEmb m) hj)
    (fun h' => hi ((mem_map' (Fin.succEmb m)).mp h'))
  rwa [map_insert, map_erase]

lemma Shifted.sec1 {U : Finset (Finset (Fin (m + 1)))} (h : Shifted U) : Shifted (sec1 U) := by
  intro X hX i j hij hj hi
  rw [mem_sec1] at hX ⊢
  have := h _ hX i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (mem_insert_of_mem (mem_map_of_mem
    (Fin.succEmb m) hj)) ?_
  · rw [erase_insert_of_ne (Fin.succ_ne_zero j).symm, Finset.insert_comm] at this
    rwa [map_insert, map_erase]
  · rw [mem_insert, not_or]
    exact ⟨Fin.succ_ne_zero i, fun h' => hi ((mem_map' (Fin.succEmb m)).mp h')⟩

/-- The middle inclusion of `shifted_chain`: this is where shiftedness is used. -/
lemma Shifted.sec1_sec0_subset {L : Finset (Finset (Fin (m + 2)))} (h : Shifted L) :
    FullEMC.sec1 (FullEMC.sec0 L) ⊆ FullEMC.sec0 (FullEMC.sec1 L) := by
  intro S hS
  rw [mem_sec1, mem_sec0] at hS
  rw [mem_sec0, mem_sec1]
  have h0 : (0 : Fin (m + 2)) ∉ (insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1)) :=
    zero_notMem_map_succ _
  have h1 : Fin.succ 0 ∈ (insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1)) :=
    mem_map_of_mem (Fin.succEmb (m + 1)) (mem_insert_self _ _)
  have := h _ hS 0 (Fin.succ 0) (Fin.succ_pos 0) h1 h0
  have e : ((insert 0 (S.map (Fin.succEmb m))).map (Fin.succEmb (m + 1))).erase (Fin.succ 0) =
      (S.map (Fin.succEmb m)).map (Fin.succEmb (m + 1)) := by
    rw [map_insert]
    exact erase_insert fun h' => zero_notMem_map_succ S ((mem_map' (Fin.succEmb (m + 1))).mp h')
  rwa [e] at this

/-- **The chain** `L¹¹ ⊇ L¹⁰ ⊇ L⁰¹ ⊇ L⁰⁰` for a shifted up-set `L`.  Here `L¹⁰ = sec0 (sec1 L)`
  consists of the sets `S` with
`S ∪ {first point} ∈ L`, and `L⁰¹ = sec1 (sec0 L)` of the sets `S` with `S ∪ {second point} ∈ L`. -/
theorem shifted_chain {L : Finset (Finset (Fin (m + 2)))} (hU : IsUpperSet (L : Set (Finset (Fin (m
    + 2))))) (h : Shifted L) :
    FullEMC.sec0 (FullEMC.sec0 L) ⊆ FullEMC.sec1 (FullEMC.sec0 L) ∧ FullEMC.sec1 (FullEMC.sec0 L) ⊆
      FullEMC.sec0 (FullEMC.sec1 L) ∧
      FullEMC.sec0 (FullEMC.sec1 L) ⊆ FullEMC.sec1 (FullEMC.sec1 L) :=
  ⟨sec0_subset_sec1 (isUpperSet_sec0 hU), h.sec1_sec0_subset, sec0_subset_sec1 (isUpperSet_sec1 hU)⟩

end FullEMC
