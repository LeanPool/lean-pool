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

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
Families.lean — families of r-subsets of [n], shifting, and the 2-star.

  * `NoThreeDisjoint F`        F has no three pairwise disjoint members, i.e. ν(F) ≤ 2
  * `shift i j F`              the (i, j)-shift; it keeps the number and the sizes of the members
    and ν(F) ≤ 2
  * `shift_induction`          to prove a statement for all families: prove it for shifted
    families, and pull it back along shifts
  * `starU r u v`              the 2-star {S : |S| = r, u ∈ S or v ∈ S};   `card_starU`: it has
    C(n,r) - C(n-2,r) members
  * `kneser_closed`            a family of k-subsets of W, 2k < |W|, that contains with X every Y
    disjoint from X is empty or everything
  * `star_of_shift`            if a shift of F is a 2-star and ν(F) ≤ 2, n ≥ 3r, r ≥ 2,
    then F is a 2-star

  Self-contained shifting and Kneser-connectivity lemmas depending on Mathlib only.
-/

@[expose] public section

open Finset

namespace UniformEMC

variable {n : ℕ}

/-- `A` has no three (distinct) pairwise disjoint members. -/
def NoThreeDisjoint (A : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ X ∈ A, ∃ Y ∈ A, ∃ Z ∈ A, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z

/-- For non-empty members the condition "distinct" is automatic. -/
lemma NoThreeDisjoint.elim {A : Finset (Finset (Fin n))} (h : NoThreeDisjoint A) (h0 : ∀ S ∈ A,
    S.Nonempty) {X Y Z : Finset (Fin n)}
    (hX : X ∈ A) (hY : Y ∈ A) (hZ : Z ∈ A) (d₁ : Disjoint X Y) (d₂ : Disjoint X Z) (d₃ : Disjoint Y
      Z) : False := by
  have ne : ∀ S ∈ A, ∀ T, Disjoint S T → S ≠ T := by
    rintro S hS T hd rfl
    rw [disjoint_self_iff_empty] at hd
    exact (h0 S hS).ne_empty hd
  exact h ⟨X, hX, Y, hY, Z, hZ, ne X hX Y d₁, ne X hX Z d₂, ne Y hY Z d₃, d₁, d₂, d₃⟩

/-! ### Shifting -/

/-- Replace `j` by `i` in `X`, if `j ∈ X` and `i ∉ X`. -/
def shiftSet (i j : Fin n) (X : Finset (Fin n)) : Finset (Fin n) := if j ∈ X ∧ i ∉ X then insert i
    (X.erase j) else X

/-- **The `(i, j)`-shift**: every member `X` is replaced by `shiftSet i j X`,
  unless this set is already a member. -/
def shift (i j : Fin n) (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.filter (fun X => shiftSet i j X ∈ A) ∪ (A.filter fun X => shiftSet i j X ∉ A).image (shiftSet i
    j)

/-- `A` is shifted: replacing an element of a member by a smaller one gives a member. -/
def Shifted (A : Finset (Finset (Fin n))) : Prop :=
  ∀ X ∈ A, ∀ i j : Fin n, i < j → j ∈ X → i ∉ X → insert i (X.erase j) ∈ A

/-- The transposition of `i` and `j`, applied to a set. -/
def swapSet (i j : Fin n) (X : Finset (Fin n)) : Finset (Fin n) := X.map (Equiv.swap i
    j).toEmbedding

lemma mem_swapSet {i j x : Fin n} {X : Finset (Fin n)} : x ∈ swapSet i j X ↔ Equiv.swap i j x ∈ X
    := by
  rw [swapSet, mem_map_equiv, Equiv.symm_swap]

lemma card_swapSet (i j : Fin n) (X : Finset (Fin n)) : #(swapSet i j X) = #X := card_map _

lemma swapSet_injective (i j : Fin n) : Function.Injective (swapSet i j) := map_injective _

lemma disjoint_swapSet {i j : Fin n} {X Y : Finset (Fin n)} : Disjoint (swapSet i j X) (swapSet i j
    Y) ↔ Disjoint X Y :=
  disjoint_map _

lemma swapSet_swapSet (i j : Fin n) (X : Finset (Fin n)) : swapSet i j (swapSet i j X) = X := by
  ext x
  rw [mem_swapSet, mem_swapSet, Equiv.swap_apply_self]

lemma insert_erase_eq_swapSet {i j : Fin n} {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) :
    insert i (X.erase j) = swapSet i j X := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  ext x
  rw [mem_swapSet, mem_insert, mem_erase]
  rcases eq_or_ne x i with rfl | h1
  · simp [hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, h1]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma swapSet_of_notMem {i j : Fin n} {X : Finset (Fin n)} (hi : i ∉ X) (hj : j ∉ X) : swapSet i j
    X = X := by
  ext x
  rw [mem_swapSet]
  rcases eq_or_ne x i with rfl | h1
  · simp [hi, hj]
  rcases eq_or_ne x j with rfl | h2
  · simp [hi, hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma shiftSet_of_pos {i j : Fin n} {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) : shiftSet i j X
    = swapSet i j X := by
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, insert_erase_eq_swapSet hj hi]

lemma shiftSet_of_neg {i j : Fin n} {X : Finset (Fin n)} (h : ¬(j ∈ X ∧ i ∉ X)) : shiftSet i j X =
    X := ite_eq_right h

/-- A set that is replaced contains `j` and not `i`. -/
lemma moved {i j : Fin n} {A : Finset (Finset (Fin n))} {X : Finset (Fin n)} (hX : X ∈ A) (h :
    shiftSet i j X ∉ A) :
    j ∈ X ∧ i ∉ X := by
  by_contra hc
  rw [shiftSet, ite_eq_right hc] at h
  exact h hX

lemma shiftSet_injOn (i j : Fin n) (A : Finset (Finset (Fin n))) :
    Set.InjOn (shiftSet i j) (A.filter fun X => shiftSet i j X ∉ A : Finset (Finset (Fin n))) := by
  intro X hX Y hY h
  rw [mem_coe, mem_filter] at hX hY
  obtain ⟨a1, a2⟩ := moved hX.1 hX.2
  obtain ⟨b1, b2⟩ := moved hY.1 hY.2
  rw [shiftSet_of_pos a1 a2, shiftSet_of_pos b1 b2] at h
  exact swapSet_injective i j h

lemma mem_shift {i j : Fin n} {A : Finset (Finset (Fin n))} {Z : Finset (Fin n)} :
    Z ∈ shift i j A ↔ (Z ∈ A ∧ shiftSet i j Z ∈ A) ∨ ∃ X ∈ A, shiftSet i j X ∉ A ∧ shiftSet i j X =
      Z := by
  simp only [shift, mem_union, mem_filter, mem_image, and_assoc]

/-- Sums over the shifted family. -/
lemma sum_shift {M : Type*} [AddCommMonoid M] (i j : Fin n) (A : Finset (Finset (Fin n))) (f :
    Finset (Fin n) → M) :
    ∑ X ∈ shift i j A, f X =
      ∑ X ∈ A.filter (fun X => shiftSet i j X ∈ A), f X + ∑ X ∈ A.filter (fun X =>
        shiftSet i j X ∉ A), f (shiftSet i j X) := by
  rw [shift, sum_union, sum_image (shiftSet_injOn i j A)]
  rw [disjoint_left]
  intro Z h1 h2
  rw [mem_filter] at h1
  obtain ⟨X, hX, rfl⟩ := mem_image.mp h2
  exact (mem_filter.mp hX).2 h1.1

lemma card_shiftSet (i j : Fin n) (X : Finset (Fin n)) : #(shiftSet i j X) = #X := by
  by_cases h : j ∈ X ∧ i ∉ X
  · rw [shiftSet_of_pos h.1 h.2, card_swapSet]
  · rw [shiftSet, ite_eq_right h]

/-- **Shifting keeps the number of members.** -/
theorem card_shift (i j : Fin n) (A : Finset (Finset (Fin n))) : #(shift i j A) = #A := by
  rw [card_eq_sum_ones, sum_shift, card_eq_sum_ones]
  exact sum_filter_add_sum_filter_not A _ _

/-- **Shifting keeps the sizes of the members.** -/
theorem sized_shift {i j : Fin n} {A : Finset (Finset (Fin n))} {r : ℕ} (h : ∀ S ∈ A,
    #S = r) : ∀ S ∈ shift i j A, #S = r := by
  intro S hS
  rcases mem_shift.mp hS with h' | ⟨X, hX, -, rfl⟩
  · exact h S h'.1
  · rw [card_shiftSet]
    exact h X hX

/-- A member of `shift i j A` outside `A` contains `i` and not `j`, and the transposition brings it
  back to `A`. -/
lemma new_member {i j : Fin n} {A : Finset (Finset (Fin n))} {Z : Finset (Fin n)} (hZ : Z ∈ shift i
    j A) (hA : Z ∉ A) :
    i ∈ Z ∧ j ∉ Z ∧ swapSet i j Z ∈ A := by
  rcases mem_shift.mp hZ with h | ⟨X, hX, h1, rfl⟩
  · exact absurd h.1 hA
  · obtain ⟨a1, a2⟩ := moved hX h1
    rw [shiftSet_of_pos a1 a2]
    refine ⟨?_, ?_, ?_⟩
    · rwa [mem_swapSet, Equiv.swap_apply_left]
    · rwa [mem_swapSet, Equiv.swap_apply_right]
    · rwa [swapSet_swapSet]

/-- If `Z ∈ shift i j A` is not in `A` and `F ∈ shift i j A` is disjoint from `Z`,
  then the transposition maps `F` into `A`. -/
lemma swap_other {i j : Fin n} {A : Finset (Finset (Fin n))} {Z F : Finset (Fin n)} (hZ : Z ∈ shift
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

/-- **Shifting keeps `ν(A) ≤ 2`.** -/
theorem NoThreeDisjoint.shift {A : Finset (Finset (Fin n))} (h : NoThreeDisjoint A) (i j : Fin n) :
    NoThreeDisjoint (shift i j A) := by
  -- the case in which the first set is new
  have key : ∀ X ∈ UniformEMC.shift i j A, ∀ Y ∈ UniformEMC.shift i j A,
    ∀ Z ∈ UniformEMC.shift i j A, X ∉ A → X ≠ Y → X ≠ Z → Y ≠ Z →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → False := fun X hX Y hY Z hZ hA n₁ n₂ n₃ d₁ d₂ d₃
        =>
    h ⟨_, (new_member hX hA).2.2, _, swap_other hX hA hY d₁, _, swap_other hX hA hZ d₂,
      (swapSet_injective i j).ne n₁,
      (swapSet_injective i j).ne n₂, (swapSet_injective i j).ne n₃, disjoint_swapSet.mpr d₁,
        disjoint_swapSet.mpr d₂, disjoint_swapSet.mpr d₃⟩
  rintro ⟨X, hX, Y, hY, Z, hZ, n₁, n₂, n₃, d₁, d₂, d₃⟩
  by_cases a : X ∈ A
  · by_cases b : Y ∈ A
    · by_cases c : Z ∈ A
      · exact h ⟨X, a, Y, b, Z, c, n₁, n₂, n₃, d₁, d₂, d₃⟩
      · exact key Z hZ X hX Y hY c n₂.symm n₃.symm n₁ d₂.symm d₃.symm d₁
    · exact key Y hY X hX Z hZ b n₁.symm n₃ n₂ d₁.symm d₃ d₂
  · exact key X hX Y hY Z hZ a n₁ n₂ n₃ d₁ d₂ d₃

/-! ### Termination -/

/-- The total weight `∑_{X ∈ A} ∑_{x ∈ X} x`. -/
def weight (A : Finset (Finset (Fin n))) : ℕ := ∑ X ∈ A, ∑ x ∈ X, (x : ℕ)

lemma sum_shiftSet_lt {i j : Fin n} (hij : i < j) {X : Finset (Fin n)} (hj : j ∈ X) (hi : i ∉ X) :
    ∑ x ∈ shiftSet i j X, (x : ℕ) < ∑ x ∈ X, (x : ℕ) := by
  have h1 : i ∉ X.erase j := fun h => hi (mem_of_mem_erase h)
  rw [shiftSet, ite_eq_left ⟨hj, hi⟩, sum_insert h1, ← add_sum_erase X (fun x => (x : ℕ)) hj]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hij) _

/-- If no member is replaced, the family does not change. -/
lemma exists_moved {i j : Fin n} {A : Finset (Finset (Fin n))} (h : shift i j A ≠ A) : ∃ X ∈ A,
    shiftSet i j X ∉ A := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [shift, filter_true_of_mem hc, filter_false_of_mem (fun X hX => not_not.mpr (hc X hX)),
    image_empty, union_empty]

/-- A shift that changes the family decreases its weight. -/
theorem weight_shift_lt {i j : Fin n} (hij : i < j) {A : Finset (Finset (Fin n))} (h : shift i j A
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
lemma shifted_of_forall {A : Finset (Finset (Fin n))} (h : ∀ i j : Fin n,
    i < j → shift i j A = A) : Shifted A := by
  intro X hX i j hij hj hi
  by_contra hc
  have e : shiftSet i j X = insert i (X.erase j) := ite_eq_left ⟨hj, hi⟩
  rw [← e] at hc
  exact hc ((h i j hij) ▸ mem_shift.mpr (Or.inr ⟨X, hX, hc, rfl⟩))

/-- **Induction along shifts.** -/
theorem shift_induction {P : Finset (Finset (Fin n)) → Prop} (base : ∀ A, Shifted A → P A)
    (step : ∀ A (i j : Fin n), i < j → P (shift i j A) → P A) (A : Finset (Finset (Fin n))) : P A
      := by
  induction hw : weight A using Nat.strong_induction_on generalizing A with
  | _ w ih =>
    subst hw
    by_cases hall : ∀ i j : Fin n, i < j → shift i j A = A
    · exact base A (shifted_of_forall hall)
    · push Not at hall
      obtain ⟨i, j, hij, hne⟩ := hall
      exact step A i j hij (ih _ (weight_shift_lt hij hne) _ rfl)

/-! ### The 2-star -/

/-- The 2-star with centres `u` and `v`: all `r`-sets that contain `u` or `v`. -/
def starU (r : ℕ) (u v : Fin n) : Finset (Finset (Fin n)) := univ.filter fun S =>
    #S = r ∧ (u ∈ S ∨ v ∈ S)

lemma mem_starU {r : ℕ} {u v : Fin n} {S : Finset (Fin n)} : S ∈ starU r u v ↔ #S = r ∧ (u ∈ S ∨ v
    ∈ S) := by simp [starU]

lemma starU_comm (r : ℕ) (u v : Fin n) : starU r u v = starU r v u := by
  ext S
  rw [mem_starU, mem_starU, or_comm]

/-- The 2-star has `C(n, r) - C(n-2, r)` members. -/
theorem card_starU (r : ℕ) {u v : Fin n} (huv : u ≠ v) : #(starU r u v) = n.choose r - (n -
    2).choose r := by
  have e : starU r u v = (univ : Finset (Fin n)).powersetCard r \ (({u,
    v} : Finset (Fin n))ᶜ).powersetCard r := by
    ext S
    rw [mem_starU, mem_sdiff, mem_powersetCard, mem_powersetCard, subset_compl_comm,
      insert_subset_iff, singleton_subset_iff, mem_compl,
      mem_compl]
    simp only [subset_univ, true_and]
    tauto
  rw [e, card_sdiff_of_subset (powersetCard_mono (subset_univ _)), card_powersetCard,
    card_powersetCard, card_compl, card_pair huv,
    card_univ, Fintype.card_fin]

/-- The 2-star has no three pairwise disjoint members. -/
lemma noThreeDisjoint_starU (r : ℕ) (u v : Fin n) : NoThreeDisjoint (starU r u v) := by
  rintro ⟨X, hX, Y, hY, Z, hZ, -, -, -, dXY, dXZ, dYZ⟩
  rw [mem_starU] at hX hY hZ
  rw [disjoint_left] at dXY dXZ dYZ
  rcases hX.2 with hX | hX <;> rcases hY.2 with hY | hY <;> rcases hZ.2 with hZ | hZ <;>
    first | exact dXY hX hY | exact dXZ hX hZ | exact dYZ hY hZ

/-! ### Connectedness of the Kneser graph -/

/-- A family of `k`-subsets of `W` with `2k < |W|` that contains with `X` every `k`-subset disjoint
  from `X` is empty or everything. -/
theorem kneser_closed {W : Finset (Fin n)} {k : ℕ} (hW : 2 * k < #W) {P : Finset (Fin n) → Prop}
    (h : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → #X = k → #Y = k → Disjoint X Y → P X → P Y) {X Y :
      Finset (Fin n)} (hX : X ⊆ W)
    (hY : Y ⊆ W) (cX : #X = k) (cY : #Y = k) (hP : P X) : P Y := by
  -- exchange of one element, through a third set
  have ex : ∀ X : Finset (Fin n), X ⊆ W → #X = k → P X → ∀ a ∈ X, ∀ b ∈ W,
    b ∉ X → P (insert b (X.erase a)) := by
    intro X hX cX hP a ha b hb hbX
    have hc : k ≤ #(W \ insert b X) := by
      have h1 : insert b X ⊆ W := insert_subset hb hX
      rw [card_sdiff_of_subset h1, card_insert_of_notMem hbX]
      omega
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq hc
    rw [subset_sdiff] at hT
    have hd : Disjoint (insert b X) T := hT.2.symm
    have h1 : P T := h X T hX hT.1 cX cT (disjoint_of_subset_left (subset_insert b X) hd) hP
    refine h T _ hT.1 (insert_subset hb ((erase_subset a X).trans hX)) cT ?_ ?_ h1
    · have : b ∉ X.erase a := fun h' => hbX (mem_of_mem_erase h')
      rw [card_insert_of_notMem this, card_erase_of_mem ha, cX]
      have := card_pos.mpr ⟨a, ha⟩
      omega
    · exact (disjoint_of_subset_left (insert_subset_insert b (erase_subset a X)) hd).symm
  induction hd : #(Y \ X) generalizing X with
  | zero =>
    have : Y ⊆ X := by rwa [card_eq_zero, sdiff_eq_empty_iff_subset] at hd
    rwa [eq_of_subset_of_card_le this (by rw [cX, cY])]
  | succ d ih =>
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #(Y \ X))
    have hc : #(X \ Y) = #(Y \ X) := card_sdiff_comm (by rw [cX, cY])
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(X \ Y))
    rw [mem_sdiff] at ha hb
    have hbe : b ∉ X.erase a := fun h' => hb.2 (mem_of_mem_erase h')
    refine ih (X := insert b (X.erase a)) (insert_subset (hY hb.1) ((erase_subset a X).trans hX))
      ?_ (ex X hX cX hP a ha.1 b (hY hb.1) hb.2) ?_
    · rw [card_insert_of_notMem hbe, card_erase_of_mem ha.1, cX]
      have := card_pos.mpr ⟨a, ha.1⟩
      omega
    · have e : Y \ insert b (X.erase a) = (Y \ X).erase b := by
        ext z
        simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, h1, fun h4 => h3 (fun h5 => ha.2 (h5 ▸ h1)) h4⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, h1, fun _ => h3⟩
      rw [e, card_erase_of_mem (mem_sdiff.mpr hb), hd]
      rfl

/-! ### Pulling a 2-star back along a shift -/

/-- The case in which the centre `i` of the 2-star is the target of the shift and `j` is not a
  centre. -/
lemma star_of_shift_centre {r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n) {F : Finset (Finset (Fin n))} (hF
    : ∀ S ∈ F, #S = r) (h : NoThreeDisjoint F)
    {i j y : Fin n} (hij : i ≠ j) (hiy : i ≠ y) (hjy : j ≠ y) (hs : shift i j F = starU r i y) :
    F = starU r i y ∨ F = starU r j y := by
  have ne : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by rw [hF S hS]; omega)
  -- (1) all sets that contain y are in F
  have m1 : ∀ S : Finset (Fin n), #S = r → y ∈ S → S ∈ F := by
    intro S cS hy
    have hS : S ∈ shift i j F := by rw [hs, mem_starU]; exact ⟨cS, Or.inr hy⟩
    by_contra hSF
    obtain ⟨a1, a2, a3⟩ := new_member hS hSF
    have b1 : y ∈ swapSet i j S := by
      rw [mem_swapSet, Equiv.swap_apply_of_ne_of_ne hiy.symm hjy.symm]
      exact hy
    have b2 : swapSet i j S ∈ shift i j F
      := by rw [hs, mem_starU]; exact ⟨by rw [card_swapSet, cS], Or.inr b1⟩
    have b3 : j ∈ swapSet i j S := by rw [mem_swapSet, Equiv.swap_apply_right]; exact a1
    have b4 : i ∉ swapSet i j S := by rw [mem_swapSet, Equiv.swap_apply_left]; exact a2
    rcases mem_shift.mp b2 with c | ⟨X, hX, c1, c2⟩
    · rw [shiftSet_of_pos b3 b4, swapSet_swapSet] at c
      exact hSF c.2
    · exact c1 (c2 ▸ a3)
  -- (2) sets that contain i and j
  have m2 : ∀ S : Finset (Fin n), #S = r → i ∈ S → j ∈ S → S ∈ F := by
    intro S cS hi hj
    have hS : S ∈ shift i j F := by rw [hs, mem_starU]; exact ⟨cS, Or.inl hi⟩
    by_contra hSF
    exact (new_member hS hSF).2.1 hj
  -- (3) sets that contain none of i, j, y
  have m3 : ∀ S ∈ F, i ∉ S → j ∉ S → y ∈ S := by
    intro S hSF hi hj
    have hS : S ∈ shift i j F := mem_shift.mpr (Or.inl ⟨hSF, by rwa [shiftSet_of_neg fun h' =>
      hj h'.1]⟩)
    rw [hs, mem_starU] at hS
    exact hS.2.resolve_left hi
  -- (4) exactly one of Q ∪ {i}, Q ∪ {j} is a member
  set W : Finset (Fin n) := ({i, j, y} : Finset (Fin n))ᶜ with hWdef
  have mW : ∀ {Q : Finset (Fin n)}, Q ⊆ W → i ∉ Q ∧ j ∉ Q ∧ y ∉ Q := by
    intro Q hQ
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> simpa [hWdef] using hQ h'
  have m4 : ∀ Q : Finset (Fin n), Q ⊆ W → #Q = r - 1 → (insert i Q ∈ F ↔ insert j Q ∉ F) := by
    intro Q hQ cQ
    obtain ⟨q1, q2, q3⟩ := mW hQ
    have hjQ : i ∉ insert j Q := by rw [mem_insert, not_or]; exact ⟨hij, q1⟩
    have e1 : shiftSet i j (insert j Q) = insert i Q := by
      rw [shiftSet, ite_eq_left ⟨mem_insert_self j Q, hjQ⟩, erase_insert q2]
    have ci : #(insert i Q) = r := by rw [card_insert_of_notMem q1, cQ]; omega
    have n1 : insert j Q ∉ shift i j F := by
      rw [hs, mem_starU]
      rintro ⟨-, h' | h'⟩
      · exact hjQ h'
      · rw [mem_insert] at h'
        rcases h' with h' | h'
        · exact hjy h'.symm
        · exact q3 h'
    have n2 : insert i Q ∈ shift i j F
      := by rw [hs, mem_starU]; exact ⟨ci, Or.inl (mem_insert_self i Q)⟩
    constructor
    · intro h1 h2
      exact n1 (mem_shift.mpr (Or.inl ⟨h2, by rwa [e1]⟩))
    · intro h1
      by_contra h2
      have h3 := (new_member n2 h2).2.2
      have e2 : swapSet i j (insert i Q) = insert j Q := by
        rw [← e1, shiftSet_of_pos (mem_insert_self j Q) hjQ, swapSet_swapSet]
      rw [e2] at h3
      exact h1 h3
  -- (5) the sets Q with Q ∪ {i} ∈ F are closed under disjointness
  have cW : #W = n - 3 := by
    rw [hWdef, card_compl, Fintype.card_fin, card_eq_three.mpr ⟨i, j, y, hij, hiy, hjy, rfl⟩]
  have hWk : 2 * (r - 1) < #W := by omega
  have m5 : ∀ X Y : Finset (Fin n), X ⊆ W → Y ⊆ W → #X = r - 1 → #Y = r - 1 → Disjoint X Y → insert
    i X ∈ F → insert i Y ∈ F := by
    intro X Y hX hY cX cY hXY h1
    by_contra h2
    have h3 : insert j Y ∈ F := by
      by_contra h3
      exact h2 ((m4 Y hY cY).mpr h3)
    obtain ⟨x1, x2, x3⟩ := mW hX
    obtain ⟨y1, y2, y3⟩ := mW hY
    -- a third member that contains y
    have hc : r - 1 ≤ #(W \ (X ∪ Y)) := by
      rw [card_sdiff_of_subset (union_subset hX hY), card_union_of_disjoint hXY]
      omega
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq hc
    rw [subset_sdiff, disjoint_union_right] at hT
    obtain ⟨hTW, dX, dY⟩ := hT
    obtain ⟨t1, t2, t3⟩ := mW hTW
    have hcard : #(insert y T) = r := by
      rw [card_insert_of_notMem t3, cT]
      omega
    have h4 : insert y T ∈ F := m1 _ hcard (mem_insert_self y T)
    refine h.elim ne h1 h3 h4 ?_ ?_ ?_
    · rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨hij, y1⟩, x2, hXY⟩
    · rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨hiy, t1⟩, x3, dX.symm⟩
    · rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨hjy, t2⟩, y3, dY.symm⟩
  -- a member that contains exactly one of i, j and not y
  have dec : ∀ S : Finset (Fin n), ∀ a ∈ S, (∀ b ∈ ({i, j, y} : Finset (Fin n)),
    b ≠ a → b ∉ S) → S.erase a ⊆ W := by
    intro S a _ hb z hz
    rw [mem_erase] at hz
    rw [hWdef, mem_compl]
    intro h'
    exact hb z h' hz.1 hz.2
  by_cases hex : ∃ Q ⊆ W, #Q = r - 1 ∧ insert i Q ∈ F
  · left
    obtain ⟨Q, hQ, cQ, h1⟩ := hex
    have all : ∀ Y ⊆ W, #Y = r - 1 → insert i Y ∈ F := fun Y hY cY => kneser_closed hWk m5 hQ hY cQ
      cY h1
    ext S
    rw [mem_starU]
    constructor
    · intro hS
      refine ⟨hF S hS, ?_⟩
      by_contra hc
      rw [not_or] at hc
      have hj : j ∈ S := by
        by_contra hj
        exact hc.2 (m3 S hS hc.1 hj)
      have h2 := dec S j hj (by simp [hc.1, hc.2])
      have c2 : #(S.erase j) = r - 1 := by rw [card_erase_of_mem hj, hF S hS]
      have h3 := (m4 _ h2 c2).mp (all _ h2 c2)
      rw [insert_erase hj] at h3
      exact h3 hS
    · rintro ⟨cS, hS⟩
      by_cases hy : y ∈ S
      · exact m1 S cS hy
      · have hi := hS.resolve_right hy
        by_cases hj : j ∈ S
        · exact m2 S cS hi hj
        · have h2 := dec S i hi (by simp [hj, hy])
          have := all _ h2 (by rw [card_erase_of_mem hi, cS])
          rwa [insert_erase hi] at this
  · right
    push Not at hex
    ext S
    rw [mem_starU]
    constructor
    · intro hS
      refine ⟨hF S hS, ?_⟩
      by_contra hc
      rw [not_or] at hc
      have hi : i ∈ S := by
        by_contra hi
        exact hc.2 (m3 S hS hi hc.1)
      have h2 := dec S i hi (by simp [hc.1, hc.2])
      have h3 := hex _ h2 (by rw [card_erase_of_mem hi, hF S hS])
      rw [insert_erase hi] at h3
      exact h3 hS
    · rintro ⟨cS, hS⟩
      by_cases hy : y ∈ S
      · exact m1 S cS hy
      · have hj := hS.resolve_right hy
        by_cases hi : i ∈ S
        · exact m2 S cS hi hj
        · have h2 := dec S j hj (by simp [hi, hy])
          have c2 : #(S.erase j) = r - 1 := by rw [card_erase_of_mem hj, cS]
          by_contra h3
          rw [← insert_erase hj] at h3
          exact hex _ h2 c2 ((m4 _ h2 c2).mpr h3)

/-- **If a shift of `F` is a 2-star, then `F` is a 2-star.** -/
theorem star_of_shift {r : ℕ} (hr : 2 ≤ r) (hn : 3 * r ≤ n) {F : Finset (Finset (Fin n))} (hF : ∀ S
    ∈ F, #S = r) (h : NoThreeDisjoint F)
    {i j x y : Fin n} (hij : i ≠ j) (hxy : x ≠ y) (hs : shift i j F = starU r x y) : ∃ u v : Fin n,
      u ≠ v ∧ F = starU r u v := by
  by_cases inv : ∀ S, S ∈ starU r x y → swapSet i j S ∈ starU r x y
  · -- the 2-star is invariant under the transposition: nothing was moved
    refine ⟨x, y, hxy, eq_of_subset_of_card_le (fun S hS => ?_) (by rw [← hs, card_shift])⟩
    by_cases h1 : shiftSet i j S ∈ F
    · rw [← hs]
      exact mem_shift.mpr (Or.inl ⟨hS, h1⟩)
    · obtain ⟨a1, a2⟩ := moved hS h1
      have h2 : swapSet i j S ∈ starU r x y := by
        rw [← hs, ← shiftSet_of_pos a1 a2]
        exact mem_shift.mpr (Or.inr ⟨S, hS, h1, rfl⟩)
      have := inv _ h2
      rwa [swapSet_swapSet] at this
  · -- one of i, j is a centre and the other one is not
    -- a set Q of r - 1 points outside {i, j, z}
    have exQ : ∀ z : Fin n, ∃ Q : Finset (Fin n), #Q = r - 1 ∧ i ∉ Q ∧ j ∉ Q ∧ z ∉ Q := by
      intro z
      have hc : r - 1 ≤ #(({i, j, z} : Finset (Fin n))ᶜ) := by
        rw [card_compl, Fintype.card_fin]
        have := card_le_three (a := i) (b := j) (c := z)
        omega
      obtain ⟨Q, hQ, cQ⟩ := exists_subset_card_eq hc
      refine ⟨Q, cQ, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> simpa using hQ h'
    -- j cannot be a centre if i is not
    have no : ∀ z : Fin n, i ≠ z → shift i j F ≠ starU r j z := by
      intro z hiz hs'
      obtain ⟨Q, cQ, q1, q2, q3⟩ := exQ z
      have hjQ : i ∉ insert j Q := by rw [mem_insert, not_or]; exact ⟨hij, q1⟩
      have h1 : insert j Q ∈ shift i j F := by
        rw [hs', mem_starU]
        exact ⟨by rw [card_insert_of_notMem q2, cQ]; omega, Or.inl (mem_insert_self j Q)⟩
      have e1 : shiftSet i j (insert j Q) = insert i Q := by
        rw [shiftSet, ite_eq_left ⟨mem_insert_self j Q, hjQ⟩, erase_insert q2]
      rcases mem_shift.mp h1 with h2 | ⟨X, hX, h2, h3⟩
      · rw [e1] at h2
        have h3 : insert i Q ∈ shift i j F := by
          refine mem_shift.mpr (Or.inl ⟨h2.2, ?_⟩)
          rw [shiftSet_of_neg fun h' => h'.2 (mem_insert_self i Q)]
          exact h2.2
        rw [hs', mem_starU] at h3
        rcases h3.2 with h' | h'
        · exact (mem_insert.mp h').elim (fun e => hij e.symm) q2
        · exact (mem_insert.mp h').elim (fun e => hiz e.symm) q3
      · obtain ⟨a1, a2⟩ := moved hX h2
        rw [shiftSet_of_pos a1 a2] at h3
        have : i ∈ swapSet i j X := by rw [mem_swapSet, Equiv.swap_apply_left]; exact a1
        rw [h3] at this
        exact hjQ this
    -- the transposition fixes centres other than i, j
    have fix : ∀ z : Fin n, i ≠ z → j ≠ z → ∀ S : Finset (Fin n), z ∈ S → z ∈ swapSet i j S := by
      intro z h1 h2 S hS
      rwa [mem_swapSet, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]
    rcases eq_or_ne i x with rfl | hix
    · rcases eq_or_ne j y with rfl | hjy
      · refine absurd (fun S hS => ?_) inv
        rw [mem_starU] at hS ⊢
        rw [card_swapSet, mem_swapSet, mem_swapSet, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact ⟨hS.1, hS.2.symm⟩
      · rcases star_of_shift_centre hr hn hF h hij hxy hjy hs with h' | h'
        · exact ⟨i, y, hxy, h'⟩
        · exact ⟨j, y, hjy, h'⟩
    · rcases eq_or_ne i y with rfl | hiy
      · rw [starU_comm] at hs
        rcases eq_or_ne j x with rfl | hjx
        · refine absurd (fun S hS => ?_) inv
          rw [mem_starU] at hS ⊢
          rw [card_swapSet, mem_swapSet, mem_swapSet, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact ⟨hS.1, hS.2.symm⟩
        · rcases star_of_shift_centre hr hn hF h hij hxy.symm hjx hs with h' | h'
          · exact ⟨i, x, hxy.symm, h'⟩
          · exact ⟨j, x, hjx, h'⟩
      · rcases eq_or_ne j x with rfl | hjx
        · exact absurd hs (no y hiy)
        · rcases eq_or_ne j y with rfl | hjy
          · rw [starU_comm] at hs
            exact absurd hs (no x hix)
          · refine absurd (fun S hS => ?_) inv
            rw [mem_starU] at hS ⊢
            exact ⟨by rw [card_swapSet, hS.1], hS.2.imp (fix x hix hjx S) (fix y hiy hjy S)⟩

end UniformEMC
