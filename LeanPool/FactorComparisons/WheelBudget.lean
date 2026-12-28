/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.PhaseBound
public import LeanPool.FactorComparisons.Reset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-!
# Fitting coprime periods into a state budget

For a large family, one period pays for the selector states. The marked phase choices
compensate for the lost factor. Small families use the reset construction.
-/

@[expose] public section

namespace FactorBound
open Finset

/-- Some generator within budget forces this lower bound on every comparator. -/
def Forces (k m L : ℕ) : Prop :=
  ∃ b ≤ m, ∃ (h : ℕ → Bool) (q : Fin b) (δ : Fin b → Fin k → Fin b) (τ : Fin b → Bool),
    Generates h q δ τ ∧
    ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
      (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → L ≤ n

variable {k m : ℕ}

lemma Forces.weaken {B L : ℕ} (h : Forces k m B) (le : L ≤ B) : Forces k m L := by
  obtain ⟨b, hb, x, q, f, g, gen, test⟩ := h
  exact ⟨b, hb, x, q, f, g, gen, fun n s e u c => le.trans (test n s e u c)⟩

lemma square (hk : 2 ≤ k) (hm : 1 ≤ m) : Forces k m (m ^ 2) :=
  ⟨m, le_rfl, reset_lower k m hk hm⟩

/-- A finite set of pairwise coprime periods, each at least two. -/
def coprimePeriods (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, 2 ≤ q) ∧ (∀ q ∈ S, ∀ r ∈ S, q ≠ r → q.Coprime r)

lemma reduced (hk : 2 ≤ k) {S : Finset ℕ} (g : coprimePeriods S) (many : 2 ≤ S.card)
    (budget : (∑ i ∈ S, i) + S.card ≤ m) :
    Forces k m (((∑ q ∈ S, (q - 1) / 2) + 1) * ∏ q ∈ S, q) := by
  let t := S.card - 1
  have card : S.card = t + 1 := by omega
  let e : Fin (t + 1) ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using card)).symm
  let p : Fin (t + 1) → ℕ := fun i => (e i).val
  have hp (i) : 2 ≤ p i := g.1 _ (e i).property
  have ne (i j) (d : i ≠ j) : p i ≠ p j :=
    fun h => d (e.injective (Subtype.ext h))
  have cop (i j) (d : i ≠ j) : (p i).Coprime (p j) :=
    g.2 _ (e i).property _ (e j).property (ne _ _ d)
  have var : ∃ i j, p i ≠ p j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ne _ _ (by intro h; have := congrArg Fin.val h; contradiction)⟩
  have sum (f : ℕ → ℕ) : (∑ i, f (p i)) = ∑ q ∈ S, f q :=
    (Fintype.sum_equiv e _ (fun i => f i.val) (fun _ => rfl)).trans (sum_attach S f)
  have prod : (∏ i, p i) = ∏ q ∈ S, q :=
    (Fintype.prod_equiv e _ (fun i => i.val) (fun _ => rfl)).trans
      (prod_attach S (fun i => i))
  have eq := sum (fun i => (i - 1) / 2)
  have size : (∑ i, p i) = ∑ q ∈ S, q := sum (fun i => i)
  rw [← prod, ← eq]
  exact ⟨_, by rw [size, ← card]; exact budget, Unanimity.phase_lower p hk hp cop var⟩

lemma top {S : Finset ℕ} (nonempty : 0 < S.card) :
    ∃ a ∈ S, ∀ i ∈ S.erase a, i < a := by
  have h := card_pos.mp nonempty
  refine ⟨S.max' h, S.max'_mem h, ?_⟩
  intro i u
  obtain ⟨ne, v⟩ := mem_erase.mp u
  exact lt_of_le_of_ne (le_max' S i v) ne

/-- The third largest cycle pays for the whole selector tree.
The two remaining largest cycles already replace its product contribution. -/
theorem affordable (hk : 2 ≤ k) (hm : 1 ≤ m) {S : Finset ℕ}
    (g : coprimePeriods S) (cost : ∑ i ∈ S, i ≤ m) :
    Forces k m ((∏ i ∈ S, i) + if 2 ≤ m then 1 else 0) := by
  by_cases small : S.card ≤ 2
  · apply (square hk hm).weaken
    have up := prod_le_pow_card S (fun i => i) m (fun i hi =>
      (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hi).trans cost)
    split
    next large =>
      by_cases two : S.card = 2
      · obtain ⟨a, b, h, rfl⟩ := card_eq_two.mp two
        rw [prod_pair h, pow_two]
        rw [sum_pair h] at cost
        have high : 2 ≤ b := g.1 b (by simp)
        exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) hm
      · exact lt_of_le_of_lt up (Nat.pow_lt_pow_right large (by omega))
    next => simpa only [Nat.add_zero] using up.trans (Nat.pow_le_pow_right hm small)
  obtain ⟨a, ha, first⟩ := top (S := S) (by omega)
  have ca := card_erase_add_one ha
  obtain ⟨b, hb, second⟩ := top (S := S.erase a) (by omega)
  have cb := card_erase_add_one hb
  obtain ⟨d, hd, third⟩ := top (S := (S.erase a).erase b) (by omega)
  have lt := first b hb
  have low := second d hd
  have mem := (mem_erase.mp (mem_erase.mp hd).2).2
  have dm := g.1 _ mem
  have sub : (S.erase a).erase b ⊆ Icc 2 d := by
    intro i hi
    apply mem_Icc.mpr
    refine ⟨g.1 _ (mem_of_mem_erase (mem_of_mem_erase hi)), ?_⟩
    by_cases eq : i = d
    · exact eq.le
    · exact (third i (mem_erase.mpr ⟨eq, hi⟩)).le
  have slots := card_le_card sub
  rw [Nat.card_Icc] at slots
  have cd := card_erase_add_one mem
  have sum := sum_erase_add S (fun i => i) mem
  have rem : coprimePeriods (S.erase d) :=
    ⟨fun i hi => g.1 i (mem_of_mem_erase hi),
     fun i hi j hj => g.2 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
  apply (reduced hk rem (by omega) (m := m) (by omega)).weaken
  have two : ({a, b} : Finset ℕ) ⊆ S.erase d := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_erase.mpr ⟨by omega, ha⟩
    · exact mem_erase.mpr ⟨by omega, mem_of_mem_erase hb⟩
  have s := sum_le_sum_of_subset (f := fun i => (i - 1) / 2) two
  rw [sum_pair (by omega : a ≠ b)] at s
  rw [← mul_prod_erase S (fun i => i) mem]
  have pos : 0 < ∏ i ∈ S.erase d, i :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i hi => by have := rem.1 i hi; omega))
  have strict := Nat.mul_lt_mul_of_pos_right
    (show d < ((∑ q ∈ S.erase d, (q - 1) / 2) + 1) by omega) pos
  split <;> omega

end FactorBound
