/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeLayers

/-! Terminating a finite-by-nilpotent subgroup at a finite subgroup
using short derived subgroups. No bound on the nilpotency class enters. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
variable {r b D R k n M : ℕ}

open Classical in
/-- The word cost of one step of the derived-series construction. -/
def derivedCost (k : ℕ) := 2 * k + 4
open Classical in
/-- The word-length bound obtained by iterating the derived construction. -/
def extent (k D n r : ℕ) := (derivedCost k) ^ n * r * ((3 * D + 1) * n + 1)

open Classical in
theorem extent_step (k D n r : ℕ) :
    r * (3 * D) + (extent k D n (derivedCost k * r) + r) ≤ extent k D (n + 1) r := by
  let c := derivedCost k
  have p : 0 < c := by unfold c derivedCost; omega
  have h := Nat.mul_le_mul_right (r * (3 * D + 1)) (Nat.one_le_pow (n + 1) c p)
  calc
    _ = extent k D n (c * r) + 1 * (r * (3 * D + 1)) := by unfold c; ring
    _ ≤ extent k D n (c * r) + c ^ (n + 1) * (r * (3 * D + 1)) := Nat.add_le_add_left h _
    _ = _ := by unfold extent c; ring

open Classical in
theorem layer_extend (s : Alphabet S) (ts : T ⊆ S ^ r) (d : FiniteDown (gen T))
    (inf : Infinite (gen T)) (room : r * (3 * D) + (b + r) ≤ R) (step : r + r ≤ M)
    (ih : D ^ n * (sectionBall S ⁅gen T, gen T⁆ M).card ≤ (sectionBall S ⁅gen T, gen T⁆ b).card) :
    D ^ (n + 1) * (sectionBall S (gen T) r).card ≤ (sectionBall S (gen T) R).card := by
  let K := ⁅gen T, gen T⁆
  have pos : 0 < (sectionBall S K (r + r)).card := card_pos.mpr ⟨_, (section_alpha s _ _).unit⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  have le : D ^ n * (sectionBall S K (r + r)).card ≤ (sectionBall S K b).card :=
    (Nat.mul_le_mul_left _ (card_le_card (section_mono s step))).trans ih
  refine le_trans ?_ (layer_count s ts d inf room)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D le))
  exact le_of_eq (by ring)

open Classical in
theorem down_or_large (s : Alphabet S) (t : Alphabet T)
    (vol : (S ^ (M * derivedCost k * k)).card < 2 ^ k)
    (d : FiniteDown (gen T)) (n : ℕ) (ts : T ⊆ S ^ r)
    (cap : (derivedCost k) ^ n * r ≤ M) :
    (∃ i ≤ n, Series (S ^ M) i (gen T)) ∨
      D ^ n * (sectionBall S (gen T) r).card ≤ (sectionBall S (gen T) (extent k D n r)).card := by
  induction n generalizing T r with
  | zero => right; simp [extent]
  | succ n ih =>
    by_cases fin : Finite (gen T)
    · exact Or.inl ⟨0, Nat.zero_le _, Series.start fin⟩
    have p : 0 < derivedCost k := by unfold derivedCost; omega
    rw [pow_succ, mul_assoc] at cap
    have lim := (Nat.le_mul_of_pos_left _ (pow_pos p n)).trans cap
    have le : r ≤ M := (Nat.le_mul_of_pos_left _ p).trans lim
    have sub : T ⊆ S ^ M := ts.trans (pow_subset_pow_right s.unit le)
    have bs : brackets T k ⊆ S ^ (derivedCost k * r) := by
      rw [mul_comm]
      exact (brackets_subset t _).trans (flatten ts)
    have eq := brackets_complete t
      ((card_le_card (flatten_le s.unit sub
        (mul_assoc M (derivedCost k) k).symm.le)).trans_lt vol)
    have v : FiniteDown (gen (brackets T k)) := by
      rw [eq]
      exact d.mono (down_le (gen T).le_normalizer 1)
    rcases ih (brackets_alpha t _) v bs cap with ⟨i, hi, e⟩ | b
    · exact Or.inl ⟨i + 1, by omega, e.abelian sub (bs.trans (pow_subset_pow_right s.unit lim)) eq⟩
    rw [eq] at b
    have z : r + r ≤ derivedCost k * r := (show r + r = 2 * r from (two_mul _).symm).le.trans
      (Nat.mul_le_mul_right _ (by unfold derivedCost; omega))
    exact Or.inr (layer_extend s ts d ⟨fin⟩ (extent_step k D n r) z b)

open Classical in
theorem finite_series (s : Alphabet S) (t : Alphabet T)
    (vol : (S ^ (M * derivedCost k * k)).card < 2 ^ k)
    (d : FiniteDown (gen T)) (ts : T ⊆ S ^ r) (cap : (derivedCost k) ^ (n + 1) * r ≤ M)
    (dp : 1 < D) (lo : 2 ≤ r)
    (rel : (S ^ (1 + extent k D (n + 1) r)).card ≤ D ^ n * S.card) :
    ∃ i ≤ n + 1, Series (S ^ M) i (gen T) := by
  apply (down_or_large (D := D) s t vol d (n + 1) ts cap).resolve_right
  have a : (S ^ (1 + extent k D (n + 1) r)).card ≤ D ^ n * (S ^ 1).card := by rwa [pow_one]
  have bd := section_relative s (gen T) a le_rfl
  have e := bd.trans (Nat.mul_le_mul_left _
    (card_le_card (section_mono s (show 1 + 1 ≤ r from lo))))
  have g : 0 < (sectionBall S (gen T) r).card := card_pos.mpr ⟨_, (section_alpha s _ _).unit⟩
  exact fun bad => (Nat.pow_lt_pow_right dp (Nat.lt_succ_self n)).not_ge
    (Nat.le_of_mul_le_mul_right (bad.trans e) g)

end BGT.Gap
