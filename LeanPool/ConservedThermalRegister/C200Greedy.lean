/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.MaximalCode

/-! # Linear-scan construction of the finite rational C200 inner book
A repeated trial center is permitted in the pre-book. It is treated as a rival
at displacement zero, never silently merged or assumed distinct. -/

@[expose] public section

namespace C200.Coding
open Finset
variable {G : Type*} [AddCommGroup G]

/-- Scan all candidates against a score using one comparison for each item. -/
def scanMin {A : Type*} (f : A → ℚ) : A → List A → A
  | a, [] => a
  | a, b :: s => scanMin f (if f a ≤ f b then a else b) s

/-- The starting value is always an admissible reference for the minimum. -/
theorem scanMin_start {A : Type*} (f : A → ℚ) (x : A) (s : List A) :
    f (scanMin f x s) ≤ f x := by
  induction s generalizing x with
  | nil => exact le_rfl
  | cons a l ih =>
    unfold scanMin
    split
    · apply ih
    · rename_i h; exact (ih _).trans (le_of_not_ge h)

/-- The computed value is no greater than the score of any scanned entry. -/
theorem scanMin_le {A : Type*} (f : A → ℚ) (x a : A) (s : List A) (ha : a ∈ s) :
    f (scanMin f x s) ≤ f a := by
  induction s generalizing x with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · unfold scanMin
      split
      · rename_i h; exact (scanMin_start _ _ _).trans h
      · apply scanMin_start
    · exact ih _ hm

/-- Native enumeration, with deterministic tie handling rather than a choice
over all complete codebooks. -/
def residues (d : ℕ) : List (U3.G d) :=
  (List.range (2 ^ d)).map fun (a : ℕ) => (a : U3.G d)

/-- Every address occurs in one linear scan of the finite rotor group. -/
theorem in_residues (d : ℕ) (x : U3.G d) : x ∈ residues d :=
  by
  have hr : x.val ∈ List.range (2 ^ d) := List.mem_range.mpr x.val_lt
  have h := List.mem_map_of_mem (f := fun a : ℕ => (a : U3.G d)) hr
  simpa only [ZMod.natCast_zmod_val, residues] using h

/-- Total incoming and outgoing risk added by a single new word. -/
def bump (W : G → ℚ) (c : Fin j → G) (x : G) : ℚ :=
  ∑ i, (W (x - c i) + W (c i - x))

/-- Exact average bump before multiplying by the inverse alphabet size;
there is no independence assumption on the nuisance shifts. -/
theorem sum_bump [Fintype G] (W : G → ℚ) (c : Fin j → G) :
    (∑ x, bump W c x) = 2 * (j : ℚ) * (∑ t, W t) :=
  by
  unfold bump; rw [sum_comm]
  have row (i : Fin j) : (∑ x : G, (W (x - c i) + W (c i - x))) = 2 * (∑ t, W t) :=
    by
    rw [sum_add_distrib]
    have left : (∑ x : G, W (x - c i)) = ∑ t, W t := Equiv.sum_comp (Equiv.subRight (c i)) W
    have right : (∑ x : G, W (c i - x)) = ∑ t, W t := Equiv.sum_comp (Equiv.subLeft (c i)) W
    rw [left, right]; ring
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Deterministic conditional-expectation pre-book; exactly one scan of the
scalar address alphabet is made per new word. -/
def scannedBook (d : ℕ) (W : U3.G d → ℚ) : (j : ℕ) → Fin j → U3.G d
  | 0 => Fin.elim0
  | j + 1 =>
    let c := scannedBook d W j
    Fin.snoc c (scanMin (bump W c) 0 (residues d))

/-- Ordered-pair rival risk, excluding precisely the diagonal in message indices
even if two addresses happen to be equal. -/
def totalRisk (W : G → ℚ) (c : Fin j → G) : ℚ :=
  ∑ i : Fin j, ∑ l : Fin j, if i = l then 0 else W (c l - c i)

/-- Appending a center creates exactly its two directed interactions per old word. -/
theorem risk_snoc (W : G → ℚ) (c : Fin j → G) (x : G) :
    totalRisk W (Fin.snoc c x) = totalRisk W c + bump W c x :=
  by
  unfold totalRisk bump
  rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc]
  have hl (i : Fin j) : Fin.last j ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_inj, Fin.castSucc_ne_last, hl,
    ↓reduceIte, add_zero]
  simp only [sum_add_distrib]; ring

/-- The constructed book, not an average over books, satisfies the exact total
risk budget before the usual maximal-error expurgation. There is no n^M search. -/
theorem scanned_risk (d : ℕ) (W : U3.G d → ℚ) (j : ℕ) :
    (Fintype.card (U3.G d) : ℚ) * totalRisk W (scannedBook d W j) ≤
      (j : ℚ) * (j - 1) * (∑ t, W t) :=
  by
  induction j with
  | zero => simp [totalRisk]
  | succ j ih =>
    let c := scannedBook d W j
    let x := scanMin (bump W c) 0 (residues d)
    have pt (z : U3.G d) : bump W c x ≤ bump W c z := scanMin_le _ _ _ _ (in_residues _ z)
    have sm := Finset.sum_le_sum (s := univ) (fun z _ => pt z)
    rw [sum_const, card_univ, nsmul_eq_mul, sum_bump] at sm
    change (Fintype.card (U3.G d) : ℚ) * totalRisk W (Fin.snoc c x) ≤ _
    rw [risk_snoc, mul_add]
    change (Fintype.card (U3.G d) : ℚ) * totalRisk W c ≤ _ at ih
    push_cast
    linarith

/-- Per-word risk in an indexed book (the index, not the address, is expurgated). -/
def wordRisk (W : G → ℚ) (c : Fin j → G) (i : Fin j) : ℚ :=
  ∑ l : Fin j, if i = l then 0 else W (c l - c i)

/-- Mark all words meeting a rational threshold. Computing the set is a single
pass over the pre-book after summing each row of its displacement-risk table. -/
def retained (W : G → ℚ) (c : Fin j → G) (b : ℚ) : Finset (Fin j) :=
  univ.filter fun i => wordRisk W c i ≤ 2 * b

/-- At least half of any even book has maximal row risk at most twice the
given average bound. This is the actual finite filter used for expurgation. -/
theorem retained_half {m : ℕ} (W : G → ℚ) (hw : ∀ z, 0 ≤ W z) (c : Fin (2 * m) → G) (b : ℚ)
    (hb : 0 ≤ b) (ht : totalRisk W c ≤ 2 * (m : ℚ) * b) : m ≤ (retained W c b).card :=
  by
  by_contra! short
  let bad : Finset (Fin (2 * m)) := (retained W c b)ᶜ
  have bc : m < bad.card := by dsimp [bad]; rw [card_compl, Fintype.card_fin]; omega
  have hb' (i) (hi : i ∈ bad) : 2 * b < wordRisk W c i :=
    by
    have := mem_compl.mp hi
    simpa [retained] using this
  have pos (i) : 0 ≤ wordRisk W c i := sum_nonneg fun j _ => by split <;> simp [hw]
  have sm :=
    (sum_lt_sum_of_nonempty (card_pos.mp (show 0 < bad.card by omega)) hb').trans_le
      (sum_le_univ_sum_of_nonneg pos)
  simp only [sum_const, nsmul_eq_mul] at sm
  have cast : (m : ℚ) ≤ (bad.card : ℚ) := by exact_mod_cast bc.le
  have := mul_le_mul_of_nonneg_right cast (show 0 ≤ 2 * b by positivity)
  change (∑ i, wordRisk W c i) ≤ _ at ht
  linarith

/-- Explicit near-capacity finite pre-book and expurgation: at least m indexed
addresses survive and every survivor has row risk at most
2(2m−1) times the mean displacement risk. Requires no injectivity assumption. -/
theorem constructed_half (d m : ℕ) (hm : 0 < m) (W : U3.G d → ℚ) (hw : ∀ z, 0 ≤ W z) :
    let c := scannedBook d W (2 * m)
    let b := (2 * (m : ℚ) - 1) * (∑ z, W z) / (Fintype.card (U3.G d) : ℚ)
    m ≤ (retained W c b).card ∧ ∀ i ∈ retained W c b, wordRisk W c i ≤ 2 * b :=
  by
  dsimp only
  have np : 0 < (Fintype.card (U3.G d) : ℚ) := by exact_mod_cast Fintype.card_pos
  have mp : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have sp : 0 ≤ 2 * (m : ℚ) - 1 := by linarith
  have sm : 0 ≤ ∑ z, W z := sum_nonneg fun z _ => hw z
  constructor
  · apply retained_half W hw
    · exact div_nonneg (mul_nonneg sp sm) np.le
    · have h := scanned_risk d W (2 * m)
      push_cast at h
      rw [← mul_div_assoc, le_div_iff₀ np]
      linarith
  · intro i hi; exact (mem_filter.mp hi).2

end C200.Coding
