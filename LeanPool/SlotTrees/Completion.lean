/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Threshold
public import LeanPool.SlotTrees.Roles

/-!
# Completing the three lists

Multiply every coordinate by t to keep all steps integral. Row r gets
t states; copy 0 moves forward, copies 1,...,t-1 are loops. Swapping the
state and copy indices uses one token t times, and similarly for each
idle duration. The terminal state is the original end, not a new label.
-/
@[expose] public section

namespace SlotTree.ThreeLists
open Finset
noncomputable section

variable {k m t q B a : ℕ} {P : ThreeLists k}

open scoped Classical in
/-- Independent enumerations of the three lists whose rows all attain equality. -/
def TightPlan (P : ThreeLists k) (t : ℕ) : Prop :=
  ∃ x y z : Fin (k * t) ≃ Fin k × Fin t, ∀ i,
    P.start (x i).1 + P.duration (y i).1 = P.finish (z i).1

open scoped Classical in
theorem TightPlan.plan (h : P.TightPlan t) : P.Plan t := by
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨x, y, z, fun i => (h i).le⟩

open scoped Classical in
theorem TightPlan.balanced (ht : 0 < t) (h : P.TightPlan t) :
    (∑ i, P.start i) + ∑ i, P.duration i = ∑ i, P.finish i := by
  obtain ⟨x, y, z, h⟩ := h
  have copies (f : Fin k → ℕ) (e : Fin (k * t) ≃ Fin k × Fin t) :
      ∑ i, f (e i).1 = t * ∑ i, f i := by
    rw [e.sum_comp (fun j => f j.1), Fintype.sum_prod_type, Finset.mul_sum]
    simp
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib, copies P.start x, copies P.duration y, copies P.finish z,
    ← Nat.mul_add] at hs
  exact Nat.eq_of_mul_eq_mul_left ht hs

namespace Token
open scoped Classical in
/-- Additional labels for the slack chains and for padding. -/
abbrev Aux (k t a : ℕ) := (Fin (k * t) × Fin t) ⊕ Fin a
open scoped Classical in
/-- The original and auxiliary labels in a completed list. -/
abbrev Label (k t a : ℕ) := Fin k ⊕ Aux k t a
open scoped Classical in
/-- A completed-list label paired with its copy index. -/
abbrev Row (k t a : ℕ) := Label k t a × Fin t
open scoped Classical in
/-- An enumeration of the repeated copies of one original list. -/
abbrev Col (k t : ℕ) := Fin (k * t) ≃ Fin k × Fin t

variable (ht : 0 < t) (x y z : Col k t)

open scoped Classical in
/-- The duration-label assignment, including the swap of copy indices on slack chains. -/
def dur : Row k t a → Row k t a
  | (.inl i, c) => let j := y (x.symm (i, c)); (.inl j.1, j.2)
  | (.inr (.inl (r, i)), c) => (.inr (.inl (r, c)), i)
  | (.inr (.inr j), c) => (.inr (.inr j), c)

open scoped Classical in
/-- The duration-label assignment as a permutation of the completed rows. -/
def durationPerm : Equiv.Perm (Row k t a) :=
  Equiv.ofBijective (dur x y) (Finite.injective_iff_bijective.mp (by
    suffices Function.LeftInverse (dur y x) (dur (a := a) x y) from this.injective
    rintro ⟨i|⟨r, i⟩|j, c⟩ <;> simp [dur]))

open scoped Classical in
/-- The end-label assignment along each slack chain, terminating at the original end. -/
def dest (ht : 0 < t) (x z : Col k t) : Row k t a → Row k t a
  | (.inl i, c) => (.inr (.inl (x.symm (i, c), ⟨0, ht⟩)), ⟨0, ht⟩)
  | (.inr (.inl (r, i)), c) =>
    if c.val = 0 then
      if h : i.val + 1 < t then (.inr (.inl (r, ⟨i.val + 1, h⟩)), c)
      else (.inl (z r).1, (z r).2)
    else (.inr (.inl (r, i)), c)
  | (.inr (.inr j), c) => (.inr (.inr j), c)

open scoped Classical in
/-- The end-label assignment as a permutation of the completed rows. -/
def endPerm : Equiv.Perm (Row k t a) :=
  Equiv.ofBijective (dest ht x z) (Finite.surjective_iff_bijective.mp (by
    rintro ⟨i|⟨r, i⟩|j, c⟩
    · refine ⟨(.inr (.inl (z.symm (i, c), ⟨t - 1, by omega⟩)), ⟨0, ht⟩), ?_⟩
      simp [dest, show ¬(t - 1 + 1<t) by omega]
    · by_cases hc : c.val = 0
      · obtain ⟨u, hu⟩ := i
        cases u with
        | zero =>
          refine ⟨(.inl (x r).1, (x r).2), ?_⟩
          simp [dest, show c = ⟨0, ht⟩ from Fin.ext hc]
        | succ u =>
          exact ⟨(.inr (.inl (r, ⟨u, by omega⟩)), c), by simp [dest, hc, hu]⟩
      · exact ⟨(.inr (.inl (r, i)), c), by simp [dest, hc]⟩
    · exact ⟨(.inr (.inr j), c), rfl⟩))

variable (P : ThreeLists k) (B : ℕ)

open scoped Classical in
/-- The sum of the start and duration coordinates in an original row. -/
def load (P : ThreeLists k) (x y : Col k t) (r : Fin (k * t)) :=
  P.start (x r).1 + P.duration (y r).1

open scoped Classical in
/-- The difference between an original row's end coordinate and its load. -/
def slack (P : ThreeLists k) (x y z : Col k t) (r : Fin (k * t)) :=
  P.finish (z r).1 - load P x y r

open scoped Classical in
/-- The start and finish coordinate of an auxiliary label at the chosen scale. -/
def coord (P : ThreeLists k) (B : ℕ) (x y z : Col k t) : Aux k t a → ℕ
  | .inl (r, i) => 4 * B + t * load P x y r + i.val * slack P x y z r
  | .inr _ => 2 * B

open scoped Classical in
/-- The auxiliary duration carrying an original row's slack on its first copy. -/
def token (P : ThreeLists k) (x y z : Col k t) : Aux k t a → ℕ
  | .inl (r, c) => if c.val = 0 then slack P x y z r else 0
  | .inr _ => 0

open scoped Classical in
theorem terminal (fits : ∀ r, load P x y r ≤ P.finish (z r).1) (r : Fin (k * t)) :
    t * load P x y r + t * slack P x y z r = t * P.finish (z r).1 := by
  rw [← Nat.mul_add, slack, Nat.add_sub_of_le (fits r)]

open scoped Classical in
theorem coord_range (fits : ∀ r, load P x y r ≤ P.finish (z r).1)
    (pos : 0 < B) (small : ∀ i, t * P.finish i < B) (j : Aux k t a) :
    2 * B ≤ coord P B x y z j ∧ coord P B x y z j < 5 * B := by
  rcases j with ⟨r, i⟩|j
  · rw [coord]
    have := terminal x y z P fits r
    have := small (z r).1
    have := Nat.mul_le_mul_right (slack P x y z r) i.isLt.le
    omega
  · rw [coord]; omega

open scoped Classical in
theorem tight (ht : 0 < t) (e : Fin m ≃ Label k t a)
    (fits : ∀ r, load P x y r ≤ P.finish (z r).1) :
    (extend P t B e (coord P B x y z) (token P x y z)).TightPlan t := by
  let f := Equiv.prodCongr e (Equiv.refl (Fin t))
  let g := finProdFinEquiv.symm.trans f
  let S := Sum.elim (fun i => t * P.start i) (coord (a := a) P B x y z)
  let L := Sum.elim (fun i => 4 * B + t * P.duration i) (token (a := a) P x y z)
  let E := Sum.elim (fun i => 4 * B + t * P.finish i) (coord (a := a) P B x y z)
  have row (u : Row k t a) : S u.1 + L (dur x y u).1 = E (dest ht x z u).1 := by
    rcases u with ⟨i|⟨r, i⟩|j, c⟩
    · simp [S, L, E, dur, dest, coord, load, Nat.mul_add]
      omega
    · by_cases hc : c.val = 0
      · by_cases h : i.val + 1 < t
        · simp [S, L, E, dur, dest, coord, token, hc, h, Nat.add_mul, add_assoc]
        · have hs := terminal x y z P fits r
          rw [show t * slack P x y z r = i.val * slack P x y z r + slack P x y z r by
            rw [← Nat.succ_mul, show i.val.succ = t by omega]] at hs
          simp [S, L, E, dur, dest, coord, token, hc, h]
          omega
      · simp [S, L, E, dur, dest, coord, token, hc]
    · simp [S, L, E, dur, dest, token]
  refine ⟨g.trans f.symm, g.trans ((durationPerm x y).trans f.symm),
    g.trans ((endPerm ht x z).trans f.symm), ?_⟩
  intro i
  have undo (u : Row k t a) : e (f.symm u).1 = u.1 := e.apply_symm_apply _
  simp only [extend, Equiv.trans_apply, undo]
  exact row (g i)

end Token

open scoped Classical in
/-- Completion lemma, with arbitrary padding to m. All entries use the
same integer scale. Requiring only t > 0 also covers t = 1. -/
theorem complete_lists (ht : 0 < t) (plan : P.Plan t) (loss : P.deficit q)
    (room : k * (1 + t ^ 2) ≤ m) :
    ∃ Q : ThreeLists m, Q.TightPlan t ∧ Q.deficit ((q + 1) / 2) := by
  obtain ⟨x, y, z, legal⟩ := plan
  obtain ⟨H, pos, bound⟩ := scale P
  let a := m - k * (1 + t ^ 2)
  have size : Fintype.card (Fin m) = Fintype.card (Token.Label k t a) := by
    simp only [Token.Label, Token.Aux, a, Fintype.card_fin, Fintype.card_sum, Fintype.card_prod]
    rw [show k * (1 + t ^ 2) = k + k * t * t by ring] at *
    omega
  let e := Fintype.equivOfCardEq size
  have small (i : Fin k) : t * P.finish i < t * H := by
    have := (bound i).2.2
    exact Nat.mul_lt_mul_of_pos_left (by omega) ht
  exact ⟨_, Token.tight x y z P (t * H) ht e legal, extend_deficit ht e _ _
    (Token.coord_range x y z P (t * H) legal (by positivity) small) small loss⟩

end
end SlotTree.ThreeLists
