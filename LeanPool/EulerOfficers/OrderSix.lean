/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import LeanPool.EulerOfficers.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Latin squares of order 6 up to isotopy

Every Latin square of order `6` is isotopic to one of 22 squares, given by their tables. Two of the
first three rows have the same sign, so that one is carried into the other by an even derangement,
of cycle type `(2, 4)` or `(3, 3)`. An isotopy makes the first row `0 1 2 3 4 5` and the second one
of two fixed rows; the squares which remain are run through by computation in the kernel.

Adapted from `PaperLib/Combinatorics/LatinSquare/Order6.lean` of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), release v4.36.0
(commit 73c76b4). Only the declarations used by the main theorem are kept, in the namespace
`EulerOfficers`; their proofs are unchanged.
-/

@[expose] public section

namespace EulerOfficers

namespace LatinSquare

/-! ### The 22 canonical order-6 representatives -/

private abbrev Row6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6
private abbrev Sq6Tail := Row6 × Row6 × Row6 × Row6 × Row6

private def row6Get (r : Row6) : Fin 6 → Fin 6
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | 3 => r.2.2.2.1
  | 4 => r.2.2.2.2.1
  | 5 => r.2.2.2.2.2

private def idRow6 : Row6 := (0, 1, 2, 3, 4, 5)

private def sq6TailGet (t : Sq6Tail) : Fin 6 → Fin 6 → Fin 6
  | 0 => row6Get idRow6
  | 1 => row6Get t.1
  | 2 => row6Get t.2.1
  | 3 => row6Get t.2.2.1
  | 4 => row6Get t.2.2.2.1
  | 5 => row6Get t.2.2.2.2

/-- Explicit binary table of the `k`-th canonical order-`6` Latin square representative
($k : \mathrm{Fin}\,22$). -/
def order6RepTable (k : Fin 22) (i j : Fin 6) : Fin 6 :=
  let row (r : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) : Fin 6 → Fin 6
    | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1
    | 3 => r.2.2.2.1 | 4 => r.2.2.2.2.1 | 5 => r.2.2.2.2.2
  let tail : (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ×
      (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ×
      (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ×
      (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ×
      (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
    match k.val with
    | 0 => ((1, 0, 3, 2, 5, 4), (2, 3, 4, 5, 0, 1),
            (3, 2, 5, 4, 1, 0), (4, 5, 0, 1, 3, 2), (5, 4, 1, 0, 2, 3))
    | 1 => ((1, 2, 3, 4, 5, 0), (2, 3, 4, 5, 0, 1),
            (3, 4, 5, 0, 1, 2), (4, 5, 0, 1, 2, 3), (5, 0, 1, 2, 3, 4))
    | 2 => ((1, 0, 3, 2, 5, 4), (2, 3, 4, 5, 0, 1),
            (3, 4, 5, 0, 1, 2), (4, 5, 0, 1, 2, 3), (5, 2, 1, 4, 3, 0))
    | 3 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 1, 3),
            (3, 5, 1, 4, 0, 2), (4, 2, 5, 0, 3, 1), (5, 3, 4, 1, 2, 0))
    | 4 => ((1, 0, 3, 2, 5, 4), (2, 3, 4, 5, 0, 1),
            (3, 4, 5, 1, 2, 0), (4, 5, 1, 0, 3, 2), (5, 2, 0, 4, 1, 3))
    | 5 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 1, 3),
            (3, 5, 1, 4, 0, 2), (4, 2, 5, 1, 3, 0), (5, 3, 4, 0, 2, 1))
    | 6 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 1, 3),
            (3, 5, 1, 4, 2, 0), (4, 3, 5, 1, 0, 2), (5, 2, 4, 0, 3, 1))
    | 7 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 1, 3),
            (3, 5, 4, 0, 2, 1), (4, 3, 5, 1, 0, 2), (5, 2, 1, 4, 3, 0))
    | 8 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 3, 1),
            (3, 5, 1, 4, 2, 0), (4, 2, 5, 1, 0, 3), (5, 3, 4, 0, 1, 2))
    | 9 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 3, 1),
            (3, 5, 4, 0, 1, 2), (4, 2, 5, 1, 0, 3), (5, 3, 1, 4, 2, 0))
    | 10 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 3, 1),
             (3, 5, 4, 0, 1, 2), (4, 3, 5, 1, 2, 0), (5, 2, 1, 4, 0, 3))
    | 11 => ((1, 0, 3, 2, 5, 4), (2, 4, 0, 5, 3, 1),
             (3, 5, 4, 1, 0, 2), (4, 2, 5, 0, 1, 3), (5, 3, 1, 4, 2, 0))
    | 12 => ((1, 0, 3, 4, 5, 2), (2, 3, 0, 5, 1, 4),
             (3, 4, 5, 0, 2, 1), (4, 5, 1, 2, 0, 3), (5, 2, 4, 1, 3, 0))
    | 13 => ((1, 0, 3, 4, 5, 2), (2, 3, 0, 5, 1, 4),
             (3, 4, 5, 0, 2, 1), (4, 5, 1, 2, 3, 0), (5, 2, 4, 1, 0, 3))
    | 14 => ((1, 0, 3, 4, 5, 2), (2, 3, 1, 5, 0, 4),
             (3, 4, 5, 1, 2, 0), (4, 5, 0, 2, 3, 1), (5, 2, 4, 0, 1, 3))
    | 15 => ((1, 0, 3, 4, 5, 2), (2, 3, 1, 5, 0, 4),
             (3, 5, 4, 1, 2, 0), (4, 2, 5, 0, 1, 3), (5, 4, 0, 2, 3, 1))
    | 16 => ((1, 0, 3, 4, 5, 2), (2, 3, 4, 5, 0, 1),
             (3, 2, 5, 0, 1, 4), (4, 5, 0, 1, 2, 3), (5, 4, 1, 2, 3, 0))
    | 17 => ((1, 0, 3, 4, 5, 2), (2, 3, 4, 5, 0, 1),
             (3, 2, 5, 0, 1, 4), (4, 5, 1, 2, 3, 0), (5, 4, 0, 1, 2, 3))
    | 18 => ((1, 0, 3, 4, 5, 2), (2, 3, 4, 5, 0, 1),
             (3, 4, 5, 2, 1, 0), (4, 5, 0, 1, 2, 3), (5, 2, 1, 0, 3, 4))
    | 19 => ((1, 0, 3, 4, 5, 2), (2, 3, 4, 5, 1, 0),
             (3, 5, 1, 0, 2, 4), (4, 2, 5, 1, 0, 3), (5, 4, 0, 2, 3, 1))
    | 20 => ((1, 0, 3, 4, 5, 2), (2, 4, 0, 5, 3, 1),
             (3, 5, 1, 0, 2, 4), (4, 2, 5, 1, 0, 3), (5, 3, 4, 2, 1, 0))
    | _ => ((1, 2, 0, 4, 5, 3), (2, 0, 1, 5, 3, 4),
            (3, 5, 4, 1, 0, 2), (4, 3, 5, 2, 1, 0), (5, 4, 3, 0, 2, 1))
  match i with
  | 0 => j
  | 1 => row tail.1 j
  | 2 => row tail.2.1 j
  | 3 => row tail.2.2.1 j
  | 4 => row tail.2.2.2.1 j
  | 5 => row tail.2.2.2.2 j

/-- The `22` canonical reduced Latin squares of order `6` representing all `22` isotopy classes
$S_1^{(6)}, \dots, S_{22}^{(6)}$, indexed so that `order6Rep 1` is the addition table of `Fin 6` and
`order6Rep 3` is the Cayley table of $S_3$. -/
def order6Rep (k : Fin 22) : LatinSquare (Fin 6) where
  toFun := order6RepTable k
  row_bijective i := by
    have hall : ∀ k : Fin 22, ∀ i j₁ j₂ : Fin 6,
        order6RepTable k i j₁ = order6RepTable k i j₂ → j₁ = j₂ := by
      decide
    exact Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦ hall k i j₁ j₂ h
  col_bijective j := by
    have hall : ∀ k : Fin 22, ∀ j i₁ i₂ : Fin 6,
        order6RepTable k i₁ j = order6RepTable k i₂ j → i₁ = i₂ := by
      decide
    exact Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦ hall k j i₁ i₂ h

/-- Evaluating `order6Rep k` at `(i, j)` returns `order6RepTable k i j`. -/
@[simp, grind =]
lemma order6Rep_apply (k : Fin 22) (i j : Fin 6) :
    order6Rep k i j = order6RepTable k i j := rfl

/-! ### Even-derangement normalization of order-6 Latin squares -/

private def prof24 : Row6 := (1, 0, 3, 4, 5, 2)
private def prof33 : Row6 := (1, 2, 0, 4, 5, 3)

private def perm222 : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

private def perm6Cycle : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5

private lemma sign_perm222 : Equiv.Perm.sign perm222 = -1 := by
  simp [perm222, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]

private lemma sign_perm6Cycle : Equiv.Perm.sign perm6Cycle = -1 := by
  simp [perm6Cycle, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]

private lemma exists_fin6_of_card_lt {s : Finset (Fin 6)} (hs : s.card < 6) :
    ∃ x : Fin 6, x ∉ s := by
  by_contra h
  push Not at h
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hs
  omega

private lemma perm_from_six_distinct (a0 a1 a2 a3 a4 a5 : Fin 6)
    (hnd : [a0, a1, a2, a3, a4, a5].Nodup) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ a0 = 0 ∧ σ a1 = 1 ∧ σ a2 = 2 ∧ σ a3 = 3 ∧ σ a4 = 4 ∧ σ a5 = 5 := by
  let f : Fin 6 → Fin 6 := ![a0, a1, a2, a3, a4, a5]
  have hfinj : Function.Injective f := by
    intro i j hij
    have hget : [a0, a1, a2, a3, a4, a5].get ⟨i.val, i.isLt⟩ =
        [a0, a1, a2, a3, a4, a5].get ⟨j.val, j.isLt⟩ := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact hij
    exact Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) hget))
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨e.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact e.symm_apply_eq.mpr rfl

private lemma nodup_six_mem_univ {a0 a1 a2 a3 a4 a5 : Fin 6}
    (hnd : [a0, a1, a2, a3, a4, a5].Nodup) (x : Fin 6) :
    x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5 := by
  have hcard : ([a0, a1, a2, a3, a4, a5] : List (Fin 6)).toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  have huniv : ([a0, a1, a2, a3, a4, a5] : List (Fin 6)).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hx : x ∈ ([a0, a1, a2, a3, a4, a5] : List (Fin 6)).toFinset := by
    rw [huniv]; exact Finset.mem_univ x
  simpa using hx

private lemma exists_fixed_of_five_invariant (d : Equiv.Perm (Fin 6))
    {s : Finset (Fin 6)} (hcard : s.card = 5) (hinv : ∀ x ∈ s, d x ∈ s) :
    ∃ y : Fin 6, d y = y := by
  obtain ⟨y, hy⟩ := exists_fin6_of_card_lt (by omega : s.card < 6)
  refine ⟨y, ?_⟩
  have hdy : d y ∉ s := fun h ↦ by
    have hsurj : Finset.image d s = s :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hinv)
        (by rw [Finset.card_image_of_injective _ d.injective])
    rw [← hsurj, Finset.mem_image] at h
    rcases h with ⟨x, hxs, hxd⟩
    exact hy (d.injective hxd ▸ hxs)
  by_contra hne
  have hle := Finset.card_le_card (Finset.subset_univ (insert y (insert (d y) s)))
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne, hy]),
    Finset.card_insert_of_notMem hdy, hcard, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma sign_eq_of_conj {d p σ : Equiv.Perm (Fin 6)} (h : ∀ x, σ (d x) = p (σ x)) :
    Equiv.Perm.sign d = Equiv.Perm.sign p := by
  have hconj : σ * d * σ⁻¹ = p := by
    ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact congrArg Fin.val (h x)
  have := congrArg Equiv.Perm.sign hconj
  rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign σ), mul_assoc,
    mul_inv_cancel, mul_one] at this
  exact this

private lemma card_four_lt_six (a b c d : Fin 6) : ({a, b, c, d} : Finset (Fin 6)).card < 6 := by
  have := Finset.card_insert_le a {b, c, d}; have := Finset.card_insert_le b {c, d}
  have := Finset.card_insert_le c {d}; simp only [Finset.card_singleton] at *; omega

private lemma not_five_invariant_of_derang {d : Equiv.Perm (Fin 6)} (hder : ∀ x, d x ≠ x)
    {x0 x1 x2 x3 x4 : Fin 6} (hnd : [x0, x1, x2, x3, x4].Nodup)
    (hinv : ∀ x ∈ ({x0, x1, x2, x3, x4} : Finset (Fin 6)),
      d x ∈ ({x0, x1, x2, x3, x4} : Finset (Fin 6))) : False := by
  have hcard : ({x0, x1, x2, x3, x4} : Finset (Fin 6)).card = 5 := by
    have h := List.toFinset_card_of_nodup hnd
    have heq : [x0, x1, x2, x3, x4].toFinset = {x0, x1, x2, x3, x4} := by ext x; simp
    rw [heq] at h; exact h
  obtain ⟨y, hy⟩ := exists_fixed_of_five_invariant d hcard hinv
  exact hder y hy

private lemma even_derang_of_two_cycle {d : Equiv.Perm (Fin 6)} (hder : ∀ x, d x ≠ x)
    (hsign : Equiv.Perm.sign d = 1) {a0 a1 : Fin 6} (ha1 : d a0 = a1) (ha0 : d a1 = a0) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ x, σ (d x) = row6Get prof24 (σ x) := by
  have h01 : a1 ≠ a0 := ha1 ▸ hder a0
  obtain ⟨b0, hb0⟩ := exists_fin6_of_card_lt (lt_of_le_of_lt Finset.card_le_two (by decide) :
    ({a0, a1} : Finset (Fin 6)).card < 6)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0
  set b1 := d b0; set b2 := d b1
  have hb10 : b1 ≠ b0 := hder b0
  have hb1a0 : b1 ≠ a0 := fun h ↦ hb0.2 (d.injective (h.trans ha0.symm))
  have hb1a1 : b1 ≠ a1 := fun h ↦ hb0.1 (d.injective (h.trans ha1.symm))
  have hb2a0 : b2 ≠ a0 := fun h ↦ hb1a1 (d.injective (h.trans ha0.symm))
  have hb2a1 : b2 ≠ a1 := fun h ↦ hb1a0 (d.injective (h.trans ha1.symm))
  by_cases hb20 : b2 = b0
  · have hdb1 : d b1 = b0 := hb20
    obtain ⟨c0, hc0⟩ := exists_fin6_of_card_lt (card_four_lt_six a0 a1 b0 b1)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc0
    set c1 := d c0
    have hc10 : c1 ≠ c0 := hder c0
    have hc1a0 : c1 ≠ a0 := fun h ↦ hc0.2.1 (d.injective (h.trans ha0.symm))
    have hc1a1 : c1 ≠ a1 := fun h ↦ hc0.1 (d.injective (h.trans ha1.symm))
    have hc1b0 : c1 ≠ b0 := fun h ↦ hc0.2.2.2 (d.injective (h.trans hdb1.symm))
    have hc1b1 : c1 ≠ b1 := fun h ↦ hc0.2.2.1 (d.injective h)
    have hnd : [a0, a1, b0, b1, c0, c1].Nodup := by
      simp [Ne.symm h01, Ne.symm hb0.1, Ne.symm hb0.2, Ne.symm hb1a0, Ne.symm hb1a1,
        Ne.symm hb10, Ne.symm hc0.1, Ne.symm hc0.2.1, Ne.symm hc0.2.2.1, Ne.symm hc0.2.2.2,
        Ne.symm hc1a0, Ne.symm hc1a1, Ne.symm hc1b0, Ne.symm hc1b1, Ne.symm hc10]
    have hdc1 : d c1 = c0 := by
      rcases nodup_six_mem_univ hnd (d c1) with h | h | h | h | h | h
      · exact absurd (d.injective (h.trans ha0.symm)) hc1a1
      · exact absurd (d.injective (h.trans ha1.symm)) hc1a0
      · exact absurd (d.injective (h.trans hdb1.symm)) hc1b1
      · exact absurd (d.injective h) hc1b0
      · exact h
      · exact absurd h (hder c1)
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := perm_from_six_distinct a0 a1 b0 b1 c0 c1 hnd
    have hdb0 : d b0 = b1 := rfl; have hdc0 : d c0 = c1 := rfl
    have hs : Equiv.Perm.sign d = -1 := (sign_eq_of_conj (p := perm222) (σ := σ) fun x ↦ by
      rcases nodup_six_mem_univ hnd x with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hσ0, ha1, hσ1]; decide
      · rw [ha0, hσ0, hσ1]; decide
      · rw [hσ2, hdb0, hσ3]; decide
      · rw [hdb1, hσ2, hσ3]; decide
      · rw [hσ4, hdc0, hσ5]; decide
      · rw [hdc1, hσ4, hσ5]; decide).trans sign_perm222
    rw [hsign] at hs; exact absurd hs (by decide)
  · have hb21 : b2 ≠ b1 := hder b1
    set b3 := d b2
    have hb3a0 : b3 ≠ a0 := fun h ↦ hb2a1 (d.injective (h.trans ha0.symm))
    have hb3a1 : b3 ≠ a1 := fun h ↦ hb2a0 (d.injective (h.trans ha1.symm))
    have hb3b1 : b3 ≠ b1 := fun h ↦ hb20 (d.injective h)
    have hb3b2 : b3 ≠ b2 := hder b2
    have hb3b0 : b3 ≠ b0 := fun h ↦ not_five_invariant_of_derang hder (x0 := a0) (x1 := a1)
      (x2 := b0) (x3 := b1) (x4 := b2)
      (by simp [Ne.symm h01, Ne.symm hb0.1, Ne.symm hb0.2, Ne.symm hb1a0, Ne.symm hb1a1,
        Ne.symm hb10, Ne.symm hb2a0, Ne.symm hb2a1, Ne.symm hb20, Ne.symm hb21])
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ha1)
        · exact Or.inl ha0
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr (Or.inr (Or.inl h)))
    have hnd : [a0, a1, b0, b1, b2, b3].Nodup := by
      simp [Ne.symm h01, Ne.symm hb0.1, Ne.symm hb0.2, Ne.symm hb1a0, Ne.symm hb1a1,
        Ne.symm hb10, Ne.symm hb2a0, Ne.symm hb2a1, Ne.symm hb20, Ne.symm hb21,
        Ne.symm hb3a0, Ne.symm hb3a1, Ne.symm hb3b0, Ne.symm hb3b1, Ne.symm hb3b2]
    have hdb3 : d b3 = b0 := by
      rcases nodup_six_mem_univ hnd (d b3) with h | h | h | h | h | h
      · exact absurd (d.injective (h.trans ha0.symm)) hb3a1
      · exact absurd (d.injective (h.trans ha1.symm)) hb3a0
      · exact h
      · exact absurd (d.injective h) hb3b0
      · exact absurd (d.injective h) hb3b1
      · exact absurd h (hder b3)
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := perm_from_six_distinct a0 a1 b0 b1 b2 b3 hnd
    have hdb0 : d b0 = b1 := rfl
    refine ⟨σ, fun x ↦ ?_⟩
    rcases nodup_six_mem_univ hnd x with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hσ0, ha1, hσ1]; rfl
    · rw [ha0, hσ0, hσ1]; rfl
    · rw [hσ2, hdb0, hσ3]; rfl
    · rw [hσ3, show d b1 = b2 from rfl, hσ4]; rfl
    · rw [hσ4, show d b2 = b3 from rfl, hσ5]; rfl
    · rw [hdb3, hσ5, hσ2]; rfl

private lemma even_derang_of_three_cycle {d : Equiv.Perm (Fin 6)} (hder : ∀ x, d x ≠ x)
    {a0 a1 a2 : Fin 6} (ha1 : d a0 = a1) (ha2 : d a1 = a2) (ha0 : d a2 = a0) (h20 : a2 ≠ a0) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ x, σ (d x) = row6Get prof33 (σ x) := by
  have h01 : a1 ≠ a0 := ha1 ▸ hder a0
  have h12 : a2 ≠ a1 := ha2 ▸ hder a1
  obtain ⟨b0, hb0⟩ := exists_fin6_of_card_lt (by
    have := card_four_lt_six a0 a0 a1 a2
    simpa using this : ({a0, a1, a2} : Finset (Fin 6)).card < 6)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0
  set b1 := d b0; set b2 := d b1
  have hb10 : b1 ≠ b0 := hder b0
  have hb1a0 : b1 ≠ a0 := fun h ↦ hb0.2.2 (d.injective (h.trans ha0.symm))
  have hb1a1 : b1 ≠ a1 := fun h ↦ hb0.1 (d.injective (h.trans ha1.symm))
  have hb1a2 : b1 ≠ a2 := fun h ↦ hb0.2.1 (d.injective (h.trans ha2.symm))
  have hb2a0 : b2 ≠ a0 := fun h ↦ hb1a2 (d.injective (h.trans ha0.symm))
  have hb2a1 : b2 ≠ a1 := fun h ↦ hb1a0 (d.injective (h.trans ha1.symm))
  have hb2a2 : b2 ≠ a2 := fun h ↦ hb1a1 (d.injective (h.trans ha2.symm))
  have hb21 : b2 ≠ b1 := hder b1
  have hb20 : b2 ≠ b0 := fun h ↦ not_five_invariant_of_derang hder (x0 := a0) (x1 := a1)
    (x2 := a2) (x3 := b0) (x4 := b1)
    (by simp [Ne.symm h01, Ne.symm h20, Ne.symm h12, Ne.symm hb0.1, Ne.symm hb0.2.1,
      Ne.symm hb0.2.2, Ne.symm hb1a0, Ne.symm hb1a1, Ne.symm hb1a2, Ne.symm hb10])
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl ha1)
      · exact Or.inr (Or.inr (Or.inl ha2))
      · exact Or.inl ha0
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hnd : [a0, a1, a2, b0, b1, b2].Nodup := by
    simp [Ne.symm h01, Ne.symm h20, Ne.symm h12, Ne.symm hb0.1, Ne.symm hb0.2.1,
      Ne.symm hb0.2.2, Ne.symm hb1a0, Ne.symm hb1a1, Ne.symm hb1a2, Ne.symm hb10,
      Ne.symm hb2a0, Ne.symm hb2a1, Ne.symm hb2a2, Ne.symm hb20, Ne.symm hb21]
  have hdb2 : d b2 = b0 := by
    rcases nodup_six_mem_univ hnd (d b2) with h | h | h | h | h | h
    · exact absurd (d.injective (h.trans ha0.symm)) hb2a2
    · exact absurd (d.injective (h.trans ha1.symm)) hb2a0
    · exact absurd (d.injective (h.trans ha2.symm)) hb2a1
    · exact h
    · exact absurd (d.injective h) hb20
    · exact absurd h (hder b2)
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := perm_from_six_distinct a0 a1 a2 b0 b1 b2 hnd
  have hdb0 : d b0 = b1 := rfl
  refine ⟨σ, fun x ↦ ?_⟩
  rcases nodup_six_mem_univ hnd x with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hσ0, ha1, hσ1]; rfl
  · rw [hσ1, ha2, hσ2]; rfl
  · rw [ha0, hσ2, hσ0]; rfl
  · rw [hσ3, hdb0, hσ4]; rfl
  · rw [hσ4, show d b1 = b2 from rfl, hσ5]; rfl
  · rw [hdb2, hσ5, hσ3]; rfl

private lemma even_derang_of_four_cycle {d : Equiv.Perm (Fin 6)} (hder : ∀ x, d x ≠ x)
    {a0 a1 a2 a3 : Fin 6} (ha1 : d a0 = a1) (ha2 : d a1 = a2) (ha3 : d a2 = a3)
    (ha0 : d a3 = a0) (h20 : a2 ≠ a0) (h30 : a3 ≠ a0) (h31 : a3 ≠ a1) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ x, σ (d x) = row6Get prof24 (σ x) := by
  have h01 : a1 ≠ a0 := ha1 ▸ hder a0
  have h12 : a2 ≠ a1 := ha2 ▸ hder a1
  have h32 : a3 ≠ a2 := ha3 ▸ hder a2
  obtain ⟨b0, hb0⟩ := exists_fin6_of_card_lt (card_four_lt_six a0 a1 a2 a3)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0
  set b1 := d b0
  have hb10 : b1 ≠ b0 := hder b0
  have hb1a0 : b1 ≠ a0 := fun h ↦ hb0.2.2.2 (d.injective (h.trans ha0.symm))
  have hb1a1 : b1 ≠ a1 := fun h ↦ hb0.1 (d.injective (h.trans ha1.symm))
  have hb1a2 : b1 ≠ a2 := fun h ↦ hb0.2.1 (d.injective (h.trans ha2.symm))
  have hb1a3 : b1 ≠ a3 := fun h ↦ hb0.2.2.1 (d.injective (h.trans ha3.symm))
  have hnd : [b0, b1, a0, a1, a2, a3].Nodup := by
    simp [Ne.symm hb10, hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2, hb1a0, hb1a1, hb1a2, hb1a3,
      Ne.symm h01, Ne.symm h20, Ne.symm h30, Ne.symm h12, Ne.symm h31, Ne.symm h32]
  have hdb1 : d b1 = b0 := by
    rcases nodup_six_mem_univ hnd (d b1) with h | h | h | h | h | h
    · exact h
    · exact absurd h (hder b1)
    · exact absurd (d.injective (h.trans ha0.symm)) hb1a3
    · exact absurd (d.injective (h.trans ha1.symm)) hb1a0
    · exact absurd (d.injective (h.trans ha2.symm)) hb1a1
    · exact absurd (d.injective (h.trans ha3.symm)) hb1a2
  obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := perm_from_six_distinct b0 b1 a0 a1 a2 a3 hnd
  have hdb0 : d b0 = b1 := rfl
  refine ⟨σ, fun x ↦ ?_⟩
  rcases nodup_six_mem_univ hnd x with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hσ0, hdb0, hσ1]; rfl
  · rw [hdb1, hσ1, hσ0]; rfl
  · rw [hσ2, ha1, hσ3]; rfl
  · rw [hσ3, ha2, hσ4]; rfl
  · rw [hσ4, ha3, hσ5]; rfl
  · rw [ha0, hσ5, hσ2]; rfl

private lemma even_derangement_fin6_normal_form (d : Equiv.Perm (Fin 6))
    (hder : ∀ x, d x ≠ x) (hsign : Equiv.Perm.sign d = 1) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ x, σ (d x) = row6Get prof24 (σ x)) ∨ (∀ x, σ (d x) = row6Get prof33 (σ x)) := by
  set a0 : Fin 6 := 0
  set a1 := d a0; set a2 := d a1; set a3 := d a2; set a4 := d a3; set a5 := d a4
  have h01 : a1 ≠ a0 := hder a0
  have h12 : a2 ≠ a1 := hder a1
  by_cases h20 : a2 = a0
  · obtain ⟨σ, hσ⟩ := even_derang_of_two_cycle hder hsign rfl h20
    exact ⟨σ, Or.inl hσ⟩
  · have h31 : a3 ≠ a1 := fun h ↦ h20 (d.injective h)
    have h32 : a3 ≠ a2 := hder a2
    by_cases h30 : a3 = a0
    · obtain ⟨σ, hσ⟩ := even_derang_of_three_cycle hder rfl rfl h30 h20
      exact ⟨σ, Or.inr hσ⟩
    · have h41 : a4 ≠ a1 := fun h ↦ h30 (d.injective h)
      have h42 : a4 ≠ a2 := fun h ↦ h31 (d.injective h)
      have h43 : a4 ≠ a3 := hder a3
      by_cases h40 : a4 = a0
      · obtain ⟨σ, hσ⟩ := even_derang_of_four_cycle hder rfl rfl rfl h40 h20 h30 h31
        exact ⟨σ, Or.inl hσ⟩
      · have h51 : a5 ≠ a1 := fun h ↦ h40 (d.injective h)
        have h52 : a5 ≠ a2 := fun h ↦ h41 (d.injective h)
        have h53 : a5 ≠ a3 := fun h ↦ h42 (d.injective h)
        have h54 : a5 ≠ a4 := hder a4
        have h50 : a5 ≠ a0 := fun h ↦ not_five_invariant_of_derang hder (x0 := a0) (x1 := a1)
          (x2 := a2) (x3 := a3) (x4 := a4)
          (by simp [Ne.symm h01, Ne.symm h20, Ne.symm h30, Ne.symm h40, Ne.symm h12,
            Ne.symm h31, Ne.symm h41, Ne.symm h32, Ne.symm h42, Ne.symm h43])
          (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inl h)
        have hnd : [a0, a1, a2, a3, a4, a5].Nodup := by
          simp [Ne.symm h01, Ne.symm h20, Ne.symm h30, Ne.symm h40, Ne.symm h50,
            Ne.symm h12, Ne.symm h31, Ne.symm h41, Ne.symm h51, Ne.symm h32,
            Ne.symm h42, Ne.symm h52, Ne.symm h43, Ne.symm h53, Ne.symm h54]
        have hda5 : d a5 = a0 := by
          rcases nodup_six_mem_univ hnd (d a5) with h | h | h | h | h | h
          · exact h
          · exact absurd (d.injective h) h50
          · exact absurd (d.injective h) h51
          · exact absurd (d.injective h) h52
          · exact absurd (d.injective h) h53
          · exact absurd h (hder a5)
        obtain ⟨σ, hσ0, hσ1, hσ2, hσ3, hσ4, hσ5⟩ := perm_from_six_distinct a0 a1 a2 a3 a4 a5 hnd
        have hs : Equiv.Perm.sign d = -1 := (sign_eq_of_conj (p := perm6Cycle) (σ := σ) fun x ↦ by
          rcases nodup_six_mem_univ hnd x with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hσ0, show d a0 = a1 from rfl, hσ1]; decide
          · rw [hσ1, show d a1 = a2 from rfl, hσ2]; decide
          · rw [hσ2, show d a2 = a3 from rfl, hσ3]; decide
          · rw [hσ3, show d a3 = a4 from rfl, hσ4]; decide
          · rw [hσ4, show d a4 = a5 from rfl, hσ5]; decide
          · rw [hda5, hσ5, hσ0]; decide).trans sign_perm6Cycle
        rw [hsign] at hs; exact absurd hs (by decide)

private lemma exists_same_sign_rows (L : LatinSquare (Fin 6)) :
    ∃ r0 r1 : Fin 6, r0 ≠ r1 ∧
      Equiv.Perm.sign (L.rowEquiv r0) = Equiv.Perm.sign (L.rowEquiv r1) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (L.rowEquiv 0)) with h0 | h0 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign (L.rowEquiv 1)) with h1 | h1 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign (L.rowEquiv 2)) with h2 | h2
  · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
  · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
  · exact ⟨1, 2, by decide, h1.trans h2.symm⟩
  · exact ⟨0, 2, by decide, h0.trans h2.symm⟩
  · exact ⟨0, 1, by decide, h0.trans h1.symm⟩
  · exact ⟨0, 1, by decide, h0.trans h1.symm⟩

private lemma exists_isotopic_reduced_prof24_or_prof33 (L : LatinSquare (Fin 6)) :
    ∃ M : LatinSquare (Fin 6), L.Isotopic M ∧ M.IsReducedAt 0 ∧
      ((∀ j, M 1 j = row6Get prof24 j) ∨ (∀ j, M 1 j = row6Get prof33 j)) := by
  obtain ⟨r0, r1, hne, hsign⟩ := exists_same_sign_rows L
  let d : Equiv.Perm (Fin 6) := (L.rowEquiv r1).trans (L.rowEquiv r0).symm
  have hd_der : ∀ j, d j ≠ j := fun j h ↦ by
    have heq : L r1 j = L r0 j := (L.rowEquiv r0).symm_apply_eq.mp h
    exact hne (L.col_injective j heq).symm
  have hd_sign : Equiv.Perm.sign d = 1 := by
    change Equiv.Perm.sign ((L.rowEquiv r0)⁻¹ * L.rowEquiv r1) = 1
    rw [map_mul, map_inv, hsign, inv_mul_cancel]
  obtain ⟨σ, hσ⟩ := even_derangement_fin6_normal_form d hd_der hd_sign
  let σS : Equiv.Perm (Fin 6) := (L.rowEquiv r0).symm.trans σ
  let σC : Equiv.Perm (Fin 6) := σ
  let σR : Equiv.Perm (Fin 6) := (L.colEquiv (σ.symm 0)).trans σS
  let M : LatinSquare (Fin 6) := L.isotopicMap σR σC σS
  have hσR0 : σR r0 = 0 := by
    change σ ((L.rowEquiv r0).symm (L r0 (σ.symm 0))) = 0
    rw [← L.rowEquiv_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hM0 : ∀ j, M 0 j = j := fun j ↦ by
    have h0 : σR.symm 0 = r0 := σR.symm_apply_eq.mpr hσR0.symm
    change σ ((L.rowEquiv r0).symm (L (σR.symm 0) (σ.symm j))) = j
    rw [h0, ← L.rowEquiv_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hMc0 : ∀ i, M i 0 = i := fun i ↦ by
    change σS (L (σR.symm i) (σ.symm 0)) = i
    change σR (σR.symm i) = i
    exact σR.apply_symm_apply i
  refine ⟨M, L.isotopic_isotopicMap σR σC σS, ⟨hM0, hMc0⟩, ?_⟩
  rcases hσ with h24 | h33
  · left
    have hσR1 : σR r1 = 1 := by
      change σ (d (σ.symm 0)) = 1
      rw [h24, Equiv.apply_symm_apply]; rfl
    have h1 : σR.symm 1 = r1 := σR.symm_apply_eq.mpr hσR1.symm
    intro j
    rw [show M 1 j = σS (L (σR.symm 1) (σ.symm j)) from rfl, h1]
    change σ (d (σ.symm j)) = row6Get prof24 j
    rw [h24, Equiv.apply_symm_apply]
  · right
    have hσR1 : σR r1 = 1 := by
      change σ (d (σ.symm 0)) = 1
      rw [h33, Equiv.apply_symm_apply]; rfl
    have h1 : σR.symm 1 = r1 := σR.symm_apply_eq.mpr hσR1.symm
    intro j
    rw [show M 1 j = σS (L (σR.symm 1) (σ.symm j)) from rfl, h1]
    change σ (d (σ.symm j)) = row6Get prof33 j
    rw [h33, Equiv.apply_symm_apply]

/-! ### Centralizer orbit minimization and verified isotopy witnesses -/

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_fin6List (x : Fin 6) : x ∈ fin6List := by
  fin_cases x <;> decide

private def row6OfFn (f : Fin 6 → Fin 6) : Row6 := (f 0, f 1, f 2, f 3, f 4, f 5)

private lemma row6Get_row6OfFn (f : Fin 6 → Fin 6) (j : Fin 6) :
    row6Get (row6OfFn f) j = f j := by
  fin_cases j <;> rfl

private lemma row6OfFn_row6Get (r : Row6) : row6OfFn (row6Get r) = r := by
  rcases r with ⟨a0, a1, a2, a3, a4, a5⟩; rfl

private def genRows6 (r : Fin 6) (p : Row6) : List Row6 :=
  let ok (j v : Fin 6) : Bool := v != j && v != row6Get p j
  (fin6List.filter fun v1 ↦ v1 != r && ok 1 v1).flatMap fun v1 ↦
  (fin6List.filter fun v2 ↦ v2 != r && v2 != v1 && ok 2 v2).flatMap fun v2 ↦
  (fin6List.filter fun v3 ↦ v3 != r && v3 != v1 && v3 != v2 && ok 3 v3).flatMap fun v3 ↦
  (fin6List.filter fun v4 ↦ v4 != r && v4 != v1 && v4 != v2 && v4 != v3 && ok 4 v4).flatMap fun v4 ↦
  (fin6List.filter fun v5 ↦
    v5 != r && v5 != v1 && v5 != v2 && v5 != v3 && v5 != v4 && ok 5 v5).map fun v5 ↦
    (r, v1, v2, v3, v4, v5)

private lemma mem_genRows6_of_latin {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    {p : Row6} (h1 : ∀ j, L 1 j = row6Get p j) {r : Fin 6} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    row6OfFn (L r) ∈ genRows6 r p := by
  have hne : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → L r j₁ ≠ L r j₂ :=
    fun j₁ j₂ h heq ↦ h (L.row_injective r heq)
  have hne0 : ∀ j : Fin 6, L r j ≠ j := fun j heq ↦
    hr0 (L.col_injective j (heq.trans (hred.1 j).symm))
  have hne1 : ∀ j : Fin 6, L r j ≠ row6Get p j := fun j heq ↦
    hr1 (L.col_injective j (heq.trans (h1 j).symm))
  have hr_eq : L r 0 = r := hred.2 r
  have hner : ∀ j : Fin 6, j ≠ 0 → L r j ≠ r := fun j hj heq ↦
    hne j 0 hj (heq.trans hr_eq.symm)
  simp only [genRows6, List.mem_flatMap, List.mem_filter, List.mem_map, mem_fin6List, true_and,
    Bool.and_eq_true, bne_iff_ne, ne_eq, Prod.mk.injEq, row6OfFn]
  refine ⟨L r 1, ⟨hner 1 (by decide), hne0 1, hne1 1⟩,
    L r 2, ⟨⟨hner 2 (by decide), hne 2 1 (by decide)⟩, hne0 2, hne1 2⟩,
    L r 3, ⟨⟨⟨hner 3 (by decide), hne 3 1 (by decide)⟩, hne 3 2 (by decide)⟩, hne0 3, hne1 3⟩,
    L r 4, ⟨⟨⟨⟨hner 4 (by decide), hne 4 1 (by decide)⟩, hne 4 2 (by decide)⟩,
      hne 4 3 (by decide)⟩, hne0 4, hne1 4⟩,
    L r 5, ⟨⟨⟨⟨⟨hner 5 (by decide), hne 5 1 (by decide)⟩, hne 5 2 (by decide)⟩,
      hne 5 3 (by decide)⟩, hne 5 4 (by decide)⟩, hne0 5, hne1 5⟩,
    hr_eq.symm, rfl, rfl, rfl, rfl, rfl⟩

private def rowsDisjoint (a b : Row6) : Bool :=
  a.2.1 != b.2.1 && a.2.2.1 != b.2.2.1 && a.2.2.2.1 != b.2.2.2.1 &&
  a.2.2.2.2.1 != b.2.2.2.2.1 && a.2.2.2.2.2 != b.2.2.2.2.2

private def compRow5 (p r2 r3 r4 : Row6) : Row6 :=
  (5,
   3 - 1 - p.2.1 - r2.2.1 - r3.2.1 - r4.2.1,
   3 - 2 - p.2.2.1 - r2.2.2.1 - r3.2.2.1 - r4.2.2.1,
   3 - 3 - p.2.2.2.1 - r2.2.2.2.1 - r3.2.2.2.1 - r4.2.2.2.1,
   3 - 4 - p.2.2.2.2.1 - r2.2.2.2.2.1 - r3.2.2.2.2.1 - r4.2.2.2.2.1,
   3 - 5 - p.2.2.2.2.2 - r2.2.2.2.2.2 - r3.2.2.2.2.2 - r4.2.2.2.2.2)

private def isPermRow6 (r : Row6) : Bool :=
  let (a0, a1, a2, a3, a4, a5) := r
  a0 != a1 && a0 != a2 && a0 != a3 && a0 != a4 && a0 != a5 &&
  a1 != a2 && a1 != a3 && a1 != a4 && a1 != a5 &&
  a2 != a3 && a2 != a4 && a2 != a5 &&
  a3 != a4 && a3 != a5 && a4 != a5

private lemma row6Get_injective_of_isPermRow6 {r : Row6} (h : isPermRow6 r = true) :
    Function.Injective (row6Get r) := by
  rcases r with ⟨a0, a1, a2, a3, a4, a5⟩
  simp only [isPermRow6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [row6Get]

private lemma sum_fin6_bijective {f : Fin 6 → Fin 6} (hf : Function.Bijective f) :
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = 3 := by
  have hsum : ∑ i : Fin 6, f i = ∑ i : Fin 6, i :=
    Fintype.sum_bijective f hf _ _ fun _ ↦ rfl
  have h6 : (∑ i : Fin 6, i) = 3 := by decide
  rw [h6] at hsum
  have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv] at hsum
  simp only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6) ∉ ({4, 5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6) ∉ ({5} : Finset (Fin 6))),
    Finset.sum_singleton] at hsum
  exact (by abel : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))).trans hsum

private lemma compRow5_eq_row5 {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    {p : Row6} (h1 : ∀ j, L 1 j = row6Get p j) :
    compRow5 p (row6OfFn (L 2)) (row6OfFn (L 3)) (row6OfFn (L 4)) = row6OfFn (L 5) := by
  have hcol : ∀ j : Fin 6,
      3 - j - row6Get p j - L 2 j - L 3 j - L 4 j = L 5 j := fun j ↦ by
    have hsum := sum_fin6_bijective (L.col_bijective j)
    rw [hred.1 j, h1 j] at hsum
    have : 3 - j - row6Get p j - L 2 j - L 3 j - L 4 j =
        (j + row6Get p j + L 2 j + L 3 j + L 4 j + L 5 j) - j - row6Get p j -
          L 2 j - L 3 j - L 4 j := by
      rw [hsum]
    rw [this]; abel
  rcases p with ⟨p0, p1, p2, p3, p4, p5⟩
  simp only [compRow5, row6OfFn, Prod.mk.injEq]
  exact ⟨(hred.2 5).symm, hcol 1, hcol 2, hcol 3, hcol 4, hcol 5⟩

private def enumSquaresSlice (p : Row6) (d2 : List Row6) : List Sq6Tail :=
  let d3 := genRows6 3 p
  let d4 := genRows6 4 p
  d2.flatMap fun r2 ↦
    (d3.filter (rowsDisjoint r2)).flatMap fun r3 ↦
      (d4.filter fun r4 ↦ rowsDisjoint r2 r4 && rowsDisjoint r3 r4).filterMap fun r4 ↦
        let r5 := compRow5 p r2 r3 r4
        if isPermRow6 r5 then some (p, r2, r3, r4, r5) else none

private def sq6TailOfLatin (L : LatinSquare (Fin 6)) : Sq6Tail :=
  (row6OfFn (L 1), row6OfFn (L 2), row6OfFn (L 3), row6OfFn (L 4), row6OfFn (L 5))

private lemma sq6TailGet_sq6TailOfLatin {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    (i j : Fin 6) : sq6TailGet (sq6TailOfLatin L) i j = L i j := by
  fin_cases i
  · exact (by fin_cases j <;> rfl : row6Get idRow6 j = j).trans (hred.1 j).symm
  · exact row6Get_row6OfFn (L 1) j
  · exact row6Get_row6OfFn (L 2) j
  · exact row6Get_row6OfFn (L 3) j
  · exact row6Get_row6OfFn (L 4) j
  · exact row6Get_row6OfFn (L 5) j

private lemma mem_enumSquaresSlice_of_latin {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    {p : Row6} (h1 : ∀ j, L 1 j = row6Get p j) {d2 : List Row6} (hr2 : row6OfFn (L 2) ∈ d2) :
    sq6TailOfLatin L ∈ enumSquaresSlice p d2 := by
  have hp_eq : row6OfFn (L 1) = p := by
    rw [← row6OfFn_row6Get p]; simp only [row6OfFn, h1]
  have hr3 : row6OfFn (L 3) ∈ genRows6 3 p :=
    mem_genRows6_of_latin hred h1 (by decide) (by decide)
  have hr4 : row6OfFn (L 4) ∈ genRows6 4 p :=
    mem_genRows6_of_latin hred h1 (by decide) (by decide)
  have hdisj : ∀ a b : Fin 6, a ≠ b → rowsDisjoint (row6OfFn (L a)) (row6OfFn (L b)) = true :=
    fun a b hab ↦ by
      simp only [rowsDisjoint, row6OfFn, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨⟨⟨fun h ↦ hab (L.col_injective 1 h), fun h ↦ hab (L.col_injective 2 h)⟩,
        fun h ↦ hab (L.col_injective 3 h)⟩, fun h ↦ hab (L.col_injective 4 h)⟩,
        fun h ↦ hab (L.col_injective 5 h)⟩
  have hperm5 : isPermRow6 (row6OfFn (L 5)) = true := by
    have hne : ∀ j₁ j₂ : Fin 6, j₁ ≠ j₂ → L 5 j₁ ≠ L 5 j₂ :=
      fun j₁ j₂ h heq ↦ h (L.row_injective 5 heq)
    simp only [isPermRow6, row6OfFn, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
      hne 0 4 (by decide)⟩, hne 0 5 (by decide)⟩, hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩,
      hne 1 4 (by decide)⟩, hne 1 5 (by decide)⟩, hne 2 3 (by decide)⟩, hne 2 4 (by decide)⟩,
      hne 2 5 (by decide)⟩, hne 3 4 (by decide)⟩, hne 3 5 (by decide)⟩, hne 4 5 (by decide)⟩
  have hr5_eq := compRow5_eq_row5 hred h1
  simp only [enumSquaresSlice, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
    Bool.and_eq_true]
  refine ⟨row6OfFn (L 2), hr2, row6OfFn (L 3), ⟨hr3, hdisj 2 3 (by decide)⟩,
    row6OfFn (L 4), ⟨hr4, hdisj 2 4 (by decide), hdisj 3 4 (by decide)⟩, ?_⟩
  rw [hr5_eq, hperm5]
  simp [sq6TailOfLatin, hp_eq]

private def row6Key (r : Row6) : ℕ :=
  ((((r.1.val * 6 + r.2.1.val) * 6 + r.2.2.1.val) * 6 + r.2.2.2.1.val) * 6 +
    r.2.2.2.2.1.val) * 6 + r.2.2.2.2.2.val

private lemma row6Key_lt (r : Row6) : row6Key r < 46656 := by
  rcases r with ⟨a0, a1, a2, a3, a4, a5⟩
  simp only [row6Key]
  have := a0.isLt; have := a1.isLt; have := a2.isLt
  have := a3.isLt; have := a4.isLt; have := a5.isLt
  omega

private def sq6Key (t : Sq6Tail) : ℕ :=
  (row6Key t.2.1 * 46656 + row6Key t.2.2.1) * 46656 + row6Key t.2.2.2.1

private def sq6Conj (t : Sq6Tail) (g gInv : Row6) : Sq6Tail :=
  let get (i j : Fin 6) : Fin 6 := row6Get g (sq6TailGet t (row6Get gInv i) (row6Get gInv j))
  (row6OfFn (get 1), row6OfFn (get 2), row6OfFn (get 3), row6OfFn (get 4), row6OfFn (get 5))

private def cent24Pairs : List (Row6 × Row6) :=
  [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 4, 5)),
   ((0, 1, 3, 4, 5, 2), (0, 1, 5, 2, 3, 4)),
   ((0, 1, 4, 5, 2, 3), (0, 1, 4, 5, 2, 3)),
   ((0, 1, 5, 2, 3, 4), (0, 1, 3, 4, 5, 2))]

private def cent33Pairs : List (Row6 × Row6) :=
  [((0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 4, 5)),
   ((0, 1, 2, 4, 5, 3), (0, 1, 2, 5, 3, 4)),
   ((0, 1, 2, 5, 3, 4), (0, 1, 2, 4, 5, 3))]

private def isMinUnder (pairs : List (Row6 × Row6)) (t : Sq6Tail) : Bool :=
  pairs.all fun p ↦ decide (sq6Key t ≤ sq6Key (sq6Conj t p.1 p.2))

private lemma exists_min_nat {α : Type*} (f : α → ℕ) :
    ∀ l : List α, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact le_rfl⟩
  | a :: b :: l, _ => by
      obtain ⟨m, hm, hmin⟩ := exists_min_nat f (b :: l) (List.cons_ne_nil _ _)
      rcases le_total (f a) (f m) with h | h
      · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact le_trans h (hmin x hx)
      · refine ⟨m, List.mem_cons_of_mem a hm, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hmin x hx

private lemma exists_orbit_min {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    {p : Row6} (h1 : ∀ j, L 1 j = row6Get p j) {pairs : List (Row6 × Row6)}
    (hne : pairs ≠ [])
    (hinv : ∀ g ∈ pairs, ∀ x, row6Get g.1 (row6Get g.2 x) = x ∧ row6Get g.2 (row6Get g.1 x) = x)
    (hfix : ∀ g ∈ pairs, row6Get g.1 0 = 0 ∧ row6Get g.1 1 = 1 ∧
      ∀ j, row6Get g.1 (row6Get p (row6Get g.2 j)) = row6Get p j)
    (hclosed : ∀ g ∈ pairs, ∀ h ∈ pairs, ∃ k ∈ pairs,
      ∀ x, row6Get h.1 (row6Get g.1 x) = row6Get k.1 x ∧
        row6Get g.2 (row6Get h.2 x) = row6Get k.2 x) :
    ∃ M : LatinSquare (Fin 6), L.Isotopic M ∧ M.IsReducedAt 0 ∧
      (∀ j, M 1 j = row6Get p j) ∧ isMinUnder pairs (sq6TailOfLatin M) = true := by
  let conjL (g : Row6 × Row6) (hg : g ∈ pairs) : LatinSquare (Fin 6) :=
    let σ : Equiv.Perm (Fin 6) :=
      ⟨row6Get g.1, row6Get g.2, fun x ↦ (hinv g hg x).2, fun x ↦ (hinv g hg x).1⟩
    L.isotopicMap σ σ σ
  have hconj_tail : ∀ g (hg : g ∈ pairs),
      sq6TailOfLatin (conjL g hg) = sq6Conj (sq6TailOfLatin L) g.1 g.2 := fun g hg ↦ by
    have hcell : ∀ i j, conjL g hg i j =
        row6Get g.1 (sq6TailGet (sq6TailOfLatin L) (row6Get g.2 i) (row6Get g.2 j)) := fun i j ↦ by
      rw [sq6TailGet_sq6TailOfLatin hred]; rfl
    simp only [sq6TailOfLatin, sq6Conj, row6OfFn, hcell]
  obtain ⟨g, hg, hmin⟩ :=
    exists_min_nat (fun g ↦ sq6Key (sq6Conj (sq6TailOfLatin L) g.1 g.2)) pairs hne
  let M := conjL g hg
  have hMred : M.IsReducedAt 0 := by
    have h0 : row6Get g.2 0 = 0 := by
      have := (hinv g hg 0).2; rwa [(hfix g hg).1] at this
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · change row6Get g.1 (L (row6Get g.2 0) (row6Get g.2 j)) = j
      rw [h0, hred.1, (hinv g hg j).1]
    · change row6Get g.1 (L (row6Get g.2 i) (row6Get g.2 0)) = i
      rw [h0, hred.2, (hinv g hg i).1]
  have hM1 : ∀ j, M 1 j = row6Get p j := fun j ↦ by
    have h1g : row6Get g.2 1 = 1 := by
      have := (hinv g hg 1).2; rwa [(hfix g hg).2.1] at this
    change row6Get g.1 (L (row6Get g.2 1) (row6Get g.2 j)) = row6Get p j
    rw [h1g, h1, (hfix g hg).2.2 j]
  refine ⟨M, L.isotopic_isotopicMap _ _ _, hMred, hM1, ?_⟩
  simp only [isMinUnder, List.all_eq_true, decide_eq_true_eq]
  intro h hh
  obtain ⟨k, hk, hcomp⟩ := hclosed g hg h hh
  have hstep : sq6Conj (sq6TailOfLatin M) h.1 h.2 = sq6Conj (sq6TailOfLatin L) k.1 k.2 := by
    have hcell : ∀ i j,
        row6Get h.1 (sq6TailGet (sq6TailOfLatin M) (row6Get h.2 i) (row6Get h.2 j)) =
        row6Get k.1 (sq6TailGet (sq6TailOfLatin L) (row6Get k.2 i) (row6Get k.2 j)) := fun i j ↦ by
      rw [sq6TailGet_sq6TailOfLatin hMred, sq6TailGet_sq6TailOfLatin hred]
      change row6Get h.1 (row6Get g.1 (L (row6Get g.2 (row6Get h.2 i))
        (row6Get g.2 (row6Get h.2 j)))) = _
      rw [(hcomp _).1, (hcomp _).2, (hcomp _).2]
    simp only [sq6Conj, row6OfFn, hcell]
  rw [hstep, hconj_tail g hg]
  exact hmin k hk

private def unpackRow6 (n : ℕ) : Row6 :=
  (⟨(n / 7776) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 1296) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 216) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 36) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(n / 6) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨n % 6, Nat.mod_lt _ (by decide)⟩)

private def checkWitness (t : Sq6Tail) (w : Fin 22 × ℕ × ℕ × ℕ) : Bool :=
  let (k, rN, cN, sN) := w
  let rP := unpackRow6 rN
  let cP := unpackRow6 cN
  let sP := unpackRow6 sN
  isPermRow6 rP && isPermRow6 cP && isPermRow6 sP &&
  fin6List.all fun i ↦ fin6List.all fun j ↦
    row6Get sP (sq6TailGet t i j) == order6RepTable k (row6Get rP i) (row6Get cP j)

private lemma exists_isotopic_of_checkWitness {L : LatinSquare (Fin 6)} (hred : L.IsReducedAt 0)
    {w : Fin 22 × ℕ × ℕ × ℕ} (h : checkWitness (sq6TailOfLatin L) w = true) :
    ∃ k : Fin 22, L.Isotopic (order6Rep k) := by
  rcases w with ⟨k, rN, cN, sN⟩
  simp only [checkWitness, Bool.and_eq_true, List.all_eq_true, mem_fin6List, true_implies,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨hr, hc⟩, hs⟩, hmap⟩
  let σR : Equiv.Perm (Fin 6) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (row6Get_injective_of_isPermRow6 hr))
  let σC : Equiv.Perm (Fin 6) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (row6Get_injective_of_isPermRow6 hc))
  let σS : Equiv.Perm (Fin 6) := Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (row6Get_injective_of_isPermRow6 hs))
  refine ⟨k, ⟨⟨σR, σC, σS, fun i j ↦ ?_⟩⟩⟩
  simpa [σR, σC, σS, sq6TailGet_sq6TailOfLatin hred] using hmap i j

private def checkAllWitnesses : List Sq6Tail → List (Fin 22 × ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | t :: ts, w :: ws => checkWitness t w && checkAllWitnesses ts ws
  | _, _ => false

private lemma exists_checkWitness_of_checkAllWitnesses :
    ∀ {ts : List Sq6Tail} {ws : List (Fin 22 × ℕ × ℕ × ℕ)},
      checkAllWitnesses ts ws = true → ∀ t ∈ ts, ∃ w, checkWitness t w = true
  | [], [], _, _, ht => nomatch ht
  | t :: ts, w :: ws, h, x, hx => by
      simp only [checkAllWitnesses, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w, h.1⟩
      · exact exists_checkWitness_of_checkAllWitnesses h.2 x hx
  | _ :: _, [], h, _, _ => nomatch h
  | [], _ :: _, h, _, _ => nomatch h

private def witnesses24A : List (Fin 22 × ℕ × ℕ × ℕ) := [
  (12, 1865, 1865, 1865), (13, 1865, 1865, 1865), (13, 4265, 4265, 4265),
  (9, 3735, 3735, 3735), (11, 3735, 3735, 3735), (9, 22195, 22150, 1935),
  (9, 16785, 16765, 3010), (13, 38025, 38025, 23720), (14, 1865, 1865, 1865),
  (11, 3305, 16555, 16555), (15, 1865, 1865, 1865), (9, 22410, 41835, 8765),
  (15, 8375, 8415, 2050), (16, 1865, 1865, 1865), (17, 1865, 1865, 1865),
  (18, 1865, 1865, 1865), (14, 6320, 40900, 40900), (17, 4525, 4525, 4525),
  (10, 16355, 3525, 16355), (9, 16355, 3525, 16355), (17, 2540, 8835, 8835),
  (17, 37820, 1935, 37820), (14, 20315, 20315, 14350), (15, 9020, 2285, 9020),
  (19, 1865, 1865, 1865), (4, 25090, 14390, 31805), (17, 37635, 8415, 44300),
  (15, 2510, 8835, 8835), (4, 15230, 6345, 15230), (19, 2510, 8835, 8835),
  (16, 2050, 8345, 8345), (10, 3735, 3735, 3735), (9, 3305, 16555, 16555),
  (17, 4310, 24245, 24245), (8, 2975, 2975, 2975), (5, 7075, 20925, 20925),
  (5, 34795, 1935, 34795), (6, 11860, 2975, 11860), (8, 2975, 16390, 16390),
  (20, 1865, 1865, 1865), (9, 20925, 1870, 20925), (19, 4310, 4310, 4310),
  (6, 25240, 3525, 25240), (9, 21870, 8735, 34375), (19, 22090, 5120, 22090),
  (19, 5125, 23830, 23830)
]

private def witnesses24B : List (Fin 22 × ℕ × ℕ × ℕ) := [
  (20, 2355, 8345, 8345), (19, 22825, 24560, 41530), (14, 5525, 14420, 14420),
  (14, 2355, 8950, 8950), (18, 2470, 8345, 8345), (13, 2355, 8950, 8950),
  (14, 20665, 26795, 40270), (13, 4265, 24295, 24295), (12, 2470, 8345, 8345),
  (13, 38305, 44505, 4280)
]

private def witnesses33A : List (Fin 22 × ℕ × ℕ × ℕ) := [
  (1, 3595, 3595, 3595), (2, 3515, 3515, 3515), (16, 3515, 3515, 3515),
  (18, 3515, 3515, 3515), (16, 3645, 20795, 20795), (2, 20795, 3645, 20795),
  (2, 16485, 5815, 16485), (16, 5815, 16485, 16485), (16, 3515, 12760, 12760),
  (18, 3525, 12760, 12760), (3, 4820, 4820, 4820), (2, 12770, 3525, 12770),
  (21, 1865, 1865, 1865), (18, 3655, 30040, 30040), (18, 5805, 25730, 25730),
  (21, 2950, 2950, 2950), (14, 7180, 7180, 7180), (17, 3805, 20925, 20925),
  (4, 21065, 33065, 5065), (0, 3595, 3595, 3595), (5, 4835, 17950, 17950),
  (4, 29905, 13625, 34050), (17, 3730, 30170, 30170), (14, 7190, 33030, 33030),
  (0, 3515, 20875, 20875), (14, 7280, 42820, 42820), (4, 21090, 3730, 21090),
  (17, 3730, 31725, 31725), (14, 7285, 11430, 11430), (5, 4820, 4820, 4820),
  (17, 3805, 40970, 40970), (4, 29890, 3835, 29890), (7, 11610, 4945, 11610),
  (10, 22830, 8585, 34885), (10, 21570, 2300, 21570), (10, 20485, 37665, 25085),
  (10, 22950, 4310, 22950), (4, 16535, 5685, 16535), (4, 3515, 3515, 3515),
  (0, 6975, 17825, 17825), (10, 21870, 13055, 35455), (4, 20875, 22165, 33015),
  (10, 22705, 34815, 23705), (6, 13530, 7225, 13530)
]

private def witnesses33B : List (Fin 22 × ℕ × ℕ × ℕ) := [
  (10, 19860, 12125, 37675), (4, 5915, 5915, 5915), (17, 3515, 3515, 3515),
  (14, 7065, 24505, 24505), (4, 16265, 33815, 5815), (9, 19830, 12125, 37675),
  (15, 12545, 14055, 6970), (15, 12245, 19615, 28920), (15, 12125, 37910, 41625),
  (9, 19840, 6385, 19840), (4, 16750, 16535, 33895), (10, 19840, 6385, 19840),
  (4, 5915, 18090, 18090), (15, 12720, 3415, 12720), (14, 7075, 20985, 20985),
  (17, 3595, 12840, 12840), (15, 11825, 23825, 33080), (9, 20345, 39800, 11190),
  (6, 14160, 32945, 39610), (9, 20670, 26320, 39795), (6, 30385, 2300, 30385),
  (9, 20665, 37665, 25085), (10, 20925, 31415, 26815), (9, 20315, 17525, 6355),
  (5, 5030, 28595, 28595), (6, 11475, 4820, 11475), (4, 30100, 22095, 39685),
  (15, 11870, 41055, 16690)
]

private def isMinRow2Cent33 (r2 : Row6) : Bool :=
  cent33Pairs.all fun p ↦
    decide (row6Key r2 ≤ row6Key (row6OfFn fun j ↦ row6Get p.1 (row6Get r2 (row6Get p.2 j))))

private lemma checkAll_24A :
    checkAllWitnesses
      ((enumSquaresSlice prof24 ((genRows6 2 prof24).take 10)).filter (isMinUnder cent24Pairs))
      witnesses24A = true := by
  decide

private lemma checkAll_24B :
    checkAllWitnesses
      ((enumSquaresSlice prof24 ((genRows6 2 prof24).drop 10)).filter (isMinUnder cent24Pairs))
      witnesses24B = true := by
  decide

private lemma checkAll_33A :
    checkAllWitnesses
      ((enumSquaresSlice prof33
        (((genRows6 2 prof33).filter isMinRow2Cent33).take 4)).filter (isMinUnder cent33Pairs))
      witnesses33A = true := by
  decide

private lemma checkAll_33B :
    checkAllWitnesses
      ((enumSquaresSlice prof33
        (((genRows6 2 prof33).filter isMinRow2Cent33).drop 4)).filter (isMinUnder cent33Pairs))
      witnesses33B = true := by
  decide

private lemma isMinRow2Cent33_of_isMinUnder {t : Sq6Tail} (h : isMinUnder cent33Pairs t = true) :
    isMinRow2Cent33 t.2.1 = true := by
  simp only [isMinRow2Cent33, isMinUnder, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro p hp
  have hp2 : row6Get p.2 2 = 2 := by
    simp only [cent33Pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  have hle := h p hp
  have hrow : (sq6Conj t p.1 p.2).2.1 =
      row6OfFn (fun j ↦ row6Get p.1 (row6Get t.2.1 (row6Get p.2 j))) := by
    dsimp [sq6Conj]; rw [hp2]; rfl
  simp only [sq6Key, hrow] at hle
  have hlt1 := row6Key_lt t.2.2.1
  have hlt2 := row6Key_lt t.2.2.2.1
  have hlt3 := row6Key_lt (sq6Conj t p.1 p.2).2.2.1
  have hlt4 := row6Key_lt (sq6Conj t p.1 p.2).2.2.2.1
  omega

private lemma isotopic_order6Rep_of_slice {L N : LatinSquare (Fin 6)} (hLN : L.Isotopic N)
    (hNred : N.IsReducedAt 0) {p : Row6} (hN1 : ∀ j, N 1 j = row6Get p j)
    {pairs : List (Row6 × Row6)} (hNmin : isMinUnder pairs (sq6TailOfLatin N) = true)
    {d2 : List Row6} (hr2 : row6OfFn (N 2) ∈ d2) {ws : List (Fin 22 × ℕ × ℕ × ℕ)}
    (hcheck : checkAllWitnesses ((enumSquaresSlice p d2).filter (isMinUnder pairs)) ws = true) :
    ∃ k : Fin 22, L.Isotopic (order6Rep k) := by
  have hmem : sq6TailOfLatin N ∈ (enumSquaresSlice p d2).filter (isMinUnder pairs) :=
    List.mem_filter.mpr ⟨mem_enumSquaresSlice_of_latin hNred hN1 hr2, hNmin⟩
  obtain ⟨w, hw⟩ := exists_checkWitness_of_checkAllWitnesses hcheck _ hmem
  obtain ⟨k, hNk⟩ := exists_isotopic_of_checkWitness hNred hw
  exact ⟨k, hLN.trans hNk⟩

/-- Every Latin square on `Fin 6` is isotopic to one of the `22` canonical representatives
`LatinSquare.order6Rep k`. -/
theorem exists_isotopic_order6Rep (L : LatinSquare (Fin 6)) :
    ∃ k : Fin 22, L.Isotopic (order6Rep k) := by
  obtain ⟨M, hLM, hMred, hM1⟩ := exists_isotopic_reduced_prof24_or_prof33 L
  rcases hM1 with h24 | h33
  · obtain ⟨N, hMN, hNred, hN1, hNmin⟩ := exists_orbit_min hMred h24 (pairs := cent24Pairs)
      (by decide) (by decide) (by decide) (by decide)
    have hr2 := mem_genRows6_of_latin hNred hN1 (by decide : (2 : Fin 6) ≠ 0) (by decide)
    rw [← List.take_append_drop 10 (genRows6 2 prof24), List.mem_append] at hr2
    rcases hr2 with hr2A | hr2B
    · exact isotopic_order6Rep_of_slice (hLM.trans hMN) hNred hN1 hNmin hr2A checkAll_24A
    · exact isotopic_order6Rep_of_slice (hLM.trans hMN) hNred hN1 hNmin hr2B checkAll_24B
  · obtain ⟨N, hMN, hNred, hN1, hNmin⟩ := exists_orbit_min hMred h33 (pairs := cent33Pairs)
      (by decide) (by decide) (by decide) (by decide)
    have hr2_min : isMinRow2Cent33 (row6OfFn (N 2)) = true := by
      change isMinRow2Cent33 (sq6TailOfLatin N).2.1 = true
      exact isMinRow2Cent33_of_isMinUnder hNmin
    have hr2 : row6OfFn (N 2) ∈ (genRows6 2 prof33).filter isMinRow2Cent33 :=
      List.mem_filter.mpr ⟨mem_genRows6_of_latin hNred hN1 (by decide) (by decide), hr2_min⟩
    rw [← List.take_append_drop 4 ((genRows6 2 prof33).filter isMinRow2Cent33),
      List.mem_append] at hr2
    rcases hr2 with hr2A | hr2B
    · exact isotopic_order6Rep_of_slice (hLM.trans hMN) hNred hN1 hNmin hr2A checkAll_33A
    · exact isotopic_order6Rep_of_slice (hLM.trans hMN) hNred hN1 hNmin hr2B checkAll_33B

end LatinSquare

end EulerOfficers
