/-
Copyright (c) 2026 The Artin Quintic Green 98 Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.FinCases

/-!
# The 5-Variable Mod-2 Anisotropic Quintic Form `Q`

We define the homogeneous degree-5 form `formQ : MvPolynomial (Fin 5) ℤ`:
$$Q(z_0, \dots, z_4) = \sum_{\emptyset \neq S \subseteq \operatorname{Fin} 5}
  z_{\min S}^{6 - |S|} \prod_{i \in S \setminus \{\min S\}} z_i$$
consisting of 31 monomials with coefficient `+1`.

Modulo `2`, `formQ` reduces to $\prod_{i=0}^4 (1 + z_i) - 1$, which evaluates to `1 (mod 2)` on
every nonzero vector in `Fin 5 → ZMod 2`.
-/

@[expose] public section

namespace ArtinQuintic

open MvPolynomial

/-- A single monomial of `Q` indexed by a nonempty subset `S : Finset (Fin 5)`. -/
noncomputable def qTerm (S : Finset (Fin 5)) (hS : S.Nonempty) : MvPolynomial (Fin 5) ℤ :=
  X (S.min' hS) ^ (6 - S.card) * ∏ i ∈ S.erase (S.min' hS), X i

/-- Every term `qTerm S hS` is homogeneous of exact degree `5`. -/
theorem qTerm_isHomogeneous (S : Finset (Fin 5)) (hS : S.Nonempty) :
    (qTerm S hS).IsHomogeneous 5 := by
  unfold qTerm
  have hmin : S.min' hS ∈ S := Finset.min'_mem S hS
  have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  have hcard_le : S.card ≤ 5 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ S
      _ = 5 := by decide
  have h1 : (X (S.min' hS) ^ (6 - S.card) : MvPolynomial (Fin 5) ℤ).IsHomogeneous (6 - S.card) := by
    simpa using (isHomogeneous_X ℤ (S.min' hS)).pow (6 - S.card)
  have h2 : (∏ i ∈ S.erase (S.min' hS), (X i : MvPolynomial (Fin 5) ℤ)).IsHomogeneous
      (S.erase (S.min' hS)).card := by
    simpa using MvPolynomial.IsHomogeneous.prod (S.erase (S.min' hS))
      (fun i => (X i : MvPolynomial (Fin 5) ℤ)) (fun _ => 1)
      (fun i _ => isHomogeneous_X ℤ i)
  have hdeg : (6 - S.card) + (S.erase (S.min' hS)).card = 5 := by
    rw [Finset.card_erase_of_mem hmin]
    omega
  have hm := h1.mul h2
  rwa [hdeg] at hm

/-- The 5-variable homogeneous degree-5 form `Q : MvPolynomial (Fin 5) ℤ`. -/
noncomputable def formQ : MvPolynomial (Fin 5) ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅,
    if hS : S.Nonempty then qTerm S hS else 0

/-- `formQ` is homogeneous of exact degree `5`. -/
theorem formQ_isHomogeneous : formQ.IsHomogeneous 5 := by
  unfold formQ
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS => ?_
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  rw [dite_eq_left hne]
  exact qTerm_isHomogeneous S hne

/-- In `ZMod 2`, `a ^ k = a` for every `k ≥ 1`. -/
private theorem zmod2_pow_eq_self (a : ZMod 2) {k : ℕ} (hk : 1 ≤ k) : a ^ k = a := by
  fin_cases a
  · exact zero_pow (by omega)
  · exact one_pow k

/-- Evaluating `qTerm S hS` at integer cast into `ZMod 2` equals `∏ i ∈ S, (z i : ZMod 2)`. -/
private theorem eval_qTerm_zmod2 (z : Fin 5 → ℤ) (S : Finset (Fin 5)) (hS : S.Nonempty) :
    ((eval z (qTerm S hS) : ℤ) : ZMod 2) = ∏ i ∈ S, (z i : ZMod 2) := by
  have hmin : S.min' hS ∈ S := Finset.min'_mem S hS
  have hcard_le : S.card ≤ 5 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ S
      _ = 5 := by decide
  unfold qTerm
  rw [map_mul, map_pow, eval_X, map_prod]
  simp only [eval_X, Int.cast_mul, Int.cast_pow, Int.cast_prod]
  rw [zmod2_pow_eq_self (z (S.min' hS) : ZMod 2) (by omega)]
  exact Finset.mul_prod_erase S (fun i => (z i : ZMod 2)) hmin

/-- Modulo `2`, `formQ` evaluates to `∏ i : Fin 5, (1 + z i) - 1`. -/
theorem eval_formQ_zmod2 (z : Fin 5 → ℤ) :
    ((eval z formQ : ℤ) : ZMod 2) = (∏ i : Fin 5, (1 + (z i : ZMod 2))) - 1 := by
  unfold formQ
  rw [map_sum, Int.cast_sum]
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅,
      ((eval z (if hS : S.Nonempty then qTerm S hS else 0) : ℤ) : ZMod 2) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅,
        ∏ i ∈ S, (z i : ZMod 2) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
    rw [dite_eq_left hne]
    exact eval_qTerm_zmod2 z S hne
  rw [hsum]
  have hprod : ∏ i ∈ (Finset.univ : Finset (Fin 5)), ((z i : ZMod 2) + 1) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset, ∏ i ∈ S, (z i : ZMod 2) := by
    simpa using Finset.prod_add (fun i : Fin 5 => (z i : ZMod 2))
      (fun _ : Fin 5 => (1 : ZMod 2)) (Finset.univ : Finset (Fin 5))
  have hprod' : ∏ i : Fin 5, (1 + (z i : ZMod 2)) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset, ∏ i ∈ S, (z i : ZMod 2) := by
    simpa [add_comm] using hprod
  rw [hprod']
  have h0 : (∏ i ∈ (∅ : Finset (Fin 5)), (z i : ZMod 2)) = 1 := Finset.prod_empty
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)).powerset
    (fun S => ∏ i ∈ S, (z i : ZMod 2)) (Finset.empty_mem_powerset _)
  rw [h0] at hadd
  exact eq_sub_of_add_eq' hadd

/-- **Lemma 1 (Mod-2 Anisotropy of `Q`)**: If `2 ∣ eval z formQ`, then `2 ∣ z i` for all `i`. -/
theorem formQ_anisotropic_mod2 (z : Fin 5 → ℤ) (h : (2 : ℤ) ∣ eval z formQ) :
    ∀ i : Fin 5, (2 : ℤ) ∣ z i := by
  intro i
  change ((2 : ℕ) : ℤ) ∣ eval z formQ at h
  change ((2 : ℕ) : ℤ) ∣ z i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  by_contra hi
  have hi1 : (z i : ZMod 2) = 1 := by
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hcases (z i : ZMod 2)).resolve_left hi
  have h1 : (1 : ZMod 2) + (z i : ZMod 2) = 0 := by rw [hi1]; decide
  have hprod0 : ∏ j : Fin 5, (1 + (z j : ZMod 2)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h1
  rw [eval_formQ_zmod2, hprod0] at h
  exact absurd h (by decide)

end ArtinQuintic
