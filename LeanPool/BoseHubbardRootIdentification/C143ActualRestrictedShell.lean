/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143ActualFiniteSelectors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# C143: actual ordered restricted-sector shell and SAME finite Recipe

The accepted finite selectors COUNT occupations. The actual ordered product
below selects every assignment of 0,3,...,3(n-1), only on interior total <=M.
Full Option V exponents retain arbitrary root occupation. At each fixed root
occupation the shell exponents correspond bijectively to V ≃ Fin (card V),
hence there are exactly n! distinct assignments. Empty/singleton V are included.

The restricted support formula, exact range, idempotence and orthogonality use
the actual factorial coefficient form. Global self Pair uses rationality and
diagonal commutation, and does NOT claim global idempotence. The final join
derives one literal finite Recipe from actual equal-moment full connected
graphs with real nonzero J,U, using the accepted Tag/product construction.
No distinct calibration weights, site preassignment, interpolation/shell/
access premise or associative closure of the generated Lie algebra is added.

Excluded: W, multinomial amplitudes, factorial witness norm, hopping, Gram,
physical jets, bounded Hilbert projectors, optimized bounds, identification.
-/

@[expose] public section

noncomputable section

namespace AbPhLean.C143ActualRestrictedShell

open scoped BigOperators
open AbPhLean.C143ActualRootAlgebra AbPhLean.C143ActualGeneratedLie
open AbPhLean.C143ActualFactorialMetricReversal AbPhLean.C143ActualWeightedTransfer
open AbPhLean.C143ActualOddMoments AbPhLean.C143ActualCommonNormalizer
open AbPhLean.C143ActualOccupation AbPhLean.C143ActualFiniteSelectors

universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Define the nonnegative sum first; no natural-division rearrangement is assumed. -/
def shellMass (n : ℕ) : ℕ := ∑ i : Fin n, 3 * i.val

theorem shellMass_succ (n : ℕ) : shellMass (n + 1) = shellMass n + 3 * n := by
  simp [shellMass, Fin.sum_univ_castSucc]

theorem shellMass_twice (n : ℕ) : 2 * shellMass n = 3 * n * (n - 1) := by
  induction n with
  | zero => simp [shellMass]
  | succ n ih =>
    rw [shellMass_succ]
    cases n with
    | zero => simp [shellMass]
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

theorem shellMass_eq (n : ℕ) : shellMass n = 3 * n * (n - 1) / 2 := by
  have h := shellMass_twice n
  omega

theorem label_le_shellMass {n : ℕ} (i : Fin n) : 3 * i.val ≤ shellMass n := by
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (3 * j.val)) (Finset.mem_univ i)

/-- An assignment is quantified in this predicate, never supplied to the Recipe. -/
def Shell (m : Option V →₀ ℕ) : Prop :=
  ∃ e : V ≃ Fin (Fintype.card V), ∀ v : V, m (some v) = 3 * (e v).val

theorem shell_iff_all_labels (m : Option V →₀ ℕ) :
    Shell m ↔ ∀ i : Fin (Fintype.card V), ∃ v : V, m (some v) = 3 * i.val := by
  constructor
  · rintro ⟨e, he⟩ i
    exact ⟨e.symm i, by simpa using he (e.symm i)⟩
  · intro h
    choose f hf using h
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      have hi := hf i
      have hj := hf j
      rw [hij] at hi
      omega
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
    let E : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
    refine ⟨E.symm, fun v => ?_⟩
    have hfv := hf (E.symm v)
    change m (some (E (E.symm v))) = 3 * (E.symm v).val at hfv
    simpa using hfv

theorem shell_multiplicity_one {m : Option V →₀ ℕ} (hm : Shell m)
    (i : Fin (Fintype.card V)) : multiplicity m (3 * i.val) = 1 := by
  obtain ⟨e, he⟩ := hm
  have hf : Finset.univ.filter (fun v : V => m (some v) = 3 * i.val) =
      {e.symm i} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv
      apply e.injective
      apply Fin.ext
      have hev := he v
      simp only [Equiv.apply_symm_apply]
      omega
    · intro hv
      simpa [hv] using he (e.symm i)
  simp only [AbPhLean.C143ActualFiniteSelectors.multiplicity, hf, Finset.card_singleton]

theorem not_shell_missing_label {m : Option V →₀ ℕ} (hm : ¬ Shell m) :
    ∃ i : Fin (Fintype.card V), multiplicity m (3 * i.val) = 0 := by
  have h : ¬ ∀ i : Fin (Fintype.card V), ∃ v : V, m (some v) = 3 * i.val :=
    fun h => hm ((shell_iff_all_labels m).mpr h)
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, Finset.card_filter_eq_zero_iff.mpr ?_⟩
  intro v _
  exact hi v

theorem shell_interiorTotal {m : Option V →₀ ℕ} (hm : Shell m) :
    interiorTotal m = shellMass (Fintype.card V) := by
  obtain ⟨e, he⟩ := hm
  exact Fintype.sum_equiv e (fun v => m (some v)) (fun i => 3 * i.val) he

/-- Literal full exponent for an assignment, with root occupation r untouched. -/
def assignment (r : ℕ) (e : V ≃ Fin (Fintype.card V)) : Option V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun o => o.elim r (fun v => 3 * (e v).val))

theorem assignment_none (r : ℕ) (e : V ≃ Fin (Fintype.card V)) :
    assignment r e none = r := rfl

theorem assignment_some (r : ℕ) (e : V ≃ Fin (Fintype.card V)) (v : V) :
    assignment r e (some v) = 3 * (e v).val := rfl

theorem assignment_shell (r : ℕ) (e : V ≃ Fin (Fintype.card V)) :
    Shell (assignment r e) := ⟨e, fun _ => rfl⟩

theorem assignment_injective (r : ℕ) : Function.Injective (assignment (V := V) r) := by
  intro e f hef
  apply Equiv.ext
  intro v
  apply Fin.ext
  have h := congrArg (fun m : Option V →₀ ℕ => m (some v)) hef
  change 3 * (e v).val = 3 * (f v).val at h
  omega

theorem shell_iff_assignment (m : Option V →₀ ℕ) (r : ℕ) :
    m none = r ∧ Shell m ↔ ∃ e : V ≃ Fin (Fintype.card V), assignment r e = m := by
  constructor
  · rintro ⟨hr, e, he⟩
    refine ⟨e, ?_⟩
    ext o
    cases o with
    | none => exact hr.symm
    | some v => exact (he v).symm
  · rintro ⟨e, rfl⟩
    exact ⟨rfl, assignment_shell r e⟩

/-- Bijection between vertex assignments and shell exponents with root occupation `r`. -/
def assignmentEquiv (r : ℕ) : (V ≃ Fin (Fintype.card V)) ≃
    {m : Option V →₀ ℕ // m none = r ∧ Shell m} :=
  Equiv.ofBijective (fun e => ⟨assignment r e, rfl, assignment_shell r e⟩) (by
    constructor
    · intro e f hef
      exact assignment_injective r (congrArg Subtype.val hef)
    · intro m
      obtain ⟨e, he⟩ := (shell_iff_assignment m.val r).mp m.property
      exact ⟨e, Subtype.ext he⟩)

/-- Exactly n! different full exponents at EACH fixed root occupation, including 0!=1. -/
theorem shell_assignment_card (r : ℕ) :
    Nat.card {m : Option V →₀ ℕ // m none = r ∧ Shell m} = (Fintype.card V).factorial := by
  rw [← Nat.card_congr (assignmentEquiv (V := V) r), Nat.card_eq_fintype_card]
  exact Fintype.card_equiv (Fintype.equivFin V)

/-- Ordered endomorphism product; k varies while L stays fixed. -/
def orderedSelectorProduct (L : ℕ) : ℕ → Op V
  | 0 => 1
  | k + 1 => orderedSelectorProduct L k * collectiveSelector L (3 * k)

/-- Ordered occupation-selector product at the shell mass. -/
def shellOp : Op V := orderedSelectorProduct (shellMass (Fintype.card V)) (Fintype.card V)

theorem partial_monomial (L k : ℕ) (m : Option V →₀ ℕ) (z : ℂ) :
    orderedSelectorProduct L k (MvPolynomial.monomial m z) =
      (∏ i : Fin k, ∑ v : V, (ellC L (3 * i.val)).eval (m (some v) : ℂ)) •
        MvPolynomial.monomial m z := by
  induction k with
  | zero => simp [orderedSelectorProduct]
  | succ k ih =>
    rw [orderedSelectorProduct, mul_apply_eq_comp, collectiveSelector, occupation_monomial,
      map_smul, ih, smul_smul, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    exact mul_comm _ _

theorem partial_selector_commute (L k q : ℕ) :
    orderedSelectorProduct (V := V) L k * collectiveSelector L q =
      collectiveSelector L q * orderedSelectorProduct L k := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m z =>
    simp only [mul_apply_eq_comp, collectiveSelector, occupation_monomial,
      partial_monomial, map_smul, smul_smul]
    congr 1
    exact mul_comm _ _
  | add p q hp hq => simp only [map_add, hp, hq]

theorem pair_partial (L k : ℕ) :
    Pair (orderedSelectorProduct (V := V) L k) (orderedSelectorProduct L k) := by
  induction k with
  | zero => exact pair_one
  | succ k ih =>
    have h := pair_mul ih (pair_collectiveSelector (V := V) L (3 * k))
    rw [← partial_selector_commute L k (3 * k)] at h
    exact h

theorem pair_shellOp : Pair (shellOp (V := V)) shellOp :=
  pair_partial (shellMass (Fintype.card V)) (Fintype.card V)

theorem shellOp_monomial_multiplicities (m : Option V →₀ ℕ) (z : ℂ)
    (hm : interiorTotal m ≤ shellMass (Fintype.card V)) :
    shellOp (MvPolynomial.monomial m z) =
      (∏ i : Fin (Fintype.card V), (multiplicity m (3 * i.val) : ℂ)) •
        MvPolynomial.monomial m z := by
  rw [shellOp, partial_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [multiplicity_cast]
  apply Finset.sum_congr rfl
  intro v _
  exact ellC_node _ _ _ (label_le_shellMass i)
    (le_trans (occupation_le_interiorTotal m v) hm)

theorem multiplicity_product (m : Option V →₀ ℕ) :
    (∏ i : Fin (Fintype.card V), (multiplicity m (3 * i.val) : ℂ)) =
      if Shell m then 1 else 0 := by
  by_cases hm : Shell m
  · simp only [ite_eq_left hm, shell_multiplicity_one hm, Nat.cast_one, Finset.prod_const_one]
  · rw [ite_eq_right hm]
    obtain ⟨i, hi⟩ := not_shell_missing_label hm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, Nat.cast_zero])

/-- DRE2 Eq10 / DRE3 Eq21 on the ENTIRE interior <=M sum, arbitrary m none. -/
theorem shellOp_monomial (m : Option V →₀ ℕ) (z : ℂ)
    (hm : interiorTotal m ≤ shellMass (Fintype.card V)) :
    shellOp (MvPolynomial.monomial m z) =
      if Shell m then MvPolynomial.monomial m z else 0 := by
  rw [shellOp_monomial_multiplicities m z hm, multiplicity_product]
  split_ifs <;> simp

theorem shellOp_sum (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    shellOp p = ∑ m ∈ p.support, if Shell m then MvPolynomial.monomial m (p.coeff m) else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun m hm => shellOp_monomial m (p.coeff m) (hp m hm))

theorem shellOp_coeff (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V))
    (m : Option V →₀ ℕ) : (shellOp p).coeff m = if Shell m then p.coeff m else 0 := by
  rw [shellOp_sum p hp, MvPolynomial.coeff_sum]
  calc
    _ = ∑ s ∈ p.support, if Shell s then (if m = s then p.coeff s else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : Shell s <;> simp [hs]
    _ = if Shell m then p.coeff m else 0 := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hsm
        simp [Ne.symm hsm]
      · intro hm
        simp [MvPolynomial.notMem_support_iff.mp hm]

theorem shellOp_support (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    ∀ m ∈ (shellOp p).support, Shell m := by
  intro m hm
  by_contra hs
  have hne := MvPolynomial.mem_support_iff.mp hm
  rw [shellOp_coeff p hp m, ite_eq_right hs] at hne
  exact hne rfl

theorem shellOp_support_eq (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    (shellOp p).support = p.support.filter Shell := by
  ext m
  simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, shellOp_coeff p hp m]
  by_cases hm : Shell m <;> simp [hm]

theorem shellOp_preserves_bound (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    ∀ m ∈ (shellOp p).support, interiorTotal m ≤ shellMass (Fintype.card V) := by
  intro m hm
  exact le_of_eq (shell_interiorTotal (shellOp_support p hp m hm))

theorem shellOp_idempotent (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    shellOp (shellOp p) = shellOp p := by
  apply MvPolynomial.ext
  intro m
  simp only [shellOp_coeff _ (shellOp_preserves_bound p hp) m, shellOp_coeff p hp m]
  split_ifs <;> rfl

theorem shellOp_fixed_iff (p : Poly V)
    (hp : ∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    shellOp p = p ↔ ∀ m ∈ p.support, Shell m := by
  constructor
  · intro he
    simpa only [he] using shellOp_support p hp
  · intro hs
    apply MvPolynomial.ext
    intro m
    rw [shellOp_coeff p hp m]
    by_cases hm : Shell m
    · exact ite_eq_left hm
    · rw [ite_eq_right hm]
      exact (MvPolynomial.notMem_support_iff.mp (fun hmem => hm (hs m hmem))).symm

theorem shellOp_range_iff (q : Poly V) :
    (∃ p : Poly V, (∀ m ∈ p.support, interiorTotal m ≤ shellMass (Fintype.card V)) ∧
      shellOp p = q) ↔ ∀ m ∈ q.support, Shell m := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact shellOp_support p hp
  · intro hq
    have hb : ∀ m ∈ q.support, interiorTotal m ≤ shellMass (Fintype.card V) :=
      fun m hm => le_of_eq (shell_interiorTotal (hq m hm))
    exact ⟨q, hb, (shellOp_fixed_iff q hb).mpr hq⟩

/-- The actual factorial-form orthogonality. Only q needs the interior bound. -/
theorem shellOp_orthogonal (p q : Poly V)
    (hq : ∀ m ∈ q.support, interiorTotal m ≤ shellMass (Fintype.card V)) :
    form (shellOp p) (q - shellOp q) = 0 := by
  rw [pair_shellOp p (q - shellOp q), map_sub, shellOp_idempotent q hq,
    sub_self, form_zero_right]

theorem shellOp_empty (hcard : Fintype.card V = 0) : shellOp (V := V) = 1 := by
  simp [shellOp, hcard, orderedSelectorProduct]

theorem shellOp_singleton (hcard : Fintype.card V = 1) : shellOp (V := V) = 1 := by
  have hmass : shellMass (Fintype.card V) = 0 := by
    rw [shellMass_eq, hcard]
  change orderedSelectorProduct (shellMass (Fintype.card V)) (Fintype.card V) = 1
  rw [hmass, hcard]
  simpa only [orderedSelectorProduct, Nat.mul_zero, one_mul] using
    (collectiveSelector_zero_singleton (V := V) hcard)

/-- n and L stay fixed through this ordered syntax recursion. -/
def partialRecipe (n : ℕ) (U : ℝ) (R : Recipe) (L : ℕ) : ℕ → Recipe
  | 0 => .one
  | k + 1 => .mul (partialRecipe n U R L k) (selectorRecipe n U R L (3 * k))

/-- Recipe for the full selector product at the prescribed shell mass. -/
def shellRecipe (n : ℕ) (U : ℝ) (R : Recipe) : Recipe :=
  partialRecipe n U R (shellMass n) n

theorem partialRecipe_eval (G : SimpleGraph (Option V)) (J U : ℝ)
    (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) (L k : ℕ) :
    Recipe.eval G (J : ℂ) (U : ℂ) (partialRecipe (Fintype.card V) U R L k) =
      orderedSelectorProduct L k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Recipe.eval G (J : ℂ) (U : ℂ) (partialRecipe (Fintype.card V) U R L k) *
      Recipe.eval G (J : ℂ) (U : ℂ) (selectorRecipe (Fintype.card V) U R L (3 * k)) = _
    rw [ih, selectorRecipe_eval G J U hU R hR]
    rfl

/-- Auxiliary only: the scientific joins below derive the actual collective. -/
theorem shell_paired_access_of_collective (G : SimpleGraph (Option V)) (J U : ℝ)
    (hJ : J ≠ 0) (hU : U ≠ 0) (R : Recipe)
    (hR : Recipe.eval G (J : ℂ) (U : ℂ) R = bWeight (fun _ : V => 1)) :
    Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (shellRecipe (Fintype.card V) U R)) = shellOp ∧
    Pair (shellOp (V := V)) shellOp ∧
    Access G (J : ℂ) (U : ℂ) shellOp ∧ Access G (J : ℂ) (U : ℂ) shellOp := by
  have he := partialRecipe_eval G J U hU R hR (shellMass (Fintype.card V)) (Fintype.card V)
  change Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp at he
  have hr := reverse_eval_of_pair G J U _ he (pair_shellOp (V := V))
  have ha := paired_recipe_accessibility G J U hJ hU (shellRecipe (Fintype.card V) U R)
  rw [he, hr] at ha
  exact ⟨he, hr, ha⟩

theorem actual_uniform_shell_paired_access (G : SimpleGraph (Option V))
    (hG : G.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0) :
    let R := collectiveRecipe (Fintype.card V) J U (actualNormalizer G)
    Recipe.eval G (J : ℂ) (U : ℂ) (shellRecipe (Fintype.card V) U R) = shellOp ∧
    Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe (shellRecipe (Fintype.card V) U R)) = shellOp ∧
    Pair (shellOp (V := V)) shellOp ∧
    Access G (J : ℂ) (U : ℂ) shellOp ∧ Access G (J : ℂ) (U : ℂ) shellOp := by
  dsimp only
  exact shell_paired_access_of_collective G J U hJ hU _
    (actual_uniform_collective_recipe G hG J U hJ hU).1

/-- ONE literal shell term, derived from equal actual data, with both orientations. -/
theorem actual_equal_moments_common_shell_recipe (G G' : SimpleGraph (Option V))
    (hG : G.Connected) (hG' : G'.Connected) (J U : ℝ) (hJ : J ≠ 0) (hU : U ≠ 0)
    (hdata : actualMomentData G = actualMomentData G') :
    ∃ RS : Recipe,
      RS = shellRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G)) ∧
      RS = shellRecipe (Fintype.card V) U
        (collectiveRecipe (Fintype.card V) J U (actualNormalizer G')) ∧
      (Recipe.eval G (J : ℂ) (U : ℂ) RS = shellOp ∧
       Recipe.eval G (J : ℂ) (U : ℂ) (reverseRecipe RS) = shellOp ∧
       Pair (shellOp (V := V)) shellOp ∧
       Access G (J : ℂ) (U : ℂ) shellOp ∧ Access G (J : ℂ) (U : ℂ) shellOp) ∧
      (Recipe.eval G' (J : ℂ) (U : ℂ) RS = shellOp ∧
       Recipe.eval G' (J : ℂ) (U : ℂ) (reverseRecipe RS) = shellOp ∧
       Pair (shellOp (V := V)) shellOp ∧
       Access G' (J : ℂ) (U : ℂ) shellOp ∧ Access G' (J : ℂ) (U : ℂ) shellOp) := by
  obtain ⟨R, hR, hR', he, he'⟩ :=
    actual_equal_moments_common_collective_recipe G G' hG hG' J U hJ hU hdata
  exact ⟨shellRecipe (Fintype.card V) U R,
    congrArg (shellRecipe (Fintype.card V) U) hR,
    congrArg (shellRecipe (Fintype.card V) U) hR',
    shell_paired_access_of_collective G J U hJ hU R he.1,
    shell_paired_access_of_collective G' J U hJ hU R he'.1⟩

end AbPhLean.C143ActualRestrictedShell
