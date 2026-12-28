/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import LeanPool.DirectionGraphCI.ModDirDefs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Rédei Polynomials, Hasse Derivatives, and Bivariate Factorizations over Finite Fields

For a function `f : F → F` on a finite field `F` of cardinality `q = p ^ h` (`p = ringChar F`),
its Rédei polynomial is the bivariate polynomial `H(X, Y) ∈ F[Y][X]` defined by
`H(X, Y) = ∏ a : F, (X + C (Y * C a - C (f a)))` (so specializing `Y ↦ d` yields
`∏ a : F, (X - C (f a - d * a))`).

This module develops:
1. **Evaluation and non-direction characterization**: evaluating `redeiPoly f` at `Y = d` gives
   `∏ a : F, (X - C (f a - d * a))`, which equals `X ^ q - X` if and only if `d ∉ directionSet f`.
   Furthermore, `HasLineMultiplicityDvd s f` holds iff for every `d ∈ directionSet f`, the
   specialization `evalY d (redeiPoly f)` is an `s`-th power in `F[X]`.
2. **Hasse derivatives and `p^e`-th powers in characteristic `p`**: over any field `K` of prime
   characteristic `p`, a polynomial `g ∈ K[X]` has `coeff n = 0` for all `n` not divisible by `p^e`
   if and only if `hasseDeriv k g = 0` for all `0 < k < p^e`; over a finite field (or any perfect
   field), this is equivalent to `g` being a `(p^e)`-th power `h ^ (p^e)`.
3. **Bivariate degree bounds and the BBBSSz / Ball polynomial decomposition**:
   - The `Y`-degree of the `X^i`-coefficient of `redeiPoly f` is at most `q - i` (total degree
     `≤ q`).
   - Factoring out `∏ d ∉ directionSet f, (Y - d)` from `redeiPoly f - (X ^ q - X)` yields the
     fundamental BBBSSz / Ball identity
     `redeiPoly f = X ^ q - X + C (nonDirectionPoly f) * redeiQuot f`
     where `nonDirectionPoly f = ∏ d ∉ directionSet f, (Y - d)` has degree `q - N` and
     `redeiQuot f` has `X`-degree `< q`, `Y`-degree `< N`, and total degree `≤ N`.
   - From this identity we derive the Hasse-derivative criterion and the key degree bounds
     underlying BBBSSz (1999) and Ball (2003).

## Main declarations

* `FiniteField.evalY`: ring homomorphism `F[Y][X] →+* F[X]` evaluating coefficients at `d : F`.
* `FiniteField.redeiPoly`: the Rédei polynomial `∏ a : F, (X - C (C (f a) - C a * Y))` in `F[Y][X]`.
* `FiniteField.evalY_redeiPoly`: `evalY d (redeiPoly f) = ∏ a : F, (X - C (f a - d * a))`.
* `FiniteField.notMem_directionSet_iff_evalY_redeiPoly`:
  `d ∉ directionSet f ↔ evalY d (redeiPoly f) = X ^ Nat.card F - X`.
* `FiniteField.hasLineMultiplicityDvd_iff_exists_pow`:
  `HasLineMultiplicityDvd s f ↔ ∀ d ∈ directionSet f, ∃ g : F[X], evalY d (redeiPoly f) = g ^ s`.
* `FiniteField.forall_hasseDeriv_eq_zero_iff_coeff_eq_zero`: over a ring of prime characteristic
  `p`, `∀ k, 0 < k → k < p ^ e → hasseDeriv k g = 0` iff `∀ n, ¬ p ^ e ∣ n → g.coeff n = 0`.
* `FiniteField.exists_pow_iff_forall_hasseDeriv_eq_zero`: over a finite field, `g` is a `(p^e)`-th
  power iff `hasseDeriv k g = 0` for all `0 < k < p^e`.
* `FiniteField.nonDirectionPoly`: the monic polynomial `∏ d ∉ directionSet f, (Y - C d) ∈ F[Y]`.
* `FiniteField.exists_redeiPoly_decomposition`: existence and degree bounds for the Rédei quotient
  `H(X, Y) = X ^ q - X + C (nonDirectionPoly f) * R(X, Y)`.
-/

@[expose] public section

open Polynomial

namespace FiniteField

/-! ### 1. Evaluation of Bivariate Polynomials `F[Y][X]` at `Y = d` -/

section EvalY

variable {F : Type*} [CommSemiring F]

/-- Evaluation of the coefficient variable `Y` at `d : F` as a ring homomorphism
`Polynomial (Polynomial F) →+* Polynomial F`. -/
noncomputable def evalY (d : F) : (Polynomial F)[X] →+* Polynomial F :=
  Polynomial.mapRingHom (Polynomial.evalRingHom d)

/-- Definitional unfolding of `FiniteField.evalY`. -/
theorem evalY_def (d : F) : evalY d = Polynomial.mapRingHom (Polynomial.evalRingHom d) := rfl

@[simp, grind =]
theorem evalY_X (d : F) : evalY d Polynomial.X = Polynomial.X := by
  simp [evalY]

@[simp, grind =]
theorem evalY_C (d : F) (p : Polynomial F) :
    evalY d (Polynomial.C p) = Polynomial.C (p.eval d) := by
  simp [evalY]

@[simp, grind =]
theorem coeff_evalY (d : F) (H : (Polynomial F)[X]) (n : ℕ) :
    (evalY d H).coeff n = (H.coeff n).eval d := by
  simp [evalY]

/-- `evalY d` commutes with Hasse derivatives in `X`. -/
@[simp]
theorem hasseDeriv_evalY (d : F) (k : ℕ) (H : (Polynomial F)[X]) :
    Polynomial.hasseDeriv k (evalY d H) = evalY d (Polynomial.hasseDeriv k H) := by
  simp [evalY]

end EvalY

/-! ### 2. The Rédei Polynomial and Its Basic Properties -/

section RedeiPoly

variable {F : Type*} [Field F] [Finite F]

/-- The Rédei polynomial of a function `f : F → F` over a finite field `F`, defined in `F[Y][X]` as
`∏ a : F, (X - C (C (f a) - C a * Y))`. Evaluating `Y ↦ d` yields `∏ a : F, (X - C (f a - d * a))`.
-/
noncomputable def redeiPoly (f : F → F) : (Polynomial F)[X] :=
  let _ := Fintype.ofFinite F
  ∏ a : F, (Polynomial.X - Polynomial.C (Polynomial.C (f a) - Polynomial.C a * Polynomial.X))

/-- Definitional unfolding of `FiniteField.redeiPoly`. -/
theorem redeiPoly_def (f : F → F) :
    redeiPoly f =
      let _ := Fintype.ofFinite F
      ∏ a : F,
        (Polynomial.X - Polynomial.C (Polynomial.C (f a) - Polynomial.C a * Polynomial.X)) :=
  rfl

end RedeiPoly

section RedeiPolyFintype

variable {F : Type*} [Field F] [Fintype F]

/-- Product expression for `redeiPoly f` with an explicit `[Fintype F]` instance. -/
theorem redeiPoly_eq_prod (f : F → F) :
    redeiPoly f =
      ∏ a : F,
        (Polynomial.X - Polynomial.C (Polynomial.C (f a) - Polynomial.C a * Polynomial.X)) := by
  rw [redeiPoly]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext a
  simp

/-- Evaluating `redeiPoly f` at `Y = d` gives `∏ a : F, (X - C (f a - d * a))`. -/
@[simp, grind =]
theorem evalY_redeiPoly (f : F → F) (d : F) :
    evalY d (redeiPoly f) = ∏ a : F, (Polynomial.X - Polynomial.C (f a - d * a)) := by
  rw [redeiPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_sub, evalY_X, evalY_C, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm]

/-- Grouping the factors of `evalY d (redeiPoly f)` by intercept `c = f a - d * a` expresses it as
`∏ c : F, (X - C c) ^ lineIntersectionCount f d c`. -/
theorem evalY_redeiPoly_eq_prod_pow (f : F → F) (d : F) :
    evalY d (redeiPoly f) =
      ∏ c : F, (Polynomial.X - Polynomial.C c) ^ lineIntersectionCount f d c := by
  classical
  rw [evalY_redeiPoly]
  have hfiber : ∀ c : F,
      ∏ a ∈ Finset.univ.filter (fun x : F ↦ f x - d * x = c),
          (Polynomial.X - Polynomial.C (f a - d * a)) =
        (Polynomial.X - Polynomial.C c) ^ lineIntersectionCount f d c := by
    intro c
    have hcongr : ∏ a ∈ Finset.univ.filter (fun x : F ↦ f x - d * x = c),
        (Polynomial.X - Polynomial.C (f a - d * a)) =
        ∏ _a ∈ Finset.univ.filter (fun x : F ↦ f x - d * x = c),
          (Polynomial.X - Polynomial.C c) :=
      Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr, Finset.prod_const, lineIntersectionCount_def, ← Set.ncard_coe_finset]
    congr 2; ext x; simp
  simp_rw [← hfiber]
  rw [← Finset.prod_biUnion]
  · congr 1; ext x; simp
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

/-- Over a finite field `F`, `∏ c : F, (X - C c) = X ^ Nat.card F - X`. -/
theorem prod_X_sub_C_eq_X_pow_natCard_sub_X :
    (∏ c : F, (Polynomial.X - Polynomial.C c)) = Polynomial.X ^ Nat.card F - Polynomial.X := by
  rw [Nat.card_eq_fintype_card]
  have hmon1 : (∏ c : F, (Polynomial.X - Polynomial.C c)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c
  have hmon2 : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).Monic :=
    Polynomial.monic_X_pow_sub (by simpa using (Fintype.one_lt_card : 1 < Fintype.card F))
  have hdeg1 : (∏ c : F, (Polynomial.X - Polynomial.C c)).natDegree = Fintype.card F := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c]; simp
  have hdeg2 : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial F).natDegree =
      Fintype.card F := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using (Fintype.one_lt_card : 1 < Fintype.card F)
  obtain ⟨r, hr⟩ : (∏ c : F, (Polynomial.X - Polynomial.C c)) ∣
      (Polynomial.X ^ Fintype.card F - Polynomial.X) :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
      (fun c _ ↦ by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, FiniteField.pow_card, sub_self])
  have hrne : r ≠ 0 := by
    rintro rfl; rw [mul_zero] at hr; exact hmon2.ne_zero hr
  have hrdeg : r.natDegree = 0 := by
    have hmul : (∏ c : F, (Polynomial.X - Polynomial.C c)).natDegree + r.natDegree =
        Fintype.card F := by
      rw [← Polynomial.natDegree_mul hmon1.ne_zero hrne, ← hr, hdeg2]
    omega
  have hr1 : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg]
    have hlead : (∏ c : F, (Polynomial.X - Polynomial.C c)).leadingCoeff * r.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hr, hmon2.leadingCoeff]
    rw [hmon1.leadingCoeff, one_mul, Polynomial.leadingCoeff, hrdeg] at hlead
    rw [hlead, map_one]
  rw [hr, hr1, mul_one]

end RedeiPolyFintype

section RedeiPoly

variable {F : Type*} [Field F] [Finite F]

private lemma rootMultiplicity_pow_self {R : Type*} [Field R] {g : Polynomial R} (hg : g ≠ 0)
    (c : R) (s : ℕ) : (g ^ s).rootMultiplicity c = s * g.rootMultiplicity c := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero s hg) hg), ih]
    ring

private lemma rootMultiplicity_finset_prod {R ι : Type*} [Field R] (S : Finset ι)
    (p : ι → Polynomial R) (hp : ∀ i ∈ S, p i ≠ 0) (c : R) :
    (∏ i ∈ S, p i).rootMultiplicity c = ∑ i ∈ S, (p i).rootMultiplicity c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hpa : p a ≠ 0 := hp a (Finset.mem_insert_self a S)
    have hpS : ∀ i ∈ S, p i ≠ 0 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ S, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpS
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hpa hprod_ne), ih hpS]

/-- The multiplicity of `c` as a root of `evalY d (redeiPoly f)` is `lineIntersectionCount f d c`.
-/
theorem rootMultiplicity_evalY_redeiPoly (f : F → F) (d c : F) :
    (evalY d (redeiPoly f)).rootMultiplicity c = lineIntersectionCount f d c := by
  classical
  let _ := Fintype.ofFinite F
  rw [evalY_redeiPoly_eq_prod_pow]
  rw [rootMultiplicity_finset_prod Finset.univ
    (fun t : F ↦ (Polynomial.X - Polynomial.C t) ^ lineIntersectionCount f d t)
    (fun t _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t)) c]
  rw [Finset.sum_eq_single c]
  · rw [rootMultiplicity_pow_self (Polynomial.X_sub_C_ne_zero c),
      Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl, mul_one]
  · intro t _ htc
    rw [rootMultiplicity_pow_self (Polynomial.X_sub_C_ne_zero t),
      Polynomial.rootMultiplicity_X_sub_C, ite_eq_right htc.symm, mul_zero]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- A direction `d` is NOT in `directionSet f` iff `evalY d (redeiPoly f) = X ^ Nat.card F - X`. -/
theorem notMem_directionSet_iff_evalY_redeiPoly (f : F → F) (d : F) :
    d ∉ directionSet f ↔ evalY d (redeiPoly f) = Polynomial.X ^ Nat.card F - Polynomial.X := by
  classical
  let _ := Fintype.ofFinite F
  constructor
  · intro hd
    rw [evalY_redeiPoly_eq_prod_pow]
    have h1 : ∀ c : F, lineIntersectionCount f d c = 1 :=
      lineIntersectionCount_eq_one_of_notMem_directionSet hd
    simp_rw [h1, pow_one]
    exact prod_X_sub_C_eq_X_pow_natCard_sub_X
  · intro heq
    by_contra hd
    obtain ⟨c, hc⟩ := mem_directionSet_iff_exists_two_le_lineIntersectionCount.mp hd
    have hmult : (evalY d (redeiPoly f)).rootMultiplicity c = lineIntersectionCount f d c :=
      rootMultiplicity_evalY_redeiPoly f d c
    rw [heq, ← prod_X_sub_C_eq_X_pow_natCard_sub_X] at hmult
    have h1 : (∏ t : F, (Polynomial.X - Polynomial.C t)).rootMultiplicity c = 1 := by
      rw [rootMultiplicity_finset_prod Finset.univ (fun t : F ↦ Polynomial.X - Polynomial.C t)
        (fun t _ ↦ Polynomial.X_sub_C_ne_zero t) c, Finset.sum_eq_single c]
      · rw [Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl]
      · intro t _ htc
        rw [Polynomial.rootMultiplicity_X_sub_C, ite_eq_right htc.symm]
      · intro hc'; exact absurd (Finset.mem_univ c) hc'
    omega

/-- For any `s : ℕ`, `HasLineMultiplicityDvd s f` holds iff for every `d ∈ directionSet f`,
`evalY d (redeiPoly f)` is an `s`-th power in `F[X]`. -/
theorem hasLineMultiplicityDvd_iff_exists_pow (s : ℕ) (f : F → F) :
    HasLineMultiplicityDvd s f ↔
      ∀ d ∈ directionSet f, ∃ g : Polynomial F, evalY d (redeiPoly f) = g ^ s := by
  let _ := Fintype.ofFinite F
  constructor
  · intro h d hd
    choose k hk using fun c : F ↦ h d hd c
    refine ⟨∏ c : F, (Polynomial.X - Polynomial.C c) ^ k c, ?_⟩
    rw [evalY_redeiPoly_eq_prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [← pow_mul, mul_comm, ← hk c]
  · intro h d hd c
    obtain ⟨g, hg⟩ := h d hd
    have hne : g ≠ 0 := by
      rintro rfl
      by_cases hs : s = 0
      · subst hs
        rw [pow_zero] at hg
        have hdeg : (evalY d (redeiPoly f)).natDegree = Fintype.card F := by
          rw [evalY_redeiPoly, Polynomial.natDegree_prod_of_monic _ _
            fun a _ ↦ Polynomial.monic_X_sub_C _]
          simp_rw [Polynomial.natDegree_X_sub_C]
          simp
        rw [hg, Polynomial.natDegree_one] at hdeg
        have hq : 1 < Fintype.card F := Fintype.one_lt_card
        omega
      · rw [zero_pow hs] at hg
        rw [evalY_redeiPoly] at hg
        exact (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero _) hg
    have hmult : (evalY d (redeiPoly f)).rootMultiplicity c = s * g.rootMultiplicity c := by
      rw [hg, rootMultiplicity_pow_self hne]
    rw [rootMultiplicity_evalY_redeiPoly] at hmult
    exact ⟨g.rootMultiplicity c, hmult⟩

/-- `redeiPoly f` is monic in `X`. -/
theorem monic_redeiPoly (f : F → F) : (redeiPoly f).Monic := by
  let _ := Fintype.ofFinite F
  rw [redeiPoly_eq_prod]
  exact Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _

/-- `redeiPoly f` has `X`-degree `Nat.card F`. -/
theorem natDegree_redeiPoly (f : F → F) : (redeiPoly f).natDegree = Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [redeiPoly_eq_prod,
    Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C _,
    Nat.card_eq_fintype_card]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

/-- For any `S : Finset R`, the `i`-th `X`-coefficient of
`∏ a ∈ S, (X - C (C (f a) - C a * Y))` has `Y`-degree at most `S.card - i`. -/
theorem natDegree_coeff_prod_linear_le {R : Type*} [CommRing R] (S : Finset R) (f : R → R) :
    ∀ i : ℕ,
      ((∏ a ∈ S,
        (Polynomial.X - Polynomial.C (Polynomial.C (f a) - Polynomial.C a * Polynomial.X))).coeff
          i).natDegree ≤ S.card - i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_sub]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Polynomial.coeff_one, hi]
  | insert a S ha ih =>
    intro i
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ b ∈ S,
      (Polynomial.X - Polynomial.C (Polynomial.C (f b) - Polynomial.C b * Polynomial.X))
    set L : Polynomial R := Polynomial.C (f a) - Polynomial.C a * Polynomial.X
    have hLdeg : L.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hcoeff : ((Polynomial.X - Polynomial.C L) * P).coeff i =
        (if i = 0 then 0 else P.coeff (i - 1)) - L * P.coeff i := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases i with
      | zero => simp
      | succ j => simp
    rw [hcoeff]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · cases i with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact (ih j).trans (by omega)
    · by_cases hPi : P.coeff i = 0
      · simp [hPi]
      · have hdegP : P.natDegree ≤ S.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have h1 : ∀ b ∈ S,
              (Polynomial.X -
                Polynomial.C (Polynomial.C (f b) - Polynomial.C b * Polynomial.X)).natDegree ≤ 1 :=
            fun b _ ↦ (Polynomial.natDegree_sub_le _ _).trans
              (max_le Polynomial.natDegree_X_le (by rw [Polynomial.natDegree_C]; omega))
          exact (Finset.sum_le_sum h1).trans (by simp)
        have hi_le : i ≤ S.card :=
          (Polynomial.le_natDegree_of_ne_zero hPi).trans hdegP
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 := ih i
        omega

/-- Total-degree bound for `redeiPoly f`: the `X^i`-coefficient of `redeiPoly f` has `Y`-degree
at most `Nat.card F - i`. -/
theorem natDegree_coeff_redeiPoly_le (f : F → F) (i : ℕ) :
    ((redeiPoly f).coeff i).natDegree ≤ Nat.card F - i := by
  let _ := Fintype.ofFinite F
  rw [redeiPoly_eq_prod, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact natDegree_coeff_prod_linear_le Finset.univ f i

end RedeiPoly

/-! ### 3. Hasse Derivatives and `p^e`-th Powers in Characteristic `p` -/

section HassePow

/-- If `p` is prime, then `p ∤ n.choose (n % p ^ e)` for every `e, n : ℕ`. -/
theorem not_dvd_choose_mod_pow {p e n : ℕ} (hp : p.Prime) :
    ¬ p ∣ n.choose (n % p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : n.choose (n % p ^ e) ≡
      (n / p ^ e).choose ((n % p ^ e) / p ^ e) *
        ∏ i ∈ Finset.range e, (n / p ^ i % p).choose ((n % p ^ e) / p ^ i % p) [ZMOD p] :=
    Choose.choose_modEq_choose_mul_prod_range_choose e
  have hdiv0 : (n % p ^ e) / p ^ e = 0 :=
    Nat.div_eq_of_lt (Nat.mod_lt n (pow_pos hp.pos e))
  have hdigits : ∀ i ∈ Finset.range e, (n % p ^ e) / p ^ i % p = n / p ^ i % p := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hpow : p ^ (i + 1) ∣ p ^ e := pow_dvd_pow p hi
    have h1 : n % p ^ e % p ^ (i + 1) = n % p ^ (i + 1) := Nat.mod_mod_of_dvd n hpow
    have h2 : ∀ m : ℕ, m / p ^ i % p = m % p ^ (i + 1) / p ^ i := by
      intro m
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [h2, h2, h1]
  rw [hdiv0, Nat.choose_zero_right, Nat.cast_one, one_mul] at hmod
  have hprod1 : ∏ i ∈ Finset.range e, (n / p ^ i % p).choose ((n % p ^ e) / p ^ i % p) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [hdigits i hi, Nat.choose_self]
  rw [hprod1, Nat.cast_one] at hmod
  intro hdvd
  have h0 : (n.choose (n % p ^ e) : ℤ) ≡ 0 [ZMOD p] := by
    rw [Int.modEq_zero_iff_dvd]
    exact_mod_cast hdvd
  have h10 : (1 : ℤ) ≡ 0 [ZMOD p] := hmod.symm.trans h0
  rw [Int.modEq_zero_iff_dvd] at h10
  have hp1 : p ∣ 1 := by exact_mod_cast h10
  exact hp.not_dvd_one hp1

/-- Conversely, if `p` is prime, `p ^ e ∣ n`, and `0 < k < p ^ e`, then `p ∣ n.choose k`. -/
theorem dvd_choose_of_pow_dvd {p e n k : ℕ} (hp : p.Prime)
    (hdvd : p ^ e ∣ n) (hk0 : 0 < k) (hkl : k < p ^ e) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : n.choose k ≡
      (n / p ^ e).choose (k / p ^ e) *
        ∏ i ∈ Finset.range e, (n / p ^ i % p).choose (k / p ^ i % p) [ZMOD p] :=
    Choose.choose_modEq_choose_mul_prod_range_choose e
  have hex : ∃ i ∈ Finset.range e, 0 < k / p ^ i % p := by
    by_contra hall
    push Not at hall
    have hzero : ∀ m ≤ e, k % p ^ m = 0 := by
      intro m hm
      induction m with
      | zero => rw [pow_zero, Nat.mod_one]
      | succ m ih =>
        have hm' : m < e := hm
        have hdigit : k / p ^ m % p = 0 :=
          Nat.eq_zero_of_le_zero (hall m (Finset.mem_range.mpr hm'))
        have hmodm : k % p ^ m = 0 := ih (Nat.le_of_lt hm')
        rw [pow_succ, Nat.mod_mul, hmodm, zero_add, hdigit, mul_zero]
    have hke : k % p ^ e = 0 := hzero e le_rfl
    rw [Nat.mod_eq_of_lt hkl] at hke
    omega
  obtain ⟨i, hi, hki⟩ := hex
  have hni : n / p ^ i % p = 0 := by
    rw [Finset.mem_range] at hi
    have hpow : p ^ (i + 1) ∣ n := dvd_trans (pow_dvd_pow p hi) hdvd
    rw [pow_succ] at hpow
    rw [← Nat.dvd_iff_mod_eq_zero]
    rcases hpow with ⟨m, rfl⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
    exact dvd_mul_right p m
  have hprod0 : ∏ j ∈ Finset.range e, (n / p ^ j % p).choose (k / p ^ j % p) = 0 :=
    Finset.prod_eq_zero hi (by rw [hni]; exact Nat.choose_eq_zero_of_lt hki)
  rw [hprod0, Nat.cast_zero, mul_zero] at hmod
  rw [Int.modEq_zero_iff_dvd] at hmod
  exact_mod_cast hmod

/-- Over a commutative ring `R` of prime characteristic `p`, `hasseDeriv k g = 0` for all
`0 < k < p ^ e` if and only if `g.coeff n = 0` for every `n` not divisible by `p ^ e`. -/
theorem forall_hasseDeriv_eq_zero_iff_coeff_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (e : ℕ) (g : Polynomial R) :
    (∀ k : ℕ, 0 < k → k < p ^ e → Polynomial.hasseDeriv k g = 0) ↔
      ∀ n : ℕ, ¬ p ^ e ∣ n → g.coeff n = 0 := by
  constructor
  · intro h n hndvd
    set k := n % p ^ e
    have hkl : k < p ^ e := Nat.mod_lt n (pow_pos hp.pos e)
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hD := congrArg (fun q : Polynomial R ↦ q.coeff (n - k)) (h k hk0 hkl)
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero] at hD
    have hkn : n - k + k = n := Nat.sub_add_cancel (Nat.mod_le n (p ^ e))
    rw [hkn] at hD
    have hndvd_c : ¬ p ∣ n.choose k := not_dvd_choose_mod_pow hp
    have hcop : Nat.Coprime (n.choose k) p := (hp.coprime_iff_not_dvd.mpr hndvd_c).symm
    have hbez := Nat.gcd_eq_gcd_ab (n.choose k) p
    rw [hcop.gcd_eq_one] at hbez
    have hcast : ((n.choose k : R) * (Nat.gcdA (n.choose k) p : R)) = 1 := by
      have h1 := congrArg (Int.cast (R := R)) hbez
      push_cast at h1
      have hp0 : (p : R) = 0 := CharP.cast_eq_zero R p
      rw [hp0, zero_mul, add_zero] at h1
      exact h1.symm
    have hmul : ((n.choose k : R) * g.coeff n) * (Nat.gcdA (n.choose k) p : R) = 0 := by
      rw [hD, zero_mul]
    calc g.coeff n = 1 * g.coeff n := (one_mul _).symm
      _ = ((n.choose k : R) * (Nat.gcdA (n.choose k) p : R)) * g.coeff n := by rw [hcast]
      _ = ((n.choose k : R) * g.coeff n) * (Nat.gcdA (n.choose k) p : R) := by ring
      _ = 0 := hmul
  · intro h k hk0 hkl
    ext m
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
    by_cases hdvd : p ^ e ∣ m + k
    · have hpc : p ∣ (m + k).choose k := dvd_choose_of_pow_dvd hp hdvd hk0 hkl
      rcases hpc with ⟨r, hr⟩
      rw [hr, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_mul]
    · rw [h (m + k) hdvd, mul_zero]

/-- Over a finite field `F` of characteristic `p`, a polynomial `g : Polynomial F` is a `(p^e)`-th
power if and only if `hasseDeriv k g = 0` for all `0 < k < p ^ e`. -/
theorem exists_pow_iff_forall_hasseDeriv_eq_zero {F : Type*} [Field F] [Finite F]
    (e : ℕ) (g : Polynomial F) :
    (∃ h : Polynomial F, g = h ^ ringChar F ^ e) ↔
      ∀ k : ℕ, 0 < k → k < ringChar F ^ e → Polynomial.hasseDeriv k g = 0 := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  rw [forall_hasseDeriv_eq_zero_iff_coeff_eq_zero hp e g]
  constructor
  · rintro ⟨h, rfl⟩ n hndvd
    rw [← Polynomial.map_iterateFrobenius_expand p h e, Polynomial.coeff_map,
      Polynomial.coeff_expand (pow_pos hp.pos e)]
    rw [ite_eq_right hndvd, map_zero]
  · intro hcoeff
    have hbij : Function.Bijective (iterateFrobenius F p e) :=
      Finite.injective_iff_bijective.mp (iterateFrobenius_inj F p e)
    let φ := Equiv.ofBijective (iterateFrobenius F p e) hbij
    let h : Polynomial F :=
      ∑ j ∈ Finset.range (g.natDegree / p ^ e + 1),
        Polynomial.monomial j (φ.symm (g.coeff (j * p ^ e)))
    refine ⟨h, ?_⟩
    rw [← Polynomial.map_iterateFrobenius_expand p h e]
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_expand (pow_pos hp.pos e)]
    by_cases hdvd : p ^ e ∣ n
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j (pow_pos hp.pos e)]
      have hhj : h.coeff j = φ.symm (g.coeff (j * p ^ e)) := by
        simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hj : j ∈ Finset.range (g.natDegree / p ^ e + 1)
        · rw [Finset.sum_eq_single j (fun b _ hbj ↦ ite_eq_right hbj) (fun h' ↦ absurd hj h'),
            ite_eq_left rfl]
        · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hbj : b = j ↦ hj (hbj ▸ hb))]
          rw [Finset.mem_range, not_lt] at hj
          have hgt : g.natDegree < j * p ^ e :=
            (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          exact (φ.injective (by
            rw [φ.apply_symm_apply]; exact (map_zero (iterateFrobenius F p e)).symm)).symm
      rw [hhj, mul_comm (p ^ e) j]
      exact (φ.apply_symm_apply _).symm
    · rw [ite_eq_right hdvd, map_zero]
      exact hcoeff n hdvd

/-- Over any commutative ring `R` of prime characteristic `p`, `hasseDeriv k g = 0` for all
`0 < k < p ^ e` iff `g` lies in the range of `Polynomial.expand R (p ^ e)`. -/
theorem forall_hasseDeriv_eq_zero_iff_exists_expand {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (e : ℕ) (g : Polynomial R) :
    (∀ k : ℕ, 0 < k → k < p ^ e → Polynomial.hasseDeriv k g = 0) ↔
      ∃ h : Polynomial R, g = Polynomial.expand R (p ^ e) h := by
  rw [forall_hasseDeriv_eq_zero_iff_coeff_eq_zero hp e g]
  constructor
  · intro hcoeff
    let h : Polynomial R :=
      ∑ j ∈ Finset.range (g.natDegree / p ^ e + 1),
        Polynomial.monomial j (g.coeff (j * p ^ e))
    refine ⟨h, by
      ext n
      rw [Polynomial.coeff_expand (pow_pos hp.pos e)]
      by_cases hdvd : p ^ e ∣ n
      · rw [ite_eq_left hdvd]; rcases hdvd with ⟨j, rfl⟩
        rw [Nat.mul_div_cancel_left j (pow_pos hp.pos e)]
        simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases hj : j ∈ Finset.range (g.natDegree / p ^ e + 1)
        · rw [Finset.sum_eq_single j (fun b _ hbj ↦ ite_eq_right hbj) (fun h' ↦ absurd hj h'),
            ite_eq_left rfl, mul_comm]
        · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hbj : b = j ↦ hj (hbj ▸ hb))]
          rw [Finset.mem_range, not_lt] at hj
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp (by omega))
      · rw [ite_eq_right hdvd]; exact hcoeff n hdvd⟩
  · rintro ⟨h, rfl⟩ n hndvd
    rw [Polynomial.coeff_expand (pow_pos hp.pos e), ite_eq_right hndvd]

end HassePow

/-! ### 4. The Non-Direction Polynomial and Rédei Decomposition -/

section RedeiDecomposition

variable {F : Type*} [Field F] [Finite F]

/-- The monic polynomial in `F[Y]` whose simple roots are the non-directions of `f`:
`nonDirectionPoly f = ∏ d ∈ Finset.univ.filter (· ∉ directionSet f), (Y - C d)`. -/
noncomputable def nonDirectionPoly (f : F → F) : Polynomial F :=
  let _ := Fintype.ofFinite F
  let _ := Classical.decPred (· ∈ directionSet f)
  ∏ d ∈ Finset.univ.filter (fun d : F ↦ d ∉ directionSet f), (Polynomial.X - Polynomial.C d)

/-- Definitional unfolding of `FiniteField.nonDirectionPoly`. -/
theorem nonDirectionPoly_def (f : F → F) :
    nonDirectionPoly f =
      let _ := Fintype.ofFinite F
      let _ := Classical.decPred (· ∈ directionSet f)
      ∏ d ∈ Finset.univ.filter (fun d : F ↦ d ∉ directionSet f), (Polynomial.X - Polynomial.C d) :=
  rfl

/-- `nonDirectionPoly f` is monic. -/
theorem monic_nonDirectionPoly (f : F → F) : (nonDirectionPoly f).Monic := by
  classical
  let _ := Fintype.ofFinite F
  exact Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.monic_X_sub_C d

/-- `nonDirectionPoly f` is nonzero. -/
theorem nonDirectionPoly_ne_zero (f : F → F) : nonDirectionPoly f ≠ 0 :=
  (monic_nonDirectionPoly f).ne_zero

/-- The degree of `nonDirectionPoly f` is `Nat.card F - (directionSet f).ncard`. -/
theorem natDegree_nonDirectionPoly (f : F → F) :
    (nonDirectionPoly f).natDegree = Nat.card F - (directionSet f).ncard := by
  classical
  let _ := Fintype.ofFinite F
  rw [nonDirectionPoly, Polynomial.natDegree_prod_of_monic _ _ fun d _ ↦ Polynomial.monic_X_sub_C d]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (p := fun d : F ↦ d ∈ directionSet f)
  rw [Finset.card_univ] at hcompl
  have hncard : (Finset.univ.filter fun d : F ↦ d ∈ directionSet f).card =
      (directionSet f).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [Nat.card_eq_fintype_card]; omega

/-- Evaluating `nonDirectionPoly f` at `d : F` vanishes iff `d ∉ directionSet f`. -/
@[simp, grind =]
theorem eval_nonDirectionPoly_eq_zero_iff (f : F → F) (d : F) :
    (nonDirectionPoly f).eval d = 0 ↔ d ∉ directionSet f := by
  classical
  let _ := Fintype.ofFinite F
  rw [nonDirectionPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- If `d ∈ directionSet f`, then `(nonDirectionPoly f).eval d ≠ 0`. -/
theorem eval_nonDirectionPoly_ne_zero {f : F → F} {d : F} (hd : d ∈ directionSet f) :
    (nonDirectionPoly f).eval d ≠ 0 :=
  fun h ↦ (eval_nonDirectionPoly_eq_zero_iff f d).mp h hd

/-- A polynomial `P ∈ F[Y]` is divisible by `nonDirectionPoly f` iff `P.eval d = 0` for all
`d ∉ directionSet f`. -/
theorem nonDirectionPoly_dvd_iff (f : F → F) (P : Polynomial F) :
    nonDirectionPoly f ∣ P ↔ ∀ d : F, d ∉ directionSet f → P.eval d = 0 := by
  classical
  let _ := Fintype.ofFinite F
  constructor
  · rintro ⟨Q, rfl⟩ d hd
    rw [Polynomial.eval_mul, (eval_nonDirectionPoly_eq_zero_iff f d).mpr hd, zero_mul]
  · intro h
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
      (fun d hd ↦ by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        exact h d (Finset.mem_filter.mp hd).2)

omit [Finite F] in
/-- Helper: `∏ a ∈ s, (X - C (C (f a) - C a * Y))` and `∏ a ∈ s, (X + C (C a * Y))` have the same
leading homogeneous part of total degree `s.card`. -/
private lemma coeff_sub_homogeneous_natDegree_lt {s : Finset F} (f : F → F) :
    ∀ i : ℕ, ((∏ a ∈ s, (Polynomial.X - Polynomial.C (Polynomial.C (f a) -
      Polynomial.C a * Polynomial.X))).coeff i -
      (∏ a ∈ s, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X))).coeff i).natDegree <
      s.card - i ∨
      ((∏ a ∈ s, (Polynomial.X - Polynomial.C (Polynomial.C (f a) -
        Polynomial.C a * Polynomial.X))).coeff i -
        (∏ a ∈ s, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X))).coeff i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; right; simp
  | @insert a s ha ih =>
    intro i
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ b ∈ s, (Polynomial.X - Polynomial.C (Polynomial.C (f b) -
      Polynomial.C b * Polynomial.X))
    set Q := ∏ b ∈ s, (Polynomial.X + Polynomial.C (Polynomial.C b * Polynomial.X))
    have hsplit :
        ((Polynomial.X - Polynomial.C (Polynomial.C (f a) - Polynomial.C a * Polynomial.X)) * P -
         (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) * Q) =
        Polynomial.X * (P - Q) + Polynomial.C (Polynomial.C a * Polynomial.X) * (P - Q) -
        Polynomial.C (Polynomial.C (f a)) * P := by simp only [map_sub]; ring
    rw [← Polynomial.coeff_sub, hsplit, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hadd : ∀ p q : Polynomial F,
        (p.natDegree < s.card + 1 - i ∨ p = 0) → (q.natDegree < s.card + 1 - i ∨ q = 0) →
        ((p + q).natDegree < s.card + 1 - i ∨ p + q = 0) := by
      intro p q hp hq; by_cases h : p + q = 0
      · exact Or.inr h
      · left; rcases hp with hp | rfl <;> rcases hq with hq | rfl
        · exact (Polynomial.natDegree_add_le p q).trans_lt (max_lt hp hq)
        · simpa using hp
        · simpa using hq
        · simp at h
    have hsub : ∀ p q : Polynomial F,
        (p.natDegree < s.card + 1 - i ∨ p = 0) → (q.natDegree < s.card + 1 - i ∨ q = 0) →
        ((p - q).natDegree < s.card + 1 - i ∨ p - q = 0) := fun p q hp hq ↦ by
      rw [sub_eq_add_neg]; exact hadd p (-q) hp (hq.imp (by simp) (by rintro rfl; simp))
    refine hsub _ _ (hadd _ _ ?_ ?_) ?_
    · cases i with
      | zero => right; simp
      | succ k =>
        rw [Polynomial.coeff_X_mul, Nat.add_sub_add_right, Polynomial.coeff_sub]; exact ih k
    · by_cases h0 : (P - Q).coeff i = 0
      · right; rw [h0, mul_zero]
      · by_cases ha0 : a = 0
        · right; simp [ha0]
        · rcases ih i with hlt | heq
          · rw [← Polynomial.coeff_sub] at hlt; left
            have h1 : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
              rw [Polynomial.natDegree_C_mul ha0, Polynomial.natDegree_X]
            have h2 : Polynomial.C a * Polynomial.X ≠ 0 := fun h ↦
              ha0 (by simpa using congrArg (fun p : Polynomial F ↦ p.coeff 1) h)
            rw [Polynomial.natDegree_mul h2 h0, h1]; omega
          · rw [← Polynomial.coeff_sub] at heq; exact absurd heq h0
    · by_cases h0 : P.coeff i = 0
      · right; simp [h0]
      · by_cases hfa : f a = 0
        · right; simp [hfa]
        · have hi : i ≤ s.card := by
            by_contra hgt
            have hPdeg : P.natDegree ≤ s.card := by
              refine (Polynomial.natDegree_prod_le _ _).trans ?_
              have : ∀ b ∈ s, (Polynomial.X - Polynomial.C (Polynomial.C (f b) -
                  Polynomial.C b * Polynomial.X)).natDegree = 1 :=
                fun b _ ↦ Polynomial.natDegree_X_sub_C _
              rw [Finset.sum_congr rfl this]; simp
            exact h0 (Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt (not_le.mp hgt)))
          left; rw [Polynomial.natDegree_C_mul hfa]
          have hle : (P.coeff i).natDegree ≤ s.card - i := natDegree_coeff_prod_linear_le s f i
          omega

/-- Over a finite field `F` of cardinality `q`, `∏ a : F, (X + C (C a * Y)) = X^q - C(Y^(q-1)) X`.
-/
private lemma prod_X_add_C_mul_Y :
    let _ := Fintype.ofFinite F
    (∏ a : F, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) : (Polynomial F)[X]) =
      Polynomial.X ^ Nat.card F -
        Polynomial.C (Polynomial.X ^ (Nat.card F - 1)) * Polynomial.X := by
  classical
  let _ := Fintype.ofFinite F
  dsimp only
  have hq_pos : 0 < Nat.card F := Nat.card_pos
  have hq2 : 2 ≤ Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hdeg_lin : ∀ (s : Finset F),
      (∏ b ∈ s, (Polynomial.X + Polynomial.C b : Polynomial F)).natDegree ≤ s.card := by
    intro s
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have : ∀ b ∈ s, (Polynomial.X + Polynomial.C b : Polynomial F).natDegree = 1 := fun b _ ↦ by
      rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl this]; simp
  have hsplit :
      (∏ a : F, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) : (Polynomial F)[X]) =
      Polynomial.X * ∏ a ∈ (Finset.univ : Finset F).erase 0,
        (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : F))]; simp
  have hprod_F :
      (∏ a ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X + Polynomial.C a) : Polynomial F) =
      Polynomial.X ^ (Nat.card F - 1) - 1 := by
    have h1 : (∏ a : F, (Polynomial.X + Polynomial.C a) : Polynomial F) =
        Polynomial.X ^ Nat.card F - Polynomial.X := by
      have hbij : (∏ a : F, (Polynomial.X + Polynomial.C a) : Polynomial F) =
          ∏ a : F, (Polynomial.X - Polynomial.C a) :=
        Fintype.prod_equiv (Equiv.neg F) _ _ fun a ↦ by simp [sub_eq_add_neg]
      rw [hbij, prod_X_sub_C_eq_X_pow_natCard_sub_X]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : F))] at h1
    simp only [map_zero, add_zero] at h1
    have hfac : (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial F) =
        Polynomial.X * (Polynomial.X ^ (Nat.card F - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq_pos]
    rw [hfac] at h1; exact mul_left_cancel₀ Polynomial.X_ne_zero h1
  have hhom : ∀ (s : Finset F) (i : ℕ),
      (∏ a ∈ s, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) :
        (Polynomial F)[X]).coeff i =
      Polynomial.C ((∏ a ∈ s, (Polynomial.X + Polynomial.C a) : Polynomial F).coeff i) *
        Polynomial.X ^ (s.card - i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; cases i <;> simp [Polynomial.coeff_one]
    | @insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      by_cases hi : i ≤ s.card + 1
      · cases i with
        | zero =>
          rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, zero_add, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ih 0, Nat.sub_zero,
            Nat.sub_zero, Polynomial.C_mul, pow_succ]; ring
        | succ k =>
          rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul, ih k, ih (k + 1), Nat.add_sub_add_right]
          by_cases hks : k + 1 ≤ s.card
          · rw [show s.card - k = (s.card - (k + 1)) + 1 by omega, pow_succ,
              Polynomial.C_add, Polynomial.C_mul]; ring
          · have hzero : (∏ b ∈ s, (Polynomial.X + Polynomial.C b) : Polynomial F).coeff (k + 1)
                = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
                  ((hdeg_lin s).trans_lt (by omega))
            rw [hzero, map_zero, zero_mul, mul_zero, add_zero, show k = s.card by omega,
              Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero, mul_one]
      · have hdeg1 : ((Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) *
            ∏ b ∈ s, (Polynomial.X + Polynomial.C (Polynomial.C b * Polynomial.X)) :
            (Polynomial F)[X]).natDegree ≤ s.card + 1 := by
          rw [← Finset.prod_insert (f := fun b : F ↦
            (Polynomial.X + Polynomial.C (Polynomial.C b * Polynomial.X) : (Polynomial F)[X])) ha]
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have : ∀ b ∈ insert a s, (Polynomial.X + Polynomial.C (Polynomial.C b * Polynomial.X) :
              (Polynomial F)[X]).natDegree = 1 := fun b _ ↦ by
            rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.natDegree_X_sub_C _
          rw [Finset.sum_congr rfl this]; simp [Finset.card_insert_of_notMem ha]
        have hdeg2 : ((Polynomial.X + Polynomial.C a) *
            ∏ b ∈ s, (Polynomial.X + Polynomial.C b) : Polynomial F).natDegree ≤ s.card + 1 := by
          rw [← Finset.prod_insert (f := fun b : F ↦ (Polynomial.X + Polynomial.C b :
            Polynomial F)) ha]
          exact (hdeg_lin (insert a s)).trans (by simp [Finset.card_insert_of_notMem ha])
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < i),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < i), map_zero, zero_mul]
  have hnz :
      (∏ a ∈ (Finset.univ : Finset F).erase 0,
        (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) : (Polynomial F)[X]) =
      Polynomial.X ^ (Nat.card F - 1) - Polynomial.C (Polynomial.X ^ (Nat.card F - 1)) := by
    ext i
    rw [hhom, hprod_F, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hq1_ne : Nat.card F - 1 ≠ 0 := by omega
    rw [Nat.card_eq_fintype_card] at hq1_ne
    by_cases hiq : i = Fintype.card F - 1
    · subst hiq; simp [hq1_ne]
    · by_cases hi0 : i = 0
      · subst hi0; simp [hq1_ne.symm]
      · simp [hiq, hi0]
  rw [hsplit, hnz, mul_sub, ← pow_succ', Nat.sub_add_cancel hq_pos, mul_comm Polynomial.X]

/-- Strict `Y`-degree bound on intermediate coefficients of `redeiPoly f`: for `2 ≤ i < Nat.card F`,
`((redeiPoly f).coeff i).natDegree < Nat.card F - i`. -/
theorem natDegree_coeff_redeiPoly_lt (f : F → F) {i : ℕ} (hi2 : 2 ≤ i) (hiq : i < Nat.card F) :
    ((redeiPoly f).coeff i).natDegree < Nat.card F - i := by
  let _ := Fintype.ofFinite F
  have hhom := prod_X_add_C_mul_Y (F := F)
  have hhom_zero :
      (∏ a : F, (Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X)) :
        (Polynomial F)[X]).coeff i = 0 := by
    rw [hhom, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
    rw [ite_eq_right (Nat.ne_of_lt hiq), ite_eq_right (show i ≠ 1 by omega), sub_self]
  have hdiff := coeff_sub_homogeneous_natDegree_lt (s := (Finset.univ : Finset F)) f i
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← redeiPoly_def, hhom_zero, sub_zero] at hdiff
  rcases hdiff with hlt | hzero
  · exact hlt
  · rw [hzero, Polynomial.natDegree_zero]; omega

/-- **BBBSSz / Ball Rédei Decomposition**: there exists `R : (Polynomial F)[X]` such that
`redeiPoly f = X ^ Nat.card F - X + C (nonDirectionPoly f) * R`, with
`(R.coeff i).natDegree ≤ (directionSet f).ncard - i` for all `i`,
`(R.coeff i).natDegree ≤ (directionSet f).ncard - 1 - i` for all `2 ≤ i`, and
`R.coeff i = 0` for all `i > (directionSet f).ncard` as well as all
`i ≥ max 2 (directionSet f).ncard`. -/
theorem exists_redeiPoly_decomposition (f : F → F) :
    ∃ R : (Polynomial F)[X],
      redeiPoly f =
        Polynomial.X ^ Nat.card F - Polynomial.X + Polynomial.C (nonDirectionPoly f) * R ∧
      (∀ i : ℕ, (R.coeff i).natDegree ≤ (directionSet f).ncard - i) ∧
      (∀ i : ℕ, (directionSet f).ncard < i → R.coeff i = 0) ∧
      (∀ i : ℕ, 2 ≤ i → (R.coeff i).natDegree ≤ (directionSet f).ncard - 1 - i) ∧
      (∀ i : ℕ, 2 ≤ i → (directionSet f).ncard ≤ i → R.coeff i = 0) := by
  classical
  let _ := Fintype.ofFinite F
  set q := Nat.card F; set N := (directionSet f).ncard; set M := nonDirectionPoly f
  set D : (Polynomial F)[X] := redeiPoly f - (Polynomial.X ^ q - Polynomial.X)
  have hMdeg : M.natDegree = q - N := natDegree_nonDirectionPoly f
  have hMne : M ≠ 0 := nonDirectionPoly_ne_zero f
  have hq1 : 1 < q := by
    change 1 < Nat.card F; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hNle : N ≤ q := by
    have := Set.ncard_le_ncard (Set.subset_univ (directionSet f)) (Set.toFinite _)
    rwa [Set.ncard_univ] at this
  have hD_dvd : ∀ i : ℕ, M ∣ D.coeff i := fun i ↦ (nonDirectionPoly_dvd_iff f _).mpr fun d hd ↦ by
    have hev : evalY d D = 0 := by
      simp only [D, map_sub, map_pow, evalY_X]
      rw [(notMem_directionSet_iff_evalY_redeiPoly f d).mp hd]; exact sub_self _
    simpa [coeff_evalY] using congrArg (fun p : Polynomial F ↦ p.coeff i) hev
  have hD_deg : ∀ i : ℕ, (D.coeff i).natDegree ≤ q - i := fun i ↦ by
    have h1 : (D.coeff i).natDegree ≤ max ((redeiPoly f).coeff i).natDegree
        ((Polynomial.X ^ q - Polynomial.X : (Polynomial F)[X]).coeff i).natDegree := by
      rw [show D.coeff i = (redeiPoly f).coeff i -
          (Polynomial.X ^ q - Polynomial.X : (Polynomial F)[X]).coeff i by simp [D]]
      exact Polynomial.natDegree_sub_le _ _
    refine h1.trans (max_le (natDegree_coeff_redeiPoly_le f i) ?_)
    have h2 : ((Polynomial.X ^ q - Polynomial.X : (Polynomial F)[X]).coeff i).natDegree = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]; split_ifs <;> simp
    rw [h2]; exact Nat.zero_le _
  have hD_q : ∀ i : ℕ, q ≤ i → D.coeff i = 0 := fun i hi ↦ by
    have hdegH : (redeiPoly f).natDegree = q := natDegree_redeiPoly f
    by_cases heq : i = q
    · subst heq
      have hlead : (redeiPoly f).coeff q = 1 := by
        rw [← hdegH]; exact (monic_redeiPoly f).leadingCoeff
      simp [D, hlead, Polynomial.coeff_X, show (1 : ℕ) ≠ q by omega]
    · have hgt : q < i := lt_of_le_of_ne hi (Ne.symm heq)
      have hH0 : (redeiPoly f).coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdegH.symm ▸ hgt)
      simp [D, hH0, Polynomial.coeff_X_pow, Polynomial.coeff_X, Nat.ne_of_gt hgt,
        show (1 : ℕ) ≠ i by omega]
  choose r hr using hD_dvd
  let R : (Polynomial F)[X] := ∑ i ∈ Finset.range q, Polynomial.monomial i (r i)
  have hR_coeff : ∀ i : ℕ, R.coeff i = if i < q then r i else 0 := fun i ↦ by
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hi : i < q
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; exact ite_eq_right hji
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · rw [ite_eq_right hi, Finset.sum_eq_zero]
      exact fun j hj ↦ ite_eq_right fun hji : j = i ↦ hi (hji ▸ Finset.mem_range.mp hj)
  have hCR : Polynomial.C M * R = D := by
    ext i
    rw [Polynomial.coeff_C_mul, hR_coeff]
    by_cases hi : i < q
    · rw [ite_eq_left hi, ← hr i]
    · rw [ite_eq_right hi, mul_zero, hD_q i (not_lt.mp hi)]
  have hR_zero : ∀ i : ℕ, N < i → R.coeff i = 0 := fun i hi ↦ by
    by_contra hRi
    have hiq : i < q := by by_contra hge; exact hRi (by rw [hR_coeff, ite_eq_right hge])
    have hprod : D.coeff i = M * R.coeff i := by rw [← hCR, Polynomial.coeff_C_mul]
    have hle := hD_deg i
    rw [hprod, Polynomial.natDegree_mul hMne hRi, hMdeg] at hle; omega
  have hR_deg : ∀ i : ℕ, (R.coeff i).natDegree ≤ N - i := fun i ↦ by
    by_cases hRi : R.coeff i = 0
    · simp [hRi]
    · have hiN : i ≤ N := by by_contra hgt; exact hRi (hR_zero i (not_le.mp hgt))
      have hprod : D.coeff i = M * R.coeff i := by rw [← hCR, Polynomial.coeff_C_mul]
      have hle := hD_deg i
      rw [hprod, Polynomial.natDegree_mul hMne hRi, hMdeg] at hle; omega
  have hsharp : ∀ i : ℕ, 2 ≤ i → (R.coeff i).natDegree ≤ N - 1 - i ∧ (N ≤ i → R.coeff i = 0) := by
    intro i hi2
    by_cases hRi : R.coeff i = 0
    · exact ⟨by simp [hRi], fun _ ↦ hRi⟩
    · have hiN : i ≤ N := by by_contra hgt; exact hRi (hR_zero i (not_le.mp hgt))
      have hiq : i < q := by by_contra hge; exact hRi (by rw [hR_coeff, ite_eq_right hge])
      have hH_eq : (redeiPoly f).coeff i = M * R.coeff i := by
        have hprod : D.coeff i = M * R.coeff i := by rw [← hCR, Polynomial.coeff_C_mul]
        rw [← hprod, show D.coeff i = (redeiPoly f).coeff i -
            (Polynomial.X ^ q - Polynomial.X : (Polynomial F)[X]).coeff i by simp [D],
          Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          ite_eq_right (Nat.ne_of_lt hiq), ite_eq_right (show (1 : ℕ) ≠ i by omega)]
        simp
      have hlt := natDegree_coeff_redeiPoly_lt f hi2 hiq
      rw [hH_eq, Polynomial.natDegree_mul hMne hRi, hMdeg] at hlt
      exact ⟨by omega, fun _ ↦ by omega⟩
  exact ⟨R, by linear_combination -hCR, hR_deg, hR_zero,
    fun i hi2 ↦ (hsharp i hi2).1, fun i hi2 hle ↦ (hsharp i hi2).2 hle⟩

/-- For `1 < k < Nat.card F`, the `k`-th Hasse derivative of `X ^ Nat.card F - X` vanishes over
any `F`-algebra `R`. -/
theorem hasseDeriv_X_pow_natCard_sub_X {R : Type*} [CommRing R] [Nontrivial R] [Algebra F R]
    {k : ℕ} (hk1 : 1 < k) (hkq : k < Nat.card F) :
    Polynomial.hasseDeriv k (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial R) = 0 := by
  let _ := Fintype.ofFinite F
  obtain ⟨h, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : CharP R (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F R).injective (ringChar F)
  have hq : Nat.card F = ringChar F ^ (h : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard
  rw [map_sub, Polynomial.hasseDeriv_X k hk1, sub_zero, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.hasseDeriv_monomial]
  have hdvd : ringChar F ∣ (Nat.card F).choose k := by
    rw [hq]; exact dvd_choose_of_pow_dvd hp dvd_rfl (by omega) (by rwa [← hq])
  rcases hdvd with ⟨m, hm⟩
  rw [hm, Nat.cast_mul, CharP.cast_eq_zero R (ringChar F), zero_mul, zero_mul,
    Polynomial.monomial_zero_right]

/-- The first Hasse derivative (ordinary derivative) of `X ^ Nat.card F - X` is `-1`. -/
theorem hasseDeriv_one_X_pow_natCard_sub_X {R : Type*} [CommRing R] [Algebra F R] :
    Polynomial.hasseDeriv 1 (Polynomial.X ^ Nat.card F - Polynomial.X : Polynomial R) = -1 := by
  let _ := Fintype.ofFinite F
  have hchar : (Fintype.card F : R) = 0 := by
    rw [← map_natCast (algebraMap F R), FiniteField.cast_card_eq_zero F, map_zero]
  rw [Polynomial.hasseDeriv_one', map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
    Nat.card_eq_fintype_card, hchar, map_zero, zero_mul, zero_sub]

end RedeiDecomposition

end FiniteField
