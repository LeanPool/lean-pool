/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GaussCyclotomy.Examples
public import LeanPool.GaussCyclotomy.RealPeriods
public import LeanPool.GaussCyclotomy.Resolvents
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The division of the circle by square roots

C. F. Gauss, *Disquisitiones Arithmeticae* (1801), section VII, arts. 365 and 366, in *Werke* I
(Göttingen, 1863), pp. 461–463; P. L. Wantzel (1837) for the necessity of the condition.

`Constructible x` says that the real number `x` is found from the rational numbers by the four
operations and square roots, and `Quad z` that the complex number `z` is found by the four
operations and quadratic equations. The cosine of the `N`-th part of the circle is constructible if
and only if the number of the numbers below `N` and prime to it is a power of `2`
(`constructible_iff`). `Polygon.lean` shows that this is the notion of ruler and compass.

* The condition is sufficient: the group of automorphisms has a chain of subgroups of index `2`,
  which corresponds to Gauss's chain of periods (`quad_of_galois`).
* It is necessary: each square root multiplies the degree of the field by `1` or `2`
  (`Quad.degree`). Gauss writes that he can prove this with all rigour, but that the limits of his
  work do not allow him to give the proof.

The expression of `cos (2 π / 17)` with square roots (`cos_17`, art. 365) is obtained from the
equations of Gauss's periods in `Examples.lean`. Art. 366 has a list of the `38` numbers `N` below
`300` (`list_366`).
-/

@[expose] public section

namespace GaussCyclotomy

open Finset

/-! ### Art. 365: the primes `2 ^ m + 1` -/

/-! ### Square roots -/

/-- The complex numbers which can be found from the rational numbers by the four operations and by
quadratic equations. -/
inductive Quad : ℂ → Prop
  | rat (q : ℚ) : Quad q
  | add {x y : ℂ} : Quad x → Quad y → Quad (x + y)
  | mul {x y : ℂ} : Quad x → Quad y → Quad (x * y)
  | inv {x : ℂ} : Quad x → Quad x⁻¹
  | root {x w : ℂ} : Quad x → w ^ 2 = x → Quad w

/-- The real numbers which can be found from the rational numbers by the four operations and by the
square root of numbers which are not negative. These are the lengths (with their signs) which can be
constructed with ruler and compass from a given unit. -/
inductive Constructible : ℝ → Prop
  | rat (q : ℚ) : Constructible q
  | add {x y : ℝ} : Constructible x → Constructible y → Constructible (x + y)
  | mul {x y : ℝ} : Constructible x → Constructible y → Constructible (x * y)
  | inv {x : ℝ} : Constructible x → Constructible x⁻¹
  | sqrt {x : ℝ} : Constructible x → Constructible √x

theorem Constructible.neg {x : ℝ} (h : Constructible x) : Constructible (-x) := by
  simpa using (Constructible.rat (-1)).mul h

theorem Constructible.sub {x y : ℝ} (h : Constructible x) (h' : Constructible y) :
    Constructible (x - y) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem Constructible.half {x : ℝ} (h : Constructible x) : Constructible (x / 2) := by
  simpa [div_eq_mul_inv] using h.mul (Constructible.rat (2 : ℚ)⁻¹)

theorem Quad.neg {x : ℂ} (h : Quad x) : Quad (-x) := by
  simpa using (Quad.rat (-1)).mul h

theorem Quad.sub {x y : ℂ} (h : Quad x) (h' : Quad y) : Quad (x - y) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem Quad.half {x : ℂ} (h : Quad x) : Quad (x / 2) := by
  simpa [div_eq_mul_inv] using h.mul (Quad.rat (2 : ℚ)⁻¹)

theorem Quad.I : Quad Complex.I :=
  Quad.root (x := -1) (by simpa using Quad.rat (-1)) Complex.I_sq

theorem Constructible.quad {x : ℝ} (h : Constructible x) : Quad (x : ℂ) := by
  induction h with
  | rat q => simpa using Quad.rat q
  | add _ _ h1 h2 => simpa using h1.add h2
  | mul _ _ h1 h2 => simpa using h1.mul h2
  | inv _ h1 => simpa using h1.inv
  | @sqrt x _ h1 =>
    by_cases hx : 0 ≤ x
    · exact Quad.root h1 (by rw [← Complex.ofReal_pow, Real.sq_sqrt hx])
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 hx).le]
      simpa using Quad.rat 0

/-- The real and the imaginary part of a number which is found by quadratic equations are found by
real square roots. -/
theorem Quad.re_im {z : ℂ} (h : Quad z) : Constructible z.re ∧ Constructible z.im := by
  induction h with
  | rat q =>
    have h0 := Constructible.rat 0
    refine ⟨by simpa using Constructible.rat q, by simpa using h0⟩
  | add _ _ h1 h2 => exact ⟨by simpa using h1.1.add h2.1, by simpa using h1.2.add h2.2⟩
  | mul _ _ h1 h2 =>
    rw [Complex.mul_re, Complex.mul_im]
    exact ⟨(h1.1.mul h2.1).sub (h1.2.mul h2.2), (h1.1.mul h2.2).add (h1.2.mul h2.1)⟩
  | @inv x _ h1 =>
    have hN : Constructible (Complex.normSq x)⁻¹ := by
      rw [Complex.normSq_apply]
      exact ((h1.1.mul h1.1).add (h1.2.mul h1.2)).inv
    rw [Complex.inv_re, Complex.inv_im, div_eq_mul_inv, div_eq_mul_inv]
    exact ⟨h1.1.mul hN, h1.2.neg.mul hN⟩
  | @root x w _ hw h1 =>
    have hre : x.re = w.re * w.re - w.im * w.im := by rw [← hw, sq, Complex.mul_re]
    have him : x.im = 2 * (w.re * w.im) := by rw [← hw, sq, Complex.mul_im]; ring
    have hN : Constructible (w.re * w.re + w.im * w.im) := by
      have h2 := ((h1.1.mul h1.1).add (h1.2.mul h1.2)).sqrt
      have h3 : x.re * x.re + x.im * x.im = (w.re * w.re + w.im * w.im) ^ 2 := by
        rw [hre, him]; ring
      rwa [h3, Real.sqrt_sq (by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im])] at h2
    have key (u : ℝ) (hu : Constructible (u * u)) : Constructible u := by
      have h2 := hu.sqrt
      rw [Real.sqrt_mul_self_eq_abs] at h2
      rcases abs_choice u with h3 | h3 <;> rw [h3] at h2
      · exact h2
      · simpa using h2.neg
    constructor
    · apply key
      have h2 := (hN.add h1.1).half
      rw [hre] at h2
      convert h2 using 1
      ring
    · apply key
      have h2 := (hN.sub h1.1).half
      rw [hre] at h2
      convert h2 using 1
      ring

/-- The cosine and the sine of an angle, and the root of unity which belongs to it. -/
theorem quad_exp_iff (θ : ℝ) :
    Quad (Complex.exp (θ * Complex.I)) ↔ Constructible (Real.cos θ) := by
  constructor
  · intro h
    have := h.re_im.1
    rwa [Complex.exp_ofReal_mul_I_re] at this
  · intro h
    have h2 : Quad (Real.sin θ : ℂ) := by
      refine Quad.root (x := ((1 - Real.cos θ * Real.cos θ : ℝ) : ℂ)) ?_ ?_
      · have h3 := ((Constructible.rat 1).sub (h.mul h)).quad
        simpa using h3
      · rw [← Complex.ofReal_pow, Real.sin_sq]; congr 1; ring
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact h.quad.add (h2.mul Quad.I)

/-! ### Art. 365: the division of the circle by quadratic equations -/

/-- If the group of automorphisms of a normal field has `2 ^ k` elements, all the numbers of the
field are found by quadratic equations. -/
theorem quad_of_galois {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ι : L →+* ℂ) {k : ℕ} (hk : Nat.card Gal(L/ℚ) = 2 ^ k) (x : L) : Quad (ι x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have key : ∀ d ≤ k, ∀ H : Subgroup Gal(L/ℚ), Nat.card H = 2 ^ (k - d) →
      ∀ x : L, (∀ σ ∈ H, σ x = x) → Quad (ι x) := by
    intro d
    induction d with
    | zero =>
      intro _ H hH x hx
      have hH' : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hk, Nat.sub_zero])
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1
        ((IsGalois.mem_bot_iff_fixed x).2 fun σ ↦ hx σ (hH' ▸ Subgroup.mem_top σ))
      have : ι (algebraMap ℚ L q) = q := by simp
      rw [this]
      exact Quad.rat q
    | succ d ih =>
      intro hd H hH x hx
      have he : k - (d + 1) + 1 = k - d := by omega
      obtain ⟨H', hH', hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := Gal(L/ℚ)) (p := 2)
        (n := k - (d + 1)) (by rw [hk]; exact pow_dvd_pow 2 (by omega)) hH
      rw [he] at hH'
      -- `H` has index `2` in `H'`
      have hidx : (H.subgroupOf H').index = 2 := by
        have h1 := (H.subgroupOf H').card_mul_index
        have h2 : Nat.card (H.subgroupOf H') = Nat.card H :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
        rw [h2, hH, hH', ← he, pow_succ] at h1
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
      have hmul (a b : Gal(L/ℚ)) (ha : a ∈ H') (hb : b ∈ H') : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := by
        have := Subgroup.mul_mem_iff_of_index_two hidx (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
        simpa [Subgroup.mem_subgroupOf] using this
      obtain ⟨σ, hσ, hσ'⟩ : ∃ σ ∈ H', σ ∉ H := by
        by_contra! hcon
        have : H' = H := le_antisymm hcon hle
        rw [this, hH, ← he, pow_succ] at hH'
        have : 0 < 2 ^ (k - (d + 1)) := by positivity
        omega
      -- the sum and the product of the two conjugates are fixed by `H'`
      have hact (τ : Gal(L/ℚ)) (hτ : τ ∈ H') :
          (τ x = x ∧ τ (σ x) = σ x) ∨ (τ x = σ x ∧ τ (σ x) = x) := by
        have h1 (ρ : Gal(L/ℚ)) (hρ : ρ ∈ H') (hρ' : ρ ∉ H) : ρ x = σ x := by
          have h2 : σ⁻¹ * ρ ∈ H := by
            rw [hmul _ _ (inv_mem hσ) hρ, inv_mem_iff]; tauto
          have h3 := hx _ h2
          rw [AlgEquiv.mul_apply] at h3
          have h4 := congrArg σ h3
          rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h4
        by_cases h : τ ∈ H
        · refine Or.inl ⟨hx τ h, ?_⟩
          rw [← AlgEquiv.mul_apply]
          exact h1 _ (mul_mem hτ hσ) (by rw [hmul _ _ hτ hσ]; tauto)
        · refine Or.inr ⟨h1 τ hτ h, ?_⟩
          rw [← AlgEquiv.mul_apply]
          exact hx _ (by rw [hmul _ _ hτ hσ]; tauto)
      have hs : Quad (ι (x + σ x)) := ih (by omega) H' hH' _ fun τ hτ ↦ by
        rcases hact τ hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [map_add, h1, h2]
        ring
      have hd' : Quad (ι ((x - σ x) ^ 2)) := ih (by omega) H' hH' _ fun τ hτ ↦ by
        rcases hact τ hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [map_pow, map_sub, h1, h2]
        ring
      have hd2 : Quad (ι (x - σ x)) := Quad.root hd' (by rw [map_pow])
      have h1 := (hs.add hd2).half
      convert h1 using 1
      rw [map_add, map_sub]
      ring
  refine key k le_rfl ⊥ (by simp) x fun σ hσ ↦ ?_
  rw [Subgroup.mem_bot.1 hσ]
  rfl

/-- A number which is found by quadratic equations is in a field whose degree over the rational
numbers is a power of `2`. -/
theorem Quad.degree {z : ℂ} (h : Quad z) : ∀ (F : IntermediateField ℚ ℂ) (j : ℕ),
    Module.finrank ℚ F = 2 ^ j →
    ∃ (F' : IntermediateField ℚ ℂ) (j' : ℕ), F ≤ F' ∧ Module.finrank ℚ F' = 2 ^ j' ∧ z ∈ F' := by
  induction h with
  | rat q => exact fun F j hF ↦ ⟨F, j, le_rfl, hF, by simp⟩
  | add _ _ h1 h2 =>
    intro F j hF
    obtain ⟨F1, j1, hle1, hF1, hz1⟩ := h1 F j hF
    obtain ⟨F2, j2, hle2, hF2, hz2⟩ := h2 F1 j1 hF1
    exact ⟨F2, j2, hle1.trans hle2, hF2, add_mem (hle2 hz1) hz2⟩
  | mul _ _ h1 h2 =>
    intro F j hF
    obtain ⟨F1, j1, hle1, hF1, hz1⟩ := h1 F j hF
    obtain ⟨F2, j2, hle2, hF2, hz2⟩ := h2 F1 j1 hF1
    exact ⟨F2, j2, hle1.trans hle2, hF2, mul_mem (hle2 hz1) hz2⟩
  | inv _ h1 =>
    intro F j hF
    obtain ⟨F1, j1, hle1, hF1, hz1⟩ := h1 F j hF
    exact ⟨F1, j1, hle1, hF1, inv_mem hz1⟩
  | @root x w _ hw h1 =>
    intro F j hF
    obtain ⟨F1, j1, hle1, hF1, hz1⟩ := h1 F j hF
    have : FiniteDimensional ℚ F1 := Module.finite_of_finrank_pos (by rw [hF1]; positivity)
    let P : Polynomial F1 := Polynomial.X ^ 2 - Polynomial.C ⟨x, hz1⟩
    have hPm : P.Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have hPw : Polynomial.aeval w P = 0 := by
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [hw]
      exact sub_self x
    have hint : IsIntegral F1 w := ⟨P, hPm, hPw⟩
    have hdeg : (minpoly F1 w).natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd (minpoly.dvd F1 w hPw) hPm.ne_zero
      rwa [Polynomial.natDegree_X_pow_sub_C] at this
    have hpos := minpoly.natDegree_pos hint
    let L := IntermediateField.adjoin F1 {w}
    have hfd : FiniteDimensional F1 L := IntermediateField.adjoin.finiteDimensional hint
    have : Module.Free F1 L := Module.Free.of_divisionRing F1 L
    have hL : Module.finrank ℚ (L.restrictScalars ℚ) = 2 ^ j1 * (minpoly F1 w).natDegree := by
      change Module.finrank ℚ L = _
      rw [← Module.finrank_mul_finrank ℚ F1 L, hF1, IntermediateField.adjoin.finrank hint]
    have hle : F1 ≤ L.restrictScalars ℚ := fun y hy ↦ L.algebraMap_mem ⟨y, hy⟩
    have hmem : w ∈ L.restrictScalars ℚ := IntermediateField.mem_adjoin_simple_self F1 w
    rcases (show (minpoly F1 w).natDegree = 1 ∨ (minpoly F1 w).natDegree = 2 by omega) with h | h
    · exact ⟨_, j1, hle1.trans hle, by rw [hL, h, mul_one], hmem⟩
    · exact ⟨_, j1 + 1, hle1.trans hle, by rw [hL, h, pow_succ], hmem⟩

/-- Arts. 365, 366: the division of the circle into `N` equal parts is possible with ruler and
compass if and only if the number of the numbers below `N` and prime to it is a power of `2`. Gauss
proves that this condition is sufficient; that it is necessary he states, and says that the limits
of his work do not allow him to give the proof. -/
theorem constructible_iff {N : ℕ} (hN : N ≠ 0) :
    Constructible (Real.cos (2 * Real.pi / N)) ↔ ∃ k : ℕ, N.totient = 2 ^ k := by
  have hr := Complex.isPrimitiveRoot_exp N hN
  have e : Complex.exp (2 * Real.pi * Complex.I / N) =
      Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [e] at hr
  have : NeZero N := ⟨hN⟩
  rw [← quad_exp_iff]
  set ζ := Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I)
  have hint : IsIntegral ℚ ζ := (hr.isIntegral (Nat.pos_of_ne_zero hN)).tower_top
  have hmin : (minpoly ℚ ζ).natDegree = N.totient := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hr (Nat.pos_of_ne_zero hN),
      Polynomial.natDegree_cyclotomic]
  constructor
  · intro h
    obtain ⟨F, j, -, hF, hz⟩ := h.degree ⊥ 0 (by rw [IntermediateField.finrank_bot, pow_zero])
    have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (by rw [hF]; positivity)
    have h1 : (minpoly ℚ (⟨ζ, hz⟩ : F)).natDegree ∣ Module.finrank ℚ F :=
      minpoly.degree_dvd (IsIntegral.of_finite ℚ _)
    have h2 : minpoly ℚ (⟨ζ, hz⟩ : F) = minpoly ℚ ζ :=
      (minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨ζ, hz⟩ : F)).symm
    rw [h2, hmin, hF] at h1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    have hc : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
      hr.intermediateField_adjoin_isCyclotomicExtension ℚ
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
      IntermediateField.adjoin.finiteDimensional hint
    have : IsGalois ℚ (IntermediateField.adjoin ℚ {ζ}) := IsCyclotomicExtension.isGalois {N} ℚ _
    have hcard : Nat.card Gal(IntermediateField.adjoin ℚ {ζ}/ℚ) = 2 ^ k := by
      rw [IsGalois.card_aut_eq_finrank, IntermediateField.adjoin.finrank hint, hmin, hk]
    exact quad_of_galois (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ) hcard
      ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩

/-! ### Art. 366: the numbers `N` -/

/-- Art. 366: the number of the numbers below `N` and prime to it is a power of `2` if and only if
`N` contains no odd prime factor which is not of the form `2 ^ m + 1`, and none of this form more
than once. -/
theorem totient_pow_two_iff {N : ℕ} (hN : N ≠ 0) :
    (∃ k : ℕ, N.totient = 2 ^ k) ↔
      ∀ p : ℕ, p.Prime → p ∣ N → p ≠ 2 → (∃ m : ℕ, p = 2 ^ m + 1) ∧ ¬ p ^ 2 ∣ N := by
  have pow_iff (a : ℕ) : (∃ k : ℕ, a = 2 ^ k) ↔ ∃ k : ℕ, a ∣ 2 ^ k :=
    ⟨fun ⟨k, h⟩ ↦ ⟨k, h ▸ dvd_rfl⟩, fun ⟨k, h⟩ ↦ by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
      exact ⟨j, hj⟩⟩
  constructor
  · rintro ⟨k, hk⟩ p hp hpN hp2
    constructor
    · have h1 : p - 1 ∣ 2 ^ k := by
        rw [← hk, ← Nat.totient_prime hp]; exact Nat.totient_dvd_of_dvd hpN
      obtain ⟨m, hm⟩ := (pow_iff _).2 ⟨k, h1⟩
      exact ⟨m, by have := hp.two_le; omega⟩
    · intro h2
      have h1 : p ∣ 2 ^ k := by
        rw [← hk]
        refine dvd_trans ?_ (Nat.totient_dvd_of_dvd h2)
        rw [Nat.totient_prime_pow hp two_pos]
        simp
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h1))
  · intro h
    rw [Nat.totient_eq_prod_factorization hN, Finsupp.prod]
    refine prod_induction _ (fun a ↦ ∃ k : ℕ, a = 2 ^ k) ?_ ⟨0, rfl⟩ fun p hp ↦ ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, (pow_add 2 a b).symm⟩
    · rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      obtain ⟨hp, hpN, -⟩ := hp
      by_cases hp2 : p = 2
      · subst hp2
        exact ⟨N.factorization 2 - 1, by simp⟩
      · obtain ⟨⟨m, hm⟩, h2⟩ := h p hp hpN hp2
        have h3 : N.factorization p = 1 := by
          have h4 := (hp.dvd_iff_one_le_factorization hN).1 hpN
          have h5 : ¬ 2 ≤ N.factorization p := fun h5 ↦
            h2 ((hp.pow_dvd_iff_le_factorization hN).2 h5)
          omega
        exact ⟨m, by rw [h3, hm]; simp⟩

/-- Art. 366: the `38` numbers `N` below `300` for which the circle is divided geometrically into
`N` parts. -/
theorem list_366 :
    (range 300).filter (fun N ↦ 2 ≤ N ∧ N.totient ∣ 2 ^ 8) =
      {2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 17, 20, 24, 30, 32, 34, 40, 48, 51, 60, 64, 68, 80, 85, 96,
        102, 120, 128, 136, 160, 170, 192, 204, 240, 255, 256, 257, 272} ∧
    #((range 300).filter (fun N ↦ 2 ≤ N ∧ N.totient ∣ 2 ^ 8)) = 38 := by
  decide +kernel

/-- Art. 365: the circle is divided with ruler and compass into `3`, `5`, `17`, `257`, `65537`
parts; it can not be divided in this way into `7`, `9`, `11`, `13`, `19` parts. -/
theorem examples_365 :
    (∀ N ∈ [3, 5, 17, 257, 65537], Constructible (Real.cos (2 * Real.pi / (N : ℕ)))) ∧
    ∀ N ∈ [7, 9, 11, 13, 19], ¬ Constructible (Real.cos (2 * Real.pi / (N : ℕ))) := by
  constructor
  · have key (N k : ℕ) (hp : N.Prime) (h : N = 2 ^ k + 1) :
        Constructible (Real.cos (2 * Real.pi / (N : ℕ))) :=
      (constructible_iff hp.ne_zero).2 ⟨k, by rw [Nat.totient_prime hp, h, Nat.add_sub_cancel]⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨key _ 1 (by norm_num) (by norm_num), key _ 2 (by norm_num) (by norm_num),
      key _ 4 (by norm_num) (by norm_num), key _ 8 (by norm_num) (by norm_num),
      key _ 16 (by norm_num) (by norm_num)⟩
  · have key (N q : ℕ) (hN : N ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ∣ N.totient) :
        ¬ Constructible (Real.cos (2 * Real.pi / (N : ℕ))) := by
      rw [constructible_iff hN]
      rintro ⟨k, hk⟩
      rw [hk] at h
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨key _ 3 (by norm_num) (by norm_num) (by norm_num) (by decide),
      key _ 3 (by norm_num) (by norm_num) (by norm_num) (by decide),
      key _ 5 (by norm_num) (by norm_num) (by norm_num) (by decide),
      key _ 3 (by norm_num) (by norm_num) (by norm_num) (by decide),
      key _ 3 (by norm_num) (by norm_num) (by norm_num) (by decide)⟩

/-! ### Art. 365: the cosine of the seventeenth part of the circle -/

/-- The equations of art. 354 for the real numbers `u k = 2 cos (k P / 17)`, and the signs. -/
theorem equations_17 : ∃ u13 a1 a9 a3 a10 e1 e3 : ℝ,
    a1 + a9 = e1 ∧ a1 * a9 = -1 ∧ (a1 - a9) * (a3 - a10) = 2 * e1 - 2 * e3 ∧
    a3 + a10 = e3 ∧ a3 * a10 = -1 ∧ e1 + e3 = -1 ∧ e1 * e3 = -4 ∧
    2 * Real.cos (2 * Real.pi / 17) + u13 = a1 ∧ 2 * Real.cos (2 * Real.pi / 17) * u13 = a3 ∧
    a9 < a1 ∧ a10 < a3 ∧ u13 < 2 * Real.cos (2 * Real.pi / 17) := by
  have hr := Complex.isPrimitiveRoot_exp 17 (by norm_num)
  have hk : Complex.exp (2 * Real.pi * Complex.I / (17 : ℕ)) =
      Complex.exp (2 * Real.pi * (1 : ℕ) / (17 : ℕ) * Complex.I) := by
    congr 1; push_cast; ring
  let u : ℕ → ℝ := fun l ↦ 2 * Real.cos (2 * Real.pi * l / (17 : ℕ))
  have hu (l : ℕ) : per (br hr) 16 2 (l : ZMod 17) = (u l : ℂ) := by
    have := two_cos hr 1 hk l
    rw [Nat.cast_one, one_mul] at this
    exact this
  obtain ⟨o1, -, o3⟩ := order_of_cosines (n := 17) (by norm_num)
  have hsym (l : ℕ) (hl : l ≤ 17) : u (17 - l) = u l := by
    simp only [u]; rw [(o3 l hl).1]
  have hlt (j k : ℕ) (h : j < k) (h' : 2 * k ≤ 17) : u k < u j := by
    have := o1 j k h h'
    simp only [u]; linarith
  obtain ⟨f1, f2, f3, -⟩ := four_17 hr (a := 1) (by decide)
  obtain ⟨g1, g2, -, -⟩ := four_17 hr (a := 3) (by decide)
  obtain ⟨e1, e2, -⟩ := eight_17 hr (a := 1) (by decide)
  obtain ⟨t1, t2, -⟩ := two_17 hr (a := 1) (by decide)
  have t9 := (two_17 hr (a := 9) (by decide)).1
  have t3 := (two_17 hr (a := 3) (by decide)).1
  have t10 := (two_17 hr (a := 10) (by decide)).1
  rw [show (1 * 9 : ZMod 17) = 9 by decide] at f1 f2 f3
  rw [show (1 * 3 : ZMod 17) = 3 by decide] at f3 e1 e2 t2
  rw [show (1 * 10 : ZMod 17) = 10 by decide] at f3
  rw [show (3 * 9 : ZMod 17) = 10 by decide] at g1 g2
  rw [show (1 : ZMod 17) = ((1 : ℕ) : ZMod 17) by decide,
    show ((1 : ℕ) : ZMod 17) * 13 = ((13 : ℕ) : ZMod 17) by decide, hu, hu] at t1 t2
  rw [show (9 * 13 : ZMod 17) = ((15 : ℕ) : ZMod 17) by decide,
    show (9 : ZMod 17) = ((9 : ℕ) : ZMod 17) by decide, hu, hu] at t9
  rw [show (3 * 13 : ZMod 17) = ((5 : ℕ) : ZMod 17) by decide,
    show (3 : ZMod 17) = ((3 : ℕ) : ZMod 17) by decide, hu, hu] at t3
  rw [show (10 * 13 : ZMod 17) = ((11 : ℕ) : ZMod 17) by decide,
    show (10 : ZMod 17) = ((10 : ℕ) : ZMod 17) by decide, hu, hu] at t10
  simp only [Nat.cast_one, Nat.cast_ofNat] at t1 t2 t9 t3 t10
  rw [← f1, ← g1] at e1 e2 f3
  rw [← t1, ← t9] at f2 f3 e1 e2
  rw [← t3, ← t10] at f3 e1 e2
  rw [← t3, ← t10] at g2
  rw [← t3] at t2
  have h1 : 2 * Real.cos (2 * Real.pi / 17) = u 1 := by simp [u]
  rw [h1]
  refine ⟨u 13, u 1 + u 13, u 9 + u 15, u 3 + u 5, u 10 + u 11, _, _, rfl, ?_, ?_, rfl, ?_, ?_, ?_,
    rfl, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast f2
  · exact_mod_cast f3
  · exact_mod_cast g2
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast t2
  · have := hsym 2 (by norm_num); have := hsym 4 (by norm_num); have := hsym 8 (by norm_num)
    have := hlt 1 2 (by norm_num) (by norm_num); have := hlt 4 8 (by norm_num) (by norm_num)
    norm_num at *
    linarith
  · have := hsym 7 (by norm_num); have := hsym 6 (by norm_num)
    have := hlt 3 6 (by norm_num) (by norm_num); have := hlt 5 7 (by norm_num) (by norm_num)
    norm_num at *
    linarith
  · have := hsym 4 (by norm_num); have := hlt 1 4 (by norm_num) (by norm_num)
    norm_num at *
    linarith

/-- Art. 365: the cosine of the angle `P / 17`. -/
theorem cos_17 : Real.cos (2 * Real.pi / 17) =
    -1 / 16 + 1 / 16 * √17 + 1 / 16 * √(34 - 2 * √17) +
      1 / 8 * √(17 + 3 * √17 - √(34 - 2 * √17) - 2 * √(34 + 2 * √17)) := by
  obtain ⟨u13, a1, a9, a3, a10, e1, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, l1, l2, l3⟩ :=
    equations_17
  generalize Real.cos (2 * Real.pi / 17) = c at *
  have hpos : 0 < (a1 - a9) * (a3 - a10) := mul_pos (by linarith) (by linarith)
  have ht : √17 = e1 - e3 := by
    rw [show (17 : ℝ) = (e1 - e3) ^ 2 by linear_combination (-(e1 + e3) + 1) * h6 + 4 * h7]
    exact Real.sqrt_sq (by linarith)
  have hA : √(34 - 2 * √17) = 2 * (a1 - a9) := by
    rw [ht, show 34 - 2 * (e1 - e3) = (2 * (a1 - a9)) ^ 2 by
      subst h1
      linear_combination 16 * h2 + (-4 * (a1 + a9) + 2) * h6 + 4 * h7]
    exact Real.sqrt_sq (by linarith)
  have hB : √(34 + 2 * √17) = 2 * (a3 - a10) := by
    rw [ht, show 34 + 2 * (e1 - e3) = (2 * (a3 - a10)) ^ 2 by
      subst h4
      linear_combination 16 * h5 + (-4 * (a3 + a10) + 2) * h6 + 4 * h7]
    exact Real.sqrt_sq (by linarith)
  have hAB : (e1 - e3 + 1) * (a1 - a9) = 4 * (a3 - a10) := by
    have h10 : 0 < a3 - a10 := by linarith
    have h11 : 4 * (a3 - a10) ^ 2 = 34 + 2 * (e1 - e3) := by
      subst h4
      linear_combination -16 * h5 - (-4 * (a3 + a10) + 2) * h6 - 4 * h7
    have h12 : (e1 - e3) ^ 2 = 17 := by linear_combination (e1 + e3 - 1) * h6 - 4 * h7
    apply mul_right_cancel₀ h10.ne'
    linear_combination (e1 - e3 + 1) * h3 + 2 * h12 - h11
  have hC : √(17 + 3 * √17 - √(34 - 2 * √17) - 2 * √(34 + 2 * √17)) = 2 * (2 * c - u13) := by
    rw [hA, hB, ht, show 17 + 3 * (e1 - e3) - 2 * (a1 - a9) - 2 * (2 * (a3 - a10)) =
      (2 * (2 * c - u13)) ^ 2 by
        have h10 : (2 * (2 * c - u13)) ^ 2 = 4 * a1 ^ 2 - 16 * a3 := by rw [← h8, ← h9]; ring
        rw [h10]
        subst h1 h4
        linear_combination (5 - 2 * (a1 + a9) - (a1 - a9)) * h6 + 2 * h7 + 4 * h2 - hAB]
    exact Real.sqrt_sq (by linarith)
  rw [hC, hA, ht]
  linarith

end GaussCyclotomy
