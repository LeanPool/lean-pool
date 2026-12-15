/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P35.Def
public import LeanPool.Dart.Proofs.RingProperties.P156.Def

public import Mathlib.RingTheory.Polynomial.Opposites

/-! # Database of Ring Theory logic entry 000418 -/

@[expose] public section

universe u

namespace DartLean

open Polynomial

variable {R : Type u} [Ring R]

/-- The one-sided half of DART `LOG_000418`: a reversible ring satisfies the **right** McCoy
sentence — `f * g = 0` with both nonzero yields `r ≠ 0` with `f * C r = 0`, i.e. the coefficients
of `f` have a common nonzero right annihilator.

Note this is the *right*-handed sentence, so it is **not** `P156.left` (which, since `P156` was
corrected to follow Nielsen's convention, carries the left-handed `C r * g = 0`). See
`T418_mccoy_left_of_right` below for the bridge.

The proof is the classical minimal-degree argument. Given `f * g = 0` with `g ≠ 0`, replace `g`
by a nonzero `h` of **minimal** degree with `f * h = 0`, and prove
`f.coeff i * h.coeff j = 0` for all `i, j` by downward induction on `i`:

* the coefficient of `X ^ (i + h.natDegree)` in `f * h` collapses to the single term
  `f.coeff i * h.leadingCoeff` — every other term of the convolution either has first index
  `> i` (killed by the induction hypothesis) or second index `> h.natDegree` (killed because
  `h.coeff` vanishes there) — so `f.coeff i * h.leadingCoeff = 0`;
* **reversibility** turns that into `h.leadingCoeff * f.coeff i = 0`, so the polynomial
  `h * C (f.coeff i)` has all coefficients in degrees `≥ h.natDegree` equal to `0`, while still
  annihilating `f` (`f * (h * C a) = (f * h) * C a = 0`). Minimality of `h.natDegree` forces
  `h * C (f.coeff i) = 0`, i.e. `h.coeff j * f.coeff i = 0` for every `j`;
* reversibility once more gives `f.coeff i * h.coeff j = 0`.

Then `r := h.leadingCoeff ≠ 0` is a nonzero common right annihilator of all coefficients of `f`,
i.e. `f * C r = 0`. -/
theorem T418_mccoy_right : P35 R →
    ∀ f g : R[X], f ≠ 0 → g ≠ 0 → f * g = 0 → ∃ r : R, r ≠ 0 ∧ f * Polynomial.C r = 0 := by
  dsimp [P35]
  intro hrev f g _hf hg hfg
  classical
  -- a nonzero annihilator of `f` of minimal degree
  have hex : ∃ n : ℕ, ∃ k : R[X], k ≠ 0 ∧ f * k = 0 ∧ k.natDegree = n :=
    ⟨g.natDegree, g, hg, hfg, rfl⟩
  obtain ⟨h, hh0, hfh, hhm⟩ := Nat.find_spec hex
  have hmin : ∀ k : R[X], k ≠ 0 → f * k = 0 → Nat.find hex ≤ k.natDegree :=
    fun k hk hfk => Nat.find_min' hex ⟨k, hk, hfk, rfl⟩
  -- the inductive step: knowing all higher coefficients of `f` kill `h`, so does `f.coeff i`
  have step : ∀ i : ℕ, (∀ p, i < p → ∀ j, f.coeff p * h.coeff j = 0) →
      ∀ j, f.coeff i * h.coeff j = 0 := by
    intro i IH
    have h1 : f.coeff i * h.coeff h.natDegree = 0 := by
      have hz : (f * h).coeff (i + h.natDegree) = 0 := by rw [hfh, Polynomial.coeff_zero]
      rw [Polynomial.coeff_mul] at hz
      rw [Finset.sum_eq_single_of_mem (i, h.natDegree) (Finset.mem_antidiagonal.mpr rfl)] at hz
      · exact hz
      · rintro ⟨p, q⟩ hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        rcases lt_trichotomy p i with hlt | heq | hgt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (n := q) (by omega), mul_zero]
        · exact absurd (by simp only [Prod.mk.injEq]; omega) hne
        · exact IH p hgt q
    have h2 : h.coeff h.natDegree * f.coeff i = 0 := hrev _ _ h1
    have h3 : h * Polynomial.C (f.coeff i) = 0 := by
      by_contra hne
      have hfk : f * (h * Polynomial.C (f.coeff i)) = 0 := by
        rw [← mul_assoc, hfh, zero_mul]
      have hdlt : (h * Polynomial.C (f.coeff i)).degree < (h.natDegree : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        have hj' : h.natDegree ≤ j := by exact_mod_cast hj
        rw [Polynomial.coeff_mul_C]
        rcases eq_or_lt_of_le hj' with heq | hlt
        · rw [← heq, h2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
      have := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdlt
      have := hmin _ hne hfk
      omega
    intro j
    have h4 : h.coeff j * f.coeff i = 0 := by
      have := congrArg (fun p : R[X] => p.coeff j) h3
      simpa [Polynomial.coeff_mul_C] using this
    exact hrev _ _ h4
  -- downward induction, anchored at `i > f.natDegree` where `f.coeff i = 0`
  have all : ∀ i j, f.coeff i * h.coeff j = 0 := by
    have aux : ∀ d i, f.natDegree < i + d → ∀ j, f.coeff i * h.coeff j = 0 := by
      intro d
      induction d with
      | zero =>
        intro i hi j
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      | succ d ih =>
        intro i hi j
        exact step i (fun p hp j => ih p (by omega) j) j
    intro i j
    exact aux (f.natDegree + 1) i (by omega) j
  refine ⟨h.coeff h.natDegree, ?_, ?_⟩
  · exact fun hc => hh0 (Polynomial.leadingCoeff_eq_zero.mp hc)
  · ext n
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_zero]
    exact all n h.natDegree

/-- Bridge from the right-handed McCoy sentence to the left-handed one, via the opposite ring.

`T418_mccoy_right` proves the *right* McCoy sentence for whatever ring it is applied to, while
`P156.left` (post-correction) demands the *left* one. Applying `T418_mccoy_right` at `Rᵐᵒᵖ` and
transporting along Mathlib's `Polynomial.opRingEquiv R : R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]` converts between
them: `op` reverses products, so a right annihilator of the coefficients of `op g` in `Rᵐᵒᵖ[X]`
is exactly a left annihilator of the coefficients of `g` in `R[X]`. -/
theorem T418_mccoy_left (h : P35 Rᵐᵒᵖ) : P156.left R := by
  dsimp [P156]
  intro f g hf hg hfg
  set e := Polynomial.opRingEquiv R with he
  have hop : ∀ p : R[X], p ≠ 0 → e (MulOpposite.op p) ≠ 0 := by
    intro p hp hc
    exact hp (by simpa using congrArg (fun q => MulOpposite.unop (e.symm q)) hc)
  have hFG : e (MulOpposite.op g) * e (MulOpposite.op f) = 0 := by
    rw [← map_mul, ← MulOpposite.op_mul, hfg, MulOpposite.op_zero, map_zero]
  obtain ⟨ρ, hρ, hEq⟩ := T418_mccoy_right h _ _ (hop g hg) (hop f hf) hFG
  refine ⟨MulOpposite.unop ρ, fun hc => hρ (by simpa using congrArg MulOpposite.op hc), ?_⟩
  have := congrArg (fun q => MulOpposite.unop (e.symm q)) hEq
  simpa [he, map_mul] using this

/-- DART `LOG_000418`: *"ring is reversible ===> ring is McCoy on the left and right."*

**Sidedness.** `PROP_000035` (reversible, `a * b = 0 → b * a = 0`) is a `SymmetricRingProperty`.
DART tags the conclusion `PROP_000156` (McCoy) with side code `1` ("left **and** right"), so the
conclusion is a genuine conjunction `P156.left R ∧ P156.right R` — no left-handed collapse here.

Which DART side is which: `P156`'s `Def.lean` places DART's *right* McCoy sentence — `f * g = 0`
with `f, g ≠ 0` implies `f * C r = 0` for some `r ≠ 0`, i.e. the coefficients of the *left*
factor have a common nonzero **right** annihilator — into the `.left` slot verbatim. So
`P156.left R` is DART's "McCoy on the right" and `P156.right R` (= `P156.left Rᵐᵒᵖ`) is DART's
"McCoy on the left". This is the same reading `T570` uses, so the two files are consistent.
Since the conclusion here is the conjunction of both, the indexing convention does not change
the mathematical statement at all.

**Proof.** The left conjunct is `T418_left` (a minimal-degree/Fitting-style argument, see its
docstring; this is the classical theorem of P. P. Nielsen, *Semi-commutativity and the McCoy
condition*, J. Algebra 298 (2006), that reversible rings are McCoy). The right conjunct is
`T418_left` instantiated at `Rᵐᵒᵖ`, using `P35.symmetric` to move the reversibility hypothesis
there.

Note that reversibility is used *twice and essentially*: semicommutativity alone (`a * b = 0 →
a * r * b = 0`, which reversibility implies) yields only `f.coeff i * (h.leadingCoeff) ^ (n+1)
= 0`, and that power can vanish — indeed Nielsen's counterexample of a semicommutative non-McCoy
ring lives exactly in that gap. Reversibility is what lets the minimal-degree argument convert
`f.coeff i * h.leadingCoeff = 0` into a *left* annihilation and shrink `h`.

In the zero ring `g ≠ 0` is unsatisfiable, so the McCoy condition holds vacuously. -/
@[dart_ring_theorem]
theorem T418 : P35 R → P156.left R ∧ P156.right R := fun h =>
  ⟨T418_mccoy_left (P35.symmetric h), T418_mccoy_left (R := Rᵐᵒᵖ) (P35.symmetric
    (P35.symmetric h))⟩

end DartLean
