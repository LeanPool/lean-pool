/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Regular.Azumaya
public import LeanPool.Dart.Proofs.RingProperties.P45.Def
public import LeanPool.Dart.RingProperties.P52.Def

public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Ring.Idempotent

import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory logic entry 000122 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- **Azumaya's theorem** (the "commuting witness" upgrade of strong π-regularity).

`P45 R` only provides, for each `a`, *some* `y` with `aⁿ = aⁿ⁺¹ y`; that witness need
not commute with `a`. Azumaya (1954) proved that in a strongly π-regular ring the witness can
always be chosen to commute with `a`, and this commuting form is what every proof of
"strongly π-regular ⟹ (strongly) clean" actually uses.

The proof lives in `DartLean/Slop/Regular/Azumaya.lean` as `Azumaya.exists_commuting_witness`; it
    is the
element-wise Fitting decomposition `R = aⁿR ⊕ r(aⁿ)`, whose left-hand half consumes Dischinger's
theorem in the shape already proved in `DartLean/Slop/RingProperties/P45/Def.lean`
(`P45.exists_regular_witness` + `P45.exists_left_witness`). -/
private theorem T122_azumaya (h : P45 R) (a : R) :
    ∃ (n : ℕ) (b : R), 0 < n ∧ Commute a b ∧ a ^ n = a ^ (n + 1) * b :=
  Azumaya.exists_commuting_witness h a

/-- Nicholson's argument: an element admitting a *commuting* strongly π-regular witness is
clean (in fact strongly clean).

From `Commute a b` and `aⁿ = aⁿ⁺¹ b` one gets a Fitting-style splitting: `e := aⁿ bⁿ` is an
idempotent commuting with `a`; `a` is invertible on the `e`-corner (with inverse `b e`) and
nilpotent on the `1 - e` corner (`aⁿ (1 - e) = 0`). Hence `a - (1 - e)` is a unit, and
`a = (1 - e) + (a - (1 - e))` is a clean decomposition (indeed a *strongly* clean one, since
the idempotent `1 - e` commutes with `a`).

Concretely the unit is factored as
`a - (1 - e) = (1 - a(1-e)) * ((e - (1-e)) * (a e + (1 - e)))`, a product of
a "one minus nilpotent" unit, the involution `2e - 1`, and the unit `a e + (1 - e)` whose
inverse is `b e + (1 - e)`. -/
private theorem T122_clean_of_commuting_witness {a b : R} {n : ℕ} (hn : 0 < n)
    (hc : Commute a b) (hab : a ^ n = a ^ (n + 1) * b) :
    ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u := by
  -- Rewrite the hypothesis as `aⁿ = aⁿ * (a * b)`, then iterate it.
  have hc1 : a ^ n * (a * b) = a ^ n := by rw [← mul_assoc, ← pow_succ, ← hab]
  have hpow : ∀ k : ℕ, a ^ n * (a * b) ^ k = a ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hc1]
  obtain ⟨e, he_def⟩ : ∃ e : R, e = a ^ n * b ^ n := ⟨_, rfl⟩
  -- `aⁿ e = aⁿ`: the stabilization identity.
  have hane : a ^ n * e = a ^ n := by
    rw [he_def, ← hc.mul_pow n]
    exact hpow n
  -- `e` is idempotent.
  have hcba : b ^ n * a ^ n = a ^ n * b ^ n := ((hc.pow_pow n n).eq).symm
  have hee : e * e = e := by
    calc e * e = a ^ n * (b ^ n * a ^ n) * b ^ n := by rw [he_def]; noncomm_ring
      _ = a ^ n * (a ^ n * b ^ n) * b ^ n := by rw [hcba]
      _ = a ^ n * e * b ^ n := by rw [he_def]
      _ = a ^ n * b ^ n := by rw [hane]
      _ = e := he_def.symm
  -- `a` and `b` both commute with `e`.
  have hae : e * a = a * e := by
    rw [he_def]
    exact (((Commute.refl a).pow_right n).mul_right (hc.pow_right n)).eq.symm
  have hbe : e * b = b * e := by
    rw [he_def]
    exact (((hc.symm.pow_right n)).mul_right ((Commute.refl b).pow_right n)).eq.symm
  -- `a * b` acts as the identity on the `e`-corner.
  have hcae : Commute a e := hae.symm
  have hcbe : Commute b e := hbe.symm
  have hce : Commute (a * b) e := hcae.mul_left hcbe
  have habe : a * b * e = e := by
    have hcb : Commute (a * b) (b ^ n) :=
      ((hc.pow_right n)).mul_left ((Commute.refl b).pow_right n)
    have h1 : a ^ n * (a * b) = a ^ n := hc1
    rw [hce.eq, he_def, mul_assoc, ← hcb.eq, ← mul_assoc, h1]
  -- On the complementary corner `1 - e`, `a` is nilpotent.
  have hidem : IsIdempotentElem e := hee
  have hf : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub hidem
  have hcaf : Commute a (1 - e) := (Commute.one_right a).sub_right hcae
  have hanf : a ^ n * (1 - e) = 0 := by rw [mul_sub, mul_one, hane, sub_self]
  have hnil : IsNilpotent (a * (1 - e)) := by
    refine ⟨n, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hcaf.mul_pow, hf.pow_succ_eq m, hanf]
  -- The three units whose product is `a - (1 - e)`.
  have hU1 : IsUnit (1 - a * (1 - e)) := hnil.isUnit_one_sub
  have hU2 : IsUnit (e - (1 - e)) := by
    have h : (e - (1 - e)) * (e - (1 - e)) = 1 := by noncomm_ring [hee]
    exact ⟨⟨_, _, h, h⟩, rfl⟩
  have hU3 : IsUnit (a * e + (1 - e)) := by
    have h1 : e * (b * e) = b * e := by rw [← mul_assoc, hbe, mul_assoc, hee]
    have h2 : e * (a * e) = a * e := by rw [← mul_assoc, hae, mul_assoc, hee]
    have h3 : a * (b * e) = e := by rw [← mul_assoc, habe]
    have h4 : b * (a * e) = e := by rw [← mul_assoc, ← hc.eq, habe]
    exact ⟨⟨a * e + (1 - e), b * e + (1 - e), by noncomm_ring [h1, h2, h3, h4, hee],
      by noncomm_ring [h1, h2, h3, h4, hee]⟩, rfl⟩
  refine ⟨1 - e, a - (1 - e), hf, ?_, by abel⟩
  have hprod : (1 - a * (1 - e)) * ((e - (1 - e)) * (a * e + (1 - e))) = a - (1 - e) := by
    have h1 : e * (a * e) = a * e := by rw [← mul_assoc, hae, mul_assoc, hee]
    noncomm_ring [h1, hee]
  rw [← hprod]
  exact hU1.mul (hU2.mul hU3)

/-- DART `LOG_000122`: *"ring is strongly π-regular ===> ring is clean."*

`P45 R` is `∀ x, ∃ n > 0, ∃ y, xⁿ = xⁿ⁺¹ y` (the principal-right-ideal chain `xR ⊇ x²R ⊇ ⋯`
stabilizes); `P52 R` is `∀ a, ∃ e u, IsIdempotentElem e ∧ IsUnit u ∧ a = e + u`.

The mathematical content is Nicholson's theorem (*Strongly clean rings and Fitting's lemma*,
Comm. Algebra 27 (1999), Prop. 2.6): every strongly π-regular ring is strongly clean, hence
clean. (In the zero ring `0 = 0 + 0` is a clean decomposition, so `[Nontrivial R]` is not
needed.) The proof here is the
standard one, split into two steps: Azumaya's commuting-witness theorem (`T122_azumaya`,
delegating to `Azumaya.exists_commuting_witness`) followed by the Fitting decomposition
(`T122_clean_of_commuting_witness`). -/
@[dart_ring_theorem]
theorem T122 : P45 R → P52 R := by
  dsimp [P45, P52]
  intro h a
  obtain ⟨n, b, hn, hc, hab⟩ := T122_azumaya h a
  exact T122_clean_of_commuting_witness hn hc hab

end DartLean
