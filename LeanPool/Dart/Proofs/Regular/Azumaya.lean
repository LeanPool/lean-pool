/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P45.Def

import Mathlib.Tactic.NoncommRing

/-! # Azumaya's commuting-witness theorem for strongly π-regular rings

G. Azumaya, *Strongly π-regular rings*, J. Fac. Sci. Hokkaido Univ. **13** (1954), 34–39,
Theorem 3: if `R` is strongly π-regular then for every `a ∈ R` there are `n ≥ 1` and `b ∈ R`
with `a * b = b * a` and `aⁿ = aⁿ⁺¹ b`.

The classical proof is the Fitting decomposition of `R` as a right module over itself with
respect to left multiplication by `a`: strong π-regularity on the right stabilizes the chain of
images `aⁿR ⊇ aⁿ⁺¹R ⊇ ⋯`, and strong π-regularity on the *left* (Dischinger's theorem) stabilizes
the chain of kernels `r(aⁿ) ⊆ r(aⁿ⁺¹) ⊆ ⋯`, so that `R = aⁿR ⊕ r(aⁿ)`. The projection onto the
first summand is left multiplication by an idempotent `e`, which automatically commutes with `a`
because `a` preserves both summands; `a` acts invertibly on `eR` and `aⁿ` kills `(1-e)R`.

Everything below is carried out with ring elements rather than modules. The left-hand
stabilization is supplied by `DartLean.P45.exists_regular_witness` (Dischinger's hard step) and
`DartLean.P45.exists_left_witness`, both already proved in
`DartLean/Slop/RingProperties/P45/Def.lean`; the only other global input is Dedekind finiteness
(`DartLean.P45.mul_eq_one_comm`), used to turn a one-sided corner inverse into a two-sided one.
-/

@[expose] public section

namespace DartLean



namespace Azumaya

variable {R : Type*} [Ring R]

/-- Dedekind finiteness passes to corner rings: if `e` is idempotent and `x y ∈ eRe` satisfy
`x * y = e`, then `y * x = e`. (Add `1 - e` to both and apply Dedekind finiteness of `R`.) -/
theorem corner_mul_eq_comm (hdf : ∀ u v : R, u * v = 1 → v * u = 1)
    {e x y : R} (he : e * e = e) (hxe : x * e = x) (hex : e * x = x)
    (hye : y * e = y) (hey : e * y = y) (hxy : x * y = e) : y * x = e := by
  have h1 : (x + 1 - e) * (y + 1 - e) = 1 := by
    have hexp : (x + 1 - e) * (y + 1 - e)
        = x * y + (x - x * e) + (y - e * y) + (1 - e) - (e - e * e) := by noncomm_ring
    rw [hexp, hxy, hxe, hey, he]
    abel
  have h2 := hdf _ _ h1
  have hexp : (y + 1 - e) * (x + 1 - e)
      = y * x + (y - y * e) + (x - e * x) + (1 - e) - (e - e * e) := by noncomm_ring
  rw [hexp, hye, hex, he] at h2
  have h3 : y * x + (1 - e) = 1 := by simpa using h2
  have h4 : y * x = 1 - (1 - e) := eq_sub_of_add_eq h3
  simpa using h4

/-- The Fitting step, with the two-sided stabilization already extracted.

Given `A = aⁿ` (`n = m + 1`) admitting a right witness `A = A²Y` and a left witness `A = W A²`,
the element `e := A Y = W A` is an idempotent that commutes with `a`, and `a` has a two-sided
inverse `b` in the corner `eRe`. -/
theorem exists_corner_inverse (hdf : ∀ u v : R, u * v = 1 → v * u = 1)
    {a A Y W : R} {m : ℕ} (hA : A = a ^ (m + 1))
    (hAA : A * (A * Y) = A) (hW : A = W * (A * A)) :
    ∃ b : R, a * b = b * a ∧ a ^ (m + 1) = a ^ (m + 1 + 1) * b := by
  -- `W A = A Y`, because `W A = W A² Y = A Y`.
  have hWA : W * A = A * Y := by
    calc W * A = W * (A * (A * Y)) := by rw [hAA]
    _ = W * (A * A) * Y := by noncomm_ring
    _ = A * Y := by rw [← hW]
  obtain ⟨e, he⟩ : ∃ e : R, e = A * Y := ⟨_, rfl⟩
  have heW : e = W * A := by rw [he, hWA]
  have hee : e * e = e := by
    rw [he]
    calc A * Y * (A * Y) = (W * A) * (A * Y) := by rw [hWA]
    _ = W * (A * A) * Y := by noncomm_ring
    _ = A * Y := by rw [← hW]
  have hAe : A * e = A := by rw [he]; exact hAA
  have heA : e * A = A := by
    calc e * A = W * (A * A) := by rw [heW]; noncomm_ring
    _ = A := hW.symm
  -- `a` commutes with `A = aⁿ`.
  have haA : a * A = A * a := by rw [hA]; exact ((Commute.refl a).pow_right (m + 1)).eq
  -- `a` preserves `eR = AR`.
  have h_ae : e * (a * e) = a * e := by
    calc e * (a * e) = (A * Y) * ((a * A) * Y) := by rw [he]; noncomm_ring
    _ = (A * Y) * ((A * a) * Y) := by rw [haA]
    _ = ((A * Y) * A) * (a * Y) := by noncomm_ring
    _ = A * (a * Y) := by rw [← he, heA]
    _ = (a * A) * Y := by rw [haA]; noncomm_ring
    _ = a * e := by rw [he]; noncomm_ring
  -- `a` preserves `(1-e)R = r(A)`, hence `e a (1-e) = 0`.
  have h_ea : e * a = e * (a * e) := by
    have hAsub : A * (a * (1 - e)) = 0 := by
      calc A * (a * (1 - e)) = (A * a) * (1 - e) := by noncomm_ring
      _ = (a * A) * (1 - e) := by rw [← haA]
      _ = a * (A - A * e) := by noncomm_ring
      _ = 0 := by rw [hAe, sub_self, mul_zero]
    have hz : e * (a * (1 - e)) = 0 := by
      calc e * (a * (1 - e)) = W * (A * (a * (1 - e))) := by rw [heW]; noncomm_ring
      _ = 0 := by rw [hAsub, mul_zero]
    have hexp : e * (a * (1 - e)) = e * a - e * (a * e) := by noncomm_ring
    rw [hexp] at hz
    exact sub_eq_zero.mp hz
  have hcomm_ae : a * e = e * a := by rw [h_ea, h_ae]
  -- Build the corner inverse of `a` on `eR`.
  obtain ⟨c, hc⟩ : ∃ c : R, c = a ^ m * Y := ⟨_, rfl⟩
  have hac : a * c = e := by
    rw [hc, ← mul_assoc, ← pow_succ' a m, ← hA, ← he]
  obtain ⟨b, hb⟩ : ∃ b : R, b = e * c * e := ⟨_, rfl⟩
  have hbe : b * e = b := by rw [hb, mul_assoc, hee]
  have heb : e * b = b := by rw [hb, ← mul_assoc, ← mul_assoc, hee]
  have hab : a * b = e := by
    calc a * b = (a * e) * (c * e) := by rw [hb]; noncomm_ring
    _ = (e * a) * (c * e) := by rw [hcomm_ae]
    _ = e * ((a * c) * e) := by noncomm_ring
    _ = e * (e * e) := by rw [hac]
    _ = e := by rw [hee, hee]
  have hxe : (a * e) * e = a * e := by rw [mul_assoc, hee]
  have hxb : (a * e) * b = e := by
    calc (a * e) * b = a * (e * b) := by noncomm_ring
    _ = a * b := by rw [heb]
    _ = e := hab
  have hbx : b * (a * e) = e :=
    corner_mul_eq_comm hdf hee hxe h_ae hbe heb hxb
  have hba : b * a = e := by
    calc b * a = (b * e) * a := by rw [hbe]
    _ = b * (a * e) := by rw [mul_assoc, ← hcomm_ae]
    _ = e := hbx
  refine ⟨b, hab.trans hba.symm, ?_⟩
  calc a ^ (m + 1) = A := hA.symm
  _ = A * e := hAe.symm
  _ = A * (a * b) := by rw [hab]
  _ = a ^ (m + 1) * a * b := by rw [hA]; noncomm_ring
  _ = a ^ (m + 1 + 1) * b := by rw [← pow_succ]

/-- **Azumaya's theorem.** In a strongly π-regular ring the strong π-regularity witness for `a`
can be chosen to commute with `a`.

`H` is the (right-handed) strong π-regularity hypothesis `∀ x, ∃ n > 0, ∃ y, xⁿ = xⁿ⁺¹ y`, i.e.
`P45 R`. The `b` produced here in fact satisfies `a * b = b * a = e` for the Fitting
idempotent `e = aⁿ y ⁿ`, so it is an honest corner inverse of `a`, not merely a commuting
witness. -/
theorem exists_commuting_witness
    (H : ∀ x : R, ∃ (n : ℕ) (y : R), 0 < n ∧ x ^ n = x ^ (n + 1) * y) (a : R) :
    ∃ (n : ℕ) (b : R), 0 < n ∧ Commute a b ∧ a ^ n = a ^ (n + 1) * b := by
  obtain ⟨n, y, hn, hy⟩ := H a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  -- `A := aᵐ⁺¹` satisfies `A = A² Y` with `Y := yᵐ⁺¹`.
  have hAA : a ^ (m + 1) * (a ^ (m + 1) * y ^ (m + 1)) = a ^ (m + 1) := by
    have h := P45.pow_eq_pow_add_mul_pow a y (m + 1) hy (m + 1)
    rw [pow_add a (m + 1) (m + 1)] at h
    rw [← mul_assoc]
    exact h.symm
  -- Dischinger's hard step and the side flip provide the left witness `A = W A²`.
  obtain ⟨z, hz⟩ := P45.exists_regular_witness H (a ^ (m + 1)) (y ^ (m + 1)) hAA
  obtain ⟨W, hW⟩ :=
    P45.exists_left_witness (P45.mul_eq_one_comm H) (a ^ (m + 1)) (y ^ (m + 1)) z hAA hz
  obtain ⟨b, hcomm, hb⟩ :=
    exists_corner_inverse (P45.mul_eq_one_comm H) (rfl : a ^ (m + 1) = a ^ (m + 1)) hAA hW
  exact ⟨m + 1, b, hn, hcomm, hb⟩

end Azumaya

end DartLean
