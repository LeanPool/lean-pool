/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PostNative

/-! # One original-depth polynomial for all real post-convolution gates -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3 C200.Coding InnerScan Resource Resource.Binary Finset Polynomial

/-- Cost rises monotonically in the independent dimensions that will be
substituted by genuine polynomials in original physical depth. -/
theorem postFee_mono {L k H W a b J S q j L' k' H' W' a' b' J' S' q' j' : ℕ} (h1 : L ≤ L')
    (h2 : k ≤ k') (h3 : H ≤ H') (h4 : W ≤ W') (h5 : a ≤ a') (h6 : b ≤ b') (h7 : J ≤ J')
    (h8 : S ≤ S') (h9 : q ≤ q') (h10 : j ≤ j') :
    postFee L k H W a b J S q j ≤ postFee L' k' H' W' a' b' J' S' q' j' := by
  dsimp only [postFee]; gcongr

/-- Uniform explicit complexity bound in the original depth D rather than a
unit-cost machine at an input row or a polynomial in an exponentially long
physical configuration string. -/
noncomputable def postPolynomial (M prec k R num den : ℕ) : ℕ[X] :=
  let q : ℕ[X] := (2 * (X + 1)) ^ M
  let s : ℕ[X] := (2 * (X + 1)) ^ (M * (k + 1))
  let b := 2 * (C prec * q)
  let h := b + q * (C R * b) + 1
  postFee q (C k) h (h + q + q + 5) (C num) (C den) (X ^ 2) s q (2 * q)

theorem nativePost_poly {R k : ℕ} (D M prec w num den : ℕ) (span : w ≤ geom M D)
    (name : Fin R → ℕ → Box) (u T : Fin R → ℝ)
    (valid :
      ∀ j,
        (name j (2 * (prec * geom M D))).Valid (u j) (T j)
          ((1 / 2 : ℚ) ^ (2 * (prec * geom M D))))
    (lo : ∀ j, 0 < (name j (2 * (prec * geom M D))).cold)
    (hi : ∀ j, 0 < (name j (2 * (prec * geom M D))).hot) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (g h : G (geom M D)) :
    (nativePost (geom M D) (2 * (prec * geom M D)) w name blank read num den D g h).cost ≤
      (postPolynomial M prec k R num den).eval D :=
  by
  let L := geom M D; let b := 2 * (prec * L); let H := jointWidth b L R
  let q := (2 * (D + 1)) ^ M; let s := (2 * (D + 1)) ^ (M * (k + 1))
  let bp := 2 * (prec * q); let hp := bp + q * (R * bp) + 1
  have llq : 2 ^ L ≤ q := alphabet_bound_geom (M := M) (d := D) (w := L) le_rfl
  have lq : L ≤ q := Nat.lt_two_pow_self.le.trans llq
  have wq : w ≤ q := span.trans lq
  have aq : 2 ^ w ≤ q := alphabet_bound_geom span
  have st : (nativeAlphabet L k).size ≤ s := full_state_bound M D k
  have bs : b ≤ bp := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lq)
  have hh : H ≤ hp :=
    Nat.add_le_add_right (Nat.add_le_add bs (Nat.mul_le_mul lq (Nat.mul_le_mul_left _ bs))) 1
  have ww : greedyWidth L w H ≤ hp + q + q + 5 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hh lq) wq) 5
  have a := (nativePost_exact L b w name u T valid lo hi blank read num den D g h).2.2
  have fee :=
    postFee_mono lq (le_refl k) hh ww (le_refl num) (le_refl den) (le_refl (D ^ 2)) st llq
      (Nat.mul_le_mul_left 2 aq)
  apply (a.trans fee).trans_eq
  dsimp only [q, s, hp, bp]
  simp only [postPolynomial, postFee, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat,
    Polynomial.eval_one]

end C200.Coding.InnerBits
