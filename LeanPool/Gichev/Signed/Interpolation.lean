/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Descent

/-! # The harmonic signed bound from nearby fibers

There is no choice of moment functional, multiplication operators or
nonzero determinant classes in the input. All three are unnecessary
as hypotheses once the homogeneous kernel is contained in the ideal. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Module
variable {P : Type} {n : ℕ} {f g : Form} {D : Chart P n f g}

/-- Test forms, reduction maps and continuous determinant data for the chart `D`. -/
structure Interpolation (D : Chart P n f g) where
  /-- An injective parametrization of degree-`(n - 1)` forms by test vectors. -/
  test : Test n →ₗ[ℝ] Form
  test_injective : Function.Injective test
  test_degree : ∀ a, (test a).IsHomogeneous (n - 1)
  /-- Reduction into the fixed quotient coordinates at each interpolation parameter. -/
  reduce : Point → Form →ₗ[ℝ] QuotientSpace n
  kernel : ∀ p : Form, p.IsHomogeneous (n - 1 + (n - 1)) → reduce 0 p = 0 →
    p ∈ Ideal.span ({f, g} : Set Form)
  /-- A continuous family extending the reduced row determinants at the original chart centers. -/
  B : Point → Point → QuotientSpace n
  agrees : ∀ i, B 0 (D.center i) = reduce 0 (D.rows i).det
  continuous_B : Continuous (fun z : Point × Point => B z.1 z.2)
  continuous_Q : Continuous (fun z : Point × Test n => reduce z.1 ((test z.2) ^ 2))

/-- The quotient coordinates of the square of a test form at parameter `u`. -/
def Interpolation.square (R : Interpolation D) (u : Point) (a : Test n) :=
  R.reduce u ((R.test a) ^ 2)

variable [Fintype P] [DecidableEq P]

/-- Arbitrarily small regular fibers realize the interpolated squares and local degrees. -/
def Interpolation.HasRegularFibers (R : Interpolation D) : Prop :=
  ∀ ε > 0, Nonempty (RegularFiber D.center D.degree R.square R.B (jacobian f g) ε)

theorem Interpolation.lower_changing (R : Interpolation D) (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) (hinf : NoRealInfinity f g)
    (hreg : ∀ ε > 0, ∃ J, Nonempty (RegularFiber D.center D.degree R.square R.B J ε))
      : (n : ℤ) ≤ count D.moment D.degree := by
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ (D.liftEquiv hf.1 hg.1 hinf)
  obtain ⟨_, hg', hfg⟩ := harmonic_coprime hf hg hn
  obtain ⟨L, hL⟩ := descend hf hg hn (R.reduce 0) R.kernel
  have hi : LinearIndependent ℝ (fun i => R.B 0 (D.center i)) := by
    simp only [R.agrees]
    exact D.independent_reduction hfg hg' _ R.kernel
  have hm : D.moment = fun i => L (R.B 0 (D.center i)) := by
    funext i
    rw [R.agrees, hL _ (D.rows i).homogeneous]
    rfl
  rw [hm]
  apply signed_of_changing_fibers n D.center D.degree L R.square R.B
    _ _ R.continuous_Q _ _ R.continuous_B hi hreg
  · rw [Module.finrank_pi, Fintype.card_fin]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  · rw [Module.finrank_pi, Fintype.card_fin]
  · intro u c a
    rw [Interpolation.square, map_smul, smul_eq_C_mul, mul_pow, ← map_pow,
      ← smul_eq_C_mul, map_smul]
    rfl
  · intro a ha
    rw [Interpolation.square, hL]
    · apply average_square_pos (R.test_degree _)
      exact fun he => ha (R.test_injective (he.trans (map_zero R.test).symm))
    · rw [sq]
      exact (R.test_degree _).mul (R.test_degree _)

theorem Interpolation.lower (R : Interpolation D) (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) (hinf : NoRealInfinity f g)
    (hreg : R.HasRegularFibers) : (n : ℤ) ≤ count D.moment D.degree := by
  exact R.lower_changing hn hf hg hinf (fun ε hε => ⟨jacobian f g, hreg ε hε⟩)

end ForgetDB.Harmonics.Signed
