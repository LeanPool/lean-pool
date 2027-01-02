/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Forms

/-! # Reduction of the sphere statement to explicit geometric data -/

@[expose] public section

open Finset MvPolynomial unitInterval Real
noncomputable section
namespace ForgetDB.Harmonics.Signed

/-- Real test vectors of dimension `n(n + 1)/2` for forms of degree `n - 1`. -/
abbrev Test (n : ℕ) := Fin (n * (n + 1) / 2) → ℝ
/-- The fixed `n²`-dimensional real coordinate space for quotient classes. -/
abbrev QuotientSpace (n : ℕ) := Fin (n * n) → ℝ

variable {P : Type} {n : ℕ} {f g : Form}

/-- Real projective zeros in the chart Z = 1 with isolating discs and
chosen homogeneous rows for the determinant moments. -/
structure Chart (P : Type) (n : ℕ) (f g : Form) where
  /-- The affine coordinates of the common zero indexed by each element of `P`. -/
  center : P → Point
  distinct : Function.Injective center
  roots : ∀ q, onChart f q = 0 ∧ onChart g q = 0 ↔ ∃ i, q = center i
  /-- A positive isolating radius at each center, smaller than the distance to any other center. -/
  radius : P → ℝ
  positive : ∀ i, 0 < radius i
  separated : ∀ i j, i ≠ j →
    radius i ^ 2 < ((center j).1 - (center i).1) ^ 2 + ((center j).2 - (center i).2) ^ 2
  /-- Chosen homogeneous decompositions of `f` and `g` at each chart center. -/
  rows : ∀ i, Rows n f g (center i)

theorem Chart.avoids (D : Chart P n f g) (i : P) (t : I) :
    pairAt f g (around (D.center i) (D.radius i) t) ≠ 0 := by
  intro he
  let q := around (D.center i) (D.radius i) t
  have hf : onChart f q = 0 := congrArg Complex.re he
  have hg : onChart g q = 0 := congrArg Complex.im he
  obtain ⟨j, hj⟩ := (D.roots q).mp ⟨hf, hg⟩
  have hd : (q.1 - (D.center i).1) ^ 2 + (q.2 - (D.center i).2) ^ 2 = D.radius i ^ 2 := by
    simp only [q, around, add_sub_cancel_left, mul_pow]
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [hj] at hd
  by_cases h : i = j
  · subst j
    simpa [ne_of_gt (D.positive i)] using hd.symm
  · exact (D.separated i j h).ne hd.symm

/-- The nonvanishing complex trace of `(f, g)` on the isolating circle about center `i`. -/
def Chart.boundary (D : Chart P n f g) (i : P) : Boundary :=
  circle f g (D.center i) (D.radius i) (D.avoids i)

/-- The spherical average of the row determinant associated with center `i`. -/
def Chart.moment (D : Chart P n f g) (i : P) : ℝ := average (D.rows i).det

/-- The winding number of the boundary trace around the zero at center `i`. -/
def Chart.degree (D : Chart P n f g) (i : P) : ℤ := (D.boundary i).degree

/-- A fixed basis for reducing affine polynomials. The integral identity
is only required at degree 2(n - 1). The regular fiber input is separate. -/
structure Reduction (D : Chart P n f g) where
  /-- The linear embedding of test vectors as homogeneous forms of degree `n - 1`. -/
  test : Test n →ₗ[ℝ] Form
  test_injective : Function.Injective test
  test_degree : ∀ a, (test a).IsHomogeneous (n - 1)
  /-- The family of reduction maps into common coordinates for the affine quotient. -/
  reduce : Point → Form →ₗ[ℝ] QuotientSpace n
  /-- The functional recovering spherical averages of degree-`2(n - 1)` forms after reduction at
  zero. -/
  L : QuotientSpace n →ₗ[ℝ] ℝ
  integral : ∀ h : Form, h.IsHomogeneous (n - 1 + (n - 1)) → L (reduce 0 h) = average h
  kills_f : ∀ h : Form, reduce 0 (h * f) = 0
  kills_g : ∀ h : Form, reduce 0 (h * g) = 0
  z_one : ∀ h : Form, reduce 0 (X 2 * h) = reduce 0 h
  /-- Multiplication by `X` in the central affine quotient expressed in fixed coordinates. -/
  mulX : QuotientSpace n →ₗ[ℝ] QuotientSpace n
  /-- Multiplication by `Y` in the central affine quotient expressed in fixed coordinates. -/
  mulY : QuotientSpace n →ₗ[ℝ] QuotientSpace n
  x_action : ∀ h : Form, reduce 0 (X 0 * h) = mulX (reduce 0 h)
  y_action : ∀ h : Form, reduce 0 (X 1 * h) = mulY (reduce 0 h)
  nonzero : ∀ i, reduce 0 (D.rows i).det ≠ 0
  /-- The continuous determinant vector depending on the deformation and the affine point. -/
  B : Point → Point → QuotientSpace n
  agrees : ∀ i, B 0 (D.center i) = reduce 0 (D.rows i).det
  continuous_B : Continuous (fun z : Point × Point => B z.1 z.2)
  continuous_Q : Continuous (fun z : Point × Test n => reduce z.1 ((test z.2) ^ 2))

variable {D : Chart P n f g}

/-- The reduction at `u` of the square of the test form corresponding to `a`. -/
def Reduction.square (R : Reduction D) (u : Point) (a : Test n) :=
  R.reduce u ((R.test a) ^ 2)

theorem Reduction.positive (R : Reduction D) (a : Test n) (ha : a ≠ 0) :
    0 < R.L (R.square 0 a) := by
  have hn : R.test a ≠ 0 := fun h => ha (R.test_injective (h.trans (map_zero R.test).symm))
  rw [Reduction.square, R.integral]
  · exact average_square_pos (R.test_degree a) hn
  · rw [pow_two]
    exact (R.test_degree a).mul (R.test_degree a)

theorem Reduction.actions (R : Reduction D) (i : P) :
    R.mulX (R.B 0 (D.center i)) = (D.center i).1 • R.B 0 (D.center i) ∧
    R.mulY (R.B 0 (D.center i)) = (D.center i).2 • R.B 0 (D.center i) := by
  have h₁ := congrArg (R.reduce 0) (D.rows i).adjugate.1
  have h₂ := congrArg (R.reduce 0) (D.rows i).adjugate.2
  rw [R.agrees]
  rw [sub_mul, mul_assoc (C _), ← smul_eq_C_mul, map_sub, map_smul, R.z_one,
    R.x_action, map_sub, R.kills_f, R.kills_g, sub_zero, sub_eq_zero] at h₁
  rw [sub_mul, mul_assoc (C _), ← smul_eq_C_mul, map_sub, map_smul, R.z_one,
    R.y_action, map_sub, R.kills_g, R.kills_f, sub_zero, sub_eq_zero] at h₂
  exact ⟨h₁, h₂⟩

variable [Fintype P] [DecidableEq P]

/-- Regular fibers matching the reduction data and chart degrees exist at every tolerance. -/
def Reduction.HasRegularFibers (R : Reduction D) : Prop :=
  ∀ ε > 0, Nonempty (RegularFiber D.center D.degree R.square R.B (jacobian f g) ε)

/-- The signed bound's geometric inputs assembled from a reduction and its regular fibers. -/
def Reduction.presentation (R : Reduction D) (h : R.HasRegularFibers) :
    Presentation n D.center D.boundary R.L R.square R.B (jacobian f g) where
  dimV := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self _)
  dimA := by rw [Module.finrank_pi, Fintype.card_fin]
  square_continuous := R.continuous_Q
  square_scale := by
    intro u c a
    rw [Reduction.square, map_smul, smul_eq_C_mul, mul_pow, ← map_pow,
      ← smul_eq_C_mul, map_smul]
    rfl
  positive := R.positive
  determinant_continuous := R.continuous_B
  distinct := D.distinct
  X := R.mulX
  Y := R.mulY
  nonzero i := by rw [R.agrees]; exact R.nonzero i
  first i := (R.actions i).1
  second i := (R.actions i).2
  regular := h

end ForgetDB.Harmonics.Signed
