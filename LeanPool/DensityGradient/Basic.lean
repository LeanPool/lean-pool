/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Density-gradient sector: basic 2x2 rational matrices

Real representation used throughout: `gamma = [[0,1],[-1,0]]`
(squares to `-I`), `sigma3 = [[1,0],[0,-1]]`, they anticommute.
Hamiltonian symbol `H = gamma * D + sigma3 * r` where `D` is a
derivative-like operator and `r` density-set mass. Exact `Rat`
algebra only, Lean core, no Mathlib. Candidate only: coupling
`r(rho)` and calibration are declared inputs, not derived nature.
-/

namespace LeanPool.DensityGradient

public section

/-- Absolute value on Rat (core has no absRat (.) notation). -/
@[expose] def absRat (x:Rat) : Rat := if 0 ≤ x then x else -x
theorem absRat_of_nonneg {x:Rat}(h:0≤x) : absRat x = x := by simp [absRat, h]
theorem absRat_of_neg {x:Rat}(h:¬0≤x) : absRat x = -x := by simp [absRat, h]
theorem absRat_nonneg (x:Rat) : 0 ≤ absRat x := by unfold absRat; split <;> grind
theorem absRat_mul (x y:Rat) : absRat (x*y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
      absRat_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hxy : ¬ 0 ≤ x*y := by
      intro h; apply hy
      have : 0 < x := by grind
      have hpos := Rat.mul_pos this (show (0:Rat) < -y by grind)
      have he : x * (-y) = -(x*y) := by grind
      grind
    rw [absRat_of_nonneg hx, absRat_of_neg hy, absRat_of_neg hxy]; grind
  · have hxy : ¬ 0 ≤ x*y := by
      intro h; apply hx
      have : 0 < y := by grind
      have hpos := Rat.mul_pos (show (0:Rat) < -x by grind) this
      have he : (-x) * y = -(x*y) := by grind
      grind
    rw [absRat_of_neg hx, absRat_of_nonneg hy, absRat_of_neg hxy]; grind
  · have hxy : 0 ≤ x*y := by
      have h := Rat.mul_nonneg (show (0:Rat) ≤ -x by grind)
        (show (0:Rat) ≤ -y by grind)
      grind
    rw [absRat_of_neg hx, absRat_of_neg hy, absRat_of_nonneg hxy]; grind
theorem absRat_le_mul {a b B P:Rat} (hP:0≤P)(h1:a≤B)(h2:b≤P)
    (ha:0≤a) : a*b ≤ B*P := by
  have step1 : a*b ≤ a*P := Rat.mul_le_mul_of_nonneg_left h2 ha
  have step2 : a*P ≤ B*P := Rat.mul_le_mul_of_nonneg_right h1 hP
  grind
theorem absRat_neg (x:Rat) : absRat (-x) = absRat x := by unfold absRat; split <;> split <;> grind

/-- 2x2 rational matrix. -/
structure Mat2 where
  /-- Upper-left entry. -/
  a : Rat
  /-- Upper-right entry. -/
  b : Rat
  /-- Lower-left entry. -/
  c : Rat
  /-- Lower-right entry. -/
  d : Rat
deriving DecidableEq, Repr

namespace Mat2

/-- Entrywise matrix addition. -/
@[expose] def add (m n : Mat2) : Mat2 := ⟨m.a+n.a, m.b+n.b, m.c+n.c, m.d+n.d⟩
/-- The entrywise additive inverse. -/
@[expose] def neg (m : Mat2) : Mat2 := ⟨-m.a, -m.b, -m.c, -m.d⟩
/-- Entrywise matrix subtraction. -/
@[expose] def sub (m n : Mat2) : Mat2 := add m (neg n)
/-- Multiplication of every entry by a rational scalar. -/
@[expose] def smul (s : Rat) (m : Mat2) : Mat2 := ⟨s*m.a, s*m.b, s*m.c, s*m.d⟩
/-- Row-by-column matrix multiplication. -/
@[expose] def mul (m n : Mat2) : Mat2 :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩
/-- The matrix with rows and columns exchanged. -/
@[expose] def transpose (m : Mat2) : Mat2 := ⟨m.a, m.c, m.b, m.d⟩
/-- The sum of the two diagonal entries. -/
@[expose] def trace (m : Mat2) : Rat := m.a + m.d
/-- The signed difference of the diagonal and off-diagonal products. -/
@[expose] def det (m : Mat2) : Rat := m.a*m.d - m.b*m.c
/-- The matrix with all entries zero. -/
@[expose] def zero : Mat2 := ⟨0,0,0,0⟩
/-- The identity matrix. -/
@[expose] def one : Mat2 := ⟨1,0,0,1⟩
/-- Derivative gamma matrix, squares to -I. -/
@[expose] def gamma : Mat2 := ⟨0,1,-1,0⟩
/-- Mass matrix sigma3. -/
@[expose] def sigma3 : Mat2 := ⟨1,0,0,-1⟩
/-- sigma1, gradient-term matrix up to sign. -/
@[expose] def sigma1 : Mat2 := ⟨0,1,1,0⟩

theorem ext {m n : Mat2} (h1:m.a=n.a)(h2:m.b=n.b)(h3:m.c=n.c)(h4:m.d=n.d) : m=n := by
  cases m; cases n; simp_all

@[simp] theorem add_a (m n:Mat2) : (add m n).a = m.a+n.a := rfl
@[simp] theorem add_b (m n:Mat2) : (add m n).b = m.b+n.b := rfl
@[simp] theorem add_c (m n:Mat2) : (add m n).c = m.c+n.c := rfl
@[simp] theorem add_d (m n:Mat2) : (add m n).d = m.d+n.d := rfl
@[simp] theorem smul_a (s:Rat)(m:Mat2) : (smul s m).a = s*m.a := rfl
@[simp] theorem smul_b (s:Rat)(m:Mat2) : (smul s m).b = s*m.b := rfl
@[simp] theorem smul_c (s:Rat)(m:Mat2) : (smul s m).c = s*m.c := rfl
@[simp] theorem smul_d (s:Rat)(m:Mat2) : (smul s m).d = s*m.d := rfl

theorem add_comm (m n:Mat2) : add m n = add n m := by
  apply ext <;> simp [add] <;> grind
theorem add_assoc (m n p:Mat2) : add (add m n) p = add m (add n p) := by
  apply ext <;> simp [add] <;> grind
theorem add_zero (m:Mat2) : add m zero = m := by
  apply ext <;> simp [add, zero] <;> grind
theorem zero_add (m:Mat2) : add zero m = m := by
  apply ext <;> simp [add, zero] <;> grind
theorem mul_one (m:Mat2) : mul m one = m := by
  apply ext <;> simp [mul, one] <;> grind
theorem one_mul (m:Mat2) : mul one m = m := by
  apply ext <;> simp [mul, one] <;> grind
theorem mul_zero (m:Mat2) : mul m zero = zero := by
  apply ext <;> simp [mul, zero] <;> grind
theorem zero_mul (m:Mat2) : mul zero m = zero := by
  apply ext <;> simp [mul, zero] <;> grind
theorem mul_assoc (m n p:Mat2) : mul (mul m n) p = mul m (mul n p) := by
  apply ext <;> simp [mul] <;> grind
theorem mul_add (m n p:Mat2) : mul m (add n p) = add (mul m n) (mul m p) := by
  apply ext <;> simp [mul, add] <;> grind
theorem add_mul (m n p:Mat2) : mul (add m n) p = add (mul m p) (mul n p) := by
  apply ext <;> simp [mul, add] <;> grind
theorem smul_mul (s:Rat)(m n:Mat2) : mul (smul s m) n = smul s (mul m n) := by
  apply ext <;> simp [mul, smul] <;> grind
theorem mul_smul (s:Rat)(m n:Mat2) : mul m (smul s n) = smul s (mul m n) := by
  apply ext <;> simp [mul, smul] <;> grind
theorem smul_add (s:Rat)(m n:Mat2) : smul s (add m n) = add (smul s m) (smul s n) := by
  apply ext <;> simp [smul, add] <;> grind
theorem add_smul (s t:Rat)(m:Mat2) : smul (s+t) m = add (smul s m) (smul t m) := by
  apply ext <;> simp [smul, add] <;> grind
theorem smul_smul (s t:Rat)(m:Mat2) : smul s (smul t m) = smul (s*t) m := by
  apply ext <;> simp [smul] <;> grind
theorem transpose_mul (m n:Mat2) : transpose (mul m n) = mul (transpose n) (transpose m) := by
  apply ext <;> simp [mul, transpose] <;> grind
theorem transpose_transpose (m:Mat2) : transpose (transpose m) = m := by
  apply ext <;> simp [transpose] <;> grind
theorem trace_add (m n:Mat2) : trace (add m n) = trace m + trace n := by
  simp [trace, add] <;> grind
theorem trace_smul (s:Rat)(m:Mat2) : trace (smul s m) = s * trace m := by
  simp [trace, smul] <;> grind
theorem trace_mul_comm (m n:Mat2) : trace (mul m n) = trace (mul n m) := by
  simp [trace, mul] <;> grind
theorem det_mul (m n:Mat2) : det (mul m n) = det m * det n := by
  simp [det, mul] <;> grind
theorem det_smul (s:Rat)(m:Mat2) : det (smul s m) = s*s * det m := by
  simp [det, smul] <;> grind
theorem det_transpose (m:Mat2) : det (transpose m) = det m := by
  simp [det, transpose] <;> grind

theorem gamma_sq : mul gamma gamma = neg one := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem sigma3_sq : mul sigma3 sigma3 = one := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem sigma1_sq : mul sigma1 sigma1 = one := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem gamma_sigma3 : mul gamma sigma3 = neg sigma1 := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem sigma3_gamma : mul sigma3 gamma = sigma1 := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem anticommute : add (mul gamma sigma3) (mul sigma3 gamma) = zero := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem gamma_transpose : transpose gamma = neg gamma := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem sigma3_transpose : transpose sigma3 = sigma3 := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem sigma1_transpose : transpose sigma1 = sigma1 := by apply ext <;> grind [mul, add, neg, transpose, gamma, sigma3, sigma1, one, zero]
theorem trace_gamma : trace gamma = 0 := by simp [trace, gamma] <;> grind
theorem trace_sigma3 : trace sigma3 = 0 := by simp [trace, sigma3] <;> grind
theorem trace_sigma1 : trace sigma1 = 0 := by simp [trace, sigma1] <;> grind
theorem det_gamma : det gamma = 1 := by simp [det, gamma] <;> grind
theorem det_sigma3 : det sigma3 = -1 := by simp [det, sigma3] <;> grind
theorem det_sigma1 : det sigma1 = -1 := by simp [det, sigma1] <;> grind

/-- Constant-coefficient symbol square: `(p gamma + r sigma3)^2
= (r^2 - p^2) I`. Gradient appears only when `p` is an operator
that does not commute with `r(x)` (Gradient module). -/
theorem symbol_sq (p r : Rat) :
    mul (add (smul p gamma) (smul r sigma3))
        (add (smul p gamma) (smul r sigma3))
      = smul (r*r - p*p) one := by
  apply ext <;> simp [mul, add, smul, gamma, sigma3, one] <;> grind

theorem symbol_trace (p r : Rat) :
    trace (add (smul p gamma) (smul r sigma3)) = 0 := by
  simp [trace, add, smul, gamma, sigma3] <;> grind
theorem symbol_det (p r : Rat) :
    det (add (smul p gamma) (smul r sigma3)) = p*p - r*r := by
  simp [det, add, smul, gamma, sigma3] <;> grind
/-- Mass eigenvalues are `+r, -r`: characteristic data trace 0,
det `-r^2` for pure mass term. Local rotation cannot change det. -/
theorem mass_det (r:Rat) : det (smul r sigma3) = -(r*r) := by
  simp [det, smul, sigma3] <;> grind
theorem mass_trace (r:Rat) : trace (smul r sigma3) = 0 := by
  simp [trace, smul, sigma3] <;> grind
theorem gradient_matrix_ne_zero : sigma1 ≠ zero := by intro h; have hb := congrArg Mat2.b h; simp [sigma1, zero] at hb
theorem gamma_ne_zero : gamma ≠ zero := by intro h; have hb := congrArg Mat2.b h; simp [gamma, zero] at hb
theorem sigma3_ne_zero : sigma3 ≠ zero := by intro h; have hb := congrArg Mat2.a h; simp [sigma3, zero] at hb

end Mat2

end

end LeanPool.DensityGradient
