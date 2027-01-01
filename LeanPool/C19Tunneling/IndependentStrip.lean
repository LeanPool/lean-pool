/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/

/- Adapted from gpartin/LeanTunnelingDerivation at exact revision
  1bed4b1c7ccda61e948a00f0a8e7e8e23953de65. Upstream MIT notice retained in existing project
  entry. -/
module

public import LeanPool.C19Tunneling.Hyperbolic
public import LeanPool.C19Tunneling.Scattering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence

/-! The independent polynomial and Jacobi difference-expression targets for
 the actual scalar rows. The nonlinear reciprocal two-field splice obstruction
 remains distinct: this comparison supplies no freely evolving barrier state. -/

@[expose] public section

namespace Tunneling.IndependentStrip
noncomputable section
open Polynomial Polynomial.Chebyshev Finset
open scoped ComplexConjugate

/-- The native strip coefficient is precisely Mathlib's second-kind Chebyshev
 polynomial at the scalar recurrence coefficient divided by two. This includes
 the zero-width case via the independently defined index −1 polynomial. -/
theorem strip_chebyshev (b : ℝ) (n : ℕ) :
    stripPoly b n = (U ℝ ((n : ℤ)-1)).eval (b/2) :=
  Tunneling.strip_chebyshev b n

/-- The independent Chebyshev hyperbolic identity gives the native strip
 growth formula, including zero width. -/
theorem strip_sinh_from_chebyshev (g : ℝ) (n : ℕ) :
    Real.sinh g * stripPoly (2 * Real.cosh g) n = Real.sinh ((n : ℝ) * g) :=
  Tunneling.strip_sinh_scaled g n

/-- The incoming-normalized native bond current quotient is computed using
 the independently evaluated Chebyshev polynomial, not a new transfer model. -/
theorem transmission_chebyshev {z : ℂ} (hz : 0 < z.im) (hUnit : Complex.normSq z = 1)
    (b : ℝ) (n : ℕ) :
    current ((incoming z (through b z n))⁻¹ * z,
      (incoming z (through b z n))⁻¹ * 1) / z.im =
      1 / (1 + (b - 2*z.re)^2 * ((U ℝ ((n : ℤ)-1)).eval (b/2))^2 / (4*z.im^2)) := by
  rw [transmitted_current_fraction hz, transmission_formula hz hUnit, strip_chebyshev]

/-- Independent hyperbolic Chebyshev evaluation yields the usual exponential
 strip formula on the very same outgoing-normalized and incident-normalized
 amplitudes. No continuum barrier or physical frequency assumption is added. -/
theorem native_current_hyperbolic_from_chebyshev {g θ : ℝ}
    (hg : 0 < g) (hθ : 0 < Real.sin θ) (n : ℕ) :
    current ((incoming (leadPhase θ) (through (2*Real.cosh g) (leadPhase θ) n))⁻¹ * leadPhase θ,
      (incoming (leadPhase θ) (through (2*Real.cosh g) (leadPhase θ) n))⁻¹ * 1) /
      (leadPhase θ).im =
      1 / (1 + ((Real.cosh g - Real.cos θ) / (Real.sin θ * Real.sinh g))^2 *
        (Real.sinh ((n : ℝ)*g))^2) := by
  rw [transmitted_current_fraction hθ]
  exact hyperbolic_transmission hg hθ n

/-- The independent Jacobi difference expression has unit hopping and
 diagonal −b, so its zero-spectral-parameter recurrence is the native one. -/
def jacobiFirst (b : ℝ) : ℕ → ℂ :=
  TauCeti.JacobiMatrix.firstKindSeq (fun _ => 1) (fun _ => -b) 0

/-- The second independent Jacobi solution used for the native strip depth. -/
def jacobiSecond (b : ℝ) : ℕ → ℂ :=
  TauCeti.JacobiMatrix.secondKindSeq (fun _ => 1) (fun _ => -b) 0

private theorem first_recurrence (b : ℝ) (n : ℕ) :
    jacobiFirst b (n+2) = (b : ℂ) * jacobiFirst b (n+1) - jacobiFirst b n := by
  simp [jacobiFirst, TauCeti.JacobiMatrix.firstKindSeq_add_two]

private theorem second_recurrence (b : ℝ) (n : ℕ) :
    jacobiSecond b (n+2) = (b : ℂ) * jacobiSecond b (n+1) - jacobiSecond b n := by
  simp [jacobiSecond, TauCeti.JacobiMatrix.secondKindSeq_add_two]

/-- Match both actual native outgoing samples z,1, not just formal
 characteristic roots, to the independent first/second-kind Jacobi solutions. -/
theorem depth_jacobi_basis (b : ℝ) (z : ℂ) (n : ℕ) :
    depthValue b z n = z * jacobiFirst b n + (1 - (b : ℂ)*z) * jacobiSecond b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [depthValue, jacobiFirst, jacobiSecond]
  | one =>
    simp [depthValue, through, jacobiFirst, jacobiSecond]
    ring
  | more n ih₀ ih₁ =>
    have h : depthValue b z (n+2) = (b : ℂ)*depthValue b z (n+1) - depthValue b z n := by
      linear_combination interior_row b z n
    rw [h, ih₀, ih₁, first_recurrence, second_recurrence]
    ring

/-- The independent Jacobi expression vanishes in every interior row and
 records the precisely determined outgoing-boundary residual at the end of
 the half-line representation. -/
theorem depth_jacobi_boundary (b : ℝ) (z : ℂ) (n : ℕ) :
    TauCeti.JacobiMatrix.jacobiExpr (fun _ => 1) (fun _ => -b) (depthValue b z) n =
      if n = 0 then 1-(b : ℂ)*z else 0 := by
  cases n with
  | zero => simp [TauCeti.JacobiMatrix.jacobiSeq_zero, depthValue, through, neg_mul,
      sub_eq_add_neg]
  | succ n =>
    simp only [TauCeti.JacobiMatrix.jacobiExpr_apply, TauCeti.JacobiMatrix.jacobiSeq_succ,
      Complex.ofReal_one, one_mul, Complex.ofReal_neg, Nat.succ_ne_zero, ite_false]
    linear_combination interior_row b z n

private theorem conj_depth_jacobi_boundary (b : ℝ) (z : ℂ) (n : ℕ) :
    TauCeti.JacobiMatrix.jacobiExpr (fun _ => 1) (fun _ => -b)
      (fun j => conj (depthValue b z j)) n = if n = 0 then 1-(b : ℂ)*conj z else 0 := by
  cases n with
  | zero => simp [TauCeti.JacobiMatrix.jacobiSeq_zero, depthValue, through, neg_mul,
      sub_eq_add_neg]
  | succ n =>
    simp only [TauCeti.JacobiMatrix.jacobiExpr_apply, TauCeti.JacobiMatrix.jacobiSeq_succ,
      Complex.ofReal_one, one_mul, Complex.ofReal_neg, Nat.succ_ne_zero, ite_false]
    have h := congrArg conj (interior_row b z n)
    simp only [map_add, map_mul, Complex.conj_ofReal] at h
    linear_combination h

/-- The independent Jacobi Green sum, evaluated on the actual native outgoing
 depth sequence and its conjugate, yields the exact boundary Wronskian. -/
theorem native_jacobi_green (b : ℝ) (z : ℂ) (n : ℕ) :
    TauCeti.JacobiMatrix.wronskian (fun _ => 1) (fun j => conj (depthValue b z j))
      (depthValue b z) n = z - conj z := by
  rw [← TauCeti.JacobiMatrix.sum_jacobiExpr_mul_sub (fun _ => 1) (fun _ => -b),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · rw [conj_depth_jacobi_boundary, depth_jacobi_boundary]
    simp [depthValue]
    ring
  · intro j _ hj
    simp [conj_depth_jacobi_boundary, depth_jacobi_boundary, hj]

/-- The native oriented conserved bond current follows from the external
 Green identity, with the real/imaginary sign convention kept explicit. -/
theorem native_current_from_jacobi (b : ℝ) (z : ℂ) (n : ℕ) :
    current (through b z n) = z.im := by
  have h := congrArg Complex.im (native_jacobi_green b z n)
  rw [← depth_pair]
  simp [TauCeti.JacobiMatrix.wronskian_def, current, Complex.mul_im, Complex.sub_im]
    at h ⊢
  linarith

/-- The imported fundamental pair has a unit Wronskian for every plane,
 which certifies that the outgoing boundary match uses two independent modes. -/
theorem imported_pair_wronskian (b : ℝ) (n : ℕ) :
    TauCeti.JacobiMatrix.wronskian (fun _ => 1) (jacobiSecond b) (jacobiFirst b) n = 1 := by
  exact TauCeti.JacobiMatrix.wronskian_secondKindSeq_firstKindSeq
    (fun _ _ => one_ne_zero) (fun _ => -b) 0

/-- An exact nonzero current/finite transmission witness evaluated using
 imported Chebyshev and Green identities. -/
theorem imported_strip_witness :
    current (through (5/2) Complex.I 1) = 1 ∧
      current ((incoming Complex.I (through (5/2) Complex.I 1))⁻¹ * Complex.I,
        (incoming Complex.I (through (5/2) Complex.I 1))⁻¹ * 1) / Complex.I.im = 16/41 := by
  constructor
  · simpa using native_current_from_jacobi (5/2) Complex.I 1
  · rw [transmission_chebyshev (by norm_num) (by simp)]
    norm_num

end
end Tunneling.IndependentStrip
