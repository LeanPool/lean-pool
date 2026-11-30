/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Growth of the positive exterior Chebyshev branch

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
`lem:geom` (2)–(3), lines 184–189. DAG node: `G01L_ExteriorGrowth`.

The source uses the first-kind Chebyshev polynomial to locate the two bottom
corners of the polynomial host. This module states its positive exterior branch
properties for every natural index `s ≥ 1`; the host later uses `s ≥ 2`.
The polynomial and its evaluation are explicit local bindings of the existing
Mathlib objects. The inverse uses Mathlib's real `cosh` and `arcosh`.

The proof below expands an assertion left implicit in the manuscript, using the
hyperbolic evaluation identities for that same Chebyshev family. Its only proof
placeholder is the named theorem `Hilbert16.chebyshev_exterior_growth`.
-/

@[expose] public section

namespace Hilbert16

/-- The positive exterior Chebyshev branch increases from `1` to positive infinity,
has positive derivative, and maps `(1,∞)` bijectively onto itself with the displayed inverse.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1,
`lem:geom` (2)–(3), lines 184–189; DAG node `G01L_ExteriorGrowth`.
The following proof supplies the exterior-branch details omitted in the source.

1. Put `r = (s : ℝ)`, so `r ≥ 1` and `r > 0`. For `x ≥ 1`, set `t = arcosh x`.
   The leaves `M_G01L_CoshArcosh` and `M_G01L_ArcoshNonneg` give `cosh t = x`
   and `t ≥ 0`. The leaf `M_G01L_ChebyshevCosh`, namely
   `Polynomial.Chebyshev.T_real_cosh`, gives `p x = cosh (r*t)`.
   If `x > 1`, then `t = 0` would imply `x = cosh 0 = 1`, so `t > 0`.
   Applying the same Chebyshev identity at `t = 0` gives `p 1 = 1`.

2. For `1 ≤ x < y`, put `t = arcosh x` and `u = arcosh y`. Both are nonnegative.
   If `u ≤ t`, monotonicity of `cosh` on nonnegative arguments gives `y ≤ x`,
   a contradiction. Thus `t < u`, so `r*t < r*u`. The leaf
   `M_G01L_CoshStrictMono`, namely `Real.cosh_strictMonoOn`, gives
   `p x = cosh (r*t) < cosh (r*u) = p y`. Its non-strict version used here
   follows by splitting a non-strict comparison into equality or strict order.
   This proves strict increase on the closed ray, including comparisons with `1`.

3. For `x ≥ 1`, the same coordinate satisfies `r*t - t = (r-1)*t ≥ 0`.
   Monotonicity of `cosh` gives `p x = cosh (r*t) ≥ cosh t = x`.
   Given any real threshold `A`, choose `X = max 1 A`. Every `x ≥ X` then
   satisfies `p x ≥ x ≥ A`, proving the full limit `Tendsto p atTop atTop`.

4. For `x > 1`, use `t = arcosh x > 0`. The leaf
   `M_G01L_ChebyshevDerivative`, namely `Polynomial.Chebyshev.T_derivative_eq_U`,
   evaluated at `x = cosh t`, gives
   `P.derivative.eval x = r * (U ℝ ((s : ℤ)-1)).eval (cosh t)`.
   Multiply by `sinh t` and use `M_G01L_ChebyshevUCosh`, namely
   `Polynomial.Chebyshev.U_real_cosh`, with integer index `(s : ℤ)-1`.
   Simplifying the index gives
   `P.derivative.eval x * sinh t = r * sinh (r*t)`.
   Both `sinh t` and `sinh (r*t)` are positive by `M_G01L_SinhPositive`
   (`Real.sinh_pos_iff`), since `t > 0` and `r > 0`. Dividing by `sinh t > 0`
   proves `P.derivative.eval x = r * sinh (r*t) / sinh t > 0`.
   The existing leaf `M_G01H_PolynomialEvalDeriv`, namely `Polynomial.deriv`,
   identifies this value with `deriv p x` and gives the ordinary derivative claim.

5. Given `a > 1`, set `v = arcosh a`, `t = v/r` and `b = cosh t`.
   Step 1 gives `v > 0`, hence `t > 0`; strict increase of `cosh` gives
   `b > cosh 0 = 1`. Chebyshev hyperbolic evaluation and `r*(v/r) = v` give
   `p b = cosh v = a`. If `c > 1` and `p c = a`, either `c < b`, `c = b`, or
   `b < c`. In the first and third cases step 2 contradicts `p c = p b`.
   Thus `c = b`. This proves both uniqueness and the explicit inverse formula.

6. For every `x > 1`, strict increase and `p 1 = 1` give `p x > 1`, so `p`
   maps `(1,∞)` into itself. Step 2 gives injectivity on that set, and step 5
   gives surjectivity onto it. Unfolding `Set.BijOn` gives the claimed bijection.
   Together with step 4 this is a bijection with positive ordinary derivative.

Edge cases: `s = 1` gives the identity polynomial, so the lower bound is equality
and both derivatives are `1`. The excluded index `s = 0` would give a constant
polynomial. The monotonicity domain includes `x = 1`, but the derivative quotient
is only used for `x > 1` and never divides by `sinh 0`. For `a = 1` the preimage
is `b = 1`, outside the open-ray inverse assertion, which therefore requires `a > 1`.
-/
theorem chebyshev_exterior_growth (s : ℕ) (hs : 1 ≤ s) :
    let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
    let p : ℝ → ℝ := fun x ↦ P.eval x
    p 1 = 1 ∧
      StrictMonoOn p (Set.Ici 1) ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ p x) ∧
      Filter.Tendsto p Filter.atTop Filter.atTop ∧
      (∀ x : ℝ, 1 < x → 0 < P.derivative.eval x) ∧
      (∀ a : ℝ, 1 < a →
        ∃ b : ℝ, 1 < b ∧ p b = a ∧
          b = Real.cosh (Real.arcosh a / (s : ℝ)) ∧
          (∀ c : ℝ, 1 < c → p c = a → c = b)) ∧
      Set.BijOn p (Set.Ioi 1) (Set.Ioi 1) ∧
      (∀ x : ℝ, 1 < x → 0 < deriv p x) := by
  let P : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (s : ℤ)
  let p : ℝ → ℝ := fun x ↦ P.eval x
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hspos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le zero_lt_one hsR
  have hcosh (t : ℝ) : p (Real.cosh t) = Real.cosh ((s : ℝ) * t) := by
    simp only [p, P, Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast]
  have hcoord (x : ℝ) (hx : 1 ≤ x) :
      p x = Real.cosh ((s : ℝ) * Real.arcosh x) := by
    calc
      p x = p (Real.cosh (Real.arcosh x)) := congrArg p (Real.cosh_arcosh hx).symm
      _ = Real.cosh ((s : ℝ) * Real.arcosh x) := hcosh _
  have htpos (x : ℝ) (hx : 1 < x) : 0 < Real.arcosh x := by
    apply lt_of_le_of_ne (Real.arcosh_nonneg hx.le)
    intro heq
    have h := Real.cosh_arcosh hx.le
    rw [← heq, Real.cosh_zero] at h
    exact (ne_of_lt hx) h
  have hone : p 1 = 1 := by simpa using hcosh 0
  have hmono : StrictMonoOn p (Set.Ici 1) := by
    intro x hx y hy hxy
    have htx := Real.arcosh_nonneg hx
    have hty := Real.arcosh_nonneg hy
    have htu : Real.arcosh x < Real.arcosh y := by
      apply lt_of_not_ge
      intro hle
      have h := Real.cosh_strictMonoOn.monotoneOn hty htx hle
      rw [Real.cosh_arcosh hy, Real.cosh_arcosh hx] at h
      exact (not_le_of_gt hxy) h
    rw [hcoord x hx, hcoord y hy]
    exact Real.cosh_strictMonoOn (mul_nonneg hspos.le htx)
      (mul_nonneg hspos.le hty) (mul_lt_mul_of_pos_left htu hspos)
  have hlower (x : ℝ) (hx : 1 ≤ x) : x ≤ p x := by
    have ht := Real.arcosh_nonneg hx
    have hmul : Real.arcosh x ≤ (s : ℝ) * Real.arcosh x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsR ht
    calc
      x = Real.cosh (Real.arcosh x) := (Real.cosh_arcosh hx).symm
      _ ≤ Real.cosh ((s : ℝ) * Real.arcosh x) :=
        Real.cosh_strictMonoOn.monotoneOn ht (mul_nonneg hspos.le ht) hmul
      _ = p x := (hcoord x hx).symm
  have htop : Filter.Tendsto p Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro a
    refine ⟨max 1 a, ?_⟩
    intro x hx
    exact (le_trans (le_max_right 1 a) hx).trans
      (hlower x (le_trans (le_max_left 1 a) hx))
  have hderiv (x : ℝ) (hx : 1 < x) : 0 < P.derivative.eval x := by
    have ht := htpos x hx
    have hsinh : 0 < Real.sinh (Real.arcosh x) := Real.sinh_pos_iff.mpr ht
    have hsinhmul : 0 < Real.sinh ((s : ℝ) * Real.arcosh x) :=
      Real.sinh_pos_iff.mpr (mul_pos hspos ht)
    have hU := Polynomial.Chebyshev.U_real_cosh (Real.arcosh x) ((s : ℤ) - 1)
    have hU' : (Polynomial.Chebyshev.U ℝ ((s : ℤ) - 1)).eval x *
        Real.sinh (Real.arcosh x) = Real.sinh ((s : ℝ) * Real.arcosh x) := by
      simpa only [Real.cosh_arcosh hx.le, Int.cast_sub, Int.cast_natCast, Int.cast_one,
        sub_add_cancel] using hU
    have hprod : P.derivative.eval x * Real.sinh (Real.arcosh x) =
        (s : ℝ) * Real.sinh ((s : ℝ) * Real.arcosh x) := by
      dsimp only [P]
      rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul]
      simp only [Int.cast_natCast, Polynomial.eval_natCast]
      rw [mul_assoc, hU']
    exact pos_of_mul_pos_left (hprod.trans_gt (mul_pos hspos hsinhmul)) hsinh.le
  have hinverse (a : ℝ) (ha : 1 < a) :
      ∃ b : ℝ, 1 < b ∧ p b = a ∧
        b = Real.cosh (Real.arcosh a / (s : ℝ)) ∧
        (∀ c : ℝ, 1 < c → p c = a → c = b) := by
    let b := Real.cosh (Real.arcosh a / (s : ℝ))
    have hb : 1 < b := by
      simpa only [Real.cosh_zero] using
        Real.cosh_strictMonoOn (Set.mem_Ici.mpr (le_refl (0 : ℝ)))
          (show Real.arcosh a / (s : ℝ) ∈ Set.Ici 0 from
            Set.mem_Ici.mpr (div_pos (htpos a ha) hspos).le) (div_pos (htpos a ha) hspos)
    have hpb : p b = a := by
      rw [hcosh, mul_div_cancel₀ _ hspos.ne', Real.cosh_arcosh ha.le]
    refine ⟨b, hb, hpb, rfl, ?_⟩
    intro c hc hpc
    exact hmono.injOn hc.le hb.le (hpc.trans hpb.symm)
  have hbij : Set.BijOn p (Set.Ioi 1) (Set.Ioi 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' : 1 < x := Set.mem_Ioi.mp hx
      apply Set.mem_Ioi.mpr
      rw [← hone]
      exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx'.le) hx'
    · intro x hx y hy hxy
      exact hmono.injOn (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le)
        (Set.mem_Ici.mpr (Set.mem_Ioi.mp hy).le) hxy
    · intro a ha
      obtain ⟨b, hb, hpb, _⟩ := hinverse a ha
      exact ⟨b, hb, hpb⟩
  refine ⟨hone, hmono, hlower, htop, hderiv, hinverse, hbij, ?_⟩
  intro x hx
  simpa only [p, Polynomial.deriv] using hderiv x hx

end Hilbert16
