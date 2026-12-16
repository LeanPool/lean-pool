/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# ForceDerivative

(section `Deriv` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Filter Topology

namespace Figure8

/-- derivative of the pair force `d/‖d‖³` in direction `e` -/
noncomputable def jf (d e : ℂ) : ℂ :=
  e / ((‖d‖ ^ 3 : ℝ) : ℂ) - d * ((3 * (d.re * e.re + d.im * e.im) / ‖d‖ ^ 5 : ℝ) : ℂ)

lemma hasDerivAt_re {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) :
    HasDerivAt (fun s => (d s).re) e.re t := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  exact this

lemma hasDerivAt_im {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) :
    HasDerivAt (fun s => (d s).im) e.im t := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  exact this

lemma norm_eq_sqrt' (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]

theorem hasDerivAt_force {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) (h0 : d t ≠ 0) :
    HasDerivAt (fun s => d s / ((‖d s‖ ^ 3 : ℝ) : ℂ)) (jf (d t) e) t := by
  set N := fun s => (d s).re ^ 2 + (d s).im ^ 2
  have hN : HasDerivAt N (2 * (d t).re * e.re + 2 * (d t).im * e.im) t := by
    have h1 := (hasDerivAt_re hd).pow 2
    have h2 := (hasDerivAt_im hd).pow 2
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have hn0 : 0 < ‖d t‖ := norm_pos_iff.mpr h0
  have hNt : N t = ‖d t‖ ^ 2 := by
    simp only [N]; rw [norm_eq_sqrt', Real.sq_sqrt (by positivity)]
  have hN0 : N t ≠ 0 := by rw [hNt]; positivity
  have hsq := hN.sqrt hN0
  have hnorm : (fun s => Real.sqrt (N s)) = fun s => ‖d s‖ := by
    funext s; simp only [N]; rw [norm_eq_sqrt']
  rw [hnorm] at hsq
  have hst : Real.sqrt (N t) = ‖d t‖ := by rw [hNt, Real.sqrt_sq hn0.le]
  rw [hst] at hsq
  have h3 := (hsq.pow 3).inv (pow_ne_zero 3 hn0.ne')
  have h4 := h3.ofReal_comp
  have h5 := hd.mul h4
  have heq : (fun s => d s / ((‖d s‖ ^ 3 : ℝ) : ℂ)) = fun s => d s * (((‖d s‖ ^ 3)⁻¹ : ℝ) : ℂ) := by
    funext s; rw [div_eq_mul_inv]; push_cast; rfl
  rw [heq]
  refine h5.congr_deriv ?_
  unfold jf
  have hn : ‖d t‖ ≠ 0 := hn0.ne'
  have hb : (-(↑(3 : ℕ) * ‖d t‖ ^ (3 - 1) * ((2 * (d t).re * e.re + 2 * (d t).im * e.im) / (2 * ‖d
      t‖))) /
      ((fun s => ‖d s‖) ^ 3) t ^ 2) = -(3 * ((d t).re * e.re + (d t).im * e.im) / ‖d t‖ ^ 5) := by
    simp only [Pi.pow_apply]; field_simp; ring
  rw [hb]
  simp only [Pi.inv_apply, Pi.pow_apply]
  rw [div_eq_mul_inv]; push_cast; ring

end Figure8
