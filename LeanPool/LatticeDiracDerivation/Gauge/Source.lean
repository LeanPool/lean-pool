/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
a45d64dff55ceb987c238a5996aa9732f9dd1b28.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.Connection
public import LeanPool.LatticeDiracDerivation.Gauge.C19Test

/-! # Source from varying the added phase of one charged bond -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

open Complex

/-- u is the source wedge component and w the already transported target one.
The perturbation t changes the existing phase by exp(−i k t). -/
def energy (u w : ℂ) (k t : ℝ) := normSq (parallelPhase k t * w - u)

/-- Variation of the transported scalar energy. -/
def response (u w : ℂ) (k : ℝ) := 2*k*(w.re*u.im - w.im*u.re)

theorem expanded (u w : ℂ) (k t : ℝ) :
    energy u w k t =
      (Real.cos (k*t)*w.re + Real.sin (k*t)*w.im - u.re)^2 +
      (Real.cos (k*t)*w.im - Real.sin (k*t)*w.re - u.im)^2 := by
  simp [energy, parallelPhase, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  ring

theorem energy_derivative (u w : ℂ) (k : ℝ) :
    HasDerivAt (energy u w k) (response u w k) 0 := by
  have hd := (hasDerivAt_id' (0 : ℝ)).const_mul k
  have c := hd.cos
  have s := hd.sin
  have x := (((c.mul_const w.re).add (s.mul_const w.im)).sub_const u.re).pow 2
  have y := (((c.mul_const w.im).sub (s.mul_const w.re)).sub_const u.im).pow 2
  convert x.add y using 1
  · funext t
    exact expanded u w k t
  · simp [response]
    ring

variable {S : Type}

/-- Vary one directed bond. If multiple action terms share the same variable,
their responses must be added with the corresponding orientation signs. -/
def varyBond (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ) (k t : ℝ) :=
  linkedBond r s e (fun x y => parallelPhase k t * L x y)

/-- Directed matter contribution to a link variation. -/
def bondCurrent (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ) (k : ℝ) :=
  e.weight / (2*r^2) * ∑ i : Fin 3,
    response (area s i e.source) (L e.source e.target * area s i e.target) k

theorem bond_response (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ) (k : ℝ) :
    HasDerivAt (varyBond r s e L k) (bondCurrent r s e L k) 0 := by
  unfold varyBond linkedBond bondCurrent density delta
  simp only [mul_assoc]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  exact energy_derivative _ _ _

/-- Conditional sourced equation for the added field term minus one linked bond. -/
theorem sourced_equation (h : ℝ) (a : Potential) (j : Axis) (x : Site4)
    (r : ℝ) (s : State S) (e : Bond S) (L : S → S → ℂ) (k : ℝ) :
    HasDerivAt (fun t => localAction h a j x 0 t - varyBond r s e L k t) 0 0 ↔
      ∑ i, divergenceTerm h a j x i = bondCurrent r s e L k := by
  have d := (variation h a j x 0).sub (bond_response r s e L k)
  rw [sub_zero] at d
  constructor
  · intro he
    exact sub_eq_zero.mp (d.unique he)
  · intro he
    rw [he, sub_self] at d
    exact d

/-- A shared link contributes every affected directed bond, with signed rates. -/
theorem shared_source {E : Type} [Fintype E] (h : ℝ) (a : Potential) (j : Axis) (x : Site4)
    (r : ℝ) (s : State S) (edges : E → Bond S) (L : S → S → ℂ) (k : E → ℝ) :
    HasDerivAt (fun t => localAction h a j x 0 t -
      ∑ e, varyBond r s (edges e) L (k e) t) 0 0 ↔
      ∑ i, divergenceTerm h a j x i = ∑ e, bondCurrent r s (edges e) L (k e) := by
  have d := (variation h a j x 0).sub (HasDerivAt.fun_sum (u := Finset.univ)
    (fun e _ => bond_response r s (edges e) L (k e)))
  rw [sub_zero] at d
  constructor
  · intro he
    exact sub_eq_zero.mp (d.unique he)
  · intro he
    rw [he, sub_self] at d
    exact d

end
end LeanGauge
