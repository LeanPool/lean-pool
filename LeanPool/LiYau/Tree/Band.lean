/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A smooth logarithmic test that detects the energy between two levels -/

@[expose] public section

open Set Filter Topology Real
namespace LiYau.Tree
noncomputable section
namespace Band
variable (a ε δ : ℝ) {u : ℝ}


/-- The arctangent of the shifted and scaled logarithmic time. -/
def angle (t : ℝ) := arctan ((log (t+ε)-a)/δ)
/-- The decreasing weight obtained from the angle on the band. -/
def weight (t : ℝ) := 2 - angle a ε δ t
/-- The derivative of the arctangent with respect to logarithmic time. -/
def rate (t : ℝ) := 1 / (δ * (1 + ((log (t+ε)-a)/δ)^2))
/-- The negative weight divided by the shifted time. -/
def test (t : ℝ) := -(weight a ε δ t) / (t+ε)
/-- The ordinary time derivative of the band angle. -/
def angleD (t : ℝ) := rate a ε δ t / (t+ε)
/-- The ordinary time derivative of the band test. -/
def testD (t : ℝ) := (rate a ε δ t + weight a ε δ t) / (t+ε)^2

theorem angle_le (t : ℝ) : |angle a ε δ t| ≤ 2 := by
  unfold angle
  rw [abs_le]
  exact ⟨le_of_lt (lt_trans (by linarith [pi_lt_four]) (neg_pi_div_two_lt_arctan _)),
    le_of_lt (lt_trans (arctan_lt_pi_div_two _) (by linarith [pi_lt_four]))⟩

theorem weight_bounds (t : ℝ) : 0 ≤ weight a ε δ t ∧ weight a ε δ t ≤ 4 := by
  obtain ⟨l,r⟩ := abs_le.mp (angle_le a ε δ t)
  unfold weight
  constructor <;> linarith

theorem angle_deriv (i : u ∈ Ioi (-ε)) :
    HasDerivAt (angle a ε δ) (angleD a ε δ u) u := by
  have p : 0 < u+ε := by change -ε < u at i; linarith
  have e := ((((hasDerivAt_id' u).add_const ε).log p.ne').sub_const a).div_const δ
  convert (hasDerivAt_arctan _).comp u e using 1
  · rfl
  unfold angleD rate
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem test_deriv (i : u ∈ Ioi (-ε)) :
    HasDerivAt (test a ε δ) (testD a ε δ u) u := by
  have p : 0 < u+ε := by change -ε < u at i; linarith
  have l := ((angle_deriv a ε δ i).const_sub 2).neg
  convert l.div ((hasDerivAt_id' u).add_const ε) p.ne' using 1
  · rfl
  unfold testD angleD weight
  simp only [Pi.neg_apply]
  field_simp
  ring


theorem nz (t : ℝ) (i : t ∈ Ioi (-ε)) : t + ε ≠ 0 := by
  change -ε < t at i
  exact (by linarith : 0 < t+ε).ne'

theorem rate_cont (p : 0 < δ) : ContinuousOn (rate a ε δ) (Ioi (-ε)) := by
  have l := (continuousOn_id.add continuousOn_const).log (nz ε)
  have c : ContinuousOn (fun x => ((log (x+ε)-a)/δ)^2) (Ioi (-ε)) :=
    ((l.sub continuousOn_const).div_const δ).pow 2
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add c))
    (fun t _ => mul_ne_zero p.ne' (by positivity : 1 + ((log (t+ε)-a)/δ)^2 ≠ 0))

theorem angleD_cont (p : 0 < δ) : ContinuousOn (angleD a ε δ) (Ioi (-ε)) :=
  (rate_cont a ε δ p).div (continuousOn_id.add continuousOn_const) (nz ε)

theorem testD_cont (p : 0 < δ) : ContinuousOn (testD a ε δ) (Ioi (-ε)) := by
  have c : ContinuousOn (angle a ε δ) (Ioi (-ε)) :=
    fun t ht => (angle_deriv a ε δ ht).continuousAt.continuousWithinAt
  exact ((rate_cont a ε δ p).add (continuousOn_const.sub c)).div
    ((continuousOn_id.add continuousOn_const).pow 2) (fun t i => pow_ne_zero _ (nz ε t i))

end Band
end
end LiYau.Tree
