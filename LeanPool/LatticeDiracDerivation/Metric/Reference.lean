/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Shared

/-! # Reference preparation for the C19 fields -/

@[expose] public section
namespace LeanMetric
open LeanGauge LeanDirac
noncomputable section


/-- Numerical preparation from C19FieldSectors/Stage2.lean. -/
def radius0 : ℝ := 7565233 / 500000

/-- Derivative of the radial load at the squared reference amplitude `radius0 ^ 2`. -/
def slope0 : ℝ := 15 * (radius0 ^ 2 - 361) ^ 4 / 19 ^ 8

/-- Squared amplitude of the second field selected by the reference preparation law. -/
def bath0 : ℝ := (slope0 * radius0 ^ 2 - radial (radius0 ^ 2)) / (3 / 2 * (1 - slope0))

/-- Second-field amplitude in the reference preparation. -/
def pop0 := Real.sqrt bath0

/-- Time step used in the reference preparation. -/
def dt : ℝ := 1 / 19

/-- First-field rotor in the reference preparation. -/
def alpha := rotor dt (massA radius0 pop0)

/-- Second-field rotor in the reference preparation. -/
def beta := rotor dt (massB radius0 pop0)

theorem reference_data :
    0 < radius0 ∧ radius0 < 16 ∧ 0 < pop0 ∧ pop0 < 8 ∧
    55 < massA radius0 pop0 ∧ massA radius0 pop0 < 56 ∧
    291 < massB radius0 pop0 ∧ massB radius0 pop0 < 292 := by
  have q : 62 < bath0 ∧ bath0 < 63 := by norm_num [bath0, slope0, radius0, radial]
  have sq : pop0^2 = bath0 := Real.sq_sqrt (by linarith [q.1])
  have pos : 0 < pop0 := Real.sqrt_pos.mpr (by linarith [q.1])
  have hA : massA radius0 pop0 = radial (radius0^2) + bath0 := by
    simp [massA,loadR,Complex.normSq_ofReal,← sq, pow_two]
  have hB : massB radius0 pop0 = radius0^2 + bath0 := by
    simp [massB,loadP,Complex.normSq_ofReal,← sq, pow_two]
  rw [hA,hB]
  refine ⟨by norm_num [radius0],by norm_num [radius0],pos,by nlinarith [q.2],?_⟩
  norm_num [radius0,bath0,slope0,radial]

theorem reference_rotors :
    unit alpha ∧ unit beta ∧ 1 / 2 < alpha.re ∧ 0 < alpha.im ∧
    1 / 2 < beta.re ∧ 0 < beta.im ∧
    alpha + star alpha = 2 - (dt : ℂ) ^ 2 * massA radius0 pop0 ∧
    beta + star beta = 2 - (dt : ℂ) ^ 2 * massB radius0 pop0 := by
  have aux (m : ℝ) (lo : 0 < m) (hi : m < 300) :
      unit (rotor dt m) ∧ 1/2 < (rotor dt m).re ∧ 0 < (rotor dt m).im ∧
      rotor dt m + star (rotor dt m) = 2-(dt:ℂ)^2*m := by
    have h : 0 < m*(1-dt^2*m/4) := mul_pos lo (by unfold dt; linarith)
    obtain ⟨u,c⟩ := rotor_laws dt m h.le
    exact ⟨u,by simp only [rotor,dt]; linarith, mul_pos (by unfold dt; norm_num)
      (Real.sqrt_pos.mpr h), c⟩
  obtain ⟨_,_,_,_,l,h,L,H⟩ := reference_data
  obtain ⟨a,b,c,d⟩ := aux (massA radius0 pop0) (by linarith) (by linarith)
  obtain ⟨e,f,g,i⟩ := aux (massB radius0 pop0) (by linarith) (by linarith)
  exact ⟨a,e,b,c,f,g,d,i⟩

theorem reference_pair (L : ℝ) (lo : 0 < L) (hi : L ≤ 24) :
    ∃ x z, 0 < x ∧ x < z ∧ z < Real.pi / 2 ∧
      Seen alpha beta dt radius0 pop0 L x ∧ Seen alpha beta dt radius0 pop0 L z := by
  obtain ⟨ua,ub,ar,ai,br,bi,ca,cb⟩ := reference_rotors
  obtain ⟨r,R,p,P,_⟩ := reference_data
  have t : 0 < dt^2*L := by unfold dt; positivity
  have th : dt^2*L < 1/10 := by unfold dt; linarith
  apply shared_pair _ _ _ _ _ _ ua ub ar ai br bi ca cb r p t
  · nlinarith [mul_lt_mul_of_pos_left (show m11 pop0 < 2 by unfold m11; nlinarith) t]
  · nlinarith [mul_lt_mul_of_pos_left (show m22 radius0 < 1 by unfold m22; nlinarith) t]
  · nlinarith [mul_lt_mul_of_pos_left (show mix radius0 pop0 < 1 by
      unfold mix; nlinarith [mul_lt_mul_of_pos_right R p]) t]

theorem light_band (L : ℝ) (hi : L ≤ 24) :
    alpha.re < 1 - dt ^ 2 * L / 2 := by
  obtain ⟨_,_,_,_,m,_⟩ := reference_data
  unfold alpha rotor dt
  simp only
  linarith

end
end LeanMetric
