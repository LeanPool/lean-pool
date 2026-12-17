/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Tail
public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Basic
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.GainCheck
import Mathlib.Tactic.LinearCombination

/-! # One radial bin of the deterministic shift

A lower solution of the quadratic for the phase factor is enough.
We check it by multiplication, so no square root approximation enters
the proof. The residual is bounded uniformly over both arguments.
-/

public section
namespace Lieb.Shift
open Real Scalar

/-- Grid endpoints and affine parameters for one range of shifts. -/
structure Cell where
  /-- The lower shift parameter of the grid cell. -/
  l : Frac
  /-- The upper shift parameter of the grid cell. -/
  U : Frac
  /-- The interpolation parameter used for this grid cell. -/
  t : Frac
  /-- The coefficient of the shift in the affine slope adjustment. -/
  s : Frac
  /-- The shift coefficient used in the affine constant term. -/
  B : Frac

namespace Cell
variable {c : Cell} {u r a b H d : ℝ}

/-- The constant term of the affine radial bound at shift u. -/
@[expose] noncomputable def base (c : Cell) (u : ℝ) :=
  1-c.t.val + u*(c.B.val+c.s.val)
/-- The coefficient of the squared radius in the radial bound at shift u. -/
@[expose] noncomputable def slope (c : Cell) (u : ℝ) := c.t.val - u*c.s.val
/-- The affine radial bound chosen by the cell at the specified shift. -/
@[expose] noncomputable def G (c : Cell) (u r : ℝ) := c.base u + c.slope u * r

/-- The witness inequality required uniformly over the cell's shift range. -/
@[expose] def Allowed (c : Cell) (r d : ℝ) : Prop :=
  ∀ u : ℝ, c.l.val ≤ u → u ≤ c.U.val →
    ∃ F : ℝ, 0 < F ∧ F + c.t.val^2*r*u/F ≤ 1-c.t.val+c.t.val*(r+u) ∧
      u*d ≤ c.G u r - (c.G u r)^2/F

/-- The parameter inequalities ensuring that the cell's affine factors behave monotonically. -/
@[expose] def Regular (c : Cell) : Prop :=
  c.t.val < 1 ∧ c.U.val * c.s.val ≤ c.t.val ∧ c.B.val ≤ 7*c.s.val

theorem G_pos (hc : c.Regular) (hu : 0 ≤ u) (hu' : u ≤ c.U.val) (hr : 0 ≤ r) :
    0 < c.G u r := by
  have hs := mul_le_mul_of_nonneg_right hu' c.s.nonneg
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hc.1)
      (mul_nonneg hu (add_nonneg c.B.nonneg c.s.nonneg)))
    (mul_nonneg (sub_nonneg.mpr (hs.trans hc.2.1)) hr)

theorem lower (hc : c.Regular) (hr : 0 ≤ r) (hu : c.l.val ≤ u)
    (hr' : r ≤ b) (hH : 0 ≤ H) (hT : H ≤ c.t.val)
    (hcheck : (1 - c.t.val + c.t.val * b) * H ≤
      c.t.val * (1 - c.t.val) + c.l.val * H * (c.t.val - H)) :
    let F := 1-c.t.val+c.t.val*r + u*H
    0 < F ∧ F + c.t.val^2*r*u/F ≤ 1-c.t.val+c.t.val*(r+u) := by
  have hu₀ := c.l.nonneg.trans hu
  have ht := c.t.nonneg
  have ht' := sub_pos.mpr hc.1
  dsimp only
  have hF : 0 < 1-c.t.val+c.t.val*r + u*H := by positivity
  refine ⟨hF, ?_⟩
  have h : (1-c.t.val+c.t.val*r)*H ≤ c.t.val*(1-c.t.val) + u*H * (c.t.val-H) := by
    refine le_trans ?_ (hcheck.trans ?_)
    · gcongr
    · gcongr
  rw [← le_sub_iff_add_le', div_le_iff₀ hF]
  linear_combination u * h

theorem far (hc : c.Regular) (hr : 8 ≤ r) : c.Allowed r 0 := by
  intro u hl hu
  have hr₀ : 0 ≤ r := by linarith
  obtain ⟨hp,h⟩ := lower hc hr₀ hl (le_refl r) le_rfl c.t.nonneg (by
    have := c.t.nonneg
    have := sub_pos.mpr hc.1
    simp only [mul_zero, sub_zero, zero_mul, add_zero, ge_iff_le]
    positivity)
  refine ⟨_,hp,h,?_⟩
  have hG := G_pos hc (c.l.nonneg.trans hl) hu hr₀
  rw [mul_zero] at hp ⊢
  rw [sub_nonneg, div_le_iff₀ hp, sq]
  apply mul_le_mul_of_nonneg_left _ hG.le
  unfold G base slope
  have h₀ := mul_le_mul_of_nonneg_left hr c.s.nonneg
  have h₁ := mul_le_mul_of_nonneg_left (show c.B.val+c.s.val ≤ c.s.val*r by
    linarith [hc.2.2]) (c.l.nonneg.trans hl)
  linarith

theorem gap (hc : c.Regular) (ha : 0 ≤ a) (ha' : a ≤ r) (hH : 0 ≤ H)
    (hu : 0 ≤ u) (hu' : u ≤ c.U.val) :
    u / (1-c.t.val+c.t.val*r+u*H) ≤ c.U.val / (1-c.t.val+c.t.val*a+c.U.val*H) := by
  have hr := ha.trans ha'
  have ht := c.t.nonneg
  have ht' := sub_pos.mpr hc.1
  have := c.U.nonneg
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : u * (1-c.t.val+c.t.val*a) ≤ c.U.val * (1-c.t.val+c.t.val*r) := by gcongr
  linarith

theorem local_lower (hc : c.Regular) (ha : 0 ≤ a) (ha' : a ≤ r) (hb : r ≤ b)
    (hH : 0 ≤ H) (hT : H ≤ c.t.val)
    (hcheck : (1 - c.t.val + c.t.val * b) * H ≤
      c.t.val * (1 - c.t.val) + c.l.val * H * (c.t.val - H))
    {J : ℝ} (h₁ : -(H + c.s.val * a - (c.B.val + c.s.val)) ≤ J)
    (h₂ : H + c.s.val * b - (c.B.val + c.s.val) ≤ J)
    (hd : d ≤ H + c.s.val * a - (c.B.val + c.s.val +
      c.U.val * J ^ 2 / (1 - c.t.val + c.t.val * a + c.U.val * H))) : c.Allowed r d := by
  intro u hl hu
  have hu₀ := c.l.nonneg.trans hl
  obtain ⟨hp,he⟩ := lower hc (ha.trans ha') hl hb hH hT hcheck
  refine ⟨_,hp,he,?_⟩
  let F := 1-c.t.val+c.t.val*r+u*H
  let K := H+c.s.val*r-(c.B.val+c.s.val)
  have hsa := mul_le_mul_of_nonneg_left ha' c.s.nonneg
  have hsb := mul_le_mul_of_nonneg_left hb c.s.nonneg
  have hJ : K^2 ≤ J^2 := by
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self J)
    unfold K
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg : u/F * K^2 ≤ c.U.val * J^2 / (1-c.t.val+c.t.val*a+c.U.val*H) := by
    rw [mul_div_right_comm]
    exact mul_le_mul (gap hc ha ha' hH hu₀ hu) hJ (sq_nonneg K)
      ((div_nonneg hu₀ hp.le).trans (gap hc ha ha' hH hu₀ hu))
  have hG : c.G u r = F - u*K := by unfold F K G base slope; ring
  have hD : d ≤ K - u/F*K^2 := by unfold K at *; linarith
  refine (mul_le_mul_of_nonneg_left hD hu₀).trans_eq ?_
  rw [hG]
  change _ = F-u*K - (F-u*K)^2/F
  change 0 < F at hp
  field_simp
  ring

end Cell
end Lieb.Shift
