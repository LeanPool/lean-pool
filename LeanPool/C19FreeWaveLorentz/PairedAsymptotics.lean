/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.RelativeRemainder
public import LeanPool.C19FreeWaveLorentz.PairedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A universal leading coefficient for the two-branch discrepancy -/

@[expose] public section

namespace LeanLorentz

open Filter Topology

private theorem relative_excess_bound {dt X Y M a b u v : ℝ}
    (hd : 0 < dt) (hm : 0 < M) (hx : 0 ≤ X) (hxy : X < Y) (hY : M + Y ≤ 364)
    (ha : LowCentered dt X a) (hb : LowCentered dt Y b)
    (hu : LowCentered dt (M + X) u) (hv : LowCentered dt (M + Y) v) :
    |((v ^ 2 - u ^ 2) - (b ^ 2 - a ^ 2)) / (dt ^ 2 * (dt ^ 2 * (Y - X))) - M / 6| ≤
      2 * 364 ^ 2 * dt ^ 2 := by
  have hl := ha.relative_error hb hx hxy.le
  have hh := hu.relative_error hv (add_nonneg hm.le hx) (by linarith)
  rw [show M + Y - (M + X) = Y - X by ring] at hh
  have hy := hx.trans hxy.le
  have hn := mul_nonneg (sq_nonneg dt) (sub_nonneg.mpr hxy.le)
  have cap (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 364) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (sq_nonneg dt) hz)
      (mul_le_mul_of_nonneg_left hz' (sq_nonneg dt)) 2) hn
  have h₁ := abs_le.mp (hl.trans (cap Y hy (by linarith)))
  have h₂ := abs_le.mp (hh.trans (cap (M + Y) (add_nonneg hm.le hy) hY))
  have hp := mul_pos (sq_pos_of_pos hd) (mul_pos (sq_pos_of_pos hd) (sub_pos.mpr hxy))
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith only [h₁.2, h₂.1]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [h₁.1, h₂.2]

namespace PairedPhases

variable {dt M X Y : ℝ}

/-- At two distinct spatial symbols, the temporal splitting relative to the
native gap has leading coefficient M/6. This is uniform in the symbol gap. -/
theorem excess_bound (p : PairedPhases dt M X Y)
    (hd : 0 < dt) (hm : 0 < M) (hx : 0 ≤ X) (hxy : X < Y) (hY : M + Y ≤ 364) :
    |(p.matterGap - p.lightGap) / (dt ^ 2 * p.nativeGap) - M / 6| ≤
      2 * 364 ^ 2 * dt ^ 2 := by
  have hc := p.clock_pos hd hm
  have he : (p.matterGap - p.lightGap) / (dt ^ 2 * p.nativeGap) =
      ((p.v ^ 2 - p.u ^ 2) - (p.b ^ 2 - p.a ^ 2)) / (dt ^ 2 * (dt ^ 2 * (Y - X))) := by
    unfold matterGap lightGap phaseGap nativeGap
    simp only [div_pow, ← sub_div, ← mul_div_assoc]
    rw [div_div_div_cancel_right₀ (sq_pos_of_pos hc).ne']
  rw [he]
  exact relative_excess_bound hd hm hx hxy hY p.light₁ p.light₂ p.matter₁ p.matter₂

/-- With the rest clock as unit, the mass dependence cancels. In any joint
long-wave and short-step limit with the C19 spatial enclosure, the difference
between the two normalized angular splittings has mixed coefficient 1/360. -/
theorem mixed_limit {ι : Type*} {l : Filter ι}
    (t s x y : ι → ℝ) (p : ∀ i, PairedPhases (t i) M (x i) (y i))
    (hm : 0 < M) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i < y i)
    (hy : ∀ i, y i < M / 12) (hY : ∀ i, M + y i ≤ 364)
    (hl : ∀ i, s i ^ 3 / 60 - s i ^ 4 / 560 ≤ y i - x i)
    (hu : ∀ i, y i - x i ≤ s i ^ 3 / 60 + s i ^ 4 / 560)
    (hstep : Tendsto t l (𝓝 0)) (hwave : Tendsto s l (𝓝 0))
    (hc : Tendsto (fun i => ((p i).clock / t i) ^ 2) l (𝓝 M)) :
    Tendsto (fun i => ((p i).matterGap - (p i).lightGap) / (t i ^ 2 * s i ^ 3))
      l (𝓝 (1 / 360)) := by
  have hrel : Tendsto (fun i => ((p i).matterGap - (p i).lightGap) /
      (t i ^ 2 * (p i).nativeGap)) l (𝓝 (M / 6)) := by
    have he : Tendsto (fun i => 2 * 364 ^ 2 * t i ^ 2) l (𝓝 0) := by
      simpa using (hstep.pow 2).const_mul (2 * 364 ^ 2 : ℝ)
    have h (i : ι) := abs_le.mp ((p i).excess_bound (ht i) hm (hx i) (hxy i) (hY i))
    have ha := (tendsto_const_nhds (x := M / 6)).sub he
    have hb := (tendsto_const_nhds (x := M / 6)).add he
    rw [sub_zero] at ha
    rw [add_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
      (fun i => by linarith only [(h i).1]) (fun i => by linarith only [(h i).2])
  have hnat : Tendsto (fun i => (p i).nativeGap / s i ^ 3) l (𝓝 (1 / 60 / M)) := by
    have hlo : Tendsto (fun i => (1 / 60 - s i / 560) / ((p i).clock / t i) ^ 2)
        l (𝓝 (1 / 60 / M)) := by
      simpa using! ((tendsto_const_nhds (x := (1 / 60 : ℝ))).sub
        (hwave.div_const 560)).div hc hm.ne'
    have hhi := (joint_limit t s x y p hm ht hs hx hxy hy hY hl hu hstep hwave hc).1
    have ho (i : ι) := (p i).ordered_gaps (ht i) (hx i) (hxy i) (hy i)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    · intro i
      have hg := (ho i).2.1.trans ((ho i).2.2.1.le.trans (ho i).2.2.2)
      exact ((p i).scale_gap (s i) _ (ht i) (hs i) hm le_rfl hg
        (hY i) (hl i) (hu i) (hxy i)).1
    · intro i
      exact div_le_div_of_nonneg_right (ho i).2.1 (pow_nonneg (hs i).le 3)
  have h := hrel.mul hnat
  rw [show M / 6 * (1 / 60 / M) = 1 / 360 by field_simp; ring] at h
  apply h.congr
  intro i
  have hp := (p i).nativeGap_pos (ht i) hm (hxy i)
  have hti := ht i
  have hsi := hs i
  field_simp

end PairedPhases

end LeanLorentz
