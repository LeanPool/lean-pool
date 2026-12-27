/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Basic

/-! # Landau order interface: interval feasibility

Interval readouts force sharp bounds. An interval
squared-order-parameter readout in the ordered
phase traps the quadratic coefficient between
reversed endpoints and the recovered width
between endpoint widths, with exact span and
endpoints attained by endpoint widths. A width
interval traps coefficient, order parameter, and
minimum energy between endpoint values. Two
systems sharing one width have overlapping
recovered-width intervals containing the width;
disjoint recovered intervals falsify a common
width with errors included. Candidate model only;
no added numbers, declared inputs only.
-/

namespace LeanPool.LandauOrderInterface

public section

theorem interval_readout_bounds
    {t C H sigma b lo hi : Rat} (hC : 0 < C)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hb : 0 < b)
    (ha : quadCoeff t C H sigma < 0)
    (hlo : lo ≤ orderSq (quadCoeff t C H sigma) b)
    (hhi : orderSq (quadCoeff t C H sigma) b ≤ hi)
    (_hlo0 : 0 < lo) (hloC : -b * lo < t + C) :
    -b * hi ≤ quadCoeff t C H sigma
    ∧ quadCoeff t C H sigma ≤ -b * lo
    ∧ recoverWidth t C H (-b * hi) ≤ sigma
    ∧ sigma ≤ recoverWidth t C H (-b * lo)
    ∧ recoverWidth t C H (-b * lo)
        - recoverWidth t C H (-b * hi)
      = H * C * (b * (hi - lo))
        / ((C - (-b * lo - t)) * (C - (-b * hi - t)))
    ∧ quadCoeff t C H (recoverWidth t C H (-b * hi))
        = -b * hi
    ∧ quadCoeff t C H (recoverWidth t C H (-b * lo))
        = -b * lo := by
  have hcoeff : quadCoeff t C H sigma
      = -b * orderSq (quadCoeff t C H sigma) b := by
    rw [orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind
  have hb1 : -b * hi ≤ quadCoeff t C H sigma := by
    rw [hcoeff]
    have h := Rat.mul_le_mul_of_nonneg_left hhi
      (by grind : (0:Rat) ≤ b)
    grind
  have hb2 : quadCoeff t C H sigma ≤ -b * lo := by
    rw [hcoeff]
    have h := Rat.mul_le_mul_of_nonneg_left hlo
      (by grind : (0:Rat) ≤ b)
    grind
  have hbounds : t ≤ quadCoeff t C H sigma
      ∧ quadCoeff t C H sigma < t + C :=
    quadCoeff_bounds hC hH hs
  have hrec : recoverWidth t C H
        (quadCoeff t C H sigma) = sigma :=
    recoverWidth_quadCoeff hC hH hs
  have hmono1 : recoverWidth t C H (-b * hi)
      ≤ recoverWidth t C H (quadCoeff t C H sigma) :=
    recoverWidth_mono_a hC hH hb1 (by grind)
  have hmono2 : recoverWidth t C H
        (quadCoeff t C H sigma)
      ≤ recoverWidth t C H (-b * lo) :=
    recoverWidth_mono_a hC hH hb2 (by grind)
  refine ⟨hb1, hb2, by grind, by grind, ?_, ?_, ?_⟩
  · unfold recoverWidth
    have hne1 : C - (-b * lo - t) ≠ 0 := by grind
    have hne2 : C - (-b * hi - t) ≠ 0 := by grind
    grind
  · exact quadCoeff_recoverWidth hC hH (by grind)
  · exact quadCoeff_recoverWidth hC hH (by grind)

theorem interval_width_bounds
    {t C H b lo hi : Rat} (hC : 0 < C) (hH : 0 < H)
    (hb : 0 < b) (hlo : 0 ≤ lo) (_h12 : lo ≤ hi) :
    ∀ sigma : Rat, lo ≤ sigma → sigma ≤ hi →
      quadCoeff t C H lo ≤ quadCoeff t C H sigma
      ∧ quadCoeff t C H sigma ≤ quadCoeff t C H hi
      ∧ orderSq (quadCoeff t C H hi) b
        ≤ orderSq (quadCoeff t C H sigma) b
      ∧ orderSq (quadCoeff t C H sigma) b
        ≤ orderSq (quadCoeff t C H lo) b
      ∧ minEnergy (quadCoeff t C H lo) b
        ≤ minEnergy (quadCoeff t C H sigma) b
      ∧ minEnergy (quadCoeff t C H sigma) b
        ≤ minEnergy (quadCoeff t C H hi) b := by
  intro sigma hs1 hs2
  have hc1 : quadCoeff t C H lo
      ≤ quadCoeff t C H sigma :=
    quadCoeff_mono_sigma hC hH hlo hs1
  have hc2 : quadCoeff t C H sigma
      ≤ quadCoeff t C H hi :=
    quadCoeff_mono_sigma hC hH (by grind) hs2
  exact ⟨hc1, hc2, orderSq_antitone_a hb hc2,
    orderSq_antitone_a hb hc1,
    minEnergy_mono_a hb hc1,
    minEnergy_mono_a hb hc2⟩

theorem interval_common_width
    {t1 t2 C H sigma a1lo a1hi a2lo a2hi : Rat}
    (hC : 0 < C) (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1lo : a1lo ≤ quadCoeff t1 C H sigma)
    (h1hi : quadCoeff t1 C H sigma ≤ a1hi)
    (h2lo : a2lo ≤ quadCoeff t2 C H sigma)
    (h2hi : quadCoeff t2 C H sigma ≤ a2hi)
    (hb1 : t1 ≤ a1lo) (hb2 : a1hi < t1 + C)
    (hb3 : t2 ≤ a2lo) (hb4 : a2hi < t2 + C) :
    recoverWidth t1 C H a1lo ≤ sigma
    ∧ sigma ≤ recoverWidth t1 C H a1hi
    ∧ recoverWidth t2 C H a2lo ≤ sigma
    ∧ sigma ≤ recoverWidth t2 C H a2hi
    ∧ ¬ (recoverWidth t1 C H a1hi
          < recoverWidth t2 C H a2lo
        ∨ recoverWidth t2 C H a2hi
          < recoverWidth t1 C H a1lo) := by
  have _huse1 := hb1
  have _huse3 := hb3
  have hrec1 : recoverWidth t1 C H
        (quadCoeff t1 C H sigma) = sigma :=
    recoverWidth_quadCoeff hC hH hs
  have hrec2 : recoverWidth t2 C H
        (quadCoeff t2 C H sigma) = sigma :=
    recoverWidth_quadCoeff hC hH hs
  have hm1 : recoverWidth t1 C H a1lo
      ≤ recoverWidth t1 C H (quadCoeff t1 C H sigma) :=
    recoverWidth_mono_a hC hH h1lo (by grind)
  have hm2 : recoverWidth t1 C H
        (quadCoeff t1 C H sigma)
      ≤ recoverWidth t1 C H a1hi :=
    recoverWidth_mono_a hC hH h1hi hb2
  have hm3 : recoverWidth t2 C H a2lo
      ≤ recoverWidth t2 C H (quadCoeff t2 C H sigma) :=
    recoverWidth_mono_a hC hH h2lo (by grind)
  have hm4 : recoverWidth t2 C H
        (quadCoeff t2 C H sigma)
      ≤ recoverWidth t2 C H a2hi :=
    recoverWidth_mono_a hC hH h2hi hb4
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  intro hdisj
  grind

end

end LeanPool.LandauOrderInterface
