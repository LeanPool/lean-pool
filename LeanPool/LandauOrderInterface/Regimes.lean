/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LandauOrderInterface.Basic

/-! # Landau order interface: width and scaling regimes

Zero width is exactly sharp, width equal to scale
shifts the coefficient by half the coupling,
half-scale width by a third, critical width at
half coupling equals the scale, and saturation
`t + C` is approached but never reached at finite
width. Joint scale-width scaling leaves every
readout invariant; quartic-coefficient scaling
rescales the order parameter inversely; joint
temperature-coupling scaling rescales the
coefficient and order parameter linearly.
Candidate model only; no added numbers.
-/

namespace LeanPool.LandauOrderInterface

public section

theorem width_regimes
    {t C H b : Rat} (hC : 0 < C) (hH : 0 < H)
    (hb : 0 < b) :
    quadCoeff t C H 0 = t
    ∧ quadCoeff t C H H = t + C / 2
    ∧ quadCoeff t C H (H / 2) = t + C / 3
    ∧ critWidth (-(C / 2)) C H = H
    ∧ (∀ sigma : Rat, 0 ≤ sigma →
        t ≤ quadCoeff t C H sigma
        ∧ quadCoeff t C H sigma < t + C)
    ∧ (t < 0 → orderSq (quadCoeff t C H 0) b = -t / b)
    ∧ (0 ≤ t → ∀ sigma : Rat, 0 ≤ sigma →
        orderSq (quadCoeff t C H sigma) b = 0)
    ∧ (t ≤ -C → ∀ sigma : Rat, 0 ≤ sigma →
        0 < orderSq (quadCoeff t C H sigma) b) := by
  refine ⟨quadCoeff_zero_width hH, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · unfold quadCoeff
    rw [hes_at_scale hH]
    grind
  · unfold quadCoeff
    rw [hes_at_half_scale hH]
    grind
  · unfold critWidth
    have hne : C + -(C / 2) ≠ 0 := by grind
    grind
  · intro sigma hs
    exact quadCoeff_bounds hC hH hs
  · intro ht
    rw [quadCoeff_zero_width hH, orderSq_of_neg ht]
  · intro ht sigma hs
    have h : t ≤ quadCoeff t C H sigma :=
      (quadCoeff_bounds hC hH hs).1
    exact (orderSq_eq_zero_iff hb).mpr (by grind)
  · intro ht sigma hs
    have h : quadCoeff t C H sigma < t + C :=
      (quadCoeff_bounds hC hH hs).2
    exact (orderSq_pos_iff hb).mpr (by grind)

theorem scaling_regimes
    {t C H sigma b k : Rat} (hC : 0 < C) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hb : 0 < b) (hk : 0 < k) :
    quadCoeff t C (k * H) (k * sigma)
      = quadCoeff t C H sigma
    ∧ orderSq (quadCoeff t C (k * H) (k * sigma)) b
      = orderSq (quadCoeff t C H sigma) b
    ∧ minEnergy (quadCoeff t C (k * H) (k * sigma)) b
      = minEnergy (quadCoeff t C H sigma) b
    ∧ recoverWidth t C (k * H) (quadCoeff t C H sigma)
      = k * sigma
    ∧ (quadCoeff t C H sigma < 0 →
        orderSq (quadCoeff t C H sigma) (k * b)
          = orderSq (quadCoeff t C H sigma) b / k)
    ∧ quadCoeff (k * t) (k * C) H sigma
      = k * quadCoeff t C H sigma
    ∧ (quadCoeff t C H sigma < 0 →
        orderSq (k * quadCoeff t C H sigma) b
          = k * orderSq (quadCoeff t C H sigma) b) := by
  have hcoeff : quadCoeff t C (k * H) (k * sigma)
      = quadCoeff t C H sigma := by
    unfold quadCoeff
    rw [hes_scaling hH hs hk]
  refine ⟨hcoeff, by rw [hcoeff], by rw [hcoeff], ?_,
    ?_, ?_, ?_⟩
  · unfold recoverWidth
    have hrec : recoverWidth t C H
          (quadCoeff t C H sigma) = sigma :=
      recoverWidth_quadCoeff hC hH hs
    unfold recoverWidth at hrec
    grind
  · intro ha
    rw [orderSq_of_neg ha, orderSq_of_neg ha]
    have hne1 : b ≠ 0 := by grind
    have hne2 : k ≠ 0 := by grind
    grind
  · unfold quadCoeff
    grind
  · intro ha
    have hka : k * quadCoeff t C H sigma < 0 := by
      have h1 : 0 < k * (-(quadCoeff t C H sigma)) :=
        Rat.mul_pos hk (by grind)
      grind
    rw [orderSq_of_neg hka, orderSq_of_neg ha]
    have hne : b ≠ 0 := by grind
    grind

end

end LeanPool.LandauOrderInterface
