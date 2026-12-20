/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedSame

/-!
# Pair inequalities for small shifted cores

The two side distances are bounded separately. The spare quadratic
term on an opposite - sign edge pays for the larger exterior set.
-/

@[expose] public section

namespace FonDerFlaassV2

/-- The ordinary small-exterior case and the three exceptional shapes in the shifted pair
estimate. -/
def shiftedShape (t α β q : ℤ) : Prop :=
  (q ≤ t) ∨ (α + β = 1 ∧ 4 ≤ t ∧ q = t + 2) ∨
    (α + β = 2 ∧ q = t + 1) ∨ (α = 1 ∧ β = 4 ∧ 2 ≤ t ∧ q = t + 2)

private theorem disc (t α β q U : ℤ) (ht : 0 < t) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hq : 0 < q) (hU : 0 ≤ U) (h : shiftedShape t α β q) :
    let D := 2 * t + (α + β)
    4 * D * (q - t) * U ≤ q * (D * (α + β) + 4 * U ^ 2 - (α - β) ^ 2) := by
  intro D
  have hprod : 0 ≤ 2 * t * (α + β) + 4 * α * β + 4 * U ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (by omega) (by omega))
      (mul_nonneg (by omega) hb)) (mul_nonneg (by norm_num) (sq_nonneg _))
  unfold D
  rcases h with h|⟨hr, ht', rfl⟩|⟨hr, rfl⟩|⟨rfl, rfl, ht', rfl⟩
  · apply le_trans (b := 0)
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) hU
    · exact mul_nonneg hq.le (by linarith only [hprod])
  · have hsq : (α - β) ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1 + (α - β) by omega) (show 0 ≤ 1 - (α - β) by omega)]
    rw [hr]
    have hw := mul_le_mul_of_nonneg_left hsq (show 0 ≤ t + 2 by omega)
    by_cases heq : t = 4
    · have hpos : 0 ≤ (U - 1) * (U - 2) := by
        rcases le_or_gt U 1 with h|h
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      subst t
      linarith only [hpos, hw]
    have ht5 : 0 ≤ t - 5 := by omega
    have hd : 0 ≤ t * (t + 2) ^ 2 - 2 * (2 * t + 1) ^ 2 := by
      linarith only [pow_nonneg ht5 3, sq_nonneg (t - 5), ht5]
    apply le_of_mul_le_mul_left _ (show 0 < t + 2 by omega)
    linarith only [sq_nonneg ((t + 2) * U - (2 * t + 1)), hd,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ t + 2 by omega)]
  · have hsq : (α - β) ^ 2 ≤ 4 := by
      nlinarith only [mul_nonneg (show 0 ≤ 2 + (α - β) by omega) (show 0 ≤ 2 - (α - β) by omega)]
    rw [hr]
    have hw := mul_le_mul_of_nonneg_left hsq (show 0 ≤ t + 1 by omega)
    have hpos := mul_nonneg (show 0 ≤ t + 1 by omega)
      (add_nonneg (sq_nonneg (U - 1)) (show 0 ≤ t - 1 by omega))
    linarith only [hw, hpos]
  · have hpos := mul_nonneg (show 0 ≤ t + 2 by omega)
      (add_nonneg (sq_nonneg (2 * U - 5)) (show 0 ≤ 10 * t - 9 by omega))
    linarith only [hpos, mul_nonneg (show 0 ≤ t by omega) hU]

theorem shifted_cross_quad (t α β x y q U f : ℤ)
    (ht : 0 < t) (ha : 0 ≤ α) (hb : 0 ≤ β) (hq : 0 < q) (hU : 0 ≤ U)
    (hshape : shiftedShape t α β q)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hxc : 2 * x ≤ 2 * t + (α + β)) (hyc : 2 * y ≤ 2 * t + (α + β))
    (hu : U ≤ 2 * (t + α)) (hv : U ≤ 2 * (t + β))
    (hf : t + (α + β) - x - y - 2 * U + 2 * max 0 (U - (t + α - x)) + 2 * max 0 (U - (t
      + β - y)) ≤ f) :
    -(q * (2 * x * (2 * y))) ≤ 2 * (2 * t + (α + β)) * (q * f + 2 * t * U) := by
  let D := 2 * t + (α + β)
  let A := t + α - x
  let B := t + β - y
  let X := max 0 (U - A)
  let Y := max 0 (U - B)
  have hd : 0 ≤ D := by unfold D; omega
  have h1 : 0 ≤ X := le_max_left _ _
  have h2 : 0 ≤ Y := le_max_left _ _
  have h3 : U - A ≤ X := le_max_right _ _
  have h4 : U - B ≤ Y := le_max_right _ _
  have h5 : (2 * U - (α - β)) * (2 * U + (α - β)) ≤ (D - 2 * x) * (D - 2 * y) + 4 * D * (X
    + Y) := by
    by_cases hsmall : 2 * U - (α - β) < 0
    · have hm := mul_nonpos_of_nonpos_of_nonneg hsmall.le
        (show 0 ≤ 2 * U + (α - β) by omega)
      exact hm.trans (add_nonneg (mul_nonneg (by unfold D; omega) (by unfold D; omega))
        (mul_nonneg (by omega) (by omega)))
    have hm := mul_le_mul_of_nonneg_right h3 (show 0 ≤ D - 2 * y by unfold D; omega)
    have hn := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * U - (α - β) by omega)
    have hX := mul_nonneg h1 (show 0 ≤ 2 * D - (D - 2 * y) by omega)
    have hY := mul_nonneg h2 (show 0 ≤ 2 * D - (2 * U - (α - β)) by unfold D; omega)
    dsimp only [A, B, D] at hm hn hX hY ⊢
    linarith only [hm, hn, hX, hY]
  have h6 : D * (α + β) + 4 * U ^ 2 - (α - β) ^ 2 ≤ 2 * D * (f + 2 * U) + 4 * x * y := by
    change t + (α + β) - x - y - 2 * U + 2 * X + 2 * Y ≤ f at hf
    have hh := mul_le_mul_of_nonneg_left hf hd
    unfold D at h5 hh ⊢
    linarith only [h5, hh]
  have hz := disc t α β q U ht ha hb hq hU hshape
  unfold D at h6
  dsimp only at hz
  linarith only [hz, mul_le_mul_of_nonneg_left h6 hq.le]

theorem shifted_same_tight (t α β x y U f o : ℤ)
    (ht : 0 ≤ t) (ha : 0 ≤ α) (hb : 0 ≤ β) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hU : 0 ≤ U) (ho : 0 ≤ o) (hxo : t + α - β - x ≤ o) (hyo : t + α - β - y ≤ o)
    (hf : β + |t + α - x - y - U| ≤ f + U) :
    let D := 2 * t + (α + β)
    let X := min (2 * x) D
    let Y := min (2 * y) D
    X * Y ≤ 2 * D * (f + U) + 2 * min X Y * o := by
  intro D X Y
  have hX : 0 ≤ X := le_min (by omega) (by unfold D; omega)
  have hY : 0 ≤ Y := le_min (by omega) (by unfold D; omega)
  rcases le_total x y with h|h
  · let Z := min (2 * (y + U)) D
    have h1 : X ≤ Y := by unfold X Y; omega
    have h2 : Y ≤ Z := by unfold Y Z; omega
    have h3 : X * Z ≤ 2 * D * (f + U) + 2 * min X Z * o := by
      simpa only [zero_add, mul_zero, add_zero] using
        shifted_same_ordinary t α β x (y + U) 0 0 (f + U) o ht ha hb hx (by omega)
          ho hxo (by omega) (by rw [show t + α - x - (y + U) = t + α - x - y - U by ring]; omega)
    rw [min_eq_left (h1.trans h2)] at h3
    rw [min_eq_left h1]
    exact (mul_le_mul_of_nonneg_left h2 hX).trans h3
  · let Z := min (2 * (x + U)) D
    have h1 : Y ≤ X := by unfold X Y; omega
    have h2 : X ≤ Z := by unfold X Z; omega
    have h3 : Z * Y ≤ 2 * D * (f + U) + 2 * min Z Y * o := by
      simpa only [zero_add, mul_zero, add_zero] using
        shifted_same_ordinary t α β (x + U) y 0 0 (f + U) o ht ha hb (by omega) hy
          ho (by omega) hyo (by rw [show t + α - (x + U) - y = t + α - x - y - U by ring]; omega)
    rw [min_eq_right (h1.trans h2)] at h3
    rw [min_eq_right h1]
    exact (mul_le_mul_of_nonneg_right h2 hY).trans h3

theorem shifted_cross_tight (t α β x y q U f : ℤ)
    (ht : 0 < t) (ha : 0 ≤ α) (hb : 0 ≤ β) (hq : 0 < q) (hU : 0 ≤ U)
    (hshape : shiftedShape t α β q)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : x + y ≤ 2 * t + (α + β)) (hu : U ≤ 2 * (t + α)) (hv : U ≤ 2 * (t + β))
    (hf : t + (α + β) - x - y - 2 * U + 2 * max 0 (U - (t + α - x)) + 2 * max 0 (U - (t
      + β - y)) ≤ f) :
    let D := 2 * t + (α + β)
    let X := min (2 * x) D
    let Y := min (2 * y) D
    (-(q * (X * Y))) ≤ 2 * D * (q * f + 2 * t * U) := by
  intro D X Y
  have hq2 : q ≤ 2 * t := by
    rcases hshape with h|h|h|h <;> omega
  have hd : 0 < D := by unfold D; omega
  have hdx : -x - U ≤ f := by omega
  have hdy : -y - U ≤ f := by omega
  have hn := mul_le_mul_of_nonneg_right hq2 hU
  by_cases h1 : 2 * x ≤ D
  · rw [show X = 2 * x from min_eq_left h1]
    by_cases h2 : 2 * y ≤ D
    · rw [show Y = 2 * y from min_eq_left h2]
      exact shifted_cross_quad t α β x y q U f ht ha hb hq hU hshape hx hy h1 h2 hu hv hf
    rw [show Y = D from min_eq_right (by omega)]
    have h3 : -(q * x) ≤ q * f + 2 * t * U := by
      linarith only [hn, mul_le_mul_of_nonneg_left hdx hq.le]
    linarith only [mul_le_mul_of_nonneg_left h3 hd.le]
  rw [show X = D from min_eq_right (by omega)]
  by_cases h2 : 2 * y ≤ D
  · rw [show Y = 2 * y from min_eq_left h2]
    have h3 : -(q * y) ≤ q * f + 2 * t * U := by
      linarith only [hn, mul_le_mul_of_nonneg_left hdy hq.le]
    linarith only [mul_le_mul_of_nonneg_left h3 hd.le]
  unfold D at h1 h2
  omega

end FonDerFlaassV2
