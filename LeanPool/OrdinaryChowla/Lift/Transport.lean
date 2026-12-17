/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Split
public import LeanPool.OrdinaryChowla.Lift.Median

/-! # Transport of real residuals to a common center -/

@[expose] public section

namespace Chowla.Lift

noncomputable section

variable {α : Type*} {d : ℕ} {Y Q D ε : ℝ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V U : Finset α}

/-- Geometric conditions on the vertices and the labelled edges. -/
structure Positions (E : Edges α) (X : α → ℝ) (P : Finset ℕ) (Y Q : ℝ) : Prop where
  hY : 1 ≤ Y
  hQ : 1 ≤ Q
  scale : ∀ x, Y ≤ X x ∧ X x ≤ 2 * Y
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|
  primes : ∀ p ∈ P, Nat.Prime p
  band : ∀ p ∈ P, Q ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q
  labels : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → p ∈ P ∧ q ∈ P
  loc : ∀ ⦃x y p q⦄, (p, q) ∈ E x y → |p * X x - q * X y| ≤ Q / 10

theorem Positions.labelling (h : Positions E X P Y Q) : Labelling E P :=
  Labelling.of_location h.primes (zero_lt_one.trans_le h.hQ) (fun p hp => (h.band p hp).1)
    h.sep (fun he => h.labels he) (fun he => h.loc he)

theorem Positions.ypos (h : Positions E X P Y Q) : 0 < Y := zero_lt_one.trans_le h.hY
theorem Positions.qpos (h : Positions E X P Y Q) : 0 < Q := zero_lt_one.trans_le h.hQ

theorem Positions.xpos (h : Positions E X P Y Q) (x : α) : 0 < X x :=
  h.ypos.trans_le (h.scale x).1

/-- Degree-dependent amplification in the transport estimate. -/
def cost (d : ℕ) : ℝ := 2 ^ d * (d + (1 : ℝ))

theorem cost_pos (d : ℕ) : 1 ≤ cost d := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem pow_le_cost (d : ℕ) : (2 : ℝ) ^ d ≤ cost d := by
  unfold cost
  exact le_mul_of_one_le_right (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Transport weight rescaled by the normalized position to the power `d`. -/
def weight (X ρ : α → ℝ) (Y : ℝ) (d : ℕ) (x : α) : ℝ := (X x / Y) ^ d * ρ x

/-- Error radius after `i` successive transports. -/
def radius (d : ℕ) (Y D u : ℝ) (i : ℕ) : ℝ := (2 * cost d) ^ i * (D + |u| / Y)

theorem radius_nonneg (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ) (i : ℕ) :
    0 ≤ radius d Y D u i := by unfold radius cost; positivity

theorem radius_mono (hY : 0 < Y) (hD : 0 ≤ D) (d : ℕ) (u : ℝ)
    {i j : ℕ} (hij : i ≤ j) : radius d Y D u i ≤ radius d Y D u j := by
  unfold radius
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by linarith [cost_pos d]) hij

theorem Positions.ratio (h : Positions E X P Y Q) {x y : α} {p q : ℕ} (he : (p, q) ∈ E x y) :
    0 ≤ (q * X y) / (p * X x) ∧ |(q * X y) / (p * X x) - 1| ≤ 1 / Y := by
  have h1 := h.xpos x
  have h2 := h.xpos y
  have hQ := h.qpos
  have hY := h.ypos
  have hp := (h.band p (h.labels he).1).1
  have hp0 := hQ.trans_le hp
  refine ⟨by positivity, ?_⟩
  rw [div_sub_one (by positivity : (p : ℝ) * X x ≠ 0), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < p * X x), abs_sub_comm]
  rw [div_le_div_iff₀ (by positivity) hY, one_mul]
  exact mul_le_mul ((h.loc he).trans (by linarith)) (h.scale x).1 hY.le hp0.le

theorem ratio_power {r : ℝ} (hY : 1 ≤ Y) (hr0 : 0 ≤ r) (hr : |r - 1| ≤ 1 / Y) (d : ℕ) :
    r ^ d ≤ cost d ∧ |r ^ d - 1| ≤ cost d / Y := by
  have hy := zero_lt_one.trans_le hY
  have hr2 : r ≤ 2 := by
    linarith [(abs_le.mp hr).2, one_div_le_one_div_of_le zero_lt_one hY]
  refine ⟨(pow_le_pow_left₀ hr0 hr2 d).trans (pow_le_cost _), ?_⟩
  have h1 := abs_pow_sub_pow_le r 1 d
  rw [one_pow, abs_of_nonneg hr0, abs_one] at h1
  calc
    _ ≤ _ := h1
    _ ≤ (1 / Y) * d * (2 : ℝ) ^ d := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity)) _ (by positivity)
        (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (max_le hr2 (by norm_num)) _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1))
    _ ≤ cost d / Y := by
      rw [cost]
      field_simp
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]

/-- The first-order transport law, retaining the positive multiplier explicitly. -/
theorem Positions.edge_law (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) {x y : α} (hl : Link E V x y) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ cost d ∧ |m - 1| ≤ cost d / Y ∧
      |weight X ρ Y d y - m * weight X ρ Y d x| ≤ cost d * (ε / Q ^ d) := by
  obtain ⟨hx, hy, ⟨p, q⟩, he⟩ := hl
  have hp := (h.band _ (h.labels he).1).1
  have hp0 := h.qpos.trans_le hp
  have hQ := h.qpos
  have hY := h.ypos
  have hx0 := h.xpos x
  have hy0 := h.xpos y
  have ⟨hr0, hr⟩ := h.ratio he
  have ⟨hm1, hm2⟩ := ratio_power h.hY hr0 hr d
  refine ⟨_, pow_nonneg hr0 d, hm1, hm2, ?_⟩
  have eq : weight X ρ Y d y - ((q * X y) / (p * X x)) ^ d * weight X ρ Y d x =
      (X y / Y) ^ d * ((p : ℝ) ^ d * ρ y - (q : ℝ) ^ d * ρ x) / (p : ℝ) ^ d := by
    unfold weight
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
    field_simp
  rw [eq, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (X y / Y) ^ d),
    abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ d), abs_sub_comm, ← mul_div_assoc]
  apply div_le_div₀ (mul_nonneg (zero_le_one.trans (cost_pos d)) hε) _ (by positivity)
    (pow_le_pow_left₀ hQ.le hp _)
  refine mul_le_mul ?_ (hρ hx hy he) (abs_nonneg _) (zero_le_one.trans (cost_pos d))
  have h2 := (div_le_iff₀ hY).mpr (h.scale y).2
  exact (pow_le_pow_left₀ (by positivity) h2 d).trans (pow_le_cost _)

theorem Positions.propagates (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (u : ℝ) :
    Propagates E V (weight X ρ Y d) u (radius d Y (ε / Q ^ d) u) := by
  intro x y hl s hs i hi
  obtain ⟨m, hm0, hm, hm1, herr⟩ := h.edge_law hρ hε hl
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q ^ d := by positivity
  have hcost := zero_le_one.trans (cost_pos d)
  have h1 := mul_le_mul_of_nonneg_left hi hm0
  have h2 : s * (weight X ρ Y d y - m * weight X ρ Y d x) ≤ cost d * (ε / Q ^ d) := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hs, one_mul]
  have h3 : s * ((m - 1) * u) ≤ cost d * (|u| / Y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul, abs_mul, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right hm (radius_nonneg hY hD d u i)
  have hr := radius_mono hY hD d u (Nat.zero_le i)
  rw [radius, pow_zero, one_mul] at hr
  have h5 := mul_le_mul_of_nonneg_left hr hcost
  have hsuc : radius d Y (ε / Q ^ d) u (i + 1) =
      2 * cost d * radius d Y (ε / Q ^ d) u i := by
    unfold radius
    rw [pow_succ']
    ring
  rw [hsuc]
  linarith only [h1, h2, h3, h4, h5]

end
end Chowla.Lift
