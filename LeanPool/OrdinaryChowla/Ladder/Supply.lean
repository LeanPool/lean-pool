/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Powers

/-! # The full pair of fixed prime ranges -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- Dyadic indices allocated to the first family. -/
def earlyBins (a r : ℝ) := bins (2 * a * r) ((1 / 4) * r)
/-- Dyadic indices allocated to the second family. -/
def lateBins (A B r : ℝ) := bins (2 * A * r) (B * r)
/-- Assemble the two sets of marks and their partitions from narrow prime strips. -/
def make (a A B r ξ : ℝ) : Marks where
  s := (earlyBins a r).biUnion (group ξ)
  P := narrow ξ
  A := ((earlyBins a r).biUnion (group ξ)).biUnion (narrow ξ)
  t := lateBins A B r
  Q := row 1
  B := (lateBins A B r).biUnion (row 1)

/-- Joint exponent and size assumptions for supplying the two prime bands. -/
structure FixedBands (X b a A B ξ : ℝ) : Prop where
  exponents : Powers b a A B
  lower : 1 ≤ 2 * a * R X
  positive : 12 ≤ R X
  small : ξ ≤ 1
  wide : 1 / R X ≤ ξ
  upper : B * R X + 1 ≤ Real.log X
  first : Supply (earlyBins a (R X)) ξ
  second : Supply (lateBins A B (R X)) ξ

variable {a b A B X ξ δ : ℝ} {p i k : ℕ}

theorem fixed_eventually (hθ : Theta) (h : Powers b a A B) :
    ∀ᶠ X : ℝ in atTop, ∀ ξ : ℝ, 1 / R X ≤ ξ → ξ ≤ 1 → FixedBands X b a A B ξ := by
  have hA : 0 < A := by linarith [h.large]
  have h₁ := R_tendsto.eventually (power_room hθ h.pos)
  have h₂ := R_tendsto.eventually (power_room hθ hA)
  have h₃ := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h₁, h₂, h₃.eventually_ge_atTop (B + 1), R_tendsto.eventually_ge_atTop 12,
    eventually_gt_atTop (1 : ℝ)] with X h₁ h₂ h₃ h₄ h₅
  intro ξ hl hu
  have hr : 0 < R X := by linarith
  have ha := h.pos
  have hB : 0 < B := by linarith [h.wide]
  refine ⟨h, h₁.1, h₄, hu, hl, ?_, h₁.2 ξ hl hu _ ?_, h₂.2 ξ hl hu _ ?_⟩
  · change B + 1 ≤ Real.exp (R X) / R X ^ 1 at h₃
    rw [pow_one, le_div_iff₀ hr, show Real.exp (R X) = Real.log X from
      Real.exp_log (Real.log_pos h₅)] at h₃
    linarith
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1
  · exact fun k hk => ((mem_bins (by positivity) (by positivity)).mp hk).1

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem pos : 0 < R X := by linarith [d.positive]

theorem A_pos : 0 < A := by linarith [d.exponents.large]

theorem B_pos : 0 < B := by linarith [d.exponents.wide, d.A_pos]

theorem middle : R X / 3 < A * R X := by
  have h := le_mul_of_one_le_left d.pos.le d.exponents.large
  linarith [d.pos]

theorem early_bounds (hk : k ∈ earlyBins a (R X)) :
    2 * a * R X < k ∧ (k : ℝ) ≤ (1 / 4) * R X :=
  (mem_bins (by linarith [d.lower]) (by have := d.pos; positivity)).mp hk

theorem late_bounds (hk : k ∈ lateBins A B (R X)) :
    2 * A * R X < k ∧ (k : ℝ) ≤ B * R X := by
  have ha := d.A_pos
  have hb := d.B_pos
  have hr := d.pos
  exact (mem_bins (by positivity) (by positivity)).mp hk

theorem in_first (hk : k ∈ earlyBins a (R X)) (hp : 2 ^ k ≤ p ∧ p < 2 ^ (k + 1)) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨h₁, h₂⟩ := d.early_bounds hk
  obtain ⟨h₃, h₄⟩ := log_bounds hp
  constructor <;> linarith [d.positive]

theorem in_second (hk : k ∈ lateBins A B (R X)) (hp : 2 ^ k ≤ p ∧ p < 2 ^ (k + 1)) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨h₁, h₂⟩ := d.late_bounds hk
  obtain ⟨h₃, h₄⟩ := log_bounds hp
  constructor <;> linarith

theorem edge_bounds (hi : i ∈ (make a A B (R X) ξ).s) :
    a * R X ≤ Real.log i ∧ Real.log i ≤ R X / 3 := by
  obtain ⟨k, hk, hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).inside hi)

theorem edge_even (hi : i ∈ (make a A B (R X) ξ).s) :
    Even i ∧ 4 ≤ i := by
  obtain ⟨k, hk, hi⟩ := mem_biUnion.mp hi
  have hl := d.first.large k hk
  have h₁ := (d.first.grid k hk).inside hi
  exact ⟨Grid.even (by omega : 0 < k) hi,
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans h₁.1⟩

theorem first_bounds (hp : p ∈ (make a A B (R X) ξ).A) :
    a * R X ≤ Real.log p ∧ Real.log p ≤ R X / 3 := by
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  obtain ⟨k, hk, hi⟩ := mem_biUnion.mp hi
  exact d.in_first hk ((d.first.grid k hk).prime_inside hi hp)

theorem second_bounds (hp : p ∈ (make a A B (R X) ξ).B) :
    A * R X ≤ Real.log p ∧ Real.log p ≤ B * R X + 1 := by
  obtain ⟨k, hk, hp⟩ := mem_biUnion.mp hp
  have he := strip_dyadic _ _ _ hp
  rw [← pow_succ'] at he
  exact d.in_second hk he

theorem edge_mass (hi : i ∈ (make a A B (R X) ξ).s) :
    1 / (4096 * (R X) ^ 2) ≤ mass (narrow ξ i) := by
  obtain ⟨k, hk, hi⟩ := mem_biUnion.mp hi
  have hr := d.pos
  have hk' := d.first.large k hk
  have hp : 0 < k := by omega
  have hu := (d.early_bounds hk).2
  refine le_trans ?_ (d.first.narrow_mass hk hi)
  calc
    _ = (1 / R X) / (4096 * R X) := by field_simp
    _ ≤ _ := div_le_div₀ ((by positivity : 0 < 1 / R X).le.trans d.wide)
      d.wide (by positivity) (by linarith)

theorem partition_narrow :
    Partition (make a A B (R X) ξ).A (make a A B (R X) ξ).s (narrow ξ) ∧
    required b ≤ mass (make a A B (R X) ξ).A := by
  obtain ⟨hn, hm⟩ := bins_mass d.lower d.pos (by have := d.exponents.pos; positivity)
    d.exponents.small d.exponents.first
  exact ⟨d.first.narrow_partition hn, hm.trans (d.first.narrow_total hn)⟩

theorem partition_broad :
    Partition (make a A B (R X) ξ).B (make a A B (R X) ξ).t (row 1) ∧
    required b ≤ mass (make a A B (R X) ξ).B := by
  have hl : 1 ≤ 2 * A * R X := by linarith [d.middle, d.positive]
  obtain ⟨hn, hm⟩ := bins_mass hl d.pos (by have := d.A_pos; positivity)
    d.exponents.wide d.exponents.second
  exact ⟨d.second.broad_partition hn, hm.trans (d.second.broad_total hn)⟩

omit d in
private theorem small_card {S : Finset ℕ} (hx : 1 ≤ X)
    (hp : ∀ p ∈ S, Nat.Prime p) (hb : ∀ p ∈ S, Real.log p ≤ Real.log X) :
    (S.card : ℝ) ≤ 2 * X := by
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro p h
    have hh := (hp p h).pos
    exact mem_Icc.mpr ⟨hh, Nat.le_floor
      ((Real.log_le_log_iff (by positivity) (by linarith)).mp (hb p h))⟩
  have hcard : S.card ≤ ⌊X⌋₊ := by simpa using card_le_card hsub
  have hu : (S.card : ℝ) ≤ X := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
  linarith

theorem sound (hx : 1 ≤ X) (hb : 0 < b) (he : ξ = δ ^ 10) :
    Sound (make a A B (R X) ξ) X a b δ := by
  have hn₁ : ∀ p ∈ (make a A B (R X) ξ).A, Nat.Prime p := by
    intro p hp
    obtain ⟨i, _, hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  have hn₂ : ∀ p ∈ (make a A B (R X) ξ).B, Nat.Prime p := by
    intro p hp
    obtain ⟨k, _, hp⟩ := mem_biUnion.mp hp
    exact strip_prime _ _ _ hp
  obtain ⟨hw₁, hm₁⟩ := d.partition_narrow
  obtain ⟨hw₂, hm₂⟩ := d.partition_broad
  have hsep : Disjoint (make a A B (R X) ξ).A (make a A B (R X) ξ).B :=
    disjoint_left.mpr fun p hp hq =>
      (d.middle.trans_le (d.second_bounds hq).1).not_ge (d.first_bounds hp).2
  have hu : R X / 3 ≤ Real.log X :=
    (d.middle.le.trans (mul_le_mul_of_nonneg_right
      (show A ≤ B by linarith [d.exponents.large, d.exponents.wide]) d.pos.le)).trans
      (by linarith [d.upper])
  refine ⟨hw₁, hw₂, hn₁, hn₂, hsep, (required_two b).trans hm₁, (required_two b).trans hm₂,
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₁ (sq_nonneg _)),
    (required_error hb).trans (mul_le_mul_of_nonneg_right hm₂ (sq_nonneg _)),
    small_card hx hn₁ (fun p hp => (d.first_bounds hp).2.trans hu),
    small_card hx hn₂ (fun p hp => (d.second_bounds hp).2.trans d.upper),
    fun p hp => (d.first_bounds hp).1, ?_,
    fun i hi => lt_of_lt_of_le (by decide) (d.edge_even hi).2,
    fun i hi => (d.edge_bounds hi).1, ?_⟩
  · intro p hp
    have hm : a ≤ A := by linarith [d.exponents.small, d.exponents.large]
    exact (mul_le_mul_of_nonneg_right hm d.pos.le).trans (d.second_bounds hp).1
  · intro i _ p hp
    have h := (mem_strip (by linarith [d.small] : ξ / 32 ≤ 1)).mp hp
    rw [← he]
    have hw : 0 ≤ ξ := (by have := d.pos; positivity : 0 ≤ 1 / R X).trans d.wide
    exact ⟨h.2.1, h.2.2.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity))⟩

end FixedBands
end Chowla.Ladder
