/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.ConjugatingWeights
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HeatLocal.HalfDistance
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds
import LeanPool.KPZDirectedLandscape.TASEP.Height.Bounds2

/-! The strict tag rank gap distributes one decay power to each heat half. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem heatTail_rank_gap {m : ℕ} (ξ : Fin m → ℝ) {i j : Fin m} (h : ξ i < ξ j) :
    (Finset.univ.filter fun k => ξ k < ξ i).card + 1 ≤
      (Finset.univ.filter fun k => ξ k < ξ j).card := by
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · intro he
    have hj : i ∈ Finset.univ.filter (fun k => ξ k < ξ j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [← he] at hj
    exact (lt_irrefl _) (Finset.mem_filter.mp hj).2

private theorem heatTail_base_le (u z : ℝ) :
    1 + u ^ 2 ≤ (2 * (1 + (u - z) ^ 2)) * (1 + z ^ 2) := by
  nlinarith only [sq_nonneg (u - 2 * z), sq_nonneg z,
    mul_nonneg (sq_nonneg (u - z)) (sq_nonneg z)]

private theorem heatTail_pow_gap {p q : ℕ} (hpq : p + 1 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    x ^ p * x ≤ x ^ q := by
  rw [← pow_succ]
  exact pow_le_pow_right₀ hx hpq

theorem heatTail_weight_left {m : ℕ} (ξ : Fin m → ℝ) {i j : Fin m} (h : ξ i < ξ j)
    (u z : ℝ) :
    (packedConjugatingWeight ξ (i, u) /
      Real.sqrt (packedConjugatingWeight ξ (i, z) * packedConjugatingWeight ξ (j, z))) ^ 2 ≤
    (2 * (1 + (u - z) ^ 2)) ^ (2 * ((Finset.univ.filter fun k => ξ k < ξ i).card + 1)) /
      (1 + z ^ 2) := by
  let p := (Finset.univ.filter fun k => ξ k < ξ i).card + 1
  let q := (Finset.univ.filter fun k => ξ k < ξ j).card + 1
  let X := 1 + z ^ 2
  let Y := 1 + u ^ 2
  let D := 2 * (1 + (u - z) ^ 2)
  have hpq : p + 1 ≤ q := Nat.succ_le_succ (heatTail_rank_gap ξ h)
  have hX : 1 ≤ X := by dsimp [X]; linarith only [sq_nonneg z]
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change (Y ^ p / Real.sqrt (X ^ p * X ^ q)) ^ 2 ≤ D ^ (2 * p) / X
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have hs : (Y ^ p) ^ 2 ≤ D ^ (2 * p) * X ^ (2 * p) := by
    calc
      (Y ^ p) ^ 2 ≤ ((D * X) ^ p) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hY _) (pow_le_pow_left₀ hY (heatTail_base_le u z) _) _
      _ = _ := by rw [← pow_mul, mul_comm p 2, mul_pow]
  apply (div_le_div_iff₀ (by positivity) hx).mpr
  calc
    (Y ^ p) ^ 2 * X ≤ (D ^ (2 * p) * X ^ (2 * p)) * X :=
      mul_le_mul_of_nonneg_right hs hx.le
    _ = D ^ (2 * p) * X ^ p * (X ^ p * X) := by
      rw [two_mul, pow_add]
      ring
    _ ≤ _ := by
      rw [← mul_assoc (D ^ (2 * p)) (X ^ p) (X ^ q)]
      exact mul_le_mul_of_nonneg_left (heatTail_pow_gap hpq hX) (by positivity)

theorem heatTail_weight_right {m : ℕ} (ξ : Fin m → ℝ) {i j : Fin m} (h : ξ i < ξ j)
    (v z : ℝ) :
    (Real.sqrt (packedConjugatingWeight ξ (i, z) * packedConjugatingWeight ξ (j, z)) /
      packedConjugatingWeight ξ (j, v)) ^ 2 ≤
    (2 * (1 + (z - v) ^ 2)) ^ (2 * ((Finset.univ.filter fun k => ξ k < ξ j).card + 1)) /
      (1 + z ^ 2) := by
  let p := (Finset.univ.filter fun k => ξ k < ξ i).card + 1
  let q := (Finset.univ.filter fun k => ξ k < ξ j).card + 1
  let X := 1 + z ^ 2
  let Y := 1 + v ^ 2
  let D := 2 * (1 + (z - v) ^ 2)
  have hpq : p + 1 ≤ q := Nat.succ_le_succ (heatTail_rank_gap ξ h)
  have hX : 1 ≤ X := by dsimp [X]; linarith only [sq_nonneg z]
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hy : 0 < Y := by dsimp [Y]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change (Real.sqrt (X ^ p * X ^ q) / Y ^ q) ^ 2 ≤ D ^ (2 * q) / X
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have hs : X ^ (2 * q) ≤ D ^ (2 * q) * (Y ^ q) ^ 2 := by
    calc
      X ^ (2 * q) ≤ (D * Y) ^ (2 * q) :=
        pow_le_pow_left₀ hx.le (heatTail_base_le z v) _
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm q 2]
  apply (div_le_div_iff₀ (by positivity) hx).mpr
  calc
    X ^ p * X ^ q * X = (X ^ p * X) * X ^ q := by ring
    _ ≤ X ^ q * X ^ q := mul_le_mul_of_nonneg_right (heatTail_pow_gap hpq hX) (by positivity)
    _ = X ^ (2 * q) := by rw [← pow_add, ← two_mul]
    _ ≤ _ := hs

private theorem heatTail_label_cast {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (x b : ℝ) :
    ∀ᶠ ε in positiveAtZero, (packedLabel h ε r x b : ℤ) = TASEP.observationLabel h ε r x b := by
  filter_upwards [(TASEP.packed_label_doubled_scaled_tendsto h r x b).eventually_const_lt
    r.property]
    with ε hε
  have hp := pos_of_mul_pos_right (pos_of_mul_pos_right hε (Real.sqrt_nonneg _)) ε.property.le
  have hc : (0 : ℝ) ≤ (TASEP.observationLabel h ε r x b : ℝ) := by linarith
  exact Int.toNat_of_nonneg (by exact_mod_cast hc)

private noncomputable def heatTail_origin {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) : ℤ :=
  packedAnchor h ε + ⌊r.val / (ε.val * Real.sqrt ε.val)⌋

private theorem heatTail_endpoint_error {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b u : ℝ)
    (hl : (packedLabel h ε r x b : ℤ) = TASEP.observationLabel h ε r x b) :
    |Real.sqrt ε.val * ((packedCell h ε x b u : ℝ) + 2 * (packedLabel h ε r x b : ℝ) -
      (heatTail_origin h ε r : ℝ)) + u| ≤ 4 * Real.sqrt ε.val := by
  let d := Real.sqrt ε.val
  let C := r.val / (ε.val * d)
  let A := (packedAnchor h ε : ℝ)
  let L := (TASEP.latticeObservation h ε x : ℝ)
  let v := (A - L + C - b / d) / 2
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have hlabel : (packedLabel h ε r x b : ℝ) = (⌈v⌉ : ℝ) := by
    have hl' : (packedLabel h ε r x b : ℝ) = (TASEP.observationLabel h ε r x b : ℝ) := by
      exact_mod_cast hl
    rw [hl', TASEP.observationLabel, TASEP.packed_right_intercept_eq]
    rfl
  have hulo := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one ((u - b) / d))
  have huhi := (le_div_iff₀ hd).mp (Int.floor_le ((u - b) / d))
  have hv : d * (2 * v) = d * (A - L + C) - b := by
    dsimp only [v]
    field_simp [hd.ne']
  have hceilLo := mul_le_mul_of_nonneg_left (Int.le_ceil v) (show 0 ≤ 2 * d by positivity)
  have hceilHi := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one v) (show 0 < 2 * d by positivity)
  have hfloorLo := mul_le_mul_of_nonneg_left (Int.floor_le C) hd.le
  have hfloorHi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one C) hd
  rw [hlabel, packedCell, heatTail_origin]
  push_cast
  change |d * (L - 1 - (⌊(u - b) / d⌋ : ℝ) + 2 * (⌈v⌉ : ℝ) -
    (A + (⌊C⌋ : ℝ))) + u| ≤ 4 * d
  apply abs_le.mpr
  constructor <;> linarith only [hv, hceilLo, hceilHi, hfloorLo, hfloorHi, hulo, huhi, hd]

private theorem heatTail_middle_error {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (l : ℕ) (z : ℝ) :
    |Real.sqrt ε.val * ((heatMiddleCell h ε r l z : ℝ) + 2 * (l : ℝ) -
      (heatTail_origin h ε r : ℝ)) + z| ≤ Real.sqrt ε.val := by
  let d := Real.sqrt ε.val
  have hd : 0 < d := Real.sqrt_pos_of_pos ε.property
  have he := heatLocal_scaled_floor_bounds hd z
  have hrew : d * ((heatMiddleCell h ε r l z : ℝ) + 2 * (l : ℝ) -
      (heatTail_origin h ε r : ℝ)) + z = z - d * (⌊z / d⌋ : ℝ) := by
    simp only [heatMiddleCell, heatTail_origin, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, d]
    ring
  rw [hrew]
  exact abs_le.mpr ⟨by linarith only [he.2, hd], by linarith only [he.1]⟩

private theorem heatTail_center_difference (d P Q C x y : ℝ) (s n : ℕ)
    (hp : |d * (P + 2 * (s : ℝ) - C) + x| ≤ 4 * d)
    (hq : |d * (Q + 2 * ((s + n : ℕ) : ℝ) - C) + y| ≤ d) :
    |d * (P - Q - 2 * n) - (y - x)| ≤ 5 * d := by
  have h := (abs_sub _ _).trans (add_le_add hp hq)
  convert h using 1
  · apply congrArg abs
    push_cast
    ring
  · ring

theorem heatTail_half_displacement {k : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) {x y : ℝ} (hxy : x < y) (b c : ℝ) :
    let D := fun ε => packedLabel h ε r x b - packedLabel h ε r y c
    let a := fun ε => D ε / 2
    let a' := fun ε => D ε - a ε
    let l := fun ε => packedLabel h ε r y c + a ε
    ∀ᶠ ε in positiveAtZero, ∀ u v z : ℝ,
      |Real.sqrt ε.val * ((packedCell h ε y c v : ℝ) -
        heatMiddleCell h ε r (l ε) z - 2 * (a ε : ℝ)) - (z - v)| ≤ 5 * Real.sqrt ε.val ∧
      |Real.sqrt ε.val * ((heatMiddleCell h ε r (l ε) z : ℝ) -
        packedCell h ε x b u - 2 * (a' ε : ℝ)) - (u - z)| ≤ 5 * Real.sqrt ε.val := by
  dsimp only
  let n₀ := fun ε => packedLabel h ε r y c
  let n₁ := fun ε => packedLabel h ε r x b
  let a := fun ε => (n₁ ε - n₀ ε) / 2
  let a' := fun ε => n₁ ε - n₀ ε - a ε
  let l := fun ε => n₀ ε + a ε
  obtain ⟨hsplit, _, _⟩ := heatLocal_packedLabel_halves h r hxy b c
  filter_upwards [heatTail_label_cast h r x b, heatTail_label_cast h r y c, hsplit]
    with ε hx hy hsum u v z
  change l ε + a' ε = n₁ ε at hsum
  have hp := heatTail_endpoint_error h ε r y c v hy
  have hq := heatTail_middle_error h ε r (l ε) z
  have hr := heatTail_endpoint_error h ε r x b u hx
  refine ⟨heatTail_center_difference _ _ _ _ v z (n₀ ε) (a ε) hp hq, ?_⟩
  have he : |Real.sqrt ε.val * ((heatMiddleCell h ε r (l ε) z : ℝ) -
      packedCell h ε x b u - 2 * (a' ε : ℝ)) - (u - z)| ≤ 5 * Real.sqrt ε.val := by
    have hr' : |Real.sqrt ε.val * ((packedCell h ε x b u : ℝ) +
        2 * ((l ε + a' ε : ℕ) : ℝ) - (heatTail_origin h ε r : ℝ)) + u| ≤
          4 * Real.sqrt ε.val := by
      rwa [hsum]
    have hh := (abs_sub _ _).trans (add_le_add hq hr')
    convert hh using 1
    · apply congrArg abs
      push_cast
      ring
    · ring
  exact he

end KPZDirectedLandscape.KPZFixedPoint
