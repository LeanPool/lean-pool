/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic

/-! # Logistic fixed-point interface: orbits and ramps

For a frozen parameter, orbits have geometric decay in the extinction regime and local
geometric decay near the nonzero fixed point in the stable window. Above parameter three,
each nonzero error near that fixed point exits an explicit neighborhood in finite time.

For a linear width ramp, the logistic update uses the parameter at the current width.
The instantaneous fixed point drifts by exactly `d / (R * H)` per step. A tube about it
is invariant over any segment with uniform local contraction and sufficiently small drift.
The tracking bound gives geometric decay of the initial error and a bounded drift contribution.

The threshold indices and unit-interval invariance are also characterized separately.
-/

namespace LeanPool.LogisticFixedPointInterface

public section

/-- Orbit of the logistic map from a declared start. -/
@[expose] def orbit (r x0 : Rat) : Nat → Rat
  | 0 => x0
  | n + 1 => logistic r (orbit r x0 n)
/-- Width ramp: start plus step count times step. -/
@[expose] def widthRamp (s0 d : Rat) (n : Nat) : Rat :=
  s0 + n * d
/-- Accumulated width along a ramp, summed over the
steps before `n`. -/
@[expose] def accumWidth (s0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumWidth s0 d n + widthRamp s0 d n

theorem orbit_zero (r x0 : Rat) : orbit r x0 0 = x0 := rfl

theorem orbit_succ (r x0 : Rat) (n : Nat) :
    orbit r x0 (n + 1) = logistic r (orbit r x0 n) := rfl

theorem absRat_pos_of_abs_ne {a : Rat}
    (h : absRat a ≠ 0) : 0 < absRat a := by
  have hnn := absRat_nonneg a
  grind

theorem orbit_fixed {r : Rat} (hr : r ≠ 0) (n : Nat) :
    orbit r (fixedPt r) n = fixedPt r := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [orbit_succ, ih]
    exact logistic_fixedPt hr

/-! ## Extinction decay -/

theorem extinction_orbit {r x0 : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (hx0 : 0 ≤ x0) (hx1 : x0 ≤ 1)
    (n : Nat) :
    0 ≤ orbit r x0 n ∧ orbit r x0 n ≤ 1
      ∧ orbit r x0 n ≤ r ^ n * x0 := by
  induction n with
  | zero =>
    rw [orbit_zero]
    exact ⟨hx0, hx1, by grind⟩
  | succ k ih =>
    rw [orbit_succ]
    have hnn : (0 : Rat) ≤ logistic r (orbit r x0 k) :=
      logistic_nonneg_on_unit (by grind) ih.1 ih.2.1
    have hstep : logistic r (orbit r x0 k)
        ≤ r * orbit r x0 k := by
      unfold logistic
      have hmul : r * orbit r x0 k * (1 - orbit r x0 k)
          ≤ r * orbit r x0 k * 1 :=
        Rat.mul_le_mul_of_nonneg_left (by grind)
          (Rat.mul_nonneg (by grind) ih.1)
      grind
    have hbound : logistic r (orbit r x0 k)
        ≤ r ^ (k + 1) * x0 := by
      have hmul : r * orbit r x0 k ≤ r * (r ^ k * x0) :=
        Rat.mul_le_mul_of_nonneg_left ih.2.2 (by grind)
      have hpow := pow_succ r k
      have hle : logistic r (orbit r x0 k)
          ≤ r * (r ^ k * x0) := by grind
      rw [hpow]
      grind
    have hle1 : logistic r (orbit r x0 k) ≤ 1 := by
      have hmul : r ^ (k + 1) * x0 ≤ 1 * 1 :=
        mul_le_mul_of_nonneg (pow_nonneg (by grind) (k + 1))
          (pow_le_one (by grind) (by grind) (k + 1)) hx0 hx1
      grind
    exact ⟨hnn, hle1, hbound⟩

theorem extinction_tolerance {r x0 eps : Rat}
    (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 ≤ x0)
    (hx1 : x0 ≤ 1) (he : 0 < eps) :
    ∃ n : Nat, orbit r x0 n ≤ eps := by
  by_cases hx : x0 = 0
  · exact ⟨0, by rw [orbit_zero, hx]; grind⟩
  · obtain ⟨n, hn⟩ := pow_lt_eps (show (0 : Rat) ≤ r by grind)
      hr1 (show (0 : Rat) < eps / x0 from
        div_pos_of_pos he (by grind))
    refine ⟨n, ?_⟩
    have hb := (extinction_orbit hr0 hr1 hx0 hx1 n).2.2
    have hlt : r ^ n * x0 < eps := by
      have hn2 : r ^ n < eps / x0 := hn
      rw [Rat.lt_div_iff (show (0 : Rat) < x0 by grind)] at hn2
      grind
    grind

/-! ## Stable-window local decay -/

private theorem logistic_error_le {r x delta : Rat} (hr : 0 < r)
    (hdelta : absRat (x - fixedPt r) ≤ delta) :
    absRat (logistic r x - fixedPt r) ≤
      absRat (x - fixedPt r) * (absRat (2 - r) + r * delta) := by
  rw [error_factor (by grind : r ≠ 0), absRat_mul]
  apply Rat.mul_le_mul_of_nonneg_left _ (absRat_nonneg _)
  calc
    absRat ((2 - r) - r * (x - fixedPt r))
        ≤ absRat (2 - r) + absRat (r * (x - fixedPt r)) := absRat_sub_le _ _
    _ = absRat (2 - r) + r * absRat (x - fixedPt r) := by
      rw [absRat_mul, absRat_of_nonneg (show 0 ≤ r by grind)]
    _ ≤ absRat (2 - r) + r * delta := by
      have h := Rat.mul_le_mul_of_nonneg_left hdelta (show 0 ≤ r by grind)
      grind

theorem stable_orbit {r delta x0 : Rat} (hr : 0 < r)
    (hdelta : 0 ≤ delta)
    (hq : absRat (2 - r) + r * delta < 1)
    (he0 : absRat (x0 - fixedPt r) ≤ delta) (n : Nat) :
    absRat (orbit r x0 n - fixedPt r)
        ≤ (absRat (2 - r) + r * delta) ^ n
          * absRat (x0 - fixedPt r)
      ∧ absRat (orbit r x0 n - fixedPt r) ≤ delta := by
  have hqnn : (0 : Rat) ≤ absRat (2 - r) + r * delta := by
    have h1 := absRat_nonneg (2 - r)
    have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ r by grind) hdelta
    grind
  induction n with
  | zero =>
    rw [orbit_zero]
    exact ⟨by grind, he0⟩
  | succ k ih =>
    have hstep : absRat (orbit r x0 (k + 1) - fixedPt r)
        ≤ absRat (orbit r x0 k - fixedPt r)
          * (absRat (2 - r) + r * delta) := by
      rw [orbit_succ]
      exact logistic_error_le hr ih.2
    have hbound : absRat (orbit r x0 (k + 1) - fixedPt r)
        ≤ (absRat (2 - r) + r * delta) ^ (k + 1)
          * absRat (x0 - fixedPt r) := by
      have hmul : absRat (orbit r x0 k - fixedPt r)
            * (absRat (2 - r) + r * delta)
          ≤ ((absRat (2 - r) + r * delta) ^ k
              * absRat (x0 - fixedPt r))
            * (absRat (2 - r) + r * delta) :=
        Rat.mul_le_mul_of_nonneg_right ih.1 hqnn
      have hpow := pow_succ (absRat (2 - r) + r * delta) k
      rw [hpow]
      grind
    refine ⟨hbound, ?_⟩
    have hmul : (absRat (2 - r) + r * delta) ^ (k + 1)
          * absRat (x0 - fixedPt r) ≤ 1 * delta :=
      mul_le_mul_of_nonneg (pow_nonneg hqnn (k + 1))
        (pow_le_one hqnn (by grind) (k + 1))
        (absRat_nonneg _) he0
    grind

theorem stable_tolerance {r delta x0 eps : Rat}
    (hr : 0 < r) (hdelta : 0 ≤ delta)
    (hq : absRat (2 - r) + r * delta < 1)
    (he0 : absRat (x0 - fixedPt r) ≤ delta)
    (he : 0 < eps) :
    ∃ n : Nat, absRat (orbit r x0 n - fixedPt r) ≤ eps := by
  by_cases hx : absRat (x0 - fixedPt r) = 0
  · refine ⟨0, ?_⟩
    rw [orbit_zero, hx]; grind
  · have hqnn : (0 : Rat) ≤ absRat (2 - r) + r * delta := by
      have h1 := absRat_nonneg (2 - r)
      have h2 := Rat.mul_nonneg (show (0 : Rat) ≤ r by grind) hdelta
      grind
    obtain ⟨n, hn⟩ := pow_lt_eps hqnn hq
      (show (0 : Rat) < eps / absRat (x0 - fixedPt r) from
        div_pos_of_pos he (absRat_pos_of_abs_ne hx))
    refine ⟨n, ?_⟩
    have hb := (stable_orbit hr hdelta hq he0 n).1
    have hpos : (0 : Rat) < absRat (x0 - fixedPt r) :=
      absRat_pos_of_abs_ne hx
    have hlt : (absRat (2 - r) + r * delta) ^ n
        * absRat (x0 - fixedPt r) < eps := by
      rw [Rat.lt_div_iff hpos] at hn
      grind
    grind

/-! ## Overstable exit -/

theorem overstable_exit {r delta x0 : Rat} (hr : 3 < r)
    (_hdelta : 0 < delta) (hsmall : r * delta ≤ (r - 3) / 2)
    (_he0 : absRat (x0 - fixedPt r) ≤ delta)
    (hne : x0 ≠ fixedPt r) :
    ∃ n : Nat, delta < absRat (orbit r x0 n - fixedPt r) := by
  have hg : (1 : Rat) < (r - 1) / 2 := by grind
  have he0pos : (0 : Rat) < absRat (x0 - fixedPt r) :=
    absRat_pos_of_ne (by grind : x0 - fixedPt r ≠ 0)
  have hclaim : ∀ n : Nat,
      ((r - 1) / 2) ^ n * absRat (x0 - fixedPt r)
          ≤ absRat (orbit r x0 n - fixedPt r)
        ∨ ∃ k : Nat,
            delta < absRat (orbit r x0 k - fixedPt r) := by
    intro n
    induction n with
    | zero =>
      left
      rw [orbit_zero]; grind
    | succ k ih =>
      cases ih with
      | inr h => exact Or.inr h
      | inl h =>
        by_cases hle : absRat (orbit r x0 k - fixedPt r)
            ≤ delta
        · left
          have hfactor : (r - 1) / 2
              ≤ absRat ((2 - r)
                  - r * (orbit r x0 k - fixedPt r)) := by
            have h1 := neg_le_absRat
              ((2 - r) - r * (orbit r x0 k - fixedPt r))
            have h2 : -(r * delta)
                ≤ r * (orbit r x0 k - fixedPt r) := by
              have habs := absRat_le_iff.mp hle
              have hmul := Rat.mul_le_mul_of_nonneg_left
                habs.1 (show (0 : Rat) ≤ r by grind)
              grind
            grind
          have hstep : absRat (orbit r x0 (k + 1) - fixedPt r)
              = absRat (orbit r x0 k - fixedPt r)
                * absRat ((2 - r)
                    - r * (orbit r x0 k - fixedPt r)) := by
            rw [orbit_succ, error_factor (by grind : r ≠ 0),
              absRat_mul]
          have hmul : absRat (orbit r x0 k - fixedPt r)
                * ((r - 1) / 2)
              ≤ absRat (orbit r x0 (k + 1) - fixedPt r) := by
            rw [hstep]
            exact Rat.mul_le_mul_of_nonneg_left hfactor
              (absRat_nonneg _)
          have hmul2 : (((r - 1) / 2) ^ k
                * absRat (x0 - fixedPt r)) * ((r - 1) / 2)
              ≤ absRat (orbit r x0 k - fixedPt r)
                * ((r - 1) / 2) :=
            Rat.mul_le_mul_of_nonneg_right h (by grind)
          have hpow := pow_succ ((r - 1) / 2) k
          rw [hpow]
          grind
        · exact Or.inr ⟨k, by grind⟩
  obtain ⟨n, hn⟩ := pow_gt_bound hg
    (bound := delta / absRat (x0 - fixedPt r))
  have hgt : delta
      < ((r - 1) / 2) ^ n * absRat (x0 - fixedPt r) := by
    rw [Rat.div_lt_iff he0pos] at hn
    grind
  cases hclaim n with
  | inl h => exact ⟨n, by grind⟩
  | inr h => exact h

/-! ## Width ramp -/

theorem widthRamp_succ (s0 d : Rat) (n : Nat) :
    widthRamp s0 d (n + 1) = widthRamp s0 d n + d := by
  unfold widthRamp
  rw [nat_cast_succ]; grind

theorem widthRamp_mono {s0 d : Rat} (hd : 0 < d)
    {n m : Nat} (h : n ≤ m) :
    widthRamp s0 d n ≤ widthRamp s0 d m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  unfold widthRamp
  have hcast : (((n + k : Nat)) : Rat) = (n : Rat) + k := by
    simp
  rw [hcast]
  have hnn := Rat.mul_nonneg (nat_cast_nonneg k)
    (show (0 : Rat) ≤ d by grind)
  grind

theorem widthRamp_cross {s0 d bound : Rat} (hd : 0 < d) :
    ∃ n : Nat, bound < widthRamp s0 d n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((bound - s0) / d)
  refine ⟨n, ?_⟩
  unfold widthRamp
  rw [Rat.div_lt_iff hd] at hn
  grind

/-! ## Tracking under a linear width ramp -/

/-- At each step, the orbit uses the effective parameter at that step's width. -/
@[expose] def rampOrbit (R H s0 d x0 : Rat) : Nat → Rat
  | 0 => x0
  | n + 1 => logistic (effR R H (widthRamp s0 d n)) (rampOrbit R H s0 d x0 n)

private theorem widthRamp_nonneg {s0 d : Rat} (hs0 : 0 ≤ s0) (hd : 0 ≤ d) (n : Nat) :
    0 ≤ widthRamp s0 d n := by
  have h := Rat.mul_nonneg (nat_cast_nonneg n) hd
  unfold widthRamp
  grind

/-- Each ramp step lowers the instantaneous nonzero-branch fixed point by a constant. -/
theorem xStar_ramp_drift {R H s0 d : Rat} (hR : 0 < R) (hH : 0 < H)
    (hs0 : 0 ≤ s0) (hd : 0 ≤ d) (n : Nat) :
    xStar R H (widthRamp s0 d n) - xStar R H (widthRamp s0 d (n + 1)) = d / (R * H) := by
  rw [xStar_affine hR hH (widthRamp_nonneg hs0 hd n),
    xStar_affine hR hH (widthRamp_nonneg hs0 hd (n + 1)), widthRamp_succ]
  have hRH := Rat.mul_pos hR hH
  grind

private theorem ramp_error_step {R H s0 d x0 radius rate : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 ≤ d) (n : Nat)
    (hrate : absRat (multOf R H (widthRamp s0 d n)) +
      effR R H (widthRamp s0 d n) * radius ≤ rate)
    (herror : absRat (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) ≤ radius) :
    absRat (rampOrbit R H s0 d x0 (n + 1) - xStar R H (widthRamp s0 d (n + 1)))
      ≤ rate * absRat (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) +
        d / (R * H) := by
  let previous := xStar R H (widthRamp s0 d n)
  let next := xStar R H (widthRamp s0 d (n + 1))
  let updated := rampOrbit R H s0 d x0 (n + 1)
  let error := absRat (rampOrbit R H s0 d x0 n - previous)
  have hlocal : absRat (updated - previous) ≤ error *
      (absRat (multOf R H (widthRamp s0 d n)) + effR R H (widthRamp s0 d n) * radius) :=
    logistic_error_le (effR_pos hR hH (widthRamp_nonneg hs0 hd n)) herror
  have hcontract := Rat.mul_le_mul_of_nonneg_left hrate (absRat_nonneg
    (rampOrbit R H s0 d x0 n - previous))
  have hdrift : previous - next = d / (R * H) := xStar_ramp_drift hR hH hs0 hd n
  have hmovement : 0 ≤ d / (R * H) := by
    rw [le_div_iff_of_pos (Rat.mul_pos hR hH)]
    grind
  change absRat (updated - next) ≤ rate * error + d / (R * H)
  calc
    absRat (updated - next) = absRat ((updated - previous) + (previous - next)) := by
      congr 1
      grind
    _ ≤ absRat (updated - previous) + absRat (previous - next) := absRat_add_le _ _
    _ ≤ _ := by
      rw [hdrift, absRat_of_nonneg hmovement]
      change error * _ ≤ error * rate at hcontract
      grind

/-- A finite width-driven orbit tracks the instantaneous fixed point. If each update
contracts in the specified tube and the drift fits its contraction margin, the orbit
stays in the tube. The remaining error is bounded by a geometric initial term plus
the accumulated drift, with limiting drift bound `d / (R * H) / (1 - rate)`. -/
theorem width_ramp_tracks_fixed_point {R H s0 d x0 radius rate : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 ≤ d)
    (hrate0 : 0 ≤ rate) (hrate1 : rate < 1)
    (hinitial : absRat (x0 - xStar R H s0) ≤ radius)
    (hdrift : rate * radius + d / (R * H) ≤ radius) (n : Nat)
    (hcontract : ∀ k < n, absRat (multOf R H (widthRamp s0 d k)) +
      effR R H (widthRamp s0 d k) * radius ≤ rate) :
    absRat (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) ≤ radius ∧
      absRat (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) ≤
        rate ^ n * absRat (x0 - xStar R H s0) +
          (1 - rate ^ n) * (d / (R * H) / (1 - rate)) := by
  let steady := d / (R * H) / (1 - rate)
  have hbalance : (1 - rate) * steady = d / (R * H) := by
    have hne : 1 - rate ≠ 0 := by grind
    dsimp [steady]
    grind
  induction n with
  | zero =>
    have hzero : widthRamp s0 d 0 = s0 := by
      unfold widthRamp
      grind
    rw [hzero]
    constructor
    · exact hinitial
    · change absRat (x0 - xStar R H s0) ≤
        rate ^ 0 * absRat (x0 - xStar R H s0) + (1 - rate ^ 0) * steady
      grind
  | succ k ih =>
    obtain ⟨htub, hbound⟩ := ih (fun j hj => hcontract j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    have hstep := ramp_error_step hR hH hs0 hd k (hcontract k (Nat.lt_succ_self _)) htub
    constructor
    · have h := Rat.mul_le_mul_of_nonneg_left htub hrate0
      grind
    · have hadvance := Rat.mul_le_mul_of_nonneg_left hbound hrate0
      rw [pow_succ]
      change _ ≤ rate ^ k * rate * absRat (x0 - xStar R H s0) + (1 - rate ^ k * rate) * steady
      change _ ≤ rate * (rate ^ k * absRat (x0 - xStar R H s0) +
        (1 - rate ^ k) * steady) at hadvance
      grind

theorem accumWidth_zero (s0 d : Rat) :
    accumWidth s0 d 0 = 0 := rfl

theorem accumWidth_succ (s0 d : Rat) (n : Nat) :
    accumWidth s0 d (n + 1)
      = accumWidth s0 d n + widthRamp s0 d n := rfl

theorem accumWidth_nonneg {s0 d : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 ≤ d) (n : Nat) : 0 ≤ accumWidth s0 d n := by
  induction n with
  | zero => rw [accumWidth_zero]; grind
  | succ k ih =>
    rw [accumWidth_succ]
    have hramp := widthRamp_nonneg hs0 hd k
    grind

theorem accumWidth_closed (s0 d : Rat) (n : Nat) :
    accumWidth s0 d n
      = n * s0 + d * ((n : Rat) ^ 2 - n) / 2 := by
  induction n with
  | zero => rw [accumWidth_zero]; grind
  | succ k ih =>
    rw [accumWidth_succ, ih]
    unfold widthRamp
    rw [nat_cast_succ]
    grind

theorem accumWidth_ge_ramp {s0 d : Rat} (hs0 : 0 ≤ s0)
    (hd : 0 ≤ d) (n : Nat) :
    widthRamp s0 d n ≤ accumWidth s0 d (n + 1) := by
  rw [accumWidth_succ]
  have h := accumWidth_nonneg hs0 hd n
  grind

theorem accumWidth_exceeds {s0 d bound : Rat}
    (hs0 : 0 ≤ s0) (hd : 0 < d) :
    ∃ n : Nat, bound < accumWidth s0 d n := by
  obtain ⟨n, hn⟩ := widthRamp_cross (s0 := s0) (d := d)
    (bound := bound) hd
  exact ⟨n + 1, by
    have h := accumWidth_ge_ramp hs0 (show (0 : Rat) ≤ d by grind) n
    grind⟩

/-! ## Invariant interval -/

theorem invariant_orbit {r x0 : Rat} (hr0 : 0 ≤ r)
    (hr4 : r ≤ 4) (hx0 : 0 ≤ x0) (hx1 : x0 ≤ 1)
    (n : Nat) :
    0 ≤ orbit r x0 n ∧ orbit r x0 n ≤ 1 := by
  induction n with
  | zero => rw [orbit_zero]; exact ⟨hx0, hx1⟩
  | succ k ih =>
    rw [orbit_succ]
    exact ⟨logistic_nonneg_on_unit hr0 ih.1 ih.2,
      logistic_le_one_of_le_four hr0 hr4 ih.1 ih.2⟩

theorem effR_le_four_iff {R H sigma : Rat} (hR : 0 < R)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    effR R H sigma ≤ 4 ↔ H * (R - 4) / 4 ≤ sigma :=
  effR_le_iff hR hH hs (by grind)

/-! ## Main results: evolution -/

theorem orbit_evolution_exact {R H sigma : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (∀ x : Rat,
        logistic (effR R H sigma) x - xStar R H sigma
          = multOf R H sigma * (x - xStar R H sigma)
            - effR R H sigma * (x - xStar R H sigma) ^ 2
        ∧ logistic (effR R H sigma) x - xStar R H sigma
          = (x - xStar R H sigma)
            * (multOf R H sigma
              - effR R H sigma * (x - xStar R H sigma)))
      ∧ (sigma1 R H < sigma → ∀ x0 : Rat, 0 ≤ x0 →
          x0 ≤ 1 → (∀ n : Nat,
            0 ≤ orbit (effR R H sigma) x0 n
              ∧ orbit (effR R H sigma) x0 n ≤ 1
              ∧ orbit (effR R H sigma) x0 n
                ≤ effR R H sigma ^ n * x0)
          ∧ (∀ eps : Rat, 0 < eps →
              ∃ n : Nat, orbit (effR R H sigma) x0 n ≤ eps))
      ∧ (sigma3 R H < sigma → sigma < sigma1 R H →
          ∀ x0 delta : Rat, 0 ≤ delta →
            absRat (multOf R H sigma)
                + effR R H sigma * delta < 1 →
            absRat (x0 - xStar R H sigma) ≤ delta →
            (∀ n : Nat,
              absRat (orbit (effR R H sigma) x0 n
                  - xStar R H sigma)
                ≤ (absRat (multOf R H sigma)
                    + effR R H sigma * delta) ^ n
                  * absRat (x0 - xStar R H sigma)
              ∧ absRat (orbit (effR R H sigma) x0 n
                  - xStar R H sigma) ≤ delta)
            ∧ (∀ eps : Rat, 0 < eps → ∃ n : Nat,
                absRat (orbit (effR R H sigma) x0 n
                  - xStar R H sigma) ≤ eps))
      ∧ (sigma < sigma3 R H → ∀ x0 delta : Rat,
          0 < delta →
          effR R H sigma * delta
            ≤ (effR R H sigma - 3) / 2 →
          absRat (x0 - xStar R H sigma) ≤ delta →
          x0 ≠ xStar R H sigma →
          ∃ n : Nat, delta
            < absRat (orbit (effR R H sigma) x0 n
                - xStar R H sigma))
      ∧ (∀ n : Nat, orbit (effR R H sigma)
            (xStar R H sigma) n = xStar R H sigma) := by
  have hpos := effR_pos hR hH hs
  refine ⟨fun x => ⟨?_, ?_⟩, fun hsig x0 hx0 hx1 => ?_,
    fun hsig3 hsig1 x0 delta hdelta hq he0 => ?_,
    fun hsig x0 delta hdelta hsmall he0 hne => ?_,
    fun n => orbit_fixed (by grind) n⟩
  · have h := error_recurrence (r := effR R H sigma)
      (x := x) (by grind)
    unfold xStar multOf
    exact h
  · have h := error_factor (r := effR R H sigma)
      (x := x) (by grind)
    unfold xStar multOf
    exact h
  · have hr1 : effR R H sigma < 1 :=
      (extinction_iff hR hH hs).mpr hsig
    exact ⟨fun n => extinction_orbit hpos hr1 hx0 hx1 n,
      fun eps he => extinction_tolerance hpos hr1 hx0 hx1 he⟩
  · have hstable := (stable_iff hR hH hs).mpr ⟨hsig3, hsig1⟩
    exact ⟨fun n => stable_orbit hpos hdelta hq he0 n,
      fun eps he => stable_tolerance hpos hdelta hq he0 he⟩
  · have hr3 : 3 < effR R H sigma :=
      (overstable_iff hR hH hs).mpr hsig
    exact overstable_exit hr3 hdelta hsmall he0 hne

theorem width_ramp_evolution {R H s0 d : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs0 : 0 ≤ s0)
    (hd : 0 < d) :
    (∀ n : Nat, widthRamp s0 d n < widthRamp s0 d (n + 1))
      ∧ (∀ n : Nat, 0 ≤ widthRamp s0 d n →
          effR R H (widthRamp s0 d (n + 1))
            < effR R H (widthRamp s0 d n)
          ∧ xStar R H (widthRamp s0 d (n + 1))
            < xStar R H (widthRamp s0 d n)
          ∧ multOf R H (widthRamp s0 d n)
            < multOf R H (widthRamp s0 d (n + 1)))
      ∧ (∃ n3 n1 : Nat, n3 ≤ n1
          ∧ sigma3 R H < widthRamp s0 d n3
          ∧ sigma1 R H < widthRamp s0 d n1
          ∧ (∀ m : Nat, n3 ≤ m →
              sigma3 R H < widthRamp s0 d m)
          ∧ (∀ m : Nat, n1 ≤ m →
              sigma1 R H < widthRamp s0 d m))
      ∧ (∀ n : Nat, widthRamp s0 d n < sigma3 R H →
          3 < effR R H (widthRamp s0 d n)
            ∧ multOf R H (widthRamp s0 d n) < -1)
      ∧ (∀ n : Nat, sigma3 R H < widthRamp s0 d n →
          widthRamp s0 d n < sigma1 R H →
          1 < effR R H (widthRamp s0 d n)
            ∧ effR R H (widthRamp s0 d n) < 3
            ∧ absRat (multOf R H (widthRamp s0 d n)) < 1)
      ∧ (∀ n : Nat, sigma1 R H < widthRamp s0 d n →
          effR R H (widthRamp s0 d n) < 1
            ∧ xStar R H (widthRamp s0 d n) < 0)
      ∧ (∃ n : Nat, sigma1 R H < widthRamp s0 d n) := by
  obtain ⟨n3, hn3⟩ := widthRamp_cross (s0 := s0) (d := d)
    (bound := sigma3 R H) hd
  obtain ⟨n1, hn1⟩ := widthRamp_cross (s0 := s0) (d := d)
    (bound := sigma1 R H) hd
  have hrampnn := widthRamp_nonneg hs0 (show 0 ≤ d by grind)
  refine ⟨fun n => by rw [widthRamp_succ]; grind,
    fun n hn => ⟨effR_strictAnti hR hH hn (by
        rw [widthRamp_succ]; grind),
      xStar_strictAnti hR hH hn (by
        rw [widthRamp_succ]; grind),
      multOf_strictMono hR hH hn (by
        rw [widthRamp_succ]; grind)⟩,
    ⟨n3, max n3 n1, by grind, hn3, ?_,
      fun m hm => by
        have h := widthRamp_mono (s0 := s0) hd hm; grind,
      fun m hm => by
        have hle : n1 ≤ m := by grind
        have h := widthRamp_mono (s0 := s0) hd hle; grind⟩,
    fun n hn => ⟨(overstable_iff hR hH (hrampnn n)).mpr hn,
      (multOf_lt_neg_one_iff hR hH (hrampnn n)).mpr hn⟩,
    fun n hn3' hn1' => by
      have hstable := (stable_iff hR hH (hrampnn n)).mpr
        ⟨hn3', hn1'⟩
      have habs := (absMult_lt_one_iff hR hH (hrampnn n)).mpr
        ⟨hn3', hn1'⟩
      exact ⟨hstable.1, hstable.2, habs⟩,
    fun n hn => ⟨(extinction_iff hR hH (hrampnn n)).mpr hn,
      (xStar_neg_iff hR hH (hrampnn n)).mpr hn⟩,
    ⟨n1, hn1⟩⟩
  have hle : n1 ≤ max n3 n1 := by grind
  have h := widthRamp_mono (s0 := s0) hd hle
  grind

theorem invariant_and_accumulation {R H sigma s0 d
    bound : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hs0 : 0 ≤ s0) (hd : 0 < d) :
    (∀ x : Rat, 0 ≤ x → x ≤ 1 →
        logistic (effR R H sigma) x ≤ effR R H sigma / 4
        ∧ (effR R H sigma ≤ 4 →
            0 ≤ logistic (effR R H sigma) x
              ∧ logistic (effR R H sigma) x ≤ 1))
      ∧ logistic (effR R H sigma) (1 / 2)
        = effR R H sigma / 4
      ∧ (effR R H sigma ≤ 4 ↔ H * (R - 4) / 4 ≤ sigma)
      ∧ (4 < effR R H sigma →
          1 < logistic (effR R H sigma) (1 / 2))
      ∧ (effR R H sigma ≤ 4 → ∀ x0 : Rat, 0 ≤ x0 →
          x0 ≤ 1 → ∀ n : Nat,
            0 ≤ orbit (effR R H sigma) x0 n
              ∧ orbit (effR R H sigma) x0 n ≤ 1)
      ∧ (∀ n : Nat, accumWidth s0 d n
          = n * s0 + d * ((n : Rat) ^ 2 - n) / 2)
      ∧ (∃ n : Nat, bound < widthRamp s0 d n)
      ∧ (∃ n : Nat, bound < accumWidth s0 d n) := by
  have hpos := effR_pos hR hH hs
  refine ⟨fun x hx0 hx1 => ⟨logistic_le_quarter (by grind),
      fun h4 => ⟨logistic_nonneg_on_unit (by grind) hx0 hx1,
        logistic_le_one_of_le_four (by grind) h4 hx0 hx1⟩⟩,
    logistic_half _, effR_le_four_iff hR hH hs,
    fun h4 => by rw [logistic_half]; grind,
    fun h4 x0 hx0 hx1 n =>
      invariant_orbit (by grind) h4 hx0 hx1 n,
    fun n => accumWidth_closed s0 d n,
    widthRamp_cross hd, accumWidth_exceeds hs0 hd⟩

end

end LeanPool.LogisticFixedPointInterface
