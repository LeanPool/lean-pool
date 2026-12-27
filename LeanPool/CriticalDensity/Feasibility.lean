/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalDensity.Basic

/-!
# Feasibility geometry of the prepared sector

The feasible densities at declared total `S0` are exactly
the interval `0 ≤ rho ≤ S0`; the compensating population is
then forced to be the headroom `S0 - rho`. The sector is
parametrized affinely by occupancy `t ∈ [0, 1]`, is convex,
nests monotonically in the declared total, and tolerates
perturbations exactly up to the headroom. These are
feasibility statements only: no potential, no stability,
no dynamics is claimed here or anywhere in this project.
-/

namespace LeanPool.CriticalDensity

public section

/-- Main: feasibility characterization. A density admits a
prepared pair at declared total `S0` exactly when it lies
in the interval `0 ≤ rho ≤ S0`. The right endpoint is the
compensation boundary. -/
theorem feasibility_characterization {S0 rho : Rat} :
    (∃ p, Prepared S0 rho p) ↔ 0 ≤ rho ∧ rho ≤ S0 := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨h.1, prepared_rho_le h⟩
  · rintro ⟨h0, hle⟩
    exact ⟨S0 - rho, h0, by grind, by grind⟩

/-- Main: compensation is unique and equals the headroom.
There is no freedom in `p` once `S0` and `rho` are fixed. -/
theorem compensation_unique {S0 rho p q : Rat}
    (hp : Prepared S0 rho p) (hq : Prepared S0 rho q) :
    p = q ∧ p = headroom S0 rho := by
  have h1 := hp.2.2
  have h2 := hq.2.2
  unfold headroom
  constructor <;> grind

/-- The feasible set is an interval with both endpoints
attained when `S0 ≥ 0`: empty and saturated points. -/
theorem feasible_endpoints {S0 : Rat} (hS : 0 ≤ S0) :
    (∃ p, Prepared S0 0 p) ∧ (∃ p, Prepared S0 S0 p) ∧
    ∀ rho, 0 ≤ rho → rho ≤ S0 → ∃ p, Prepared S0 rho p := by
  refine ⟨⟨S0, prepared_empty hS⟩, ⟨0, prepared_saturated hS⟩, ?_⟩
  intro rho h0 hle
  exact feasibility_characterization.mpr ⟨h0, hle⟩

/-- Interior points have strictly positive compensation;
boundary points are exactly the saturated ones. -/
theorem interior_iff {S0 rho p : Rat} (h : Prepared S0 rho p) :
    (0 < p ↔ rho < S0) ∧ (p = 0 ↔ rho = S0) ∧
    (0 < rho ↔ p < S0) ∧ (rho = 0 ↔ p = S0) := by
  have hs := h.2.2
  refine ⟨⟨fun _ => by grind, fun _ => by grind⟩,
    ⟨fun _ => by grind, fun _ => by grind⟩,
    ⟨fun _ => by grind, fun _ => by grind⟩,
    ⟨fun _ => by grind, fun _ => by grind⟩⟩

/-- Above the boundary no nonnegative compensation exists,
for any `p` whatsoever. This is the exact obstruction that
forces the declared total to step (see `Stepping`). -/
theorem above_boundary_obstruction {S0 rho p : Rat}
    (h : S0 < rho) (_hp : 0 ≤ p) : rho + p ≠ S0 := by grind

theorem below_zero_obstruction {S0 rho p : Rat}
    (h : rho < 0) (_hp : p ≤ S0) : ¬ Prepared S0 rho p := by
  intro hprep
  have h1 := hprep.1
  grind

/-- Main: affine parametrization. At nonnegative declared
total, prepared pairs are exactly
`(t * S0, (1 - t) * S0)` for occupancy `t ∈ [0, 1]`
(the converse needs `S0 > 0` to read `t` back). -/
theorem parametrization {S0 : Rat} (hS : 0 ≤ S0) :
    (∀ t, 0 ≤ t → t ≤ 1 →
      Prepared S0 (t * S0) ((1 - t) * S0)) ∧
    (0 < S0 → ∀ rho p, Prepared S0 rho p →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ rho = t * S0 ∧ p = (1 - t) * S0) := by
  constructor
  · intro t ht0 ht1
    refine ⟨Rat.mul_nonneg ht0 hS,
      Rat.mul_nonneg (by grind) hS, by grind⟩
  · intro hpos rho p h
    refine ⟨rho / S0, div_nonneg_of h.1 hpos, ?_, ?_, ?_⟩
    · have hle : rho / S0 ≤ 1 / 1 :=
        div_le_div_of_cross hpos (by grind) (by
          have := prepared_rho_le h; grind)
      grind
    · grind
    · have hs := h.2.2
      grind

/-- Occupancy reads the parameter back: `t = rho / S0`. -/
theorem occupancy_of_parametrization {S0 t : Rat}
    (hS : S0 ≠ 0) : occupancy S0 (t * S0) = t := by
  unfold occupancy; grind

theorem parametrization_injective {S0 t u : Rat}
    (hS : S0 ≠ 0) (h : t * S0 = u * S0) : t = u := by
  have := congrArg (fun x => x / S0) h
  grind

/-- Main: convexity. Convex combinations of prepared pairs
at the same declared total are prepared; in particular the
midpoint is prepared and its headroom is the average
headroom. The feasible sector has no holes. -/
theorem convex_prepared {S0 rho p sigma q t : Rat}
    (h : Prepared S0 rho p) (h' : Prepared S0 sigma q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Prepared S0 (t * rho + (1 - t) * sigma)
      (t * p + (1 - t) * q) ∧
    Prepared S0 ((rho + sigma) / 2) ((p + q) / 2) ∧
    headroom S0 ((rho + sigma) / 2) =
      (headroom S0 rho + headroom S0 sigma) / 2 := by
  have hs := h.2.2
  have hs' := h'.2.2
  have hn1 := h.1; have hn2 := h'.1
  have hn3 := h.2.1; have hn4 := h'.2.1
  refine ⟨⟨?_, ?_, by grind⟩, ⟨by grind, by grind, by grind⟩, ?_⟩
  · have h1 := Rat.mul_nonneg ht0 h.1
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 1 - t) h'.1
    grind
  · have h1 := Rat.mul_nonneg ht0 h.2.1
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 1 - t) h'.2.1
    grind
  · unfold headroom; grind

/-- Extrapolation past a segment endpoint can leave the
sector: convexity is sharp in the parameter. -/
theorem extrapolation_leaves {S0 t : Rat} (hS : 0 < S0)
    (ht : 1 < t) : ¬ ∃ p, Prepared S0 (t * S0) p := by
  intro hcon
  have hle := (feasibility_characterization.mp hcon).2
  have : S0 < t * S0 := by
    have hd : 0 < (t - 1) * S0 := Rat.mul_pos (by grind) hS
    grind
  grind

/-- Main: nesting in the declared total. Raising the total
from `S0` to `T ≥ S0` keeps every feasible density feasible
with compensation increased by exactly `T - S0`; lowering
the total below `rho` destroys feasibility. -/
theorem nested_sectors {S0 T rho p : Rat} (h : Prepared S0 rho p) :
    (S0 ≤ T → Prepared T rho (p + (T - S0))) ∧
    (T < rho → ¬ ∃ q, Prepared T rho q) ∧
    (Prepared T rho p → T = S0) := by
  refine ⟨fun hle => ⟨h.1, by have := h.2.1; grind, by
      have := h.2.2; grind⟩, ?_, ?_⟩
  · intro hlt hcon
    have hle := (feasibility_characterization.mp hcon).2
    grind
  · intro hT
    have h1 := h.2.2
    have h2 := hT.2.2
    grind

/-- Feasible intervals nest exactly with their totals. -/
theorem feasible_interval_mono {S0 T rho : Rat} (hST : S0 ≤ T)
    (h : 0 ≤ rho ∧ rho ≤ S0) : 0 ≤ rho ∧ rho ≤ T :=
  ⟨h.1, by grind⟩

theorem feasible_interval_antitone_total {S0 T : Rat}
    (h : ∀ rho, 0 ≤ rho → rho ≤ S0 → rho ≤ T) (hS : 0 ≤ S0) :
    S0 ≤ T := h S0 hS (by grind)

/-- Main: perturbation tolerance is exactly the headroom.
`rho + delta` stays feasible (on the upper side) iff
`delta ≤ headroom`; the maximal tolerated increase
saturates the sector, and any larger increase is
infeasible. -/
theorem perturbation_tolerance {S0 rho delta : Rat} :
    (rho + delta ≤ S0 ↔ delta ≤ headroom S0 rho) ∧
    (rho + headroom S0 rho = S0) ∧
    (headroom S0 rho < delta → S0 < rho + delta) ∧
    (delta ≤ headroom S0 rho →
      headroom S0 (rho + delta) = headroom S0 rho - delta) := by
  unfold headroom
  refine ⟨⟨fun h => by grind, fun h => by grind⟩, by grind,
    fun h => by grind, fun _ => by grind⟩

/-- Two-sided tolerance: staying in the sector is exactly
`-rho ≤ delta ≤ headroom`. -/
theorem perturbation_tolerance_two_sided {S0 rho delta : Rat}
    (_h0 : 0 ≤ rho) (_hle : rho ≤ S0) :
    (∃ p, Prepared S0 (rho + delta) p) ↔
      -rho ≤ delta ∧ delta ≤ headroom S0 rho := by
  rw [feasibility_characterization]
  unfold headroom
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> grind
  · rintro ⟨h1, h2⟩; constructor <;> grind

/-- Headroom is 1-Lipschitz in density, with equality of
the difference: moving `rho` moves the boundary distance
by exactly the same amount, opposite sign. -/
theorem headroom_difference (S0 rho sigma : Rat) :
    headroom S0 rho - headroom S0 sigma = sigma - rho := by
  unfold headroom; grind

theorem headroom_abs_le (S0 rho sigma : Rat) :
    absRat (headroom S0 rho - headroom S0 sigma) =
      absRat (rho - sigma) := by
  rw [headroom_difference]
  have : sigma - rho = -(rho - sigma) := by grind
  rw [this, absRat_neg]

/-- Distance to the boundary from inside equals the
compensation; distance from outside equals the overshoot. -/
theorem boundary_distance {S0 rho : Rat} :
    (rho ≤ S0 → absRat (rho - S0) = headroom S0 rho) ∧
    (S0 ≤ rho → absRat (rho - S0) = rho - S0) := by
  constructor
  · intro h
    by_cases he : rho = S0
    · rw [he]
      have h1 : absRat (S0 - S0) = 0 := by
        rw [show S0 - S0 = (0 : Rat) by grind]
        unfold absRat; simp
      rw [h1]; unfold headroom; grind
    · rw [absRat_of_neg (by grind)]; unfold headroom; grind
  · intro h
    rw [absRat_of_nonneg (by grind)]

/-- The boundary is the unique feasible point with zero
headroom, and the unique point where the two
parametrization endpoints' roles swap. -/
theorem boundary_unique {S0 rho : Rat} (hS : 0 ≤ S0)
    (_h : 0 ≤ rho ∧ rho ≤ S0) (hh : headroom S0 rho = 0) :
    rho = S0 ∧ ∃ p, Prepared S0 rho p ∧ p = 0 := by
  have hr : rho = S0 := headroom_zero_iff.mp hh
  exact ⟨hr, 0, by rw [hr]; exact prepared_saturated hS, rfl⟩

/-- Every nonnegative density is feasible for some declared
total, and every declared total has infeasible densities:
feasibility is a relation between `rho` and `S0`, never a
property of `rho` alone. -/
theorem feasibility_is_relative :
    (∀ rho, 0 ≤ rho → ∃ S0 p, Prepared S0 rho p) ∧
    (∀ S0, ∃ rho, S0 < rho ∧ ¬ ∃ p, Prepared S0 rho p) := by
  constructor
  · intro rho h0
    exact ⟨rho, 0, h0, by grind, by grind⟩
  · intro S0
    refine ⟨S0 + 1, by grind, ?_⟩
    intro hcon
    have hle := (feasibility_characterization.mp hcon).2
    grind

end

end LeanPool.CriticalDensity
