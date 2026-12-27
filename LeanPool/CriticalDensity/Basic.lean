/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Critical density: compensation feasibility toolkit

Candidate model only. Claims only what Lean proves.

This project studies one question, kept separate from the
merged DensityGradient project (PR #1587, sector masses and
density gradients) and from PreparedStability (PR #1590, the
splitting/Hessian stability theory of the compensated
potential): for a declared prepared total `S0`, which
densities `rho` admit a nonnegative compensating population
`p` with `rho + p = S0`, what does the boundary `rho = S0`
look like, and what must change when `rho` crosses it?

`S0` is a declared input throughout. Nothing here derives
`S0`, derives that a prepared sector exists in nature, or
claims a measured density. The compensated-sector setting
`S = rho + p` is the candidate model's declared ansatz; the
C19 lattice/action context for the wider programme is
Greg D. Partin's work, credited distinctly in the project
card and `formalization.yaml`. Partin is not a coauthor of
this project, and no C19 potential, Hessian, or stability
result is used or restated here. In particular the
stability threshold near `177.56` from PreparedStability is
a different boundary from the compensation boundary
`rho = S0` studied here; the two coincide only if `S0` is
chosen at that value, which is not assumed.
-/

namespace LeanPool.CriticalDensity

public section

/-! ## Rational toolkit (core has only strict division forms) -/

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`).
Used for the signed-amplitude statements, where the sign of
the amplitude is kept explicit. -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_of_nonneg {x : Rat} (hx : 0 ≤ x) :
    absRat x = x := by
  unfold absRat; simp [hx]

theorem absRat_of_neg {x : Rat} (hx : x < 0) :
    absRat x = -x := by
  unfold absRat; simp [show ¬ (0 : Rat) ≤ x by grind]

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_sq (x : Rat) : absRat x * absRat x = x * x := by
  unfold absRat; split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := le_absRat x
    have h2 := neg_le_absRat x
    grind
  · intro h; rw [h]; unfold absRat; simp

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have hnn := sq_nonneg x
  by_cases hz : x * x = 0
  · exfalso
    rcases Rat.mul_eq_zero.mp hz with h | h <;> exact hx h
  · grind

theorem sq_mono_of_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

/-- Square comparison reflects order on nonnegative numbers.
This is the signed-amplitude threshold engine: an amplitude
bound is exactly a density bound, with sign kept. -/
theorem le_of_sq_le_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hc : a ≤ b
  · exact hc
  · exfalso
    have hlt : b * b < a * a := by
      have h1 : b * b ≤ a * b :=
        Rat.mul_le_mul_of_nonneg_right (by grind) hb
      have h2 : a * b < a * a := by
        have hd : 0 < a * (a - b) :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind
    grind

theorem lt_of_sq_lt_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  by_cases hc : a < b
  · exact hc
  · exfalso
    have := sq_mono_of_nonneg hb (by grind : b ≤ a)
    grind

theorem div_nonneg_of {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · exfalso
    have hlt : a / b < 0 := by grind
    rw [Rat.div_lt_iff hb] at hlt
    grind

theorem div_pos_of {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

/-- Cross-multiplication criterion for division order at
positive denominators. -/
theorem div_le_div_of_cross {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v ≤ u * y) :
    x / y ≤ u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hnn : 0 ≤ (u * y - x * v) / (v * y) :=
    div_nonneg_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem div_lt_div_of_cross_lt {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x * v < u * y) :
    x / y < u / v := by
  have hdiff : u / v - x / y = (u * y - x * v) / (v * y) := by
    grind
  have hpos : 0 < (u * y - x * v) / (v * y) :=
    div_pos_of (by grind) (Rat.mul_pos hv hy)
  grind

theorem cross_le_of_div_le {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) (h : x / y ≤ u / v) :
    x * v ≤ u * y := by
  by_cases hc : x * v ≤ u * y
  · exact hc
  · exfalso
    have hlt : u / v < x / y :=
      div_lt_div_of_cross_lt hv hy (by grind)
    grind

theorem div_le_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y ≤ u / v ↔ x * v ≤ u * y :=
  ⟨cross_le_of_div_le hy hv, div_le_div_of_cross hy hv⟩

theorem div_lt_div_iff_pos {x y u v : Rat}
    (hy : 0 < y) (hv : 0 < v) :
    x / y < u / v ↔ x * v < u * y := by
  constructor
  · intro h
    by_cases hc : x * v < u * y
    · exact hc
    · exfalso
      have hle : u / v ≤ x / y :=
        div_le_div_of_cross hv hy (by grind)
      grind
  · exact div_lt_div_of_cross_lt hy hv

/-! ## The prepared sector

A prepared pair at declared total `S0` is a density `rho`
and a compensating population `p`, both nonnegative, with
`rho + p = S0`. The compensation boundary is `rho = S0`,
where `p` is exhausted. -/

/-- Prepared pair: nonnegative density and compensation
summing to the declared total `S0`. -/
@[expose] def Prepared (S0 rho p : Rat) : Prop :=
  0 ≤ rho ∧ 0 ≤ p ∧ rho + p = S0

/-- Headroom: distance from `rho` to the compensation
boundary. Negative headroom is exactly infeasibility. -/
@[expose] def headroom (S0 rho : Rat) : Rat := S0 - rho

/-- Occupancy fraction `rho / S0` of the prepared total. -/
@[expose] def occupancy (S0 rho : Rat) : Rat := rho / S0

/-- Compensation odds `rho / p` at compensation `p = S0 - rho`. -/
@[expose] def odds (S0 rho : Rat) : Rat := rho / (S0 - rho)

theorem prepared_rho_nonneg {S0 rho p : Rat}
    (h : Prepared S0 rho p) : 0 ≤ rho := h.1

theorem prepared_p_nonneg {S0 rho p : Rat}
    (h : Prepared S0 rho p) : 0 ≤ p := h.2.1

theorem prepared_sum {S0 rho p : Rat}
    (h : Prepared S0 rho p) : rho + p = S0 := h.2.2

theorem prepared_S0_nonneg {S0 rho p : Rat}
    (h : Prepared S0 rho p) : 0 ≤ S0 := by
  have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2; grind

theorem prepared_rho_le {S0 rho p : Rat}
    (h : Prepared S0 rho p) : rho ≤ S0 := by
  have := h.2.2; have := h.2.1; grind

theorem prepared_p_le {S0 rho p : Rat}
    (h : Prepared S0 rho p) : p ≤ S0 := by
  have := h.2.2; have := h.1; grind

theorem headroom_eq_p {S0 rho p : Rat}
    (h : Prepared S0 rho p) : headroom S0 rho = p := by
  unfold headroom; have := h.2.2; grind

theorem headroom_nonneg_iff {S0 rho : Rat} :
    0 ≤ headroom S0 rho ↔ rho ≤ S0 := by
  unfold headroom; constructor <;> intro h <;> grind

theorem headroom_pos_iff {S0 rho : Rat} :
    0 < headroom S0 rho ↔ rho < S0 := by
  unfold headroom; constructor <;> intro h <;> grind

theorem headroom_zero_iff {S0 rho : Rat} :
    headroom S0 rho = 0 ↔ rho = S0 := by
  unfold headroom; constructor <;> intro h <;> grind

theorem headroom_neg_iff {S0 rho : Rat} :
    headroom S0 rho < 0 ↔ S0 < rho := by
  unfold headroom; constructor <;> intro h <;> grind

/-- Empty sector: no density, all compensation. -/
theorem prepared_empty {S0 : Rat} (hS : 0 ≤ S0) :
    Prepared S0 0 S0 := ⟨by grind, hS, by grind⟩

/-- Saturated sector: density at the boundary, compensation
exhausted. -/
theorem prepared_saturated {S0 : Rat} (hS : 0 ≤ S0) :
    Prepared S0 S0 0 := ⟨hS, by grind, by grind⟩

/-- The degenerate total `S0 = 0` admits only the empty pair. -/
theorem prepared_zero_total {rho p : Rat}
    (h : Prepared 0 rho p) : rho = 0 ∧ p = 0 := by
  have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
  constructor <;> grind

/-- A negative declared total admits no prepared pair. -/
theorem no_prepared_of_neg_total {S0 rho p : Rat}
    (hS : S0 < 0) : ¬ Prepared S0 rho p := by
  intro h
  have := prepared_S0_nonneg h
  grind

/-- Symmetry: density and compensation swap roles. The
boundary `rho = S0` is the swap of the empty point. -/
theorem prepared_swap {S0 rho p : Rat}
    (h : Prepared S0 rho p) : Prepared S0 p rho :=
  ⟨h.2.1, h.1, by have := h.2.2; grind⟩

theorem prepared_swap_swap {S0 rho p : Rat}
    (h : Prepared S0 rho p) : Prepared S0 rho p :=
  prepared_swap (prepared_swap h)

/-- Scaling the declared total scales the whole sector. -/
theorem prepared_smul {c S0 rho p : Rat} (hc : 0 ≤ c)
    (h : Prepared S0 rho p) :
    Prepared (c * S0) (c * rho) (c * p) := by
  refine ⟨Rat.mul_nonneg hc h.1, Rat.mul_nonneg hc h.2.1, ?_⟩
  have := h.2.2; grind

/-- Adding prepared sectors adds their totals. -/
theorem prepared_add {S0 T rho p sigma q : Rat}
    (h : Prepared S0 rho p) (h' : Prepared T sigma q) :
    Prepared (S0 + T) (rho + sigma) (p + q) := by
  have h1 := h.1; have h2 := h'.1
  have h3 := h.2.1; have h4 := h'.2.1
  have h5 := h.2.2; have h6 := h'.2.2
  refine ⟨by grind, by grind, by grind⟩

end

end LeanPool.CriticalDensity
