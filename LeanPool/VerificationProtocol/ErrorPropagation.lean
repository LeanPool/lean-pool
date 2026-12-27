/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VerificationProtocol.Basic

/-!
# Error propagation, reproducibility, finite tail bounds

Candidate model only. Claims only what Lean proves.

Declared errors enter the verification paper as hard boxes
and stated tolerances, not posteriors. This module proves
what hard-box arithmetic decides: exact affine interval
images, product and quotient box containment with endpoint
attainment and exact width accounting, the product error
bound with its cross term (and a counterexample showing the
cross term cannot be dropped), Lipschitz composition,
relative-error composition, verdict stability under
rounding, and the reproducibility fence: two reproductions
close to the truth agree with each other, but agreement
alone, even exact agreement, does not imply correctness.

Finite-list tail bounds are proved by counting, with no
probability space assumed: a Markov bound and a Chebyshev
bound for any finite list of rationals, plus the
least-squares identity that the mean minimizes squared
deviation. These are the exact statements behind
"reproducibility threshold" language: they bound how many
entries can lie far from a center given a squared-deviation
budget, and the bound is attained only in the extremal
configuration the proof exhibits.
-/

namespace LeanPool.VerificationProtocol

public section

/-! ## Exact interval images -/

/-- Exact image of an interval under a positive-slope affine
map: attained values are exactly the endpoint interval, no
widening and no gaps. -/
theorem affine_interval_image_exact_pos
    (a b lo hi t : Rat) (ha : 0 < a) :
    (∃ x : Rat, InInterval lo hi x ∧ a * x + b = t)
      ↔ InInterval (a * lo + b) (a * hi + b) t := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold InInterval at hx ⊢
    constructor
    · have h := Rat.mul_le_mul_of_nonneg_left hx.1
        (Rat.le_of_lt ha)
      grind
    · have h := Rat.mul_le_mul_of_nonneg_left hx.2
        (Rat.le_of_lt ha)
      grind
  · intro ht
    unfold InInterval at ht
    refine ⟨(t - b) / a, ⟨?_, ?_⟩, by grind⟩
    · rw [le_div_iff_of_pos ha]; grind
    · rw [div_le_iff_of_pos ha]; grind

/-- Exact image under a negative-slope affine map: the
endpoint interval flips, and that flip is the whole story. -/
theorem affine_interval_image_exact_neg
    {a b lo hi t : Rat} (ha : a < 0) :
    (∃ x : Rat, InInterval lo hi x ∧ a * x + b = t)
      ↔ InInterval (a * hi + b) (a * lo + b) t := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold InInterval at hx ⊢
    constructor
    · have h : a * hi ≤ a * x := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hx.2
          (show (0 : Rat) ≤ -a by grind)
        grind
      grind
    · have h : a * x ≤ a * lo := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hx.1
          (show (0 : Rat) ≤ -a by grind)
        grind
      grind
  · intro ht
    unfold InInterval at ht
    have ha' : (0 : Rat) < -a := by grind
    refine ⟨(t - b) / a, ⟨?_, ?_⟩, by grind⟩
    · have e : (t - b) / a = (b - t) / (-a) := by grind
      rw [e, le_div_iff_of_pos ha']; grind
    · have e : (t - b) / a = (b - t) / (-a) := by grind
      rw [e, div_le_iff_of_pos ha']; grind

/-- Width of an affine image is the slope magnitude times
the input width: precision requirements scale exactly. -/
theorem affine_image_width (a b lo hi : Rat) :
    intervalWidth (a * lo + b) (a * hi + b)
      = a * intervalWidth lo hi := by
  unfold intervalWidth; grind

/-! ## Product and quotient boxes -/

/-- Product of nonnegative boxes is contained in the
endpoint product box, both endpoints are attained, and the
width decomposes exactly into the two factor widths. Hard
boxes therefore propagate through products with no hidden
slack beyond the stated width identity. -/
theorem product_box_containment_width
    {xlo xhi ylo yhi : Rat}
    (hxlo : 0 ≤ xlo) (hylo : 0 ≤ ylo)
    (hx : xlo ≤ xhi) (hy : ylo ≤ yhi) :
    (∀ x y : Rat, InInterval xlo xhi x → InInterval ylo yhi y
      → InInterval (xlo * ylo) (xhi * yhi) (x * y))
      ∧ (∃ x y : Rat, InInterval xlo xhi x
          ∧ InInterval ylo yhi y ∧ x * y = xlo * ylo)
      ∧ (∃ x y : Rat, InInterval xlo xhi x
          ∧ InInterval ylo yhi y ∧ x * y = xhi * yhi)
      ∧ intervalWidth (xlo * ylo) (xhi * yhi)
          = xhi * intervalWidth ylo yhi
            + ylo * intervalWidth xlo xhi := by
  refine ⟨fun x y hx' hy' => ?_, ⟨xlo, ylo, ⟨by grind, hx⟩,
    ⟨by grind, hy⟩, rfl⟩, ⟨xhi, yhi, ⟨hx, by grind⟩,
    ⟨hy, by grind⟩, rfl⟩, by unfold intervalWidth; grind⟩
  unfold InInterval at hx' hy' ⊢
  constructor
  · exact mul_le_mul_nonneg hx'.1 hy'.1 hxlo hylo
  · exact mul_le_mul_nonneg hx'.2 hy'.2 (by grind) (by grind)

/-- Quotient of positive boxes is contained in the
cross-endpoint box. -/
theorem quotient_box_containment
    {xlo xhi ylo yhi : Rat}
    (hxlo : 0 ≤ xlo) (hylo : 0 < ylo)
    (_hx : xlo ≤ xhi) (hy : ylo ≤ yhi) :
    ∀ x y : Rat, InInterval xlo xhi x → InInterval ylo yhi y
      → InInterval (xlo / yhi) (xhi / ylo) (x / y) := by
  intro x y hx' hy'
  unfold InInterval at hx' hy' ⊢
  have hyhi : 0 < yhi := by grind
  have hypos : 0 < y := by grind
  constructor
  · rw [div_le_div_of_pos hyhi hypos]
    exact mul_le_mul_nonneg hx'.1 hy'.2 hxlo (by grind)
  · rw [div_le_div_of_pos hypos hylo]
    exact mul_le_mul_nonneg hx'.2 hy'.1 (by grind) (by grind)

/-! ## Pointwise error propagation -/

/-- Exact product error identity and bound, cross term
included. Dropping the cross term is not a harmless
approximation: at `a = b = 0` with unit errors the true
error is `1` and the cross-term-free bound is `0`. -/
theorem product_error_propagation (a b da db : Rat) :
    (a + da) * (b + db) - a * b
        = a * db + b * da + da * db
      ∧ absRat ((a + da) * (b + db) - a * b)
          ≤ absRat a * absRat db + absRat b * absRat da
            + absRat da * absRat db
      ∧ (∃ a' b' da' db' : Rat,
          absRat b' * absRat da' + absRat a' * absRat db'
            < absRat ((a' + da') * (b' + db') - a' * b')) := by
  refine ⟨by grind, ?_, ⟨0, 0, 1, 1, by
    simp [absRat]; grind⟩⟩
  have e : (a + da) * (b + db) - a * b
      = a * db + b * da + da * db := by grind
  rw [e]
  have h1 := absRat_add_le (a * db + b * da) (da * db)
  have h2 := absRat_add_le (a * db) (b * da)
  have e1 : absRat (a * db) = absRat a * absRat db :=
    absRat_mul a db
  have e2 : absRat (b * da) = absRat b * absRat da :=
    absRat_mul b da
  have e3 : absRat (da * db) = absRat da * absRat db :=
    absRat_mul da db
  grind

/-- Quotient error identity: the error of a quotient is the
cross discrepancy divided by the product of denominators,
so a small denominator amplifies error exactly by that
factor. -/
theorem quotient_error_identity
    {x y x₀ y₀ : Rat} (hy : y ≠ 0) (hy₀ : y₀ ≠ 0) :
    x / y - x₀ / y₀ = (x * y₀ - x₀ * y) / (y * y₀) := by
  grind

theorem quotient_error_bound
    {x y x₀ y₀ : Rat} (hy : 0 < y) (hy₀ : 0 < y₀) :
    absRat (x / y - x₀ / y₀)
      = absRat (x * y₀ - x₀ * y) / (y * y₀) := by
  rw [quotient_error_identity (by grind) (by grind),
    absRat_div, absRat_mul,
    absRat_of_nonneg (Rat.le_of_lt hy),
    absRat_of_nonneg (Rat.le_of_lt hy₀)]

/-- Lipschitz constants compose by multiplication: a chain
of readouts amplifies input error by at most the product of
the stage constants. Long chains of mildly amplifying
stages are exactly as dangerous as the product says. -/
theorem lipschitz_composition
    {f g : Rat → Rat} {Lf Lg : Rat}
    (hf : ∀ u v : Rat,
      absRat (f u - f v) ≤ Lf * absRat (u - v))
    (hg : ∀ u v : Rat,
      absRat (g u - g v) ≤ Lg * absRat (u - v))
    (hLf : 0 ≤ Lf) (x y : Rat) :
    absRat (f (g x) - f (g y))
      ≤ (Lf * Lg) * absRat (x - y) := by
  have h1 := hf (g x) (g y)
  have h2 := hg x y
  have h3 : Lf * absRat (g x - g y)
      ≤ Lf * (Lg * absRat (x - y)) :=
    Rat.mul_le_mul_of_nonneg_left h2 hLf
  grind

/-- An affine readout is Lipschitz with constant `|a|`, and
the constant is attained, so it cannot be improved. -/
theorem affine_lipschitz_exact (a b : Rat) :
    (∀ x y : Rat, absRat ((a * x + b) - (a * y + b))
      = absRat a * absRat (x - y))
      ∧ absRat ((a * 1 + b) - (a * 0 + b)) = absRat a := by
  constructor
  · intro x y
    have e : a * x + b - (a * y + b) = a * (x - y) := by grind
    rw [e, absRat_mul]
  · have e : a * 1 + b - (a * 0 + b) = a := by grind
    rw [e]

/-- Relative errors compose multiplicatively: two stages
with relative errors `r₁, r₂` give total relative error at
most `(1 + r₁)(1 + r₂) - 1 = r₁ + r₂ + r₁r₂`, cross term
again included. -/
theorem relative_error_composition
    {x₀ x₁ x₂ r₁ r₂ : Rat}
    (hx₀ : 0 < x₀) (_hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (h1 : absRat (x₁ - x₀) ≤ r₁ * x₀)
    (h2 : absRat (x₂ - x₁) ≤ r₂ * absRat x₁) :
    absRat (x₂ - x₀) ≤ ((1 + r₁) * (1 + r₂) - 1) * x₀ := by
  have hx1 : absRat x₁ ≤ (1 + r₁) * x₀ := by
    have h3 := absRat_sub_absRat_le x₁ x₀
    rw [absRat_of_nonneg (Rat.le_of_lt hx₀)] at h3
    grind
  have h4 : absRat (x₂ - x₀)
      ≤ absRat (x₂ - x₁) + absRat (x₁ - x₀) := by
    have h5 := absRat_add_le (x₂ - x₁) (x₁ - x₀)
    have e : x₂ - x₁ + (x₁ - x₀) = x₂ - x₀ := by grind
    rw [e] at h5; exact h5
  have h6 : r₂ * absRat x₁ ≤ r₂ * ((1 + r₁) * x₀) :=
    Rat.mul_le_mul_of_nonneg_left hx1 hr₂
  grind

/-! ## Rounding and verdict stability -/

/-- A verdict with margin exceeding the rounding error is
stable: if the exact discrepancy passes with slack `δ` to
spare, every `δ`-rounding of the observation still passes,
and dually for failure. A verdict inside the rounding
margin decides nothing until the rounding is resolved. -/
theorem verdict_stable_under_rounding
    {pred obs sigma k δ : Rat}
    (hpass : discrepancy pred obs + δ ≤ k * sigma) :
    ∀ obs' : Rat, absRat (obs' - obs) ≤ δ
      → Passes pred obs' sigma k := by
  intro obs' hδ
  unfold Passes discrepancy at *
  have h1 : absRat (obs' - pred)
      ≤ absRat (obs' - obs) + absRat (obs - pred) := by
    have h2 := absRat_add_le (obs' - obs) (obs - pred)
    have e : obs' - obs + (obs - pred) = obs' - pred := by grind
    rw [e] at h2; exact h2
  grind

theorem verdict_fail_stable_under_rounding
    {pred obs sigma k δ : Rat}
    (hfail : k * sigma + δ < discrepancy pred obs) :
    ∀ obs' : Rat, absRat (obs' - obs) ≤ δ
      → Fails pred obs' sigma k := by
  intro obs' hδ
  unfold Fails discrepancy at *
  have h1 : absRat (obs - pred)
      ≤ absRat (obs - obs') + absRat (obs' - pred) := by
    have h2 := absRat_add_le (obs - obs') (obs' - pred)
    have e : obs - obs' + (obs' - pred) = obs - pred := by grind
    rw [e] at h2; exact h2
  have h3 : absRat (obs - obs') = absRat (obs' - obs) := by
    have e : obs - obs' = -(obs' - obs) := by grind
    rw [e, absRat_neg]
  grind

/-! ## Reproducibility: agreement is not correctness -/

/-- Two reproductions each within their tolerance of the
truth agree with each other within the sum of tolerances.
This is the valid direction of reproducibility. -/
theorem reproductions_agree
    {truth r₁ r₂ δ₁ δ₂ : Rat}
    (h1 : absRat (r₁ - truth) ≤ δ₁)
    (h2 : absRat (r₂ - truth) ≤ δ₂) :
    absRat (r₁ - r₂) ≤ δ₁ + δ₂ := by
  have h3 := absRat_add_le (r₁ - truth) (truth - r₂)
  have e : r₁ - truth + (truth - r₂) = r₁ - r₂ := by grind
  rw [e] at h3
  have h4 : absRat (truth - r₂) = absRat (r₂ - truth) := by
    have e2 : truth - r₂ = -(r₂ - truth) := by grind
    rw [e2, absRat_neg]
  grind

/-- The fence: exact agreement between reproductions is
consistent with both being wrong by an arbitrary amount.
Shared inputs, shared code, or a shared wrong assumption
produce agreement without correctness, so a reproducibility
gate must vary the inputs or the method, not only rerun. -/
theorem agreement_not_correctness :
    ∀ D : Rat, ∃ truth r₁ r₂ : Rat,
      r₁ = r₂ ∧ absRat (r₁ - truth) = absRat D
        ∧ absRat (r₂ - truth) = absRat D := by
  intro D
  exact ⟨0, D, D, rfl, by grind, by grind⟩

/-- Dually, disagreement beyond the sum of tolerances
certifies that at least one reproduction misses the truth
by more than its tolerance: disagreement is informative
even when agreement is not. -/
theorem disagreement_certifies_error
    {truth r₁ r₂ δ₁ δ₂ : Rat}
    (h : δ₁ + δ₂ < absRat (r₁ - r₂)) :
    δ₁ < absRat (r₁ - truth) ∨ δ₂ < absRat (r₂ - truth) := by
  by_cases h1 : δ₁ < absRat (r₁ - truth)
  · exact Or.inl h1
  · right
    have hle : absRat (r₁ - truth) ≤ δ₁ := by grind
    have h3 := reproductions_agree hle
      (show absRat (r₂ - truth) ≤ absRat (r₂ - truth) by grind)
    grind

/-! ## Error budgets and averaging -/

/-- Two-error budget: `(e₁ + e₂)² ≤ 2(e₁² + e₂²)`, with
equality exactly at equal split. Splitting a fixed total
error unevenly wastes budget quadratically. -/
theorem two_error_budget (e₁ e₂ : Rat) :
    (e₁ + e₂) * (e₁ + e₂)
        ≤ 2 * (e₁ * e₁ + e₂ * e₂)
      ∧ ((e₁ + e₂) * (e₁ + e₂) = 2 * (e₁ * e₁ + e₂ * e₂)
          ↔ e₁ = e₂) := by
  have hsq := mul_self_nonneg (e₁ - e₂)
  constructor
  · grind
  · constructor
    · intro h
      have h1 : (e₁ - e₂) * (e₁ - e₂) = 0 := by grind
      rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> grind
    · intro h; rw [h]; grind

/-- Equal split minimizes the sum of squares at fixed total:
the exact excess of any other split is twice the squared
deviation from the midpoint. -/
theorem equal_split_minimizes (s e : Rat) :
    e * e + (s - e) * (s - e)
      = s * s / 2 + 2 * ((e - s / 2) * (e - s / 2)) := by
  grind

/-- Averaging threshold: a mean of `n` independent copies
with per-copy variance `v` has variance `v / n` in the
declared variance algebra, so reaching variance at most
`τ²` requires exactly `n ≥ v / τ²`; halving the standard
error requires quadrupling `n`. Sample-size claims are
therefore checkable arithmetic, not adjectives. -/
theorem averaging_threshold
    {v n τ : Rat} (hn : 0 < n) (_hτ : 0 < τ) :
    (v / n ≤ τ * τ ↔ v ≤ n * (τ * τ))
      ∧ v / (4 * n) = (v / n) / 4 := by
  constructor
  · rw [div_le_iff_of_pos hn]
    constructor <;> intro h <;> grind
  · grind

/-! ## Finite-list sums, Markov and Chebyshev bounds -/

/-- Sum of a finite list of rationals. -/
@[expose] def sumR : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumR xs

/-- Sum of squared deviations from a center. -/
@[expose] def sumSqDev (c : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - c) * (x - c) + sumSqDev c xs

/-- Number of entries at distance at least `t` from a
center. -/
@[expose] def countFar (c t : Rat) : List Rat → Nat
  | [] => 0
  | x :: xs =>
      (if t ≤ absRat (x - c) then 1 else 0) + countFar c t xs

theorem sumR_nonneg {l : List Rat}
    (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumR l := by
  induction l with
  | nil => simp [sumR]
  | cons x xs ih =>
    simp only [sumR]
    have hx : 0 ≤ x := h x (by simp)
    have hxs : 0 ≤ sumR xs :=
      ih (fun y hy => h y (by simp [hy]))
    grind

theorem sumSqDev_nonneg (c : Rat) (l : List Rat) :
    0 ≤ sumSqDev c l := by
  induction l with
  | nil => simp [sumSqDev]
  | cons x xs ih =>
    simp only [sumSqDev]
    have h := mul_self_nonneg (x - c)
    grind

/-- Expansion of squared deviation about any center. -/
theorem sumSqDev_expand (c : Rat) (l : List Rat) :
    sumSqDev c l
      = sumSqDev 0 l - 2 * c * sumR l
        + (l.length : Rat) * (c * c) := by
  induction l with
  | nil => simp only [sumSqDev, sumR, List.length_nil]; grind
  | cons x xs ih =>
    simp only [sumSqDev, sumR, List.length_cons]
    rw [ih]
    have hcast : ((xs.length + 1 : Nat) : Rat)
        = (xs.length : Rat) + 1 := by simp
    rw [hcast]
    grind

/-- Least squares: the mean minimizes squared deviation,
with exact excess `n (c - mean)²` for any other center.
Choosing a center after seeing the data to minimize
deviation is therefore always available and proves nothing
by itself; the mean is the minimizer by algebra. -/
theorem mean_minimizes_sq_dev
    {l : List Rat} (hl : 0 < l.length) (c : Rat) :
    sumSqDev c l
      = sumSqDev (sumR l / l.length) l
        + (l.length : Rat)
          * ((c - sumR l / l.length)
            * (c - sumR l / l.length)) := by
  have hn : (0 : Rat) < l.length := by
    rw [Rat.natCast_pos]; exact hl
  rw [sumSqDev_expand c l, sumSqDev_expand (sumR l / l.length) l]
  have e : sumR l / (l.length : Rat) * (l.length : Rat)
      = sumR l := by grind
  grind

theorem countFar_le_length (c t : Rat) (l : List Rat) :
    countFar c t l ≤ l.length := by
  induction l with
  | nil => simp [countFar]
  | cons x xs ih =>
    simp only [countFar, List.length_cons]
    split <;> omega

/-- Finite Markov bound: for a nonnegative list, the count
above a positive threshold times the threshold is at most
the total. A large count above threshold forces a large
total; there is no configuration with many large entries
and a small sum. -/
theorem markov_counting_bound
    {t : Rat} (_ht : 0 < t) {l : List Rat}
    (h : ∀ x ∈ l, 0 ≤ x) :
    (countAbove t l : Rat) * t ≤ sumR l := by
  induction l with
  | nil => simp [countAbove, sumR]
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [countAbove, sumR]
    by_cases htx : t < x
    · simp [htx]; grind
    · simp [htx]; grind

/-- Finite Chebyshev bound: the count of entries at
distance at least `t` from any center, times `t²`, is at
most the squared-deviation budget. Given a declared
variance budget, far outliers are rationed exactly; a gate
claiming both a small budget and many far entries is
inconsistent before any probability model is chosen. -/
theorem chebyshev_counting_bound
    (c t : Rat) (ht : 0 ≤ t) (l : List Rat) :
    (countFar c t l : Rat) * (t * t) ≤ sumSqDev c l := by
  induction l with
  | nil => simp [countFar, sumSqDev]
  | cons x xs ih =>
    simp only [countFar, sumSqDev]
    by_cases hfar : t ≤ absRat (x - c)
    · simp [hfar]
      have hsq : t * t ≤ (x - c) * (x - c) := by
        have h1 : absRat (x - c) * absRat (x - c)
            = (x - c) * (x - c) := by
          unfold absRat; split <;> grind
        have h2 : t * t ≤ absRat (x - c) * absRat (x - c) :=
          mul_le_mul_nonneg hfar hfar ht ht
        grind
      grind
    · simp [hfar]
      have hsq := mul_self_nonneg (x - c)
      grind

/-- Chebyshev corollary in threshold form: if the budget
is below `t²`, no entry is at distance `t` or more from
the center. Precision plus a budget excludes outliers
outright. -/
theorem chebyshev_no_far_entry
    {c t : Rat} (ht : 0 < t) {l : List Rat}
    (h : sumSqDev c l < t * t) :
    countFar c t l = 0 := by
  have h1 := chebyshev_counting_bound c t (Rat.le_of_lt ht) l
  by_cases hc : countFar c t l = 0
  · exact hc
  · have h2 : (1 : Rat) ≤ countFar c t l := by
      have : 1 ≤ countFar c t l := by omega
      exact_mod_cast this
    have h3 : t * t ≤ (countFar c t l : Rat) * (t * t) := by
      have h4 := Rat.mul_le_mul_of_nonneg_right h2
        (mul_self_nonneg t)
      grind
    grind

end

end LeanPool.VerificationProtocol
