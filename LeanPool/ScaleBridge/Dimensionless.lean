/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-!
# Scale bridge — dimensionless ratios and scale invariance

Candidate only. Claims only what is proved below.
Lean core only (`Rat`), no Mathlib.

This module is the dimensional-analysis layer of the scale
bridge. It proves the exact sense in which a ratio carries no
absolute scale: a degree-zero homogeneous observable of two
quantities is determined by their ratio alone, two pairs with
the same ratio differ only by a common scale factor, and no
decoder can recover a nonzero absolute length from a
scale-invariant observable. It also proves how monomials and
quotients such as density rescale, and exactly when a quotient
is invariant.

Fence: nothing here derives a physical scale. The point is the
opposite. Dimensionless data — ratios, impedance contrasts,
`k*w` with `w` and the carrier wavelength scaled together —
cannot by themselves fix the missing scale. A bridge must
supply one dimensionful input that is not chosen from the
answer it is meant to predict. Later modules apply this to
replication, impedance, boundary width, and the carbon anchor.
-/

namespace LeanPool.ScaleBridge

public section

/-! ## Rational helpers -/

/-- Square of a rational is nonnegative. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

/-- Square of a nonzero rational is positive. -/
theorem sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have h := sq_nonneg x
  by_cases h0 : x * x = 0
  · exfalso
    apply hx
    grind
  · grind

/-- Powers of a product split. -/
theorem mul_pow_rat (s x : Rat) (n : Nat) : (s * x) ^ n = s ^ n * x ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e1 : (s * x) ^ (k + 1) = (s * x) ^ k * (s * x) := by grind
    have e2 : s ^ (k + 1) = s ^ k * s := by grind
    have e3 : x ^ (k + 1) = x ^ k * x := by grind
    rw [e1, e2, e3, ih]
    grind

/-- Powers add over multiplication of the same base. -/
theorem pow_add_rat (s : Rat) (m n : Nat) : s ^ (m + n) = s ^ m * s ^ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e1 : s ^ (m + (k + 1)) = s ^ (m + k) * s := by
      have h : m + (k + 1) = (m + k) + 1 := by omega
      rw [h]
      grind
    have e2 : s ^ (k + 1) = s ^ k * s := by grind
    rw [e1, e2, ih]
    grind

/-- A power of a nonzero rational is nonzero. -/
theorem pow_ne_zero {s : Rat} (hs : s ≠ 0) (n : Nat) : s ^ n ≠ 0 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : s ^ (k + 1) = s ^ k * s := by grind
    rw [e]
    grind

/-- One to any power is one. -/
theorem one_pow_rat (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => grind
  | succ k ih =>
    have e : (1 : Rat) ^ (k + 1) = (1 : Rat) ^ k * 1 := by grind
    rw [e, ih]
    grind

/-- Cubing is injective on the rationals. This is what lets a
mass, at declared density, determine a radius uniquely in the
replication module: equal cubes force equal radii. -/
theorem cube_injective {a b : Rat} (h : a ^ 3 = b ^ 3) : a = b := by
  have hfact :
      (a - b) * ((a + b / 2) * (a + b / 2) + 3 * (b / 2) * (b / 2)) = 0 := by
    grind
  by_cases hab : a - b = 0
  · grind
  · exfalso
    have hsum :
        (a + b / 2) * (a + b / 2) + 3 * (b / 2) * (b / 2) = 0 := by
      grind
    have h1 := sq_nonneg (a + b / 2)
    have h2 := sq_nonneg (b / 2)
    have hterm : (b / 2) * (b / 2) = 0 := by grind
    have hb : b = 0 := by grind
    have ha : a = 0 := by grind
    grind

/-! ## Ratios are exactly the scale-invariant content of a pair -/

/-- A common scale factor cancels in a ratio. -/
theorem ratio_scale_invariant {s x y : Rat} (hs : s ≠ 0) (hy : y ≠ 0) :
    (s * x) / (s * y) = x / y := by
  grind

/-- Two pairs have the same ratio exactly when one is a common
rescaling of the other. So the ratio is the complete
scale-invariant information in the pair: everything else is
the choice of scale. -/
theorem same_ratio_iff_scale_equiv {x y x' y' : Rat}
    (hy : y ≠ 0) (hy' : y' ≠ 0) :
    x / y = x' / y' ↔ ∃ s : Rat, s ≠ 0 ∧ x' = s * x ∧ y' = s * y := by
  constructor
  · intro h
    refine ⟨y' / y, by grind, ?_, by grind⟩
    grind
  · rintro ⟨s, hs, rfl, rfl⟩
    rw [ratio_scale_invariant hs hy]

/-- Every pair with nonzero second entry has a normalized
representative with second entry `1`, namely its ratio. -/
theorem normalized_representative {x y : Rat} (hy : y ≠ 0) :
    ∃ s : Rat, s ≠ 0 ∧ s * x = x / y ∧ s * y = 1 :=
  ⟨1 / y, by grind, by grind, by grind⟩

/-- The normalized representative is unique: two pairs with
second entry `1` on the same scale orbit are equal. Gauge
fixing the scale leaves exactly the ratio. -/
theorem normalized_representative_unique {x x' s : Rat}
    (_hs : s ≠ 0) (hx : x' = s * x) (hy : (1 : Rat) = s * 1) :
    x' = x := by
  grind

/-! ## Homogeneous observables -/

/-- `f` is homogeneous of degree `d` when rescaling both
inputs by `s` rescales the output by `s ^ d`. Degree zero is
dimensionless: the output does not see the scale at all. -/
@[expose] def Homogeneous (d : Nat) (f : Rat → Rat → Rat) : Prop :=
  ∀ s x y : Rat, s ≠ 0 → f (s * x) (s * y) = s ^ d * f x y

/-- A dimensionless (degree-zero) observable is determined by
the ratio of its inputs alone. This is the two-variable
Buckingham Pi statement, exact over `Rat`. -/
theorem homogeneous_zero_determined_by_ratio {f : Rat → Rat → Rat}
    (hf : Homogeneous 0 f) {x y : Rat} (hy : y ≠ 0) :
    f x y = f (x / y) 1 := by
  have h1 := hf (1 / y) x y (by grind)
  have e1 : (1 / y) * x = x / y := by grind
  have e2 : (1 / y) * y = 1 := by grind
  rw [e1, e2] at h1
  grind

/-- A degree-`d` observable is a power of the second input
times a function of the ratio: one dimensionful factor carries
the whole scale dependence. -/
theorem homogeneous_determined_by_ratio {d : Nat} {f : Rat → Rat → Rat}
    (hf : Homogeneous d f) {x y : Rat} (hy : y ≠ 0) :
    f x y = y ^ d * f (x / y) 1 := by
  have h1 := hf (1 / y) x y (by grind)
  have e1 : (1 / y) * x = x / y := by grind
  have e2 : (1 / y) * y = 1 := by grind
  rw [e1, e2] at h1
  have hpow : (1 / y) ^ d * y ^ d = 1 := by
    have h := mul_pow_rat (1 / y) y d
    have e3 : (1 / y) * y = 1 := by grind
    rw [e3, one_pow_rat] at h
    exact h.symm
  have hne : y ^ d ≠ 0 := pow_ne_zero hy d
  grind

/-- The ratio itself is the basic degree-zero observable. -/
theorem ratio_homogeneous_zero :
    Homogeneous 0 (fun x y : Rat => x / y) := by
  intro s x y hs
  show (s * x) / (s * y) = s ^ 0 * (x / y)
  by_cases hy : y = 0
  · rw [hy]
    grind
  · rw [ratio_scale_invariant hs hy]
    grind

/-- A sum of like-dimensioned quantities is degree one. -/
theorem add_homogeneous_one :
    Homogeneous 1 (fun x y : Rat => x + y) := by
  intro s x y _
  grind

/-- A product of two quantities is degree two. -/
theorem mul_homogeneous_two :
    Homogeneous 2 (fun x y : Rat => x * y) := by
  intro s x y _
  grind

/-- Three-variable form: a dimensionless observable of three
quantities is determined by the two ratios against the third.
Two ratios survive; the overall scale does not. -/
theorem homogeneous_zero_three_ratios {f : Rat → Rat → Rat → Rat}
    (hf : ∀ s x y z : Rat, s ≠ 0 → f (s * x) (s * y) (s * z) = f x y z)
    {x y z : Rat} (hz : z ≠ 0) :
    f x y z = f (x / z) (y / z) 1 := by
  have h1 := hf (1 / z) x y z (by grind)
  have e1 : (1 / z) * x = x / z := by grind
  have e2 : (1 / z) * y = y / z := by grind
  have e3 : (1 / z) * z = 1 := by grind
  rw [e1, e2, e3] at h1
  exact h1.symm

/-! ## The obstruction: dimensionless data cannot return a scale -/

/-- No decoder recovers a nonzero absolute quantity from a
scale-invariant observable of it. If `F` does not change when
its input is rescaled, then `F x = F (2 * x)`, so any decoder
returning the input from `F` would have to return both `x`
and `2 * x`. This is the formal reason a scale bridge needs
a dimensionful input that is not itself a ratio. -/
theorem dimensionless_cannot_recover_scale {F D : Rat → Rat}
    (hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x)
    (hD : ∀ x : Rat, D (F x) = x) {x : Rat} :
    x = 0 := by
  have h1 := hD x
  have h2 := hD (2 * x)
  have h3 : F (2 * x) = F x := hF 2 x (by grind)
  rw [h3] at h2
  grind

/-- Two-world form: a scale-invariant observable takes the
same value on a quantity and on any rescaling of it, while
the quantities themselves differ. Dimensionless agreement
between two worlds never implies they share a scale. -/
theorem scale_invariant_indistinguishable {F : Rat → Rat}
    (hF : ∀ s x : Rat, s ≠ 0 → F (s * x) = F x)
    {s x : Rat} (hs : s ≠ 0) (hs1 : s ≠ 1) (hx : x ≠ 0) :
    F (s * x) = F x ∧ s * x ≠ x :=
  ⟨hF s x hs, by grind⟩

/-! ## Monomials and dimensional quotients -/

/-- A monomial in three quantities with natural exponents:
the shape of every dimensional combination built from
products and powers, such as `density * length ^ 3`. -/
@[expose] def monomial (a b c : Rat) (p q r : Nat) : Rat :=
  a ^ p * b ^ q * c ^ r

/-- Independent rescalings of the three quantities rescale
the monomial by the corresponding powers of the factors. -/
theorem monomial_scaling (α β γ a b c : Rat) (p q r : Nat) :
    monomial (α * a) (β * b) (γ * c) p q r
      = (α ^ p * β ^ q * γ ^ r) * monomial a b c p q r := by
  unfold monomial
  rw [mul_pow_rat, mul_pow_rat, mul_pow_rat]
  grind

/-- A common rescaling of all three quantities rescales the
monomial by the total degree. Total degree zero — only
possible here with all exponents zero — is the monomial case
of dimensionless; genuine dimensionless combinations need
quotients, handled next. -/
theorem monomial_common_scaling (s a b c : Rat) (p q r : Nat) :
    monomial (s * a) (s * b) (s * c) p q r
      = s ^ (p + q + r) * monomial a b c p q r := by
  rw [monomial_scaling, pow_add_rat, pow_add_rat]

/-- Quotient scaling: if a numerator rescales by `μ` and a
denominator by `ν`, the quotient rescales by `μ / ν`. Every
density-like quantity below is this statement with a named
denominator degree. -/
theorem quotient_scaling {μ ν m v : Rat} (hν : ν ≠ 0) (hv : v ≠ 0) :
    (μ * m) / (ν * v) = (μ / ν) * (m / v) := by
  grind

/-- A quotient is invariant under rescaling exactly when the
numerator and denominator factors agree. This is the precise
condition a replication must meet to keep a density fixed:
mass factor must equal volume factor. -/
theorem quotient_invariant_iff {μ ν m v : Rat}
    (hν : ν ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    (μ * m) / (ν * v) = m / v ↔ μ = ν := by
  constructor
  · intro h
    grind
  · intro h
    rw [h, ratio_scale_invariant hν hv]

/-- Density under replication: mass factor `μ`, length factor
`λ`, so volume factor `λ ^ 3`. Density rescales by `μ / λ^3`
and is invariant exactly when `μ = λ ^ 3` — the cube law
that the replication module builds on. -/
theorem density_scaling {μ lam m v : Rat} (hlam : lam ≠ 0) (hv : v ≠ 0) :
    (μ * m) / (lam ^ 3 * v) = (μ / lam ^ 3) * (m / v) :=
  quotient_scaling (pow_ne_zero hlam 3) hv

theorem density_invariant_iff {μ lam m v : Rat}
    (hlam : lam ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    (μ * m) / (lam ^ 3 * v) = m / v ↔ μ = lam ^ 3 :=
  quotient_invariant_iff (pow_ne_zero hlam 3) hv hm

/-- Surface density (mass per area) is invariant exactly when
the mass factor is the square of the length factor. -/
theorem surface_density_invariant_iff {μ lam m a : Rat}
    (hlam : lam ≠ 0) (ha : a ≠ 0) (hm : m ≠ 0) :
    (μ * m) / (lam ^ 2 * a) = m / a ↔ μ = lam ^ 2 :=
  quotient_invariant_iff (pow_ne_zero hlam 2) ha hm

/-- The dimensionless group `mass / (density * length ^ 3)`
is invariant when mass, density, and length rescale
consistently: mass by `μ`, length by `λ`, density by
`μ / λ ^ 3`. Consistency is the whole content; the group
itself supplies no scale. -/
theorem pi_group_invariant {μ lam m rho len : Rat}
    (hμ : μ ≠ 0) (hlam : lam ≠ 0) (hrho : rho ≠ 0) (hlen : len ≠ 0) :
    (μ * m) / ((μ / lam ^ 3 * rho) * (lam * len) ^ 3)
      = m / (rho * len ^ 3) := by
  rw [mul_pow_rat]
  grind

/-- Relative error is dimensionless and transfers exactly:
rescaling a quantity by `1 + e` rescales any ratio against a
fixed reference by the same factor, whatever the scale. -/
theorem relative_error_transfers {s m e : Rat} (hs : s ≠ 0) (hm : m ≠ 0) :
    (s * ((1 + e) * m)) / (s * m) = 1 + e := by
  grind

/-- Positive rescaling preserves order; the sign of the
scale factor is the only thing order can see. -/
theorem scale_order_preserved {s x y : Rat} (hs : 0 < s) :
    s * x ≤ s * y ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · exfalso
      have hlt : y < x := by grind
      have := Rat.mul_lt_mul_of_pos_left hlt hs
      grind
  · intro h
    exact Rat.mul_le_mul_of_nonneg_left h (by grind)

/-- Composition of rescalings multiplies the factors, and
the inverse rescaling undoes a rescaling. Scale changes form
a group; no element of it is privileged by ratio data. -/
theorem scale_compose (s t x : Rat) : s * (t * x) = (s * t) * x := by
  grind

theorem scale_inverse {s x : Rat} (hs : s ≠ 0) :
    (1 / s) * (s * x) = x := by
  grind

end

end LeanPool.ScaleBridge
