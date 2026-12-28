/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# C19 prepared-background stability — finite-chain Hessian form

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib. Builds on `Potential`.

The quadratic form of a finite chain with on-site curvature
`a` and nearest-neighbour coupling `kappa`,

`Q(xs) = a * sum_i x_i^2 + kappa * sum_i (x_{i+1} - x_i)^2`,

over an explicit list of rationals (own recursive sums, no
Mathlib). Here `a` is to be read as `compFpp m` at a prepared
midpoint and `kappa >= 0` as an interface spring constant;
the identification of `a` is made in the corollaries, the
form itself is proved for all rationals `a, kappa`.

Proved: both sums nonnegative; coupling bound
`sum (diff)^2 <= 4 * sum x_i^2` for every finite chain
(each bond `(x - p)^2 <= 2 x^2 + 2 p^2`, telescoped with
the endpoint kept); Gershgorin-style upper bound
`Q <= (a + 4 kappa) * sum x_i^2` for `kappa >= 0` and the
reversed bound for `kappa <= 0`; coercivity
`a * sum x_i^2 <= Q` for `kappa >= 0`, with `Q = 0` forcing
every site zero when `a > 0`; the two-sided sandwich for
`a > 0, kappa >= 0`; homogeneity of degree two and linearity
in `(a, kappa)`; Poincare-type variance bounds for two and
three sites (fluctuation sum against bond sum, constants
`1/2` exact for two sites, `1` for three); and the exact
two-site mode decomposition

`Q2(x, y) = (a/2) (x + y)^2 + ((a + 2 kappa)/2) (x - y)^2`,

so the uniform mode `(s, s)` has eigenvalue `a`, the
antisymmetric mode `(s, -s)` has eigenvalue `a + 2 kappa`,
and `Q2` is nonnegative for all `(x, y)` iff
`a >= 0` and `a + 2 kappa >= 0` — the exact stability
threshold. Corollaries at `a = compFpp m`: low and high
midpoints yield a nonnegative two-site form for every `kappa >= 0`; in
the concave band the uniform mode is negative for every
`kappa` (coupling cannot save it) while the antisymmetric
mode is saved exactly when `kappa >= -compFpp m / 2`, at
`m = 361` exactly when `kappa >= 1/4`.

Not proved: infinite chains, spectral theory beyond the
stated finite bounds, or full C19 dynamical stability.
-/

namespace LeanPool.PreparedStability

public section

/-- Sum of squares over a finite chain. -/
@[expose] def sumSq : List Rat → Rat
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Bond sum with a given previous site:
`(x - p)^2` plus the rest of the chain from `x`. -/
@[expose] def diffSqFrom (p : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - p) * (x - p) + diffSqFrom x xs

/-- Nearest-neighbour coupling sum `sum (x_{i+1} - x_i)^2`. -/
@[expose] def sumDiffSq : List Rat → Rat
  | [] => 0
  | x :: xs => diffSqFrom x xs

/-- Finite-chain quadratic form: on-site curvature `a`,
coupling `kappa`. -/
@[expose] def chainQ (a kappa : Rat) (xs : List Rat) : Rat :=
  a * sumSq xs + kappa * sumDiffSq xs

/-- Two-site form, explicit. -/
@[expose] def twoSiteQ (a kappa x y : Rat) : Rat :=
  a * (x * x + y * y) + kappa * ((y - x) * (y - x))

theorem sumSq_nil : sumSq [] = 0 := rfl

theorem sumSq_cons (x : Rat) (xs : List Rat) :
    sumSq (x :: xs) = x * x + sumSq xs := rfl

theorem sumSq_pair (x y : Rat) :
    sumSq [x, y] = x * x + y * y := by
  show x * x + (y * y + 0) = x * x + y * y; grind

theorem sumSq_triple (x y z : Rat) :
    sumSq [x, y, z] = x * x + y * y + z * z := by
  show x * x + (y * y + (z * z + 0)) = x * x + y * y + z * z
  grind

theorem sumDiffSq_nil : sumDiffSq [] = 0 := rfl

theorem sumDiffSq_single (x : Rat) : sumDiffSq [x] = 0 := rfl

theorem sumDiffSq_pair (x y : Rat) :
    sumDiffSq [x, y] = (y - x) * (y - x) := by
  show (y - x) * (y - x) + 0 = (y - x) * (y - x); grind

theorem sumDiffSq_triple (x y z : Rat) :
    sumDiffSq [x, y, z]
      = (y - x) * (y - x) + (z - y) * (z - y) := by
  show (y - x) * (y - x) + ((z - y) * (z - y) + 0)
      = (y - x) * (y - x) + (z - y) * (z - y)
  grind

theorem chainQ_pair (a kappa x y : Rat) :
    chainQ a kappa [x, y] = twoSiteQ a kappa x y := by
  unfold chainQ twoSiteQ
  rw [sumSq_pair, sumDiffSq_pair]

theorem chainQ_triple (a kappa x y z : Rat) :
    chainQ a kappa [x, y, z]
      = a * (x * x + y * y + z * z)
        + kappa * ((y - x) * (y - x) + (z - y) * (z - y)) := by
  unfold chainQ
  rw [sumSq_triple, sumDiffSq_triple]

theorem chainQ_nil (a kappa : Rat) :
    chainQ a kappa [] = 0 := by
  unfold chainQ sumSq sumDiffSq; grind

theorem chainQ_single (a kappa x : Rat) :
    chainQ a kappa [x] = a * (x * x) := by
  unfold chainQ
  rw [sumDiffSq_single]
  show a * (x * x + 0) + kappa * 0 = a * (x * x); grind

/-! ## Nonnegativity and the coupling bound -/

theorem sumSq_nonneg : ∀ xs : List Rat, 0 ≤ sumSq xs
  | [] => by rw [sumSq_nil]; grind
  | x :: xs => by
      rw [sumSq_cons]
      have h1 := sq_nonneg' x
      have h2 := sumSq_nonneg xs
      grind

theorem diffSqFrom_nonneg (p : Rat) :
    ∀ xs : List Rat, 0 ≤ diffSqFrom p xs
  | [] => by unfold diffSqFrom; grind
  | x :: xs => by
      unfold diffSqFrom
      have h1 := sq_nonneg' (x - p)
      have h2 := diffSqFrom_nonneg x xs
      grind

theorem sumDiffSq_nonneg : ∀ xs : List Rat, 0 ≤ sumDiffSq xs
  | [] => by rw [sumDiffSq_nil]; grind
  | x :: xs => diffSqFrom_nonneg x xs

/-- One bond: `(x - p)^2 <= 2 x^2 + 2 p^2`, since the
difference is `(x + p)^2`. -/
theorem bond_sq_le (x p : Rat) :
    (x - p) * (x - p) ≤ 2 * (x * x) + 2 * (p * p) := by
  have h := sq_nonneg' (x + p)
  grind

/-- Bond sum from a previous site `p`, endpoint kept:
at most `2 p^2 + 4 * sumSq xs`. The `2 p^2` is what the
first bond contributes; interior sites are counted by
two bonds each. -/
theorem diffSqFrom_le (p : Rat) :
    ∀ xs : List Rat,
      diffSqFrom p xs ≤ 2 * (p * p) + 4 * sumSq xs
  | [] => by
      unfold diffSqFrom
      rw [sumSq_nil]
      have h := sq_nonneg' p
      grind
  | x :: xs => by
      unfold diffSqFrom
      rw [sumSq_cons]
      have hb := bond_sq_le x p
      have ih := diffSqFrom_le x xs
      generalize diffSqFrom x xs = D at ih ⊢
      generalize sumSq xs = S at ih ⊢
      generalize (x - p) * (x - p) = B at hb ⊢
      grind

/-- Coupling bound for every finite chain:
`sum (diff)^2 <= 4 * sum x_i^2`. The constant `4` is the
Gershgorin row bound for the path Laplacian. -/
theorem sumDiffSq_le_four_sumSq :
    ∀ xs : List Rat, sumDiffSq xs ≤ 4 * sumSq xs
  | [] => by rw [sumDiffSq_nil, sumSq_nil]; grind
  | x :: xs => by
      have h := diffSqFrom_le x xs
      rw [sumSq_cons]
      show diffSqFrom x xs ≤ 4 * (x * x + sumSq xs)
      have hsq := sq_nonneg' x
      generalize diffSqFrom x xs = D at h ⊢
      generalize sumSq xs = S at h ⊢
      generalize x * x = X at h hsq ⊢
      have h2 : 2 * X + 4 * S ≤ 4 * (X + S) := by grind
      exact Rat.le_trans h h2

theorem sumSq_eq_zero_of_mem {xs : List Rat} {x : Rat}
    (hx : x ∈ xs) (hz : sumSq xs = 0) : x = 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      rw [sumSq_cons] at hz
      by_cases hy : x = y
      · subst hy
        have hnn := sumSq_nonneg ys
        have hsq := sq_nonneg' x
        have h0 : x * x = 0 := by grind
        grind
      · have hm : x ∈ ys := by
          simp at hx
          rcases hx with hx | hx
          · exact absurd hx hy
          · exact hx
        have hnn := sumSq_nonneg ys
        have hsq := sq_nonneg' y
        exact ih hm (by grind)

/-! ## Coercivity and Gershgorin bounds -/

/-- Coercivity: nonnegative coupling only helps,
`a * sumSq <= Q`. -/
theorem chainQ_ge_of_kappa_nonneg {a kappa : Rat}
    (hk : 0 ≤ kappa) (xs : List Rat) :
    a * sumSq xs ≤ chainQ a kappa xs := by
  unfold chainQ
  have h := Rat.mul_nonneg hk (sumDiffSq_nonneg xs)
  grind

/-- Gershgorin-style upper bound for `kappa >= 0`:
`Q <= (a + 4 kappa) * sumSq`. -/
theorem chainQ_le_gershgorin {a kappa : Rat}
    (hk : 0 ≤ kappa) (xs : List Rat) :
    chainQ a kappa xs ≤ (a + 4 * kappa) * sumSq xs := by
  unfold chainQ
  have hb := sumDiffSq_le_four_sumSq xs
  have hmul := Rat.mul_le_mul_of_nonneg_left hb hk
  generalize sumSq xs = S at hmul ⊢
  generalize sumDiffSq xs = D at hb hmul ⊢
  grind

/-- Reversed bound for `kappa <= 0`: negative coupling
is controlled below by the same Gershgorin constant. -/
theorem chainQ_ge_gershgorin_of_kappa_nonpos {a kappa : Rat}
    (hk : kappa ≤ 0) (xs : List Rat) :
    (a + 4 * kappa) * sumSq xs ≤ chainQ a kappa xs := by
  unfold chainQ
  have hb := sumDiffSq_le_four_sumSq xs
  have hmul := Rat.mul_le_mul_of_nonneg_left hb
    (show (0 : Rat) ≤ -kappa by grind)
  generalize sumSq xs = S at hmul ⊢
  generalize sumDiffSq xs = D at hb hmul ⊢
  grind

/-- Two-sided sandwich for `a > 0, kappa >= 0`: `Q` is
comparable to `sumSq` with explicit constants. -/
theorem chainQ_sandwich {a kappa : Rat}
    (_ha : 0 < a) (hk : 0 ≤ kappa) (xs : List Rat) :
    a * sumSq xs ≤ chainQ a kappa xs
      ∧ chainQ a kappa xs ≤ (a + 4 * kappa) * sumSq xs :=
  ⟨chainQ_ge_of_kappa_nonneg hk xs,
    chainQ_le_gershgorin hk xs⟩

theorem chainQ_nonneg_of_nonneg {a kappa : Rat}
    (ha : 0 ≤ a) (hk : 0 ≤ kappa) (xs : List Rat) :
    0 ≤ chainQ a kappa xs := by
  unfold chainQ
  have h1 := Rat.mul_nonneg ha (sumSq_nonneg xs)
  have h2 := Rat.mul_nonneg hk (sumDiffSq_nonneg xs)
  grind

/-- Definiteness: for `a > 0, kappa >= 0`, `Q = 0` forces
every site to zero. -/
theorem chainQ_eq_zero_imp_all_zero {a kappa : Rat}
    (ha : 0 < a) (hk : 0 ≤ kappa) {xs : List Rat} {x : Rat}
    (hx : x ∈ xs) (hz : chainQ a kappa xs = 0) : x = 0 := by
  have hge : a * sumSq xs ≤ chainQ a kappa xs :=
    chainQ_ge_of_kappa_nonneg hk xs
  have hnn := sumSq_nonneg xs
  have hprod : a * sumSq xs ≤ 0 := by grind
  have hsum : sumSq xs = 0 := by
    by_cases hne : sumSq xs = 0
    · exact hne
    · have hpos : 0 < sumSq xs := by grind
      have := Rat.mul_pos ha hpos
      grind
  exact sumSq_eq_zero_of_mem hx hsum

/-- Instability direction, uniform chain: if `a < 0` the
constant two-site chain has strictly negative `Q` at every
nonzero amplitude, whatever the coupling. -/
theorem chainQ_uniform_neg {a kappa s : Rat}
    (ha : a < 0) (hs : s ≠ 0) :
    chainQ a kappa [s, s] < 0 := by
  rw [chainQ_pair]
  have hunif : twoSiteQ a kappa s s = a * (2 * (s * s)) := by
    unfold twoSiteQ; grind
  rw [hunif]
  have hsq : 0 < s * s := by
    by_cases hpos : 0 < s
    · exact Rat.mul_pos hpos hpos
    · have hneg : 0 < -s := by grind
      have h4 := Rat.mul_pos hneg hneg
      have heq : (-s) * (-s) = s * s := by grind
      rw [heq] at h4
      exact h4
  have hmul : 0 < (-a) * (2 * (s * s)) :=
    Rat.mul_pos (by grind) (by grind)
  have he : (-a) * (2 * (s * s)) = -(a * (2 * (s * s))) := by
    grind
  rw [he] at hmul
  generalize a * (2 * (s * s)) = T at hmul ⊢
  grind

/-- Instability direction, antisymmetric chain: if
`a + 2 kappa < 0` the alternating two-site chain has
strictly negative `Q` at every nonzero amplitude. -/
theorem chainQ_antisym_neg {a kappa s : Rat}
    (ha : a + 2 * kappa < 0) (hs : s ≠ 0) :
    chainQ a kappa [s, -s] < 0 := by
  rw [chainQ_pair]
  have hanti : twoSiteQ a kappa s (-s)
      = (a + 2 * kappa) * (2 * (s * s)) := by
    unfold twoSiteQ; grind
  rw [hanti]
  have hsq : 0 < s * s := by
    by_cases hpos : 0 < s
    · exact Rat.mul_pos hpos hpos
    · have hneg : 0 < -s := by grind
      have h4 := Rat.mul_pos hneg hneg
      have heq : (-s) * (-s) = s * s := by grind
      rw [heq] at h4
      exact h4
  have hmul : 0 < (-(a + 2 * kappa)) * (2 * (s * s)) :=
    Rat.mul_pos (by grind) (by grind)
  have he : (-(a + 2 * kappa)) * (2 * (s * s))
      = -((a + 2 * kappa) * (2 * (s * s))) := by grind
  rw [he] at hmul
  generalize (a + 2 * kappa) * (2 * (s * s)) = T at hmul ⊢
  grind

/-! ## Homogeneity and linearity -/

theorem sumSq_map_mul (c : Rat) :
    ∀ xs : List Rat,
      sumSq (xs.map (fun x => c * x)) = (c * c) * sumSq xs
  | [] => by simp [sumSq]
  | x :: xs => by
      simp [sumSq, sumSq_map_mul c xs]
      grind

theorem diffSqFrom_map_mul (c p : Rat) :
    ∀ xs : List Rat,
      diffSqFrom (c * p) (xs.map (fun x => c * x))
        = (c * c) * diffSqFrom p xs
  | [] => by simp [diffSqFrom]
  | x :: xs => by
      simp [diffSqFrom, diffSqFrom_map_mul c x xs]
      grind

theorem sumDiffSq_map_mul (c : Rat) :
    ∀ xs : List Rat,
      sumDiffSq (xs.map (fun x => c * x))
        = (c * c) * sumDiffSq xs
  | [] => by simp [sumDiffSq]
  | x :: xs => diffSqFrom_map_mul c x xs

/-- `Q` is homogeneous of degree two. -/
theorem chainQ_map_mul (a kappa c : Rat) (xs : List Rat) :
    chainQ a kappa (xs.map (fun x => c * x))
      = (c * c) * chainQ a kappa xs := by
  unfold chainQ
  rw [sumSq_map_mul, sumDiffSq_map_mul]
  grind

theorem chainQ_add_params (a1 a2 k1 k2 : Rat)
    (xs : List Rat) :
    chainQ (a1 + a2) (k1 + k2) xs
      = chainQ a1 k1 xs + chainQ a2 k2 xs := by
  unfold chainQ; grind

theorem chainQ_zero_params (xs : List Rat) :
    chainQ 0 0 xs = 0 := by
  unfold chainQ; grind

theorem chainQ_no_coupling (a : Rat) (xs : List Rat) :
    chainQ a 0 xs = a * sumSq xs := by
  unfold chainQ; grind

/-! ## Poincare-type variance bounds, two and three sites -/

/-- Two sites: fluctuation sum about the mean is exactly
half the bond square. -/
theorem variance_pair (x y : Rat) :
    (x - (x + y) / 2) * (x - (x + y) / 2)
        + (y - (x + y) / 2) * (y - (x + y) / 2)
      = ((y - x) * (y - x)) / 2 := by grind

theorem variance_pair_le_bond (x y : Rat) :
    (x - (x + y) / 2) * (x - (x + y) / 2)
        + (y - (x + y) / 2) * (y - (x + y) / 2)
      ≤ sumDiffSq [x, y] := by
  rw [variance_pair, sumDiffSq_pair]
  have h := sq_nonneg' (y - x)
  grind

/-- Three sites: fluctuation sum is one third of the
pairwise-difference sum, exact identity. -/
theorem variance_triple_identity (x y z : Rat) :
    (x - (x + y + z) / 3) * (x - (x + y + z) / 3)
        + (y - (x + y + z) / 3) * (y - (x + y + z) / 3)
        + (z - (x + y + z) / 3) * (z - (x + y + z) / 3)
      = ((x - y) * (x - y) + (y - z) * (y - z)
          + (z - x) * (z - x)) / 3 := by grind

/-- Three-site Poincare bound with constant `1`:
fluctuation sum is at most the bond sum. The end-to-end
difference is controlled by the two bonds,
`(z - x)^2 <= 2 (y - x)^2 + 2 (z - y)^2`. -/
theorem variance_triple_le_bonds (x y z : Rat) :
    (x - (x + y + z) / 3) * (x - (x + y + z) / 3)
        + (y - (x + y + z) / 3) * (y - (x + y + z) / 3)
        + (z - (x + y + z) / 3) * (z - (x + y + z) / 3)
      ≤ sumDiffSq [x, y, z] := by
  rw [variance_triple_identity, sumDiffSq_triple]
  have h1 : (x - y) * (x - y) = (y - x) * (y - x) := by grind
  have h2 : (y - z) * (y - z) = (z - y) * (z - y) := by grind
  have h3 : (z - x) * (z - x)
      ≤ 2 * ((y - x) * (y - x)) + 2 * ((z - y) * (z - y)) := by
    have h := sq_nonneg' ((y - x) - (z - y))
    grind
  rw [h1, h2]
  generalize (y - x) * (y - x) = U at h3 ⊢
  generalize (z - y) * (z - y) = V at h3 ⊢
  generalize (z - x) * (z - x) = W at h3 ⊢
  have hsum : U + V + W ≤ 3 * (U + V) := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hsum
    (show (0 : Rat) ≤ 1 / 3 by grind)
  have e1 : (U + V + W) * (1 / 3) = (U + V + W) / 3 := by grind
  have e2 : (3 * (U + V)) * (1 / 3) = U + V := by grind
  rw [e1, e2] at hmul
  exact hmul

/-- Coercivity on fluctuations, three sites: for
`kappa >= 0` the coupling term alone dominates
`kappa` times the fluctuation sum. -/
theorem coupling_ge_variance_triple {kappa : Rat}
    (hk : 0 ≤ kappa) (x y z : Rat) :
    kappa * ((x - (x + y + z) / 3) * (x - (x + y + z) / 3)
        + (y - (x + y + z) / 3) * (y - (x + y + z) / 3)
        + (z - (x + y + z) / 3) * (z - (x + y + z) / 3))
      ≤ kappa * sumDiffSq [x, y, z] :=
  Rat.mul_le_mul_of_nonneg_left
    (variance_triple_le_bonds x y z) hk

/-! ## Two-site modes and the exact threshold -/

/-- Mode decomposition of the two-site form: uniform part
with coefficient `a / 2`, antisymmetric part with
coefficient `(a + 2 kappa) / 2`. Exact identity. -/
theorem twoSiteQ_mode_decomp (a kappa x y : Rat) :
    twoSiteQ a kappa x y
      = (a / 2) * ((x + y) * (x + y))
        + ((a + 2 * kappa) / 2) * ((x - y) * (x - y)) := by
  unfold twoSiteQ; grind

/-- Uniform mode `(s, s)`: eigenvalue `a`, coupling drops
out. -/
theorem twoSiteQ_uniform (a kappa s : Rat) :
    twoSiteQ a kappa s s = a * (2 * (s * s)) := by
  unfold twoSiteQ; grind

theorem twoSiteQ_uniform_eq (a kappa s : Rat) :
    twoSiteQ a kappa s s = a * sumSq [s, s] := by
  rw [twoSiteQ_uniform, sumSq_pair]; grind

/-- Antisymmetric mode `(s, -s)`: eigenvalue
`a + 2 kappa`. -/
theorem twoSiteQ_antisym (a kappa s : Rat) :
    twoSiteQ a kappa s (-s)
      = (a + 2 * kappa) * (2 * (s * s)) := by
  unfold twoSiteQ; grind

theorem twoSiteQ_antisym_eq (a kappa s : Rat) :
    twoSiteQ a kappa s (-s)
      = (a + 2 * kappa) * sumSq [s, -s] := by
  rw [twoSiteQ_antisym, sumSq_pair]; grind

/-- Uniform mode nonnegative at every amplitude iff
`a >= 0`. -/
theorem uniform_nonneg_iff {a kappa : Rat} :
    (∀ s : Rat, 0 ≤ twoSiteQ a kappa s s) ↔ 0 ≤ a := by
  constructor
  · intro h
    have h1 := h 1
    rw [twoSiteQ_uniform] at h1
    grind
  · intro ha s
    rw [twoSiteQ_uniform]
    have h := Rat.mul_nonneg ha (sq_nonneg' s)
    grind

/-- Antisymmetric mode nonnegative at every amplitude iff
`a + 2 kappa >= 0`: the exact coupling threshold. -/
theorem antisym_nonneg_iff {a kappa : Rat} :
    (∀ s : Rat, 0 ≤ twoSiteQ a kappa s (-s))
      ↔ 0 ≤ a + 2 * kappa := by
  constructor
  · intro h
    have h1 := h 1
    rw [twoSiteQ_antisym] at h1
    grind
  · intro ha s
    rw [twoSiteQ_antisym]
    have h := Rat.mul_nonneg ha (sq_nonneg' s)
    grind

/-- Exact nonnegativity threshold: `Q2` is nonnegative
on all `(x, y)` iff `a >= 0` and
`a + 2 kappa >= 0`. Forward by the two modes, backward
by the mode decomposition. -/
theorem twoSiteQ_psd_iff {a kappa : Rat} :
    (∀ x y : Rat, 0 ≤ twoSiteQ a kappa x y)
      ↔ 0 ≤ a ∧ 0 ≤ a + 2 * kappa := by
  constructor
  · intro h
    exact ⟨uniform_nonneg_iff.mp (fun s => h s s),
      antisym_nonneg_iff.mp (fun s => h s (-s))⟩
  · rintro ⟨ha, hak⟩ x y
    rw [twoSiteQ_mode_decomp]
    have h1 : 0 ≤ (a / 2) * ((x + y) * (x + y)) :=
      Rat.mul_nonneg (by grind) (sq_nonneg' (x + y))
    have h2 : 0 ≤ ((a + 2 * kappa) / 2)
        * ((x - y) * (x - y)) :=
      Rat.mul_nonneg (by grind) (sq_nonneg' (x - y))
    grind

/-- Strict version: for `a > 0` and `a + 2 kappa > 0`,
`Q2 x y = 0` only at `x = y = 0`. -/
theorem twoSiteQ_eq_zero_imp {a kappa x y : Rat}
    (ha : 0 < a) (hak : 0 < a + 2 * kappa)
    (hz : twoSiteQ a kappa x y = 0) : x = 0 ∧ y = 0 := by
  rw [twoSiteQ_mode_decomp] at hz
  have h1 : 0 ≤ (a / 2) * ((x + y) * (x + y)) :=
    Rat.mul_nonneg (by grind) (sq_nonneg' (x + y))
  have h2 : 0 ≤ ((a + 2 * kappa) / 2)
      * ((x - y) * (x - y)) :=
    Rat.mul_nonneg (by grind) (sq_nonneg' (x - y))
  have hz1 : (a / 2) * ((x + y) * (x + y)) = 0 := by grind
  have hz2 : ((a + 2 * kappa) / 2)
      * ((x - y) * (x - y)) = 0 := by grind
  have hsum : x + y = 0 := by
    have hsq : (x + y) * (x + y) = 0 := by grind
    grind
  have hdiff : x - y = 0 := by
    have hsq : (x - y) * (x - y) = 0 := by grind
    grind
  constructor <;> grind

/-! ## Corollaries at `a = compFpp m` -/

/-- Low midpoint: two-site form is positive semidefinite
for every coupling `kappa >= 0`. -/
theorem twoSiteQ_psd_low {m kappa : Rat}
    (hm : m ≤ 177) (hk : 0 ≤ kappa) (x y : Rat) :
    0 ≤ twoSiteQ (compFpp m) kappa x y := by
  have ha := compFpp_pos_low hm
  exact twoSiteQ_psd_iff.mpr ⟨by grind, by grind⟩ x y

/-- High midpoint: same, `m >= 545`. -/
theorem twoSiteQ_psd_high {m kappa : Rat}
    (hm : 545 ≤ m) (hk : 0 ≤ kappa) (x y : Rat) :
    0 ≤ twoSiteQ (compFpp m) kappa x y := by
  have ha := compFpp_pos_high hm
  exact twoSiteQ_psd_iff.mpr ⟨by grind, by grind⟩ x y

/-- Band midpoint: the uniform mode is strictly negative
at every nonzero amplitude, for every coupling. Coupling
cannot save the uniform mode; only the antisymmetric
mode has a coupling threshold. -/
theorem band_uniform_neg {m kappa s : Rat}
    (h1 : 178 ≤ m) (h2 : m ≤ 544) (hs : s ≠ 0) :
    twoSiteQ (compFpp m) kappa s s < 0 := by
  have ha := compFpp_neg_band h1 h2
  rw [twoSiteQ_uniform]
  have hsq : 0 < s * s := by
    by_cases hpos : 0 < s
    · exact Rat.mul_pos hpos hpos
    · have hneg : 0 < -s := by grind
      have h4 := Rat.mul_pos hneg hneg
      have heq : (-s) * (-s) = s * s := by grind
      rw [heq] at h4
      exact h4
  have hmul : 0 < (-compFpp m) * (2 * (s * s)) :=
    Rat.mul_pos (by grind) (by grind)
  have he : (-compFpp m) * (2 * (s * s))
      = -(compFpp m * (2 * (s * s))) := by grind
  rw [he] at hmul
  generalize compFpp m * (2 * (s * s)) = T at hmul ⊢
  grind

/-- Band midpoint: antisymmetric mode nonnegative at
every amplitude iff `kappa >= -compFpp m / 2`, exact. -/
theorem band_antisym_threshold {m kappa : Rat} :
    (∀ s : Rat, 0 ≤ twoSiteQ (compFpp m) kappa s (-s))
      ↔ -compFpp m / 2 ≤ kappa := by
  rw [antisym_nonneg_iff]
  constructor <;> intro h <;> grind

/-- At the reference density `m = 361`, `compFpp = -1/2`,
so the antisymmetric threshold is `kappa >= 1/4` exactly,
while the uniform mode stays negative for all `kappa`. -/
theorem threshold_361 {kappa : Rat} :
    (∀ s : Rat, 0 ≤ twoSiteQ (compFpp 361) kappa s (-s))
      ↔ 1 / 4 ≤ kappa := by
  rw [antisym_nonneg_iff, compFpp_361]
  constructor <;> intro h <;> grind

theorem uniform_neg_361 {kappa s : Rat} (hs : s ≠ 0) :
    twoSiteQ (compFpp 361) kappa s s < 0 :=
  band_uniform_neg (by grind) (by grind) hs

/-- Chain coercivity at a low midpoint: with
`a = compFpp m > 0` and `kappa >= 0`, the finite-chain
form is sandwiched between explicit multiples of
`sumSq`, hence definite on every finite chain. -/
theorem chainQ_sandwich_low {m kappa : Rat}
    (hm : m ≤ 177) (hk : 0 ≤ kappa) (xs : List Rat) :
    compFpp m * sumSq xs ≤ chainQ (compFpp m) kappa xs
      ∧ chainQ (compFpp m) kappa xs
        ≤ (compFpp m + 4 * kappa) * sumSq xs :=
  chainQ_sandwich (compFpp_pos_low hm) hk xs

theorem chainQ_sandwich_high {m kappa : Rat}
    (hm : 545 ≤ m) (hk : 0 ≤ kappa) (xs : List Rat) :
    compFpp m * sumSq xs ≤ chainQ (compFpp m) kappa xs
      ∧ chainQ (compFpp m) kappa xs
        ≤ (compFpp m + 4 * kappa) * sumSq xs :=
  chainQ_sandwich (compFpp_pos_high hm) hk xs

end

end LeanPool.PreparedStability
