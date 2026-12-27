/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Bounds

/-!
# C19 stiffness derivation for the bounce coefficient

Paper gate first (see bounce-c19-derivation/README.md), then Lean.
Claims only what is proved here, in exact rational algebra.

C19 input used (Greg Partin's action, as published): fields
`Psi, chi` are complex 3-vectors, `W = chi × Psi`,
`Uarea = sum w |W_i - W_j|^2 / (2 * 361)`, face weight 2,
edge weight 1, local term `S = |Psi|^2 + |chi|^2` multiplying
`Psi` in its equation, area force coefficient `2 / 361`.

What this file proves:
1. Lagrange identity for the wedge, hence in the polarized sector
   (perturbation perpendicular to background `chi`) the wedge bond
   energy is exactly `rho = |chi|^2` times the squared perturbation
   difference: stiffness `K` is proportional to `rho`, with the
   explicit 1D normal-mode coefficient `K = 12 * rho / 361`
   (face bonds contribute weight 4, edge bonds with a normal
   component contribute weight 8, in the eigenvalue
   `sum w (u_i - u_{i+n}) = 12 (1 - cos k) u` for an x-mode;
   that eigenvalue count is stated as arithmetic, the trig is not
   formalized in Lean core).
2. The local `S` term does NOT cancel in the `Psi = 0` sector:
   its linearization is exactly `rho`, and `S / K = 361 / 12`.
   The naive massless sector is therefore obstructed, not assumed.
3. Prepared background: if a compensating `Psi` population makes
   `S = rho + p` the same on both sides, then `K` still steps by
   the density ratio while `S` does not step. Existence and
   stability of that preparation in full C19 are NOT proved here;
   they are the named open obligation for Greg's loop.
4. Finite-lattice correction: with correction factors
   `a^2 = 1 - t1^2`, `b^2 = 1 - t2^2` (these are `cos(k/2)` on the
   two sides, carried as hypotheses since Lean core has no trig),
   `t_i^2 <= k^2 / 4`, the impedance-ratio correction is
   `O(k^2)` with explicit constant, and the bounce differs from
   the board value by at most `k^2 / 2` under stated bounds.
   Numerical comparison, not used in any proof here: the gate
   in bounce-c19-derivation (gate.py, results.json; exact
   harmonic scattering, interface bond arithmetic mean
   declared, S = 361, K1 = 12, density ratios 1.9 to 12.5,
   k1 from 0.065 to 0.183) reports max ||R| - board| / k1^2
   = 0.0234 over that grid. That grid maximum is the only
   empirical constant cited; figures from other comparisons
   in the cited record are different quantities. The proved
   constant 1/2 is deliberately larger and honest.

Not proved: full C19 stationarity or stability of the prepared
step, interface-bond choice from C19 dynamics, measured bounce,
or that nature is C19. Candidate only.
-/

namespace LeanPool.BounceInterface

public section


/-! ## Rational helpers for this file -/

theorem sq_nonneg_c19 (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

theorem div_le_div_cross_c19 (x y a b : Rat)
    (ha : 0 < a) (hb : 0 < b) (h : x * b ≤ y * a) :
    x / a ≤ y / b := by
  by_cases hgoal : x / a ≤ y / b
  · exact hgoal
  · exfalso
    have hlt : y / b < x / a := by grind
    rw [Rat.div_lt_iff hb] at hlt
    have he : x / a * b = x * b / a := by grind
    rw [he, Rat.lt_div_iff ha] at hlt
    grind

theorem div_le_of_le_mul (a b c : Rat) (hb : 0 < b)
    (h : a ≤ c * b) : a / b ≤ c := by
  have e : c = c / 1 := by grind
  rw [e]
  apply div_le_div_cross_c19 a c b 1 hb (by grind)
  grind

theorem div_le_div_of_nonneg_right (x y a : Rat)
    (h : x ≤ y) (ha : 0 < a) : x / a ≤ y / a :=
  div_le_div_cross_c19 x y a a ha ha (by
    have := Rat.mul_le_mul_of_nonneg_right h (by grind : (0:Rat) ≤ a)
    grind)

theorem div_le_div_of_nonpos_num (n m a b : Rat)
    (hn : 0 ≤ n) (h : -n ≤ m) (ha : 0 < a) (hab : a ≤ b) :
    (-n) / a ≤ m / b := by
  apply div_le_div_cross_c19 (-n) m a b ha (by grind)
  have h1 : n * a ≤ n * b := Rat.mul_le_mul_of_nonneg_left hab hn
  have h2 : (-n) * a ≤ m * a :=
    Rat.mul_le_mul_of_nonneg_right h (by grind)
  grind

theorem div_le_div_of_nonneg_num (m n a b : Rat)
    (hn : 0 ≤ n) (h : m ≤ n) (ha : 0 < a) (hab : a ≤ b) :
    m / b ≤ n / a := by
  apply div_le_div_cross_c19 m n b a (by grind) ha
  have h1 : m * a ≤ n * a :=
    Rat.mul_le_mul_of_nonneg_right h (by grind)
  have h2 : n * a ≤ n * b := Rat.mul_le_mul_of_nonneg_left hab hn
  grind

/-! ## Wedge algebra on rational 3-vectors -/

/-- Rational 3-vector, the real slice of a C19 field component. -/
@[expose] def Vec3 := Rat × Rat × Rat

/-- Dot product of rational three-vectors. -/
@[expose] def dot3 (a u : Vec3) : Rat :=
  a.1 * u.1 + a.2.1 * u.2.1 + a.2.2 * u.2.2

/-- Squared norm of a rational three-vector. -/
@[expose] def normSq3 (a : Vec3) : Rat := dot3 a a

/-- Cross product of rational three-vectors. -/
@[expose] def cross3 (a u : Vec3) : Vec3 :=
  (a.2.1 * u.2.2 - a.2.2 * u.2.1,
   a.2.2 * u.1 - a.1 * u.2.2,
   a.1 * u.2.1 - a.2.1 * u.1)

/-- Lagrange identity: `|a × u|^2 = |a|^2 |u|^2 - (a · u)^2`.
    This is the whole stiffness derivation in one identity. -/
theorem lagrange_identity (a u : Vec3) :
    normSq3 (cross3 a u)
      = normSq3 a * normSq3 u - (dot3 a u) ^ 2 := by
  unfold normSq3 dot3 cross3
  grind

/-- Polarized sector: perturbation perpendicular to background
    `chi` gives wedge energy exactly `rho * |u|^2`. -/
theorem polarized_wedge (a u : Vec3) (h : dot3 a u = 0) :
    normSq3 (cross3 a u) = normSq3 a * normSq3 u := by
  rw [lagrange_identity, h]; grind

/-- Parallel sector obstruction: perturbation parallel to `chi`
    (here `u = a`) gives zero wedge stiffness. Polarization is
    load-bearing, not decoration. -/
theorem parallel_wedge_zero (a : Vec3) :
    normSq3 (cross3 a a) = 0 := by
  rw [lagrange_identity]
  unfold normSq3 dot3; grind

/-- Wedge bond energy in the polarized sector, C19 coefficient
    `1 / (2 * 361)` per unit bond weight: exactly proportional
    to `rho = |chi|^2`. -/
theorem wedge_bond_energy_polarized (a du : Vec3) (w : Rat)
    (h : dot3 a du = 0) :
    w * normSq3 (cross3 a du) / (2 * 361)
      = (w * normSq3 a / 722) * normSq3 du := by
  rw [polarized_wedge a du h]; grind

/-! ## Stiffness coefficient and its ratio -/

/-- Effective 1D stiffness for a normal mode in the polarized
    sector: `K = 12 * rho / 361`. The 12 is the C19 bond-weight
    eigenvalue count (face 4 + edge-with-normal-component 8);
    the `2 / 361` is the C19 area-force coefficient, halved by
    the `2 (1 - cos k)` dispersion convention. -/
@[expose] def c19K (rho : Rat) : Rat := 12 * rho / 361

theorem c19K_pos (rho : Rat) (h : 0 < rho) : 0 < c19K rho := by
  unfold c19K; grind

/-- Stiffness ratio equals density ratio exactly. Alpha 0.5 in
    the board is this proportionality plus impedance `~ sqrt K`
    at fixed common `S`; it is derived here, not assumed. -/
theorem c19K_ratio (rho1 rho2 : Rat) (h : rho1 ≠ 0) :
    c19K rho2 / c19K rho1 = rho2 / rho1 := by
  unfold c19K; grind

theorem c19K_scaling (c rho : Rat) :
    c19K (c * rho) = c * c19K rho := by
  unfold c19K; grind

/-- The stiffness agrees across the interface exactly when the densities agree. -/
theorem c19K_null (rho1 rho2 : Rat) : c19K rho1 = c19K rho2 ↔ rho1 = rho2 := by
  unfold c19K
  grind

/-! ## The S term: exact linearization and obstruction -/

/-- Scalar local force `-S * psi` with `S = rho + psi^2` on the
    `Psi = 0` background, finite-difference form: the linearized
    coefficient is exactly `rho`, remainder `eps^2 * u^3`. -/
theorem s_linearization (rho eps u : Rat) (he : eps ≠ 0) :
    ((rho + (eps * u) ^ 2) * (eps * u)) / eps
      = rho * u + eps ^ 2 * u ^ 3 := by
  grind

/-- In the uncompensated sector `S = rho` is 361/12 times the
    stiffness: `S` is not small against `K`, so a massless
    polarized sector cannot be claimed from `Psi = 0`. -/
theorem s_over_k (rho : Rat) (h : rho ≠ 0) :
    rho / c19K rho = 361 / 12 := by
  unfold c19K; grind

theorem k_lt_s (rho : Rat) (h : 0 < rho) : c19K rho < rho := by
  unfold c19K; grind

/-- Uncompensated step: if densities differ and `p = 0` both
    sides, then `S` steps by exactly the density difference.
    This is the mass-step failure mode, named. -/
theorem uncompensated_s_step (rho1 rho2 : Rat) :
    (rho2 + 0) - (rho1 + 0) = rho2 - rho1 := by grind

/-! ## Prepared compensated background -/

/-- Prepared background data: densities and compensating `Psi`
    populations `p = |Psi|^2` on the two sides, with common
    `S0 = rho + p`. Existence and stability in full C19 are
    open obligations, not fields of this structure. -/
structure PreparedStep where
  /-- Density on the incident side. -/
  rho1 : Rat
  /-- Density on the transmitted side. -/
  rho2 : Rat
  /-- Compensating matter population on the incident side. -/
  p1 : Rat
  /-- Compensating matter population on the transmitted side. -/
  p2 : Rat
  /-- Common local coefficient after compensation. -/
  s0 : Rat
  h1 : rho1 + p1 = s0
  h2 : rho2 + p2 = s0
  hp1 : 0 ≤ p1
  hp2 : 0 ≤ p2
  hr1 : 0 < rho1
  hr2 : 0 < rho2

/-- Compensation identity: the `Psi` population must drop by
    exactly the density rise. -/
theorem PreparedStep.compensation (P : PreparedStep) :
    P.p2 - P.p1 = P.rho1 - P.rho2 := by
  have h1 := P.h1; have h2 := P.h2; grind

/-- Densities are bounded by the common `S0`: compensation is
    only possible below the prepared level. -/
theorem PreparedStep.rho_le_s0 (P : PreparedStep) :
    P.rho1 ≤ P.s0 ∧ P.rho2 ≤ P.s0 := by
  have h1 := P.h1; have h2 := P.h2
  have hp1 := P.hp1; have hp2 := P.hp2
  constructor <;> grind

/-- On a prepared step, `S` is common while stiffness steps by
    the density ratio. This pair is the derivation's headline. -/
theorem PreparedStep.common_s_stepped_k (P : PreparedStep) :
    P.rho1 + P.p1 = P.rho2 + P.p2
      ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 := by
  constructor
  · have h1 := P.h1; have h2 := P.h2; grind
  · exact c19K_ratio P.rho1 P.rho2 (by have := P.hr1; grind)

/-- Board bounce on a prepared step: if `s^2` is the density
    ratio, the impedance ratio is `s` in the long-wave limit and
    the bounce is `rFromZRatio s`, with inversion squaring back
    to the density ratio. -/
theorem PreparedStep.board (P : PreparedStep) (s : Rat)
    (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (h : s ^ 2 = P.rho2 / P.rho1) :
    ((1 + rFromZRatio s) / (1 - rFromZRatio s)) ^ 2
      = P.rho2 / P.rho1 := by
  rw [inversion s hs1 hs]; exact h

/-! ## Finite-lattice k^2 correction, explicit constants -/

/-- Correction-factor bound: if `a^2 = 1 - t1^2`,
    `b^2 = 1 - t2^2`, `1/2 <= a`, `1/2 <= b`, `a <= 1`, `b <= 1`,
    and `t1^2, t2^2 <= k^2 / 4`, then the ratio correction
    `b / a - 1` is at most `k^2 / 2` in absolute value, stated
    two-sided. Here `a, b` are `cos(k1/2), cos(k2/2)` carried
    as hypotheses. -/
theorem correction_ratio_bound (a b t1 t2 k : Rat)
    (ha2 : a ^ 2 = 1 - t1 ^ 2) (hb2 : b ^ 2 = 1 - t2 ^ 2)
    (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b)
    (_ha1 : a ≤ 1) (_hb1 : b ≤ 1)
    (ht1 : t1 ^ 2 ≤ k ^ 2 / 4) (ht2 : t2 ^ 2 ≤ k ^ 2 / 4)
    (ht1n : 0 ≤ t1 ^ 2) (ht2n : 0 ≤ t2 ^ 2) :
    - (k ^ 2 / 2) ≤ b / a - 1 ∧ b / a - 1 ≤ k ^ 2 / 2 := by
  have hdiff : (b - a) * (b + a) = t1 ^ 2 - t2 ^ 2 := by
    have e1 : b ^ 2 - a ^ 2 = t1 ^ 2 - t2 ^ 2 := by grind
    grind
  have hsum : 1 ≤ b + a := by grind
  have hba_up : b - a ≤ k ^ 2 / 4 := by
    by_cases hsign : 0 ≤ b - a
    · have hle : (b - a) * 1 ≤ (b - a) * (b + a) :=
        Rat.mul_le_mul_of_nonneg_left hsum hsign
      grind
    · have hk : 0 ≤ k ^ 2 := by
        exact sq_nonneg_c19 k
      grind
  have hba_lo : - (k ^ 2 / 4) ≤ b - a := by
    by_cases hsign : b - a ≤ 0
    · have hle : (a - b) * 1 ≤ (a - b) * (b + a) :=
        Rat.mul_le_mul_of_nonneg_left hsum (by grind)
      grind
    · have hk : 0 ≤ k ^ 2 := by
        exact sq_nonneg_c19 k
      grind
  constructor
  · have h : b / a - 1 = (b - a) / a := by grind
    rw [h]
    have hk : 0 ≤ k ^ 2 := by
      exact sq_nonneg_c19 k
    have hle : (k ^ 2 / 4) / a ≤ k ^ 2 / 2 := by
      apply div_le_of_le_mul _ _ _ (by grind)
      have hmul := Rat.mul_le_mul_of_nonneg_left ha
        (by grind : (0 : Rat) ≤ k ^ 2 / 2)
      grind
    have hge : - (k ^ 2 / 2) ≤ - ((k ^ 2 / 4) / a) := by grind
    have hdiv : - ((k ^ 2 / 4) / a) ≤ (b - a) / a := by
      have e : - ((k ^ 2 / 4) / a) = (- (k ^ 2 / 4)) / a := by grind
      rw [e]
      exact div_le_div_of_nonneg_right _ _ _ hba_lo (by grind)
    grind
  · have h : b / a - 1 = (b - a) / a := by grind
    rw [h]
    have hk : 0 ≤ k ^ 2 := by
      exact sq_nonneg_c19 k
    have hle : (k ^ 2 / 4) / a ≤ k ^ 2 / 2 := by
      apply div_le_of_le_mul _ _ _ (by grind)
      have hmul := Rat.mul_le_mul_of_nonneg_left ha
        (by grind : (0 : Rat) ≤ k ^ 2 / 2)
      grind
    have hdiv : (b - a) / a ≤ (k ^ 2 / 4) / a :=
      div_le_div_of_nonneg_right _ _ _ hba_up (by grind)
    grind

/-- Bounce error bound: if the finite-lattice impedance ratio
    `z` differs from board ratio `s` by at most `s * k^2 / 2`
    (the correction bound above, scaled), with `1 <= s` and
    `1 <= z`, then bounce differs from board by at most
    `k^2 / 2`, two-sided. Explicit constant, no limit taken. -/
theorem bounce_k2_bound (s z k : Rat)
    (hs : 1 ≤ s) (hz : 1 ≤ z)
    (hlo : - (s * k ^ 2 / 2) ≤ z - s)
    (hhi : z - s ≤ s * k ^ 2 / 2) :
    - (k ^ 2 / 2) ≤ rFromZRatio z - rFromZRatio s
      ∧ rFromZRatio z - rFromZRatio s ≤ k ^ 2 / 2 := by
  have hdiff := rFromZRatio_sub s z (by grind) (by grind)
  have hk : 0 ≤ k ^ 2 := by
    exact sq_nonneg_c19 k
  have hden : 2 * (s + 1) ≤ (s + 1) * (z + 1) := by
    have h1 : (s + 1) * 2 ≤ (s + 1) * (z + 1) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    grind
  constructor
  · rw [hdiff]
    have hnum : - (s * k ^ 2) ≤ 2 * (z - s) := by grind
    have hle : (s * k ^ 2) / (2 * (s + 1)) ≤ k ^ 2 / 2 := by
      apply div_le_of_le_mul _ _ _ (by grind)
      have hmul := Rat.mul_le_mul_of_nonneg_left
        (by grind : s ≤ s + 1) hk
      grind
    have hdiv : - ((s * k ^ 2) / (2 * (s + 1)))
        ≤ 2 * (z - s) / ((s + 1) * (z + 1)) := by
      have e1 : - ((s * k ^ 2) / (2 * (s + 1)))
          = (- (s * k ^ 2)) / (2 * (s + 1)) := by grind
      rw [e1]
      apply div_le_div_of_nonpos_num _ _ _ _ (by grind) hnum (by grind) hden
    grind
  · rw [hdiff]
    have hnum : 2 * (z - s) ≤ s * k ^ 2 := by grind
    have hle : (s * k ^ 2) / (2 * (s + 1)) ≤ k ^ 2 / 2 := by
      apply div_le_of_le_mul _ _ _ (by grind)
      have hmul := Rat.mul_le_mul_of_nonneg_left
        (by grind : s ≤ s + 1) hk
      grind
    have hdiv : 2 * (z - s) / ((s + 1) * (z + 1))
        ≤ (s * k ^ 2) / (2 * (s + 1)) := by
      apply div_le_div_of_nonneg_num _ _ _ _ (by grind) hnum (by grind) hden
    grind

/-- S-mismatch budget: if preparation is imperfect and the
    ratio error budget grows by `s * d` (relative `S` mismatch
    `d >= 0`), the bounce error budget is `k^2 / 2 + d`.
    Preparation quality enters linearly, named. -/
theorem bounce_k2_s_bound (s z k d : Rat)
    (hs : 1 ≤ s) (hz : 1 ≤ z) (hd : 0 ≤ d)
    (hlo : - (s * (k ^ 2 / 2 + d)) ≤ z - s)
    (hhi : z - s ≤ s * (k ^ 2 / 2 + d)) :
    - (k ^ 2 / 2 + d) ≤ rFromZRatio z - rFromZRatio s
      ∧ rFromZRatio z - rFromZRatio s ≤ k ^ 2 / 2 + d := by
  have hdiff := rFromZRatio_sub s z (by grind) (by grind)
  have hk : 0 ≤ k ^ 2 := by
    exact sq_nonneg_c19 k
  have hden : 2 * (s + 1) ≤ (s + 1) * (z + 1) := by
    have h1 : (s + 1) * 2 ≤ (s + 1) * (z + 1) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    grind
  have hbudget : (s * (k ^ 2 + 2 * d)) / (2 * (s + 1))
      ≤ k ^ 2 / 2 + d := by
    apply div_le_of_le_mul _ _ _ (by grind)
    grind
  constructor
  · rw [hdiff]
    have hnum : - (s * (k ^ 2 + 2 * d)) ≤ 2 * (z - s) := by grind
    have hdiv : - ((s * (k ^ 2 + 2 * d)) / (2 * (s + 1)))
        ≤ 2 * (z - s) / ((s + 1) * (z + 1)) := by
      have e1 : - ((s * (k ^ 2 + 2 * d)) / (2 * (s + 1)))
          = (- (s * (k ^ 2 + 2 * d))) / (2 * (s + 1)) := by grind
      rw [e1]
      apply div_le_div_of_nonpos_num _ _ _ _ (by grind) hnum (by grind) hden
    grind
  · rw [hdiff]
    have hnum : 2 * (z - s) ≤ s * (k ^ 2 + 2 * d) := by grind
    have hdiv : 2 * (z - s) / ((s + 1) * (z + 1))
        ≤ (s * (k ^ 2 + 2 * d)) / (2 * (s + 1)) := by
      apply div_le_div_of_nonneg_num _ _ _ _ (by grind) hnum (by grind) hden
    grind

end

end LeanPool.BounceInterface
