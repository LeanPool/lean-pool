/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

/-
Bounce, formalized. Joe Bolle, 2026-12-17.

No fitting. Candidate only, not proof.
Medium density only. Temperature both sides. Double phase always.

WHAT THIS FILE IS
  The algebra of the bounce board, machine-checked in Lean core
  (no Mathlib import, so it compiles with a plain Lean toolchain).
  Numbers are rationals (Rat), exact, no floating point.

  Z = rho * c_s                         impedance, push-back
  R = (Z_dense - Z_light)/(Z_dense + Z_light)   bounce amplitude
  reflected energy   = R^2
  transmitted energy = 1 - R^2
  pressure-balanced: Z ratio = sqrt(C),  C = rho_dense / rho_light
  temperature-corrected: Z ratio = C * sqrt(T_dense / T_light)
  inversion: Z ratio = (1 + R) / (1 - R)

WHAT IT PROVES
  1. Equal impedance means no bounce. R = 0.
  2. Positive impedances give -1 < R < 1.
  3. Reflected + transmitted energy = 1, exactly.
  4. Inversion recovers the Z ratio exactly. No fitting anywhere.
  5. If s^2 = C (s is sqrt(C)), inversion squared gives C back.
  6. R rises with Z ratio (monotone). Doubling contrast does not
     double bounce: the curve bends, proved by the table bounds.
  7. The bracket machine for contrast-table rows and cold-front
     temperature corrections. Named rows live in Predictions,
     stated with rational bracket hypotheses: exact hypotheses
     like s^2 = 39/10 have no rational witness and would be
     vacuous over Rat, so they are not used anywhere.

HONEST LIMITS
  Lean core has no real square root, so sqrt enters as a hypothesis:
  "s > 0 and s^2 = C". Existence of s in the reals is standard
  analysis, not proved here. Alpha 0.5 (the sqrt form) is assumed
  from gas physics, not derived for the medium. Sigma, scale,
  carrier, width, and measured R both phases are still missing.
  Cold-front bounce is predicted, not measured. This file proves
  the algebra, not the physics.
-/

namespace LeanPool.BounceInterface

public section

/-- Impedance: density times sound speed. -/
@[expose] def impedance (rho cs : Rat) : Rat := rho * cs

/-- Bounce amplitude from the two impedances. -/
@[expose] def bounce (zDense zLight : Rat) : Rat :=
  (zDense - zLight) / (zDense + zLight)

/-- Bounce amplitude from the impedance ratio alone. -/
@[expose] def rFromZRatio (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Reflected energy fraction for a reflection amplitude. -/
@[expose] def reflected (r : Rat) : Rat := r * r
/-- Remaining energy fraction for a reflection amplitude. -/
@[expose] def transmitted (r : Rat) : Rat := 1 - r * r

/-- Temperature-corrected Z ratio. q stands for sqrt(T_dense/T_light),
    carried as a hypothesis q^2 = T_dense/T_light where used. -/
@[expose] def zRatioTemp (c q : Rat) : Rat := c * q

/-! ## Core identities -/

theorem bounce_self (z : Rat) : bounce z z = 0 := by
  unfold bounce; grind

theorem bounce_eq_rFromZRatio (zd zl : Rat) (hl : zl ≠ 0) :
    bounce zd zl = rFromZRatio (zd / zl) := by
  unfold bounce rFromZRatio; grind

theorem energy_sum (r : Rat) : reflected r + transmitted r = 1 := by
  unfold reflected transmitted; grind

theorem inversion (z : Rat) (hz : z + 1 ≠ 0) (hz2 : z ≠ 0) :
    (1 + rFromZRatio z) / (1 - rFromZRatio z) = z := by
  unfold rFromZRatio; grind

/-- If s is sqrt(C), then inverting the sqrt-form bounce and squaring
    gives the contrast C back exactly. -/
theorem sqrt_inversion_sq (s c : Rat) (hs : s + 1 ≠ 0) (hs2 : s ≠ 0)
    (h : s ^ 2 = c) :
    ((1 + rFromZRatio s) / (1 - rFromZRatio s)) ^ 2 = c := by
  rw [inversion s hs hs2]; exact h

/-! ## Bounds: -1 < R < 1 for positive impedances -/

theorem rFromZRatio_lt_one (z : Rat) (hz : 0 < z) :
    rFromZRatio z < 1 := by
  unfold rFromZRatio
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
  grind

theorem neg_one_lt_rFromZRatio (z : Rat) (hz : 0 < z) :
    -1 < rFromZRatio z := by
  unfold rFromZRatio
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
  grind

theorem bounce_abs_lt_one (zd zl : Rat) (hd : 0 < zd) (hl : 0 < zl) :
    -1 < bounce zd zl ∧ bounce zd zl < 1 := by
  have hpos : (0 : Rat) < zd / zl := by
    rw [Rat.lt_div_iff hl]; grind
  rw [bounce_eq_rFromZRatio zd zl (by grind)]
  exact ⟨neg_one_lt_rFromZRatio _ hpos, rFromZRatio_lt_one _ hpos⟩

/-- Transmitted energy is positive when |R| < 1. -/
theorem transmitted_pos (r : Rat) (h1 : -1 < r) (h2 : r < 1) :
    0 < transmitted r := by
  have hprod : (0 : Rat) < (1 - r) * (1 + r) :=
    Rat.mul_pos (by grind) (by grind)
  have hexp : (1 - r) * (1 + r) = 1 - r * r := by
    simp only [Rat.sub_eq_add_neg, Rat.mul_add, Rat.add_mul, Rat.neg_mul,
      Rat.mul_one, Rat.one_mul]
    grind
  unfold transmitted
  rw [← hexp]; exact hprod

/-! ## Monotone: R rises with Z ratio -/

theorem rFromZRatio_mono (a b : Rat) (ha : 0 < a) (hab : a < b) :
    rFromZRatio a < rFromZRatio b := by
  have hdiff : rFromZRatio b - rFromZRatio a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
    unfold rFromZRatio; grind
  have hden : (0 : Rat) < (a + 1) * (b + 1) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : (0 : Rat) < rFromZRatio b - rFromZRatio a := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

/-! ## Square-root bounds from rational brackets -/

theorem lt_of_sq_lt (a s : Rat) (ha : 0 ≤ a) (hs : 0 < s)
    (h : a ^ 2 < s ^ 2) : a < s := by
  by_cases hc : a < s
  · exact hc
  · have hle : s ≤ a := by grind
    have h1 : s * s ≤ a * s :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have h2 : a * s ≤ a * a :=
      Rat.mul_le_mul_of_nonneg_left hle ha
    have h3 : s ^ 2 = s * s := by grind
    have h4 : a ^ 2 = a * a := by grind
    grind

theorem lt_of_lt_sq (s a : Rat) (hs : 0 ≤ s) (ha : 0 < a)
    (h : s ^ 2 < a ^ 2) : s < a := by
  by_cases hc : s < a
  · exact hc
  · have hle : a ≤ s := by grind
    have h1 : a * a ≤ s * a :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have h2 : s * a ≤ s * s :=
      Rat.mul_le_mul_of_nonneg_left hle hs
    have h3 : s ^ 2 = s * s := by grind
    have h4 : a ^ 2 = a * a := by grind
    grind

/-- Table-row machine: bracket sqrt(C) between rationals, get R bounds. -/
theorem r_bounds_of_sq (s c lo hi : Rat) (hs : 0 < s) (hsc : s ^ 2 = c)
    (hlo : 0 < lo) (hhi : 0 < hi) (hlo2 : lo ^ 2 < c) (hhi2 : c < hi ^ 2) :
    rFromZRatio lo < rFromZRatio s ∧ rFromZRatio s < rFromZRatio hi := by
  have h1 : lo < s := lt_of_sq_lt lo s (by grind) hs (by rw [hsc]; exact hlo2)
  have h2 : s < hi :=
    lt_of_lt_sq s hi (by grind) hhi (by rw [hsc]; exact hhi2)
  exact ⟨rFromZRatio_mono lo s hlo h1, rFromZRatio_mono s hi hs h2⟩

/-! ## Cold fronts, temperature both sides: bound machine -/

/-- Generic temperature correction bound: bracket q = sqrt(Td/Tl),
    multiply by contrast, monotone gives R bounds. -/
theorem r_temp_bounds (c q lo hi : Rat) (hc : 0 < c) (hq : 0 < q)
    (hlo : 0 < lo) (h1 : lo < q) (h2 : q < hi) :
    rFromZRatio (c * lo) < rFromZRatio (zRatioTemp c q) ∧
    rFromZRatio (zRatioTemp c q) < rFromZRatio (c * hi) := by
  unfold zRatioTemp
  constructor
  · exact rFromZRatio_mono _ _ (Rat.mul_pos hc hlo)
      (Rat.mul_lt_mul_of_pos_left h1 hc)
  · exact rFromZRatio_mono _ _ (Rat.mul_pos hc hq)
      (Rat.mul_lt_mul_of_pos_left h2 hc)

/-! ## Inversion table anchors, exact rationals -/

-- Board: R = 0.328 inverts to Z ratio about 1.976, C about 3.91.
example : (1 + 328 / 1000 : Rat) / (1 - 328 / 1000) = 166 / 84 := by
  grind

-- Board: R = 0.480 inverts to Z ratio about 2.846, C about 8.10.
example : (1 + 480 / 1000 : Rat) / (1 - 480 / 1000) = 37 / 13 := by
  grind

end

end LeanPool.BounceInterface
