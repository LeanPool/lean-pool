/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.DensityGradient.Predictions

/-!
# Critical density, sector readout, gradient link

Joe approved derive-all 2026-12-26. Gate first:
derive-all-2026-12-26/gate.py. Candidate only.

Critical density: two exact statements, kept separate.
1. Compensation boundary. Prepared C19 background needs
   p = S0 - rho >= 0, so rho <= S0 is necessary and sufficient
   for a nonnegative compensating population. Above S0 the
   prepared sector cannot exist in this form; S must step.
2. Landau stability boundary in declared quartic model
   E(m) = (rc-rho) m^2/2 + m^4/4. Hessian at zero is rc-rho:
   stable below rc, unstable above, minimizer m^2 = rho-rc
   above, energy -(rho-rc)^2/4. Identifying rc with S0 is a
   declared candidate identification, NOT derived from C19.
   Full C19 stability remains open (Greg question).

Sector readout: stiffness inverts to density exactly,
mass readout from stiffness, sum/product readout of the two
sector masses inverts uniquely under ordering, interval
propagation. Kappa and 0.511 calibration remain declared.
-/

namespace LeanPool.DensityGradient

public section

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos' {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have hnn := sq_nonneg' x
  by_cases hz : x * x = 0
  · exfalso
    rcases Rat.mul_eq_zero.mp hz with h | h <;> exact hx h
  · grind

theorem sq_mono' {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h3 := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b)
  grind

/-! ## Compensation boundary: rho_c = S0 -/

/-- Compensating population. -/
@[expose] def compensation (S0 rho : Rat) : Rat := S0 - rho

theorem compensation_nonneg_iff {S0 rho : Rat} :
    0 ≤ compensation S0 rho ↔ rho ≤ S0 := by
  simp [compensation] <;> grind

theorem compensation_zero_iff {S0 rho : Rat} :
    compensation S0 rho = 0 ↔ rho = S0 := by
  simp [compensation] <;> grind

/-- Above S0 no nonnegative compensation exists: prepared
sector impossible, local term must step. Exact obstruction. -/
theorem above_critical_no_compensation {S0 rho p : Rat}
    (h : S0 < rho) (hp : 0 ≤ p) : rho + p ≠ S0 := by grind

theorem below_critical_compensation {S0 rho : Rat}
    (h : rho ≤ S0) :
    0 ≤ compensation S0 rho ∧ rho + compensation S0 rho = S0 := by
  constructor
  · exact compensation_nonneg_iff.mpr h
  · simp [compensation] <;> grind

/-- Critical stiffness at the boundary. -/
theorem critical_stiffness (S0 : Rat) :
    stiffness S0 = 12 * S0 / 361 := by simp [stiffness]

/-- Below boundary stiffness is below critical stiffness. -/
theorem stiffness_below_critical {S0 rho : Rat} (h : rho < S0) :
    stiffness rho < stiffness S0 := by
  simp [stiffness] <;> grind

/-! ## Landau stability boundary (declared quartic model) -/

/-- Declared Landau energy, order parameter m. -/
@[expose] def landauE (rc rho m : Rat) : Rat :=
  (rc - rho) * (m * m) / 2 + (m * m) * (m * m) / 4

theorem landauE_zero (rc rho : Rat) : landauE rc rho 0 = 0 := by
  simp [landauE] <;> grind

theorem landauE_even (rc rho m : Rat) :
    landauE rc rho (-m) = landauE rc rho m := by
  simp [landauE] <;> grind

/-- Exact factorization: E + (rho-rc)^2/4 is a square over 4.
This is the whole stability proof in one identity. -/
theorem landau_factor (rc rho m : Rat) :
    landauE rc rho m + (rho - rc) * (rho - rc) / 4
      = (m * m - (rho - rc)) * (m * m - (rho - rc)) / 4 := by
  simp [landauE] <;> grind

/-- Hessian coefficient at zero, as second-difference limit
form: E(eps)+E(-eps)-2E(0) over eps^2, exact polynomial. -/
theorem landau_hessian (rc rho eps : Rat) :
    landauE rc rho eps + landauE rc rho (-eps)
      - 2 * landauE rc rho 0
      = (rc - rho) * (eps * eps) + (eps * eps) * (eps * eps) / 2 := by
  simp [landauE] <;> grind

/-- Stable side: rho <= rc, zero is global minimum, E >= 0. -/
theorem landau_stable {rc rho m : Rat} (h : rho ≤ rc) :
    0 ≤ landauE rc rho m := by
  have h1 : 0 ≤ (rc - rho) * (m * m) / 2 := by
    have := Rat.mul_nonneg (by grind : 0 ≤ rc - rho) (sq_nonneg' m)
    grind
  have h2 : 0 ≤ (m * m) * (m * m) / 4 := by
    have := sq_nonneg' (m * m); grind
  simp [landauE] <;> grind

/-- Unstable side: rho > rc, explicit m with m^2 = rho-rc
has negative energy -(rho-rc)^2/4, zero not minimum. -/
theorem landau_unstable {rc rho m : Rat} (h : rho - rc = m * m)
    (hm : m ≠ 0) :
    landauE rc rho m = -((rho - rc) * (rho - rc) / 4)
    ∧ landauE rc rho m < 0 := by
  have hsq : 0 < m * m := sq_pos' hm
  constructor
  · have hf := landau_factor rc rho m
    rw [show m * m - (rho - rc) = 0 by grind] at hf
    grind
  · have hf := landau_factor rc rho m
    rw [show m * m - (rho - rc) = 0 by grind] at hf
    have hpos : 0 < (rho - rc) * (rho - rc) / 4 := by
      have he : (rho - rc) * (rho - rc) = (m * m) * (m * m) := by
        rw [h]
      rw [he]
      have := Rat.mul_pos hsq hsq; grind
    grind

/-- Global lower bound all rho: E >= -(rho-rc)^2/4, equality
iff m^2 = rho-rc. -/
theorem landau_lower_bound (rc rho m : Rat) :
    -((rho - rc) * (rho - rc) / 4) ≤ landauE rc rho m := by
  have hf := landau_factor rc rho m
  have hsq := sq_nonneg' (m * m - (rho - rc))
  grind

theorem landau_minimizer_iff {rc rho m : Rat} :
    landauE rc rho m = -((rho - rc) * (rho - rc) / 4)
    ↔ m * m = rho - rc := by
  have hf := landau_factor rc rho m
  constructor
  · intro he
    have hsq : (m * m - (rho - rc)) * (m * m - (rho - rc)) = 0 := by
      grind
    by_cases hz : m * m - (rho - rc) = 0
    · grind
    · exfalso
      have hpos : 0 < (m * m - (rho - rc)) * (m * m - (rho - rc)) := by
        have hnn := sq_nonneg' (m * m - (rho - rc)); grind
      grind
  · intro he
    rw [show m * m - (rho - rc) = 0 by grind] at hf
    grind

/-- Boundary itself: at rho = rc, E = m^4/4, quartic flat. -/
theorem landau_at_critical (rc m : Rat) :
    landauE rc rc m = (m * m) * (m * m) / 4 := by
  simp [landauE] <;> grind

/-! ## Sector mass readout inversion -/

/-- Stiffness inverts to density exactly. -/
theorem density_of_stiffness (rho : Rat) :
    361 * stiffness rho / 12 = rho := by
  simp [stiffness] <;> grind

theorem stiffness_injective {a b : Rat}
    (h : stiffness a = stiffness b) : a = b := by
  have := congrArg (fun k => 361 * k / 12) h
  simp [density_of_stiffness] at this
  exact this

/-- Sector A mass read directly from stiffness. -/
theorem sectorA_of_stiffness (rho : Rat) :
    sectorA rho = (511 * 361 / 12000) * stiffness rho := by
  simp [sectorA, stiffness] <;> grind

/-- Sum and product readout of two positive sector masses:
ordered pair is unique. If a+b = a'+b', a*b = a'*b',
a >= b, a' >= b' then a = a' and b = b'. -/
theorem readout_unique {a b a' b' : Rat}
    (hs : a + b = a' + b') (hp : a * b = a' * b')
    (ho : b ≤ a) (ho' : b' ≤ a') : a = a' ∧ b = b' := by
  have hdisc : (a - b) * (a - b) = (a' - b') * (a' - b') := by
    have e1 : (a - b) * (a - b) = (a + b) * (a + b) - 4 * (a * b) := by
      grind
    have e2 : (a' - b') * (a' - b')
        = (a' + b') * (a' + b') - 4 * (a' * b') := by grind
    rw [e1, e2, hs, hp]
  have hdiff : a - b = a' - b' := by
    have hfact : ((a - b) - (a' - b')) * ((a - b) + (a' - b')) = 0 := by
      grind
    rcases Rat.mul_eq_zero.mp hfact with h1 | h1
    · grind
    · grind
  constructor <;> grind

/-- Sector masses ordered: heavy above light for x > 0. -/
theorem sector_ordered {x : Rat} (_hx : 0 < x) (hx1 : 1 ≤ x) :
    sectorB x < sectorA x := by
  simp [sectorA, sectorB] <;> grind

/-- Readout interval: density interval gives mass and
stiffness intervals, monotone exact. -/
theorem readout_interval {lo hi x : Rat}
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    sectorA lo ≤ sectorA x ∧ sectorA x ≤ sectorA hi
    ∧ stiffness lo ≤ stiffness x ∧ stiffness x ≤ stiffness hi := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sectorA, stiffness] <;> grind

/-- Gradient readout: density gradient recovered from sector
A mass gradient exactly. -/
theorem density_grad_of_sectorA (rho : Field) (n : Nat) :
    D rho n = (1000 / 511) * D (fun k => sectorA (rho k)) n := by
  have he : D (fun k => sectorA (rho k)) n = (511/1000) * D rho n := by
    simp [D, sectorA] <;> grind
  rw [he] <;> grind

/-- Critical crossing readout: sector A mass at compensation
boundary and stiffness there, one statement. -/
theorem critical_readout (S0 : Rat) :
    sectorA S0 = (511/1000) * S0 ∧ stiffness S0 = 12 * S0 / 361
    ∧ compensation S0 S0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sectorA, stiffness, compensation] <;> grind

end

end LeanPool.DensityGradient
