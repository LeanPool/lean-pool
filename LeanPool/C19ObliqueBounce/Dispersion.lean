/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Basic

/-!
# Polarized dispersion on a prepared background, oblique mode

In the polarized sector of `BounceInterface`, the linearized
area force is `-(2 / 361) * rho * (weighted neighbor sum)`, so a
plane mode with symbol `Lambda` and common local term `S`
satisfies `omega^2 = S + (2 * rho / 361) * Lambda`. With the
affine symbol `Lambda = 4 * (A - B * cx)` this becomes
`omega^2 = S + (8 * rho / 361) * (A - B * cx)`.

The scaled mode energy `E = (omega^2 - S) * 361 / 8` therefore
satisfies `E = rho * (A - B * cx)` exactly. For fixed transverse
cosines and fixed `E`, each side's normal cosine is forced:
`cx = (A - E / rho) / B` when `B ≠ 0`. A propagating mode needs
`|cx| ≤ 1`, which is an exact band condition on `E`. Outside
the band there is no propagating mode at that transverse mode
and frequency; that obstruction is proved, not assumed.

Tighter hypotheses throughout: polarized sector, prepared
compensation with common `S`, positive density, transverse
cosines in `[-1, 1]`, and `B > 0` wherever a band interval is
stated as an interval. Candidate only.
-/

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-- Polarized dispersion relation, squared frequency. -/
@[expose] def omegaSq (S rho cx cy cz : Rat) : Rat :=
  S + (2 * rho / 361) * symbol cx cy cz

/-- Scaled mode energy above the common local term. -/
@[expose] def modeE (w2 S : Rat) : Rat :=
  (w2 - S) * 361 / 8

theorem omegaSq_affine (S rho cx cy cz : Rat) :
    omegaSq S rho cx cy cz
      = S + (8 * rho / 361)
          * (transverseA cy cz - transverseB cy cz * cx) := by
  unfold omegaSq
  rw [symbol_affine]; grind

/-- Axial dispersion recovers the merged stiffness form:
`omega^2 = S + 2 * K * (1 - cx)` with `K = 12 * rho / 361`. -/
theorem omegaSq_axial (S rho cx : Rat) :
    omegaSq S rho cx 1 1 = S + 2 * c19K rho * (1 - cx) := by
  unfold omegaSq c19K
  rw [symbol_axial]; grind

theorem modeE_omegaSq (S rho cx cy cz : Rat) :
    modeE (omegaSq S rho cx cy cz) S
      = rho * (transverseA cy cz - transverseB cy cz * cx) := by
  unfold modeE
  rw [omegaSq_affine]; grind

/-- Normal cosine forced by transverse mode, scaled energy, and
density. Defined by the formula; the theorems state when it is
the actual mode cosine. -/
@[expose] def cxOf (E rho cy cz : Rat) : Rat :=
  (transverseA cy cz - E / rho) / transverseB cy cz

theorem cxOf_spec (E rho cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0) :
    E = rho * (transverseA cy cz
        - transverseB cy cz * cxOf E rho cy cz) := by
  unfold cxOf; grind

theorem eq_cxOf (E rho cx cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0)
    (h : E = rho * (transverseA cy cz
        - transverseB cy cz * cx)) :
    cx = cxOf E rho cy cz := by
  unfold cxOf
  have h1 : transverseB cy cz * cx
      = transverseA cy cz - E / rho := by grind
  grind

/-- Dispersion at the forced cosine returns the prescribed
scaled energy, hence the prescribed squared frequency. -/
theorem omegaSq_cxOf (S E rho cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0) :
    omegaSq S rho (cxOf E rho cy cz) cy cz
      = S + 8 * E / 361 := by
  rw [omegaSq_affine]
  have h := cxOf_spec E rho cy cz hrho _hB
  grind

/-! ## Band admissibility, exact -/

/-- Propagating band: with `B > 0` and `rho > 0`, the forced
normal cosine lies in `[-1, 1]` exactly when `E` lies between
`rho * (A - B)` and `rho * (A + B)`. Both endpoints are
attained, at `cx = 1` and `cx = -1` respectively. -/
theorem band_iff (E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz) :
    (-1 ≤ cxOf E rho cy cz ∧ cxOf E rho cy cz ≤ 1)
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) := by
  unfold cxOf
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : -transverseB cy cz ≤ transverseA cy cz - E / rho := by
      have := Rat.mul_le_mul_of_nonneg_right hlo
        (by grind : (0 : Rat) ≤ transverseB cy cz)
      have e : (transverseA cy cz - E / rho) / transverseB cy cz
          * transverseB cy cz = transverseA cy cz - E / rho := by grind
      grind
    have h2 : transverseA cy cz - E / rho ≤ transverseB cy cz := by
      have := Rat.mul_le_mul_of_nonneg_right hhi
        (by grind : (0 : Rat) ≤ transverseB cy cz)
      have e : (transverseA cy cz - E / rho) / transverseB cy cz
          * transverseB cy cz = transverseA cy cz - E / rho := by grind
      grind
    constructor
    · have h3 : transverseA cy cz - transverseB cy cz ≤ E / rho := by grind
      have h4 : (transverseA cy cz - transverseB cy cz) * rho ≤ E := by
        rw [le_div_ob hrho] at h3; grind
      grind
    · have h3 : E / rho ≤ transverseA cy cz + transverseB cy cz := by grind
      have h4 : E ≤ (transverseA cy cz + transverseB cy cz) * rho := by
        rw [div_le_ob hrho] at h3; grind
      grind
  · rintro ⟨hlo, hhi⟩
    have h1 : transverseA cy cz - transverseB cy cz ≤ E / rho := by
      rw [le_div_ob hrho]; grind
    have h2 : E / rho ≤ transverseA cy cz + transverseB cy cz := by
      rw [div_le_ob hrho]; grind
    constructor
    · rw [le_div_ob hB]; grind
    · rw [div_le_ob hB]; grind

/-- Endpoint assignment. At `E = rho * (A - B)` the forced
cosine is `cx = 1` (band bottom, long normal wavelength); at
`E = rho * (A + B)` it is `cx = -1` (band top). -/
theorem cxOf_band_bottom (rho cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0) :
    cxOf (rho * (transverseA cy cz - transverseB cy cz))
        rho cy cz = 1 := by
  unfold cxOf; grind

theorem cxOf_band_top (rho cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0) :
    cxOf (rho * (transverseA cy cz + transverseB cy cz))
        rho cy cz = -1 := by
  unfold cxOf; grind

theorem cxOf_band_centre (rho cy cz : Rat)
    (hrho : rho ≠ 0) (_hB : transverseB cy cz ≠ 0) :
    cxOf (rho * transverseA cy cz) rho cy cz = 0 := by
  unfold cxOf; grind

/-- Axial band: `cy = cz = 1` gives `E` between `0` and
`6 * rho`. The band bottom is the zero mode. -/
theorem band_axial (E rho : Rat) (hrho : 0 < rho) :
    (-1 ≤ cxOf E rho 1 1 ∧ cxOf E rho 1 1 ≤ 1)
      ↔ 0 ≤ E ∧ E ≤ 6 * rho := by
  have h := band_iff E rho 1 1 hrho (by
    unfold transverseB; grind)
  have hA : transverseA 1 1 = 3 := by
    unfold transverseA; grind
  have hB : transverseB 1 1 = 3 := by
    unfold transverseB; grind
  rw [hA, hB] at h
  constructor
  · intro hh
    have := h.mp hh; grind
  · intro hh
    apply h.mpr; grind

/-- Oblique band at `cy = cz = 0`: `E` between `5 * rho` and
`7 * rho`. The band has lifted off zero: at this transverse
mode there is no low-energy propagating normal mode at all. -/
theorem band_zero_transverse (E rho : Rat) (hrho : 0 < rho) :
    (-1 ≤ cxOf E rho 0 0 ∧ cxOf E rho 0 0 ≤ 1)
      ↔ 5 * rho ≤ E ∧ E ≤ 7 * rho := by
  have h := band_iff E rho 0 0 hrho (by
    unfold transverseB; grind)
  have hA : transverseA 0 0 = 6 := by
    unfold transverseA; grind
  have hB : transverseB 0 0 = 1 := by
    unfold transverseB; grind
  rw [hA, hB] at h
  constructor
  · intro hh
    have := h.mp hh; grind
  · intro hh
    apply h.mpr; grind

/-- Two-sided propagation: one scaled energy propagates on both
sides of a density step exactly when it lies in both bands.
Band overlap is a real constraint at oblique transverse mode,
unlike the axial case where both bands start at zero. -/
theorem two_side_band (E rho1 rho2 cy cz : Rat)
    (h1 : 0 < rho1) (h2 : 0 < rho2)
    (hB : 0 < transverseB cy cz) :
    ((-1 ≤ cxOf E rho1 cy cz ∧ cxOf E rho1 cy cz ≤ 1)
      ∧ (-1 ≤ cxOf E rho2 cy cz ∧ cxOf E rho2 cy cz ≤ 1))
      ↔ (rho1 * (transverseA cy cz - transverseB cy cz) ≤ E
          ∧ E ≤ rho1 * (transverseA cy cz + transverseB cy cz))
        ∧ (rho2 * (transverseA cy cz - transverseB cy cz) ≤ E
          ∧ E ≤ rho2 * (transverseA cy cz + transverseB cy cz)) := by
  rw [band_iff E rho1 cy cz h1 hB, band_iff E rho2 cy cz h2 hB]

/-- Evanescent obstruction: outside the band, no cosine in
`[-1, 1]` satisfies the dispersion relation at this transverse
mode and scaled energy. There is no propagating transmitted
mode to match to; any reflection claim there needs evanescent
matching, which this package does not assert. -/
theorem no_propagating_outside_band (E rho cx cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz)
    (hout : E < rho * (transverseA cy cz - transverseB cy cz)
      ∨ rho * (transverseA cy cz + transverseB cy cz) < E)
    (hcx : -1 ≤ cx ∧ cx ≤ 1) :
    E ≠ rho * (transverseA cy cz - transverseB cy cz * cx) := by
  intro h
  have hcxOf : cx = cxOf E rho cy cz :=
    eq_cxOf E rho cx cy cz (by grind) (by grind) h
  have hband := (band_iff E rho cy cz hrho hB).mp
    (by rw [← hcxOf]; exact hcx)
  rcases hout with hout | hout <;> grind

/-- Degenerate transverse regime `B = 0`: dispersion does not
see the normal cosine. Either every `cx` is a mode at the one
scaled energy `E = rho * A`, or none is. Group velocity in the
normal direction is zero in this regime; impedance matching
below excludes it by hypothesis. -/
theorem dispersion_B_zero (E rho cx cy cz : Rat)
    (hB : transverseB cy cz = 0) :
    (E = rho * (transverseA cy cz - transverseB cy cz * cx))
      ↔ E = rho * transverseA cy cz := by
  rw [hB]; grind

theorem omegaSq_B_zero (S rho cx cy cz : Rat)
    (hB : transverseB cy cz = 0) :
    omegaSq S rho cx cy cz
      = S + (8 * rho / 361) * transverseA cy cz := by
  rw [omegaSq_affine, hB]; grind

/-- Main 2: dispersion profile. Affine dispersion, axial
stiffness recovery, forced normal cosine, exact band. -/
theorem dispersion_profile_exact (S E rho cy cz : Rat)
    (hrho : 0 < rho) (hB : 0 < transverseB cy cz) :
    (∀ cx, omegaSq S rho cx cy cz
      = S + (8 * rho / 361)
          * (transverseA cy cz - transverseB cy cz * cx))
    ∧ (∀ cx, omegaSq S rho cx 1 1
        = S + 2 * c19K rho * (1 - cx))
    ∧ E = rho * (transverseA cy cz
        - transverseB cy cz * cxOf E rho cy cz)
    ∧ ((-1 ≤ cxOf E rho cy cz ∧ cxOf E rho cy cz ≤ 1)
        ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
          ∧ E ≤ rho * (transverseA cy cz
              + transverseB cy cz)) :=
  ⟨fun cx => omegaSq_affine S rho cx cy cz,
    fun cx => omegaSq_axial S rho cx,
    cxOf_spec E rho cy cz (by grind) (by grind),
    band_iff E rho cy cz hrho hB⟩

end

end LeanPool.C19ObliqueBounce
