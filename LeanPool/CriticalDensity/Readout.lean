/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalDensity.Aggregate

/-!
# Occupancy readout, identifiability, signed amplitude

What can be read back from a prepared sector, and what
cannot. Occupancy and compensation odds invert exactly
inside the sector. Density alone cannot identify the
declared total (decoder impossibility); density plus
compensation can. Finally, in signed-amplitude variables
`rho = a * a` with the sign of `a` kept explicit,
feasibility is exactly an amplitude bound, and boundary
amplitudes for specific totals are enclosed between
integers: no rational square root is claimed where none
exists.
-/

namespace LeanPool.CriticalDensity

public section

theorem occupancy_nonneg {S0 rho : Rat}
    (hS : 0 < S0) (h0 : 0 ≤ rho) : 0 ≤ occupancy S0 rho :=
  div_nonneg_of h0 hS

theorem occupancy_le_one_iff {S0 rho : Rat} (hS : 0 < S0) :
    occupancy S0 rho ≤ 1 ↔ rho ≤ S0 := by
  unfold occupancy
  constructor
  · intro h
    have := cross_le_of_div_le hS (by grind)
      (show rho / S0 ≤ 1 / 1 from by grind)
    grind
  · intro h
    have hle : rho / S0 ≤ 1 / 1 :=
      div_le_div_of_cross hS (by grind) (by grind)
    grind

theorem occupancy_lt_one_iff {S0 rho : Rat} (hS : 0 < S0) :
    occupancy S0 rho < 1 ↔ rho < S0 := by
  unfold occupancy
  constructor
  · intro h
    by_cases hc : rho < S0
    · exact hc
    · exfalso
      have hge : (1 : Rat) / 1 ≤ rho / S0 :=
        div_le_div_of_cross (by grind) hS (by grind)
      grind
  · intro h
    have hlt : rho / S0 < 1 / 1 :=
      div_lt_div_of_cross_lt hS (by grind) (by grind)
    grind

theorem occupancy_eq_one_iff {S0 rho : Rat} (hS : S0 ≠ 0) :
    occupancy S0 rho = 1 ↔ rho = S0 := by
  unfold occupancy
  constructor <;> intro h <;> grind

theorem occupancy_eq_zero_iff {S0 rho : Rat} (hS : S0 ≠ 0) :
    occupancy S0 rho = 0 ↔ rho = 0 := by
  unfold occupancy
  constructor <;> intro h <;> grind

/-- Occupancy difference quotient is exact: sensitivity of
occupancy to density is `1 / S0`, no limit needed. -/
theorem occupancy_difference {S0 rho delta : Rat} (_hS : S0 ≠ 0) :
    occupancy S0 (rho + delta) - occupancy S0 rho = delta / S0 := by
  unfold occupancy; grind

theorem occupancy_mono {S0 rho sigma : Rat} (hS : 0 < S0)
    (h : rho ≤ sigma) :
    occupancy S0 rho ≤ occupancy S0 sigma := by
  unfold occupancy
  have hmul := Rat.mul_le_mul_of_nonneg_right h
    (show (0 : Rat) ≤ S0 by grind)
  exact div_le_div_of_cross hS hS (by grind)

theorem occupancy_strictMono {S0 rho sigma : Rat} (hS : 0 < S0)
    (h : rho < sigma) :
    occupancy S0 rho < occupancy S0 sigma := by
  unfold occupancy
  have hd : 0 < (sigma - rho) * S0 := Rat.mul_pos (by grind) hS
  exact div_lt_div_of_cross_lt hS hS (by grind)

theorem occupancy_injective {S0 rho sigma : Rat} (hS : S0 ≠ 0)
    (h : occupancy S0 rho = occupancy S0 sigma) : rho = sigma := by
  unfold occupancy at h; grind

/-- Compensation fraction is `1 - occupancy`. -/
theorem compensation_fraction {S0 rho : Rat} (hS : S0 ≠ 0) :
    (S0 - rho) / S0 = 1 - occupancy S0 rho := by
  unfold occupancy; grind

/-- Main: occupancy/odds inversion. Inside the sector
(`0 ≤ rho < S0`), occupancy lies in `[0, 1)`, odds are
nonnegative, each determines the other by
`occupancy = odds / (1 + odds)`, density is recovered as
`S0 * odds / (1 + odds)`, and odds `1` is exactly the
half-occupancy self-compensated point. At the boundary
odds blow up in the precise sense that the denominator
vanishes; no value at `rho = S0` is claimed. -/
theorem occupancy_odds_inversion {S0 rho : Rat}
    (hS : 0 < S0) (h0 : 0 ≤ rho) (h : rho < S0) :
    0 ≤ occupancy S0 rho ∧ occupancy S0 rho < 1 ∧
    0 ≤ odds S0 rho ∧
    occupancy S0 rho = odds S0 rho / (1 + odds S0 rho) ∧
    rho = S0 * odds S0 rho / (1 + odds S0 rho) ∧
    (odds S0 rho = 1 ↔ rho = S0 / 2) ∧
    (odds S0 rho < 1 ↔ rho < S0 / 2) := by
  unfold occupancy odds
  have hd : (0 : Rat) < S0 - rho := by grind
  refine ⟨div_nonneg_of h0 hS,
    (occupancy_lt_one_iff hS).mpr h,
    div_nonneg_of h0 hd, by grind, by grind,
    ⟨fun he => by grind, fun he => by grind⟩, ?_⟩
  constructor
  · intro he
    by_cases hc : rho < S0 / 2
    · exact hc
    · exfalso
      have hge : (1 : Rat) / 1 ≤ rho / (S0 - rho) :=
        div_le_div_of_cross (by grind) hd (by grind)
      grind
  · intro he
    have hlt : rho / (S0 - rho) < 1 / 1 :=
      div_lt_div_of_cross_lt hd (by grind) (by grind)
    grind

/-- Odds are strictly increasing in density inside the
sector: approaching the boundary is exactly odds growth. -/
theorem odds_strictMono {S0 rho sigma : Rat}
    (hS : 0 < S0) (h : rho < sigma) (hσ : sigma < S0) :
    odds S0 rho < odds S0 sigma := by
  unfold odds
  apply div_lt_div_of_cross_lt (by grind) (by grind)
  have hprod : 0 < (sigma - rho) * S0 :=
    Rat.mul_pos (by grind) hS
  grind

/-- Odds exceed any prescribed bound close enough to the
boundary, stated exactly: `odds > K` iff
`rho > K * S0 / (K + 1)` for `K ≥ 0`. -/
theorem odds_exceeds_iff {S0 rho K : Rat}
    (_hS : 0 < S0) (h : rho < S0) (hK : 0 ≤ K) :
    K < odds S0 rho ↔ K * S0 / (K + 1) < rho := by
  unfold odds
  constructor
  · intro he
    by_cases hc : K * S0 / (K + 1) < rho
    · exact hc
    · exfalso
      have hle : rho / (S0 - rho) ≤ K := by
        have hcross : rho * 1 ≤ K * (S0 - rho) := by
          have h1 := cross_le_of_div_le (by grind) (by grind)
            (show rho / 1 ≤ K * S0 / (K + 1) from by grind)
          grind
        have h2 := div_le_div_of_cross (by grind) (by grind)
          (show rho * 1 ≤ K * (S0 - rho) from hcross)
        grind
      grind
  · intro he
    have hcross : K * (S0 - rho) < rho * 1 := by
      by_cases hc : K * (S0 - rho) < rho
      · grind
      · exfalso
        have hc2 : rho ≤ K * (S0 - rho) := by grind
        have hr1 : rho * (K + 1) = rho + K * rho := by grind
        have hr2 : K * (S0 - rho) = K * S0 - K * rho := by grind
        have hle : rho / 1 ≤ K * S0 / (K + 1) :=
          div_le_div_of_cross (by grind) (by grind)
            (show rho * (K + 1) ≤ K * S0 * 1 by rw [hr1]; grind)
        grind
    have hlt : K / 1 < rho / (S0 - rho) :=
      div_lt_div_of_cross_lt (by grind) (by grind) (by grind)
    grind

/-- Main: identifiability fence. No decoder recovers the
declared total from density alone, and none recovers it
from compensation alone; but density plus compensation
determines it exactly, and occupancy plus positive density
determines it. `S0` is not identifiable from one side of
the sector. -/
theorem identifiability_fence :
    (¬ ∃ f : Rat → Rat, ∀ S0 rho, 0 ≤ rho → rho ≤ S0 →
      f rho = S0) ∧
    (¬ ∃ f : Rat → Rat, ∀ S0 p, 0 ≤ p → p ≤ S0 →
      f p = S0) ∧
    (∀ S0 rho p, Prepared S0 rho p → rho + p = S0) ∧
    (∀ S0 rho, 0 < S0 → 0 < rho →
      S0 = rho / occupancy S0 rho) := by
  refine ⟨?_, ?_, fun S0 rho p h => h.2.2, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 1 0 (by grind) (by grind)
    have h2 := hf 2 0 (by grind) (by grind)
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 0 (by grind) (by grind)
    have h2 := hf 2 0 (by grind) (by grind)
    grind
  · intro S0 rho hS hrho
    unfold occupancy
    grind

/-- Density alone does bound the total from below, and
that bound is sharp (attained at saturation). -/
theorem total_lower_bound_sharp {rho : Rat} (h0 : 0 ≤ rho) :
    (∀ S0 p, Prepared S0 rho p → rho ≤ S0) ∧
    Prepared rho rho 0 :=
  ⟨fun S0 p h => prepared_rho_le h, ⟨h0, by grind, by grind⟩⟩

/-! ## Signed amplitude

Write density as `rho = a * a` where `a` is a signed
amplitude: the sign is part of the data and is never
dropped. Feasibility `a * a ≤ S0` is an amplitude bound.
For totals that are not rational squares, the boundary
amplitude is enclosed between integers; existence of a
rational amplitude exactly at such a boundary is not
claimed (and for `177` and `545` the enclosures below are
the honest statement). -/

/-- Signed-amplitude feasibility is sign-symmetric. -/
theorem amplitude_sign_symmetric {S0 a : Rat} :
    ((-a) * (-a) ≤ S0) ↔ (a * a ≤ S0) := by
  constructor <;> intro h <;> grind

theorem amplitude_prepared_of_sq_le {S0 a : Rat}
    (h : a * a ≤ S0) :
    ∃ p, Prepared S0 (a * a) p :=
  feasibility_characterization.mpr ⟨sq_nonneg a, h⟩

/-- Main: signed-amplitude threshold. If the declared
total is a square `S0 = b * b` with `b ≥ 0`, feasibility
of signed amplitude `a` is exactly `absRat a ≤ b`, with
saturation exactly at `absRat a = b`. Boundary amplitudes
at totals `177` and `545` are enclosed strictly between
consecutive integers; at total `361 = 19 * 19` the
boundary amplitude is exactly `19` in absolute value. -/
theorem signed_amplitude_threshold {b a : Rat} (hb : 0 ≤ b) :
    (a * a ≤ b * b ↔ absRat a ≤ b) ∧
    (a * a = b * b ↔ absRat a = b) ∧
    (∀ c, c * c = 177 → 13 < absRat c ∧ absRat c < 14) ∧
    (∀ c, c * c = 545 → 23 < absRat c ∧ absRat c < 24) ∧
    (∀ c, c * c = 361 → absRat c = 19) := by
  have hsq : absRat a * absRat a = a * a := absRat_sq a
  refine ⟨⟨fun h => le_of_sq_le_sq (absRat_nonneg a) hb (by grind),
    fun h => by
      have := sq_mono_of_nonneg (absRat_nonneg a) h
      grind⟩, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hle1 : absRat a ≤ b :=
        le_of_sq_le_sq (absRat_nonneg a) hb (by grind)
      have hle2 : b ≤ absRat a :=
        le_of_sq_le_sq hb (absRat_nonneg a) (by grind)
      grind
    · intro h
      rw [← hsq, h]
  · intro c hc
    have hcsq : absRat c * absRat c = 177 := by
      rw [absRat_sq]; exact hc
    constructor
    · exact lt_of_sq_lt_sq (by grind) (absRat_nonneg c) (by grind)
    · exact lt_of_sq_lt_sq (absRat_nonneg c) (by grind) (by grind)
  · intro c hc
    have hcsq : absRat c * absRat c = 545 := by
      rw [absRat_sq]; exact hc
    constructor
    · exact lt_of_sq_lt_sq (by grind) (absRat_nonneg c) (by grind)
    · exact lt_of_sq_lt_sq (absRat_nonneg c) (by grind) (by grind)
  · intro c hc
    have hcsq : absRat c * absRat c = 361 := by
      rw [absRat_sq]; exact hc
    have hle1 : absRat c ≤ 19 :=
      le_of_sq_le_sq (absRat_nonneg c) (by grind) (by grind)
    have hle2 : (19 : Rat) ≤ absRat c :=
      le_of_sq_le_sq (by grind) (absRat_nonneg c) (by grind)
    grind

/-- Amplitude headroom: at square total, density headroom
factors as `(b - |a|) * (b + |a|)`. -/
theorem amplitude_headroom_factor {b a : Rat} :
    headroom (b * b) (a * a) =
      (b - absRat a) * (b + absRat a) := by
  unfold headroom
  have hsq : absRat a * absRat a = a * a := absRat_sq a
  grind

/-- Main: capstone fence. Feasibility is the interval
`[0, S0]` with unique compensation; the boundary is
saturated and single; above it the minimal step is the
overshoot; occupancy/odds invert inside; the total is not
identifiable from density alone; and `S0` remains a free
declared input (every density is feasible for some total,
every total excludes some density). Candidate only: no
value of `S0`, no prepared-sector existence, and no
stability claim is proved. -/
theorem critical_density_capstone :
    (∀ S0 rho, (∃ p, Prepared S0 rho p) ↔ 0 ≤ rho ∧ rho ≤ S0) ∧
    (∀ S0 rho p q, Prepared S0 rho p → Prepared S0 rho q →
      p = q ∧ p = headroom S0 rho) ∧
    (∀ S0 rho, S0 < rho → 0 ≤ rho →
      (∀ T, (∃ q, Prepared T rho q) → rho - S0 ≤ T - S0) ∧
      Prepared rho rho 0) ∧
    (∀ S0 rho, 0 < S0 → 0 ≤ rho → rho < S0 →
      occupancy S0 rho = odds S0 rho / (1 + odds S0 rho)) ∧
    (¬ ∃ f : Rat → Rat, ∀ S0 rho, 0 ≤ rho → rho ≤ S0 →
      f rho = S0) ∧
    (∀ rho, 0 ≤ rho → ∃ S0 p, Prepared S0 rho p) ∧
    (∀ S0, ∃ rho, S0 < rho ∧ ¬ ∃ p, Prepared S0 rho p) := by
  refine ⟨fun S0 rho => feasibility_characterization,
    fun S0 rho p q hp hq => compensation_unique hp hq,
    fun S0 rho h h0 => ⟨(minimal_step h h0).1,
      (minimal_step h h0).2.1⟩,
    fun S0 rho hS h0 h =>
      (occupancy_odds_inversion hS h0 h).2.2.2.1,
    identifiability_fence.1,
    feasibility_is_relative.1, feasibility_is_relative.2⟩

end

end LeanPool.CriticalDensity
