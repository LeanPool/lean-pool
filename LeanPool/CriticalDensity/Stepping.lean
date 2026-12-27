/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalDensity.Phases

/-!
# Compensation law, minimal step, and boundary crossing

Inside the sector, density and compensation trade one for
one. At the boundary that trade is exhausted: any further
increase forces the declared total itself to step, by at
least the overshoot, and the minimal step is exact. A
linear loading path crosses the boundary at one exact
rational time. No claim is made that any physical system
loads linearly or steps this way; these are the exact
bookkeeping consequences of the declared ansatz.
-/

namespace LeanPool.CriticalDensity

public section

/-- Main: compensation law. From a prepared pair, shifting
`delta` from compensation to density stays prepared
exactly when the new density is nonnegative and `delta`
does not exceed the available compensation. -/
theorem compensation_law {S0 rho p delta : Rat}
    (h : Prepared S0 rho p) :
    Prepared S0 (rho + delta) (p - delta) ↔
      0 ≤ rho + delta ∧ delta ≤ p := by
  have hs := h.2.2
  constructor
  · intro h'
    exact ⟨h'.1, by have := h'.2.1; grind⟩
  · rintro ⟨h0, hd⟩
    exact ⟨h0, by grind, by grind⟩

/-- Loading by `delta ≥ 0` needs exactly `delta ≤ p`;
unloading is always feasible on the compensation side. -/
theorem loading_feasible_iff {S0 rho p delta : Rat}
    (h : Prepared S0 rho p) (hd : 0 ≤ delta) :
    (∃ q, Prepared S0 (rho + delta) q) ↔ delta ≤ p := by
  constructor
  · intro hcon
    have hle := (feasibility_characterization.mp hcon).2
    have hs := h.2.2
    grind
  · intro hdle
    exact ⟨p - delta,
      (compensation_law h).mpr ⟨by have := h.1; grind, hdle⟩⟩

theorem unloading_feasible {S0 rho p delta : Rat}
    (h : Prepared S0 rho p) (hd : 0 ≤ delta) (hle : delta ≤ rho) :
    Prepared S0 (rho - delta) (p + delta) := by
  have hs := h.2.2
  exact ⟨by grind, by have := h.2.1; grind, by grind⟩

/-- Round trip: loading then unloading by the same amount
returns the original pair exactly. Inside the sector the
trade is reversible; the boundary is where reversibility
of further loading fails. -/
theorem load_unload_round_trip {S0 rho p delta : Rat}
    (h : Prepared S0 rho p) (_hd : delta ≤ p)
    (_hd2 : -rho ≤ delta) :
    Prepared S0 (rho + delta - delta) (p - delta + delta) ∧
    rho + delta - delta = rho ∧ p - delta + delta = p := by
  have h1 := h.1; have h2 := h.2.1; have h3 := h.2.2
  refine ⟨⟨by grind, by grind, by grind⟩, by grind, by grind⟩

/-- Overshoot: amount by which a density exceeds the
declared total. Zero inside, positive exactly outside. -/
@[expose] def overshoot (S0 rho : Rat) : Rat :=
  if S0 < rho then rho - S0 else 0

theorem overshoot_pos_iff {S0 rho : Rat} :
    0 < overshoot S0 rho ↔ S0 < rho := by
  unfold overshoot
  by_cases h : S0 < rho
  · simp only [h, ↓reduceIte]; constructor <;> intro _ <;> grind
  · simp only [h, ↓reduceIte]; constructor <;> intro he <;> grind

theorem overshoot_eq_zero_iff {S0 rho : Rat} :
    overshoot S0 rho = 0 ↔ rho ≤ S0 := by
  unfold overshoot
  by_cases h : S0 < rho
  · simp only [h, ↓reduceIte]; constructor <;> intro he <;> grind
  · simp only [h, ↓reduceIte]; constructor <;> intro _ <;> grind

theorem overshoot_nonneg (S0 rho : Rat) :
    0 ≤ overshoot S0 rho := by
  unfold overshoot; split <;> grind

/-- Headroom and overshoot are complementary: exactly one
is positive, or both vanish at the boundary, and their
difference is the signed headroom. -/
theorem headroom_overshoot_complement {S0 rho : Rat} :
    headroom S0 rho = (if rho ≤ S0 then headroom S0 rho else 0) -
      overshoot S0 rho ∧
    (0 < headroom S0 rho ∨ headroom S0 rho = 0 ∨
      0 < overshoot S0 rho) ∧
    ¬ (0 < headroom S0 rho ∧ 0 < overshoot S0 rho) := by
  unfold headroom overshoot
  by_cases h : S0 < rho
  · simp only [h, show ¬ rho ≤ S0 by grind, ↓reduceIte]
    refine ⟨by grind, Or.inr (Or.inr (by grind)), by grind⟩
  · simp only [h, show rho ≤ S0 by grind, ↓reduceIte]
    by_cases he : rho = S0
    · refine ⟨by grind, Or.inr (Or.inl (by grind)), by grind⟩
    · refine ⟨by grind, Or.inl (by grind), by grind⟩

/-- Main: minimal step. If `rho` exceeds the declared
total, any new total `T` admitting `rho` steps up by at
least the overshoot `rho - S0`; the step `T = rho` attains
the bound with compensation exhausted, and keeping a
prescribed compensation `p ≥ 0` forces `T = rho + p`
uniquely. -/
theorem minimal_step {S0 rho : Rat} (_h : S0 < rho) (h0 : 0 ≤ rho) :
    (∀ T, (∃ q, Prepared T rho q) → rho - S0 ≤ T - S0) ∧
    Prepared rho rho 0 ∧
    (∀ p, 0 ≤ p → Prepared (rho + p) rho p) ∧
    (∀ T p, Prepared T rho p → T = rho + p ∧ rho - S0 ≤ T - S0) := by
  refine ⟨?_, ⟨h0, by grind, by grind⟩,
    fun p hp => ⟨h0, hp, by grind⟩, ?_⟩
  · intro T hcon
    have hle := (feasibility_characterization.mp hcon).2
    grind
  · intro T p hT
    have hs := hT.2.2
    have hp := hT.2.1
    constructor <;> grind

/-- Stepping by exactly the overshoot lands saturated;
stepping by more leaves exactly the excess as
compensation. -/
theorem step_excess_is_compensation {rho extra : Rat}
    (h0 : 0 ≤ rho) (he : 0 ≤ extra) :
    Prepared (rho + extra) rho extra ∧
    headroom (rho + extra) rho = extra := by
  constructor
  · exact ⟨h0, he, by grind⟩
  · unfold headroom; grind

/-- Repeated steps accumulate additively, and a step down
below the density re-creates infeasibility: the total
must stay at or above `rho` once reached. -/
theorem steps_accumulate {S0 a b rho : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Prepared S0 rho 0) :
    Prepared (S0 + a + b) rho (a + b) ∧
    (∀ T, T < rho → ¬ ∃ q, Prepared T rho q) := by
  have hs := h.2.2
  constructor
  · exact ⟨h.1, by grind, by grind⟩
  · intro T hT hcon
    have hle := (feasibility_characterization.mp hcon).2
    grind

/-- Main: exact crossing time. Loading linearly from
`rho0 < S0` at rate `r > 0` reaches the boundary at the
single rational time `t* = (S0 - rho0) / r`, is strictly
inside before, saturated at, and infeasible after. No
rational root is invented: `t*` is an explicit quotient. -/
theorem crossing_time {S0 rho0 r : Rat}
    (h : rho0 < S0) (hr : 0 < r) :
    0 < (S0 - rho0) / r ∧
    rho0 + r * ((S0 - rho0) / r) = S0 ∧
    (∀ t, t < (S0 - rho0) / r → rho0 + r * t < S0) ∧
    (∀ t, (S0 - rho0) / r < t → S0 < rho0 + r * t) ∧
    (∀ t, rho0 + r * t = S0 → t = (S0 - rho0) / r) := by
  refine ⟨div_pos_of (by grind) hr, by grind, ?_, ?_, ?_⟩
  · intro t ht
    have hlt : r * t < S0 - rho0 := by
      by_cases hc : r * t < S0 - rho0
      · exact hc
      · exfalso
        have hge : (S0 - rho0) / r ≤ t := by
          have hmul := Rat.mul_le_mul_of_nonneg_right
            (show S0 - rho0 ≤ r * t by grind)
            (show (0 : Rat) ≤ r by grind)
          have hle : (S0 - rho0) / r ≤ (r * t) / r :=
            div_le_div_of_cross hr hr (by grind)
          grind
        grind
    grind
  · intro t ht
    have hlt : S0 - rho0 < r * t := by
      by_cases hc : S0 - rho0 < r * t
      · exact hc
      · exfalso
        have hge : t ≤ (S0 - rho0) / r := by
          have hmul := Rat.mul_le_mul_of_nonneg_right
            (show r * t ≤ S0 - rho0 by grind)
            (show (0 : Rat) ≤ r by grind)
          have hle : (r * t) / r ≤ (S0 - rho0) / r :=
            div_le_div_of_cross hr hr (by grind)
          grind
        grind
    grind
  · intro t ht
    grind

/-- Crossing time scales inversely with rate and linearly
with headroom; doubling the rate halves the time. -/
theorem crossing_time_scaling {S0 rho0 r : Rat}
    (_h : rho0 < S0) (hr : 0 < r) :
    (S0 - rho0) / (2 * r) = ((S0 - rho0) / r) / 2 ∧
    (2 * S0 - rho0 - (S0 - rho0)) / r = S0 / r := by
  constructor <;> grind

/-- A loading path that stays feasible on an interval of
times has rate bounded by headroom over duration: the
exact speed limit imposed by the boundary. -/
theorem loading_speed_limit {S0 rho0 r T : Rat}
    (hT : 0 < T) (hfeas : rho0 + r * T ≤ S0) :
    r ≤ headroom S0 rho0 / T := by
  unfold headroom
  have hmul := Rat.mul_le_mul_of_nonneg_right
    (show r * T ≤ S0 - rho0 by grind)
    (show (0 : Rat) ≤ T by grind)
  have hle : (r * T) / T ≤ (S0 - rho0) / T :=
    div_le_div_of_cross hT hT (by grind)
  grind

theorem loading_speed_limit_sharp {S0 rho0 T : Rat}
    (hT : 0 < T) (_h : rho0 ≤ S0) :
    rho0 + (headroom S0 rho0 / T) * T = S0 := by
  unfold headroom; grind

/-- Two-sided path: linear interpolation between two
feasible densities never crosses the boundary. -/
theorem interpolation_stays_feasible {S0 a b t : Rat}
    (ha : 0 ≤ a ∧ a ≤ S0) (hb : 0 ≤ b ∧ b ≤ S0)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ p, Prepared S0 (t * a + (1 - t) * b) p := by
  apply feasibility_characterization.mpr
  constructor
  · have h1 := Rat.mul_nonneg ht0 ha.1
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 1 - t) hb.1
    grind
  · have h1 : t * a ≤ t * S0 :=
      Rat.mul_le_mul_of_nonneg_left ha.2 ht0
    have h2 : (1 - t) * b ≤ (1 - t) * S0 :=
      Rat.mul_le_mul_of_nonneg_left hb.2 (by grind)
    grind

end

end LeanPool.CriticalDensity
