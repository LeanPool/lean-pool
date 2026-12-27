/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BarrierTunneling.ResonanceFlux

/-!
# Barrier tunnelling: identifiability and falsification

Candidate model only. Claims only what Lean proves.

A single transmission measurement cannot tell a thin
barrier with strong per-site decay from a thick
barrier with weak decay: transmission depends on the
product of thickness and decay exponent, and the
tradeoff is proved as an exact identity with distinct
witnesses. That is the identifiability limit of the
declared model, stated as a theorem rather than a
caveat. A second measurement at one more site breaks
it: the ratio of successive transmissions is exactly
`q ^ 2`, independent of thickness, so the decay factor
is recovered from the increment, and at fixed known
thickness the decay factor is unique.

The falsification criteria are the contrapositives of
the model's rigid predictions: transmission must fall
with thickness, successive ratios must be constant,
transmission must not exceed `1`, fluxes must balance,
exact resonance must transmit everything at every
thickness, positive detuning must eventually suppress,
and a heterogeneous barrier must respect its product
bounds. Any one failure, in a system claimed to fit
the declared model, kills that claim. What would not
kill it is also stated: a single small transmission
value, which the tradeoff shows is compatible with
many thicknesses.
-/

namespace LeanPool.BarrierTunneling

public section

/-! ## The thickness-decay tradeoff -/

theorem transmission_pow_decay (q : Rat)
    (m n : Nat) :
    transmission (q ^ m) n = transmission q (m * n) := by
  unfold transmission
  have h : (q ^ m) ^ n = q ^ (m * n) := pow_mul_eq q m n
  rw [h]

theorem amplitude_tradeoff (a0 q : Rat)
    (m n : Nat) :
    amplitude a0 (q ^ m) n = amplitude a0 q (m * n) := by
  unfold amplitude
  rw [pow_mul_eq]

/-- Main: identifiability tradeoff, proved. Replacing
the decay factor `q` by `q ^ m` and keeping `n` sites
gives exactly the transmission of `m * n` sites at
decay `q`; in particular decay `1 / 4` through one
site and decay `1 / 2` through two sites both transmit
exactly `1 / 16`, with different decay factors and
different thicknesses. A single transmission value
therefore determines neither the thickness nor the
per-site decay: only the combined exponent is
observable. The same tradeoff holds for amplitude.
Any inference of thickness from one transmission
measurement smuggles in an assumed decay factor. -/
theorem identifiability_tradeoff (q : Rat)
    (m n : Nat) :
    transmission (q ^ m) n = transmission q (m * n)
      ∧ amplitude 1 (q ^ m) n = amplitude 1 q (m * n)
      ∧ transmission (1 / 4) 1 = 1 / 16
      ∧ transmission (1 / 2) 2 = 1 / 16
      ∧ (1 : Rat) / 4 ≠ 1 / 2
      ∧ (1 : Nat) ≠ 2 := by
  refine ⟨transmission_pow_decay q m n,
    amplitude_tradeoff 1 q m n, ?_, ?_, by grind,
    by omega⟩
  · unfold transmission; grind
  · unfold transmission; grind

/-! ## Identifiability restored by an increment -/

/-- Main: identifiability restored. The ratio of
transmissions at successive thicknesses is exactly
`q ^ 2`, independent of thickness, so one incremental
measurement recovers the per-site power factor; equal
ratios for positive decay factors force the factors
equal; and at any fixed positive thickness, equal
transmissions force equal positive decay factors. Two
measurements, or one measurement at known thickness,
identify what one measurement at unknown thickness
cannot. -/
theorem identifiability_restored {q p : Rat}
    (hq : 0 < q) (hp : 0 < p) (n : Nat) :
    transmission q (n + 1) / transmission q n = q ^ 2
      ∧ (transmission q (n + 1) / transmission q n
          = transmission p (n + 1)
            / transmission p n → q = p)
      ∧ (0 < n → transmission q n = transmission p n
          → q = p) := by
  refine ⟨transmission_ratio hq n, fun h => ?_,
    fun hn h => ?_⟩
  · rw [transmission_ratio hq n,
      transmission_ratio hp n] at h
    exact sq_eq_sq_of_pos hq hp h
  · unfold transmission at h
    have hsq : (q ^ n) ^ 2 = (p ^ n) ^ 2 := h
    have hbase : q ^ n = p ^ n :=
      sq_eq_sq_of_pos (pow_pos_of_pos hq n)
        (pow_pos_of_pos hp n) hsq
    exact pow_eq_base_of_pos hq hp hn hbase

theorem thickness_recovered_at_known_decay
    {q : Rat} (hq0 : 0 < q) (hq1 : q < 1)
    {n m : Nat}
    (h : transmission q n = transmission q m) :
    n = m := by
  by_cases hlt : n < m
  · have := (transmission_strict_anti hq0 hq1 n m).1 hlt
    grind
  · by_cases hgt : m < n
    · have := (transmission_strict_anti hq0 hq1 m n).1 hgt
      grind
    · omega

/-! ## Falsification criteria -/

/-- Main: falsification criteria for the declared
model, as rigid predictions whose failure kills any
claim that a system fits it. Transmission strictly
falls when a site is added; successive transmission
ratios are the constant `q ^ 2` at every thickness;
transmission never exceeds `1` and never reaches `0`
at finite thickness; reflected plus transmitted flux
equals incident flux; exact resonance transmits `1`
at every thickness while positive detuning eventually
suppresses below any target; and a heterogeneous
barrier respects its product bounds. Each clause is a
theorem of the model, so an observation violating the
corresponding clause refutes the model for that
system, with no parameter left to adjust. -/
theorem falsification_criteria {q d incident : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 ≤ d)
    (n : Nat) :
    transmission q (n + 1) < transmission q n
      ∧ transmission q (n + 1) / transmission q n
          = transmission q (n + 2)
            / transmission q (n + 1)
      ∧ transmission q n ≤ 1
      ∧ 0 < transmission q n
      ∧ reflectedFlux incident q n
          + transmittedFlux incident q n = incident
      ∧ (d = 0 → resonantTransmission q n d = 1)
      ∧ (0 < d → ∃ N : Nat,
          resonantTransmission q N d ≤ 1 / 1000)
      ∧ (∀ lo hi : Rat, 0 ≤ lo →
          ∀ factors : List Rat,
            (∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) →
            lo ^ factors.length ≤ prodFactors factors
              ∧ prodFactors factors
                  ≤ hi ^ factors.length) := by
  refine ⟨?_, ?_, ?_, transmission_pos hq0 n,
    flux_balance_lossless n, fun hd0 => ?_,
    fun hdpos => ?_, fun lo hi hlo factors h => ?_⟩
  · exact (transmission_strict_anti hq0 hq1 n
      (n + 1)).1 (by omega)
  · rw [transmission_ratio hq0 n,
      transmission_ratio hq0 (n + 1)]
  · exact (transmission_pow_form hq0 (by grind) n).2.2.2.1
  · exact (resonantTransmission_eq_one_iff hq0 hd n).mpr
      hd0
  · obtain ⟨N, hN⟩ := (resonance_exception hq0 hq1
      (show (0 : Rat) < 1 / 1000 by grind)).2.2 hdpos
    exact ⟨N, hN N (by omega)⟩
  · have hb := heterogeneous_product_bounds hlo
      factors h
    exact ⟨hb.1, hb.2.1⟩

theorem kill_increasing_transmission {q : Rat}
    (hq0 : 0 < q) (hq1 : q < 1) (n : Nat)
    (hobs : transmission q n
      ≤ transmission q (n + 1)) : False := by
  have h := (transmission_strict_anti hq0 hq1 n
    (n + 1)).1 (by omega)
  grind

theorem kill_transmission_above_one {q : Rat}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n : Nat)
    (hobs : 1 < transmission q n) : False := by
  have h := (transmission_pow_form hq0 hq1 n).2.2.2.1
  grind

theorem kill_zero_transmission {q : Rat}
    (hq : q ≠ 0) (n : Nat)
    (hobs : transmission q n = 0) : False :=
  transmission_ne_zero hq n hobs

theorem kill_flux_imbalance {incident q : Rat}
    (n : Nat) {observed : Rat}
    (hobs : reflectedFlux incident q n
        + transmittedFlux incident q n ≠ observed)
    (hclaim : observed = incident) : False := by
  rw [hclaim] at hobs
  exact hobs (flux_balance_lossless n)

theorem kill_exact_resonance_suppressed {q : Rat}
    (hq : 0 < q) (n : Nat)
    (hobs : resonantTransmission q n 0 < 1) : False := by
  have h : resonantTransmission q n 0 = 1 :=
    (resonantTransmission_eq_one_iff hq (by grind) n).mpr
      rfl
  grind

theorem kill_varying_ratio {q : Rat} (hq : 0 < q)
    (n : Nat)
    (hobs : transmission q (n + 1) / transmission q n
      ≠ transmission q (n + 2)
        / transmission q (n + 1)) : False := by
  rw [transmission_ratio hq n,
    transmission_ratio hq (n + 1)] at hobs
  exact hobs rfl

/-! ## Capstone -/

/-- Main: capstone. Evanescent decay through `n`
sites is geometric with transmission `(q ^ 2) ^ n`,
strictly decreasing and multiplicative in thickness;
some least thickness beats any positive target, with
exact thresholds at concrete decay factors; resonance
at zero detuning transmits everything at every
thickness while any positive detuning restores
suppression, with the defeating detuning window
shrinking exponentially; reflected plus transmitted
flux equals incident flux in both the resonant and
amplitude models; a single transmission value cannot
separate thickness from decay, but an incremental
ratio recovers the decay exactly. Candidate declared
model only: `q` and the detuning are inputs, not
derived quantities, and no measured value is claimed. -/
theorem capstone_barrier_tunneling :
    (∀ a0 q : Rat, 0 < a0 → 0 < q → q < 1 →
        ∀ n : Nat, profile a0 q n = amplitude a0 q n)
      ∧ (∀ q : Rat, 0 < q → q < 1 → ∀ n m : Nat,
          n < m → transmission q m < transmission q n)
      ∧ (∀ q eps : Rat, 0 < q → q < 1 → 0 < eps →
          ∃ N : Nat, transmission q N ≤ eps
            ∧ ∀ k : Nat, k < N → eps < transmission q k)
      ∧ (∀ n : Nat,
          transmission (1 / 2) n ≤ 1 / 1000 ↔ 5 ≤ n)
      ∧ (∀ q : Rat, 0 < q → ∀ n : Nat,
          resonantTransmission q n 0 = 1)
      ∧ (∀ q d : Rat, 0 < q → q < 1 → 0 < d →
          ∃ N : Nat,
            resonantTransmission q N d ≤ 1 / 1000)
      ∧ (∀ q d incident : Rat, 0 < q → 0 ≤ d →
          ∀ n : Nat,
            incident * resonantReflection q n d
              + incident * resonantTransmission q n d
              = incident)
      ∧ transmission (1 / 4) 1 = transmission (1 / 2) 2
      ∧ (∀ q : Rat, 0 < q → ∀ n : Nat,
          transmission q (n + 1) / transmission q n
            = q ^ 2) := by
  refine ⟨fun a0 q ha0 hq0 hq1 n =>
      (profile_closed_form ha0 hq0 hq1 n).1,
    fun q hq0 hq1 n m h =>
      (transmission_strict_anti hq0 hq1 n m).1 h,
    fun q eps hq0 hq1 heps => ?_,
    fun n => (exact_thresholds n).1,
    fun q hq n =>
      (resonantTransmission_eq_one_iff hq (by grind)
        n).mpr rfl,
    fun q d hq0 hq1 hd => ?_,
    fun q d incident hq hd n =>
      (flux_balance_resonant hq hd n).2.1,
    by unfold transmission; grind,
    fun q hq n => transmission_ratio hq n⟩
  · obtain ⟨N, hN, _, hmin⟩ :=
      thickness_minimal hq0 hq1 heps
    exact ⟨N, hN, hmin⟩
  · obtain ⟨N, hN⟩ := (resonance_exception hq0 hq1
      (show (0 : Rat) < 1 / 1000 by grind)).2.2 hd
    exact ⟨N, hN N (by omega)⟩

end

end LeanPool.BarrierTunneling
