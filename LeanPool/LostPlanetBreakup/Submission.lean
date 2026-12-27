/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.DistanceInference
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Falsification
public import LeanPool.LostPlanetBreakup.Regimes

/-! # Exercises for the prescribed tidal and shedding model -/

challenge_pair

open LeanPool.LostPlanetBreakup

public theorem known_distance_relations_challenge :
    ∀ {G M m L R a b : Rat} (_hG : 0 < G) (_hM : 0 < M) (_hm : 0 < m) (_hL : 0 < L) (_hR : 0 < R)
      (_ha : 0 < a) (_hb : 0 < b),
      solarTide G M R a
        = 2 * (R / a) * solarGravity G M a
      ∧ escapeSq G m R = 2 * selfGravity G m R * R
      ∧ 0 < solarGravity G M a
      ∧ 0 < solarTide G M R a
      ∧ 0 < solarFlux L a
      ∧ 0 < selfGravity G m R
      ∧ 0 < escapeSq G m R
      ∧ solarGravity G M b / solarGravity G M a
          = (a * a) / (b * b)
      ∧ solarFlux L b / solarFlux L a = (a * a) / (b * b)
      ∧ solarTide G M R b / solarTide G M R a
          = (a * a * a) / (b * b * b) := known_distance_relations

public theorem distance_alone_stabilizes_challenge :
    ∀ {g G M L R a b : Rat} (_hG : 0 < G) (_hM : 0 < M) (_hL : 0 < L) (_hR : 0 < R) (_ha : 0 < a)
      (_hab : a < b),
      solarGravity G M b < solarGravity G M a
      ∧ solarTide G M R b < solarTide G M R a
      ∧ solarFlux L b < solarFlux L a
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ (0 < tidalMargin g G M R a
          → 0 < tidalMargin g G M R b)
      ∧ (tidalMargin g G M R b ≤ 0
          → tidalMargin g G M R a < 0) := distance_alone_stabilizes

public theorem hesitance_breakup_threshold_challenge :
    ∀ {g H sigma s : Rat} (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hstress : 0 < s),
      margin g H sigma s
        = s * (sigmaStar g H s - sigma) / (H + sigma)
      ∧ (0 < margin g H sigma s
          ↔ sigma < sigmaStar g H s)
      ∧ (margin g H sigma s = 0
          ↔ sigma = sigmaStar g H s)
      ∧ (margin g H sigma s < 0
          ↔ sigmaStar g H s < sigma)
      ∧ (0 < sigmaStar g H s ↔ s < g)
      ∧ (effGravity g H sigma < g ↔ 0 < sigma)
      ∧ effGravity g H sigma ≤ g
      ∧ yStar H sigma + delta H sigma = 1 := hesitance_breakup_threshold

public theorem push_out_evolution_challenge :
    ∀ {g G M L R a p : Rat} (_hG : 0 < G) (_hM : 0 < M) (_hR : 0 < R) (_ha : 0 < a) (_hp : 1 < p)
      (t : Nat),
      pushA a p 0 = a
      ∧ pushA a p (t + 1) = p * pushA a p t
      ∧ a ≤ pushA a p t
      ∧ pushA a p t < pushA a p (t + 1)
      ∧ solarGravity G M (pushA a p t)
          = solarGravity G M a / powR (p * p) t
      ∧ solarFlux L (pushA a p t)
          = solarFlux L a / powR (p * p) t
      ∧ solarTide G M R (pushA a p t)
          = solarTide G M R a / powR (p * p * p) t
      ∧ tidalMargin g G M R (pushA a p t)
          < tidalMargin g G M R (pushA a p (t + 1)) := push_out_evolution

public theorem sigma_drift_evolution_challenge :
    ∀ {g H s0 d s : Rat} (_hg : 0 < g) (_hH : 0 < H) (_hs0 : 0 ≤ s0) (_hd : 0 < d) (t m n : Nat),
      sigmaAt s0 d 0 = s0
      ∧ sigmaAt s0 d (t + 1) = sigmaAt s0 d t + d
      ∧ s0 ≤ sigmaAt s0 d t
      ∧ sigmaAt s0 d t < sigmaAt s0 d (t + 1)
      ∧ sigmaAt s0 d (m + n)
          = sigmaAt (sigmaAt s0 d m) d n
      ∧ margin g H (sigmaAt s0 d (t + 1)) s
          < margin g H (sigmaAt s0 d t) s := sigma_drift_evolution

public theorem intact_mass_shedding_evolution_challenge :
    ∀ {x q : Rat} (_hx : 0 < x) (_hq0 : 0 < q) (_hq1 : q < 1) (t m n : Nat),
      intact x q 0 = x
      ∧ intact x q (t + 1) = q * intact x q t
      ∧ 0 < intact x q t
      ∧ intact x q t ≤ x
      ∧ intact x q (t + 1) < intact x q t
      ∧ shed x q t + intact x q t = x
      ∧ 0 ≤ shed x q t
      ∧ shed x q t ≤ shed x q (t + 1)
      ∧ shed x q (t + 1) - shed x q t
          = (1 - q) * intact x q t
      ∧ sumR (fun k => (1 - q) * intact x q k) t
          = shed x q t
      ∧ intact x q (m + n) = intact (intact x q m) q n := intact_mass_shedding_evolution

public theorem fragment_cascade_conservation_challenge :
    ∀ {M : Rat} (_hM : 0 < M) (t : Nat),
      fragCount 0 = 1
      ∧ fragCount (t + 1) = 2 * fragCount t
      ∧ 1 ≤ fragCount t
      ∧ pieceMass M 0 = M
      ∧ pieceMass M (t + 1) = pieceMass M t / 2
      ∧ 0 < pieceMass M t
      ∧ pieceMass M t ≤ M
      ∧ pieceMass M (t + 1) < pieceMass M t
      ∧ fragCount t * pieceMass M t = M := fragment_cascade_conservation

public theorem threshold_linked_shedding_challenge :
    ∀ {g H s0 d s x q : Rat} (_hg : 0 < g) (_hH : 0 < H) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d) (_hstress : 0 < s) (_hx : 0 < x) (_hq0 : 0 < q) (_hq1 : q < 1),
    let marginAt := fun t => margin g H (sigmaAt s0 d t) s
    (∀ t : Nat, thresholdShed x q marginAt t + thresholdIntact x q marginAt t = x
      ∧ 0 < thresholdIntact x q marginAt t
      ∧ (thresholdShed x q marginAt t < thresholdShed x q marginAt (t + 1)
        ↔ sigmaStar g H s < sigmaAt s0 d t))
    ∧ (s0 ≤ sigmaStar g H s → ∀ t : Nat,
        thresholdShed x q (fun n => margin g H (sigmaAt s0 0 n) s) t = 0)
    ∧ (∃ start : Nat, marginAt start < 0 ∧ ∀ n : Nat,
        thresholdIntact x q marginAt (start + n) =
          intact (thresholdIntact x q marginAt start) q n)
    ∧ (∀ eps : Rat, 0 < eps → ∃ t : Nat, thresholdIntact x q marginAt t < eps) :=
  threshold_linked_shedding

public theorem driven_attainment_challenge :
    ∀ {s0 sigmaTarget x intactTarget a distTarget : Rat} (_hx : 0 < x) (_ht0 : 0 ≤ intactTarget)
      (_ht1 : intactTarget ≤ x) (_ha : 0 < a) (_hdt : 0 < distTarget),
      (∃ d : Rat, sigmaAt s0 d 1 = sigmaTarget
      ∧ ∀ d' : Rat, sigmaAt s0 d' 1 = sigmaTarget → d' = d)
      ∧ (∃ q : Rat, 0 ≤ q ∧ q ≤ 1
          ∧ intact x q 1 = intactTarget
          ∧ ∀ q' : Rat, intact x q' 1 = intactTarget
              → q' = q)
      ∧ (∃ p : Rat, 0 < p ∧ pushA a p 1 = distTarget
          ∧ ∀ p' : Rat, pushA a p' 1 = distTarget
              → p' = p) := driven_attainment

public theorem retention_comparison_challenge :
    ∀ {g H s1 s2 s x q1 q2 : Rat} (_hg : 0 < g) (_hH : 0 < H) (_hs1 : 0 ≤ s1) (_h12s : s1 < s2)
      (_hx : 0 < x) (_hq1 : 0 < q1) (_h12q : q1 < q2) {t : Nat} (_ht : 0 < t),
      intact x q1 t < intact x q2 t
      ∧ shed x q2 t < shed x q1 t
      ∧ effGravity g H s2 < effGravity g H s1
      ∧ margin g H s2 s < margin g H s1 s := retention_comparison

public theorem positive_distance_identifiability_obstruction_challenge :
    ∀ (g H sigma s x q : Rat) (t : Nat) {a b : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hne : a ≠ b),
    distanceReadout g H sigma s x q t a = distanceReadout g H sigma s x q t b
      ∧ ¬ ∃ f : Rat × Rat → Rat,
        ∀ distance : Rat, 0 < distance → f (distanceReadout g H sigma s x q t distance) =
          distance := positive_distance_identifiability_obstruction

public theorem sigma_identification_from_margin_challenge :
    ∀ {g H sigma s1 s2 s : Rat} (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hs1 : 0 ≤ s1) (_hs2
      : 0 ≤ s2),
      sigma = H * (g / effGravity g H sigma - 1)
      ∧ sigma = H * (g / (margin g H sigma s + s) - 1)
      ∧ (margin g H s1 s = margin g H s2 s → s1 = s2)
      ∧ (effGravity g H s1 = effGravity g H s2
          → s1 = s2)
      ∧ (s1 < s2 → margin g H s2 s < margin g H s1 s) := sigma_identification_from_margin

public theorem falsification_kill_criteria_challenge :
    ∀ {g G M L R H sigma s x q a b : Rat} (_hG : 0 < G) (_hM : 0 < M) (_hL : 0 < L) (_hR : 0 < R)
      (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hstress : 0 < s) (_hx : 0 < x) (_hq0 : 0 < q) (_hq1 :
        q < 1)
      (_ha : 0 < a) (_hab : a < b) (t : Nat) (_ht : 0 < t),
      ¬ (0 < tidalMargin g G M R a
        ∧ tidalMargin g G M R b ≤ 0)
      ∧ ¬ (sigma < sigmaStar g H s
          ∧ margin g H sigma s < 0)
      ∧ ¬ (sigmaStar g H s < sigma
          ∧ 0 < margin g H sigma s)
      ∧ ¬ intact x q t < intact x q (t + 1)
      ∧ ¬ shed x q (t + 1) < shed x q t
      ∧ intact x q t ≠ 0
      ∧ fragCount t * pieceMass x t = x
      ∧ ¬ pieceMass x t < pieceMass x (t + 1)
      ∧ ¬ solarFlux L a < solarFlux L b
      ∧ ¬ ∃ f : Rat × Rat → Rat,
          ∀ d : Rat, 0 < d → f (distanceReadout g H sigma s x q t d) = d :=
            falsification_kill_criteria

public theorem capstone_lost_planet_breakup_challenge :
    ∀ {g G M L R H s0 d s x q a b eps : Rat} (_hg : 0 < g) (_hG : 0 < G) (_hM : 0 < M) (_hL : 0 <
      L) (_hR : 0 < R) (_hH : 0 < H) (_hs0 : 0 ≤ s0) (_hd : 0 < d) (_hstress : 0 < s) (_hx : 0 < x)
      (_hq0 : 0 < q) (_hq1 : q < 1) (_ha : 0 < a) (_hab : a < b) (_heps : 0 < eps) (t : Nat) (_ht :
      0 < t),
      solarTide G M R b < solarTide G M R a
      ∧ solarFlux L b < solarFlux L a
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ (∃ n : Nat, margin g H (sigmaAt s0 d n) s < 0)
      ∧ (s0 ≤ sigmaStar g H s
          → ∀ n : Nat, 0 ≤ margin g H (sigmaAt s0 0 n) s)
      ∧ shed x q t + intact x q t = x
      ∧ (∃ n : Nat, intact x q n < eps)
      ∧ intact x q t ≠ 0
      ∧ fragCount t * pieceMass x t = x
      ∧ 1 < solarFlux L a / solarFlux L b
      ∧ s0 = H * (g / (margin g H s0 s + s) - 1)
      ∧ ¬ ∃ f : Rat × Rat → Rat,
          ∀ dist : Rat, 0 < dist → f (distanceReadout g H s0 s x q t dist) = dist :=
            capstone_lost_planet_breakup

public theorem distance_from_flux_tide_challenge :
    ∀ {G M R L a : Rat} (_hG : 0 < G) (_hM : 0 < M)
      (_hR : 0 < R) (_hL : 0 < L) (_ha : 0 < a),
    a = (2 * G * M * R) * solarFlux L a / (L * solarTide G M R a) :=
  distance_from_flux_tide

public theorem calibrated_flux_tide_feasible_iff_challenge :
    ∀ {G M R L f tide : Rat} (_hG : 0 < G) (_hM : 0 < M)
      (_hR : 0 < R) (_hL : 0 < L) (_hf : 0 < f) (_htide : 0 < tide),
    (∃! a : Rat, 0 < a ∧ solarFlux L a = f ∧ solarTide G M R a = tide) ↔
      L ^ 3 * tide ^ 2 = (2 * G * M * R) ^ 2 * f ^ 3 :=
  calibrated_flux_tide_feasible_iff

public theorem uncalibrated_flux_tide_at_distance_challenge :
    ∀ {G R a f tide : Rat} (_hG : 0 < G) (_hR : 0 < R)
      (_ha : 0 < a) (_hf : 0 < f) (_htide : 0 < tide),
    ∃ L M : Rat, 0 < L ∧ 0 < M ∧ solarFlux L a = f ∧ solarTide G M R a = tide :=
  uncalibrated_flux_tide_at_distance

public theorem push_flux_tide_scale_invariance_challenge :
    ∀ {G M R L a p k : Rat}
      (_ha : 0 < a) (_hp : 0 < p) (_hk : 0 < k) (t : Nat),
    solarFlux (k ^ 2 * L) (pushA (k * a) p t) = solarFlux L (pushA a p t) ∧
    solarTide G (k ^ 3 * M) R (pushA (k * a) p t) = solarTide G M R (pushA a p t) :=
  push_flux_tide_scale_invariance

public theorem shifted_flux_tide_parameters_challenge :
    ∀ {G M R L a d : Rat} (_hG : 0 < G) (_hM : 0 < M)
      (_hR : 0 < R) (_hL : 0 < L) (_ha : 0 < a) (_hd : 0 < d),
    let q := fluxTideShiftRatio (solarFlux L a) (solarTide G M R a)
      (solarFlux L (a + d)) (solarTide G M R (a + d))
    1 < q ∧ a = d / (q - 1) ∧ L = solarFlux L a * a ^ 2 ∧
      M = solarTide G M R a * a ^ 3 / (2 * G * R) :=
  shifted_flux_tide_parameters

public theorem shifted_flux_tide_feasible_iff_challenge :
    ∀ {G R d f₀ t₀ f₁ t₁ : Rat}
      (_hG : 0 < G) (_hR : 0 < R) (_hd : 0 < d)
      (_hf₀ : 0 < f₀) (_ht₀ : 0 < t₀) (_ht₁ : 0 < t₁),
    (∃! state : SolarObservationParameters,
      0 < state.distance ∧ 0 < state.luminosity ∧ 0 < state.solarMass ∧
      solarFlux state.luminosity state.distance = f₀ ∧
      solarTide G state.solarMass R state.distance = t₀ ∧
      solarFlux state.luminosity (state.distance + d) = f₁ ∧
      solarTide G state.solarMass R (state.distance + d) = t₁) ↔
    1 < fluxTideShiftRatio f₀ t₀ f₁ t₁ ∧ f₁ * fluxTideShiftRatio f₀ t₀ f₁ t₁ ^ 2 = f₀ :=
  shifted_flux_tide_feasible_iff
