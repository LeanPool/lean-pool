/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Falsification
public import LeanPool.LostPlanetBreakup.Regimes

open LeanPool.LostPlanetBreakup

challenge_pair


theorem known_distance_relations_challenge :
    ∀ {G M m L R a b : Rat} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m) (hL : 0 < L) (hR : 0 < R) (ha : 0 < a) (hb : 0 < b),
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

theorem distance_alone_stabilizes_challenge :
    ∀ {g G M L R a b : Rat} (hG : 0 < G) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (ha : 0 < a) (hab : a < b),
      solarGravity G M b < solarGravity G M a
      ∧ solarTide G M R b < solarTide G M R a
      ∧ solarFlux L b < solarFlux L a
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ (0 < tidalMargin g G M R a
          → 0 < tidalMargin g G M R b)
      ∧ (tidalMargin g G M R b ≤ 0
          → tidalMargin g G M R a < 0) := distance_alone_stabilizes

theorem hesitance_breakup_threshold_challenge :
    ∀ {g H sigma s : Rat} (hg : 0 < g) (hH : 0 < H) (hs : 0 ≤ sigma) (hstress : 0 < s),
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

theorem push_out_evolution_challenge :
    ∀ {g G M L R a p : Rat} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (ha : 0 < a) (hp : 1 < p) (t : Nat),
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

theorem sigma_drift_evolution_challenge :
    ∀ {g H s0 d s : Rat} (hg : 0 < g) (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 < d) (t m n : Nat),
      sigmaAt s0 d 0 = s0
      ∧ sigmaAt s0 d (t + 1) = sigmaAt s0 d t + d
      ∧ s0 ≤ sigmaAt s0 d t
      ∧ sigmaAt s0 d t < sigmaAt s0 d (t + 1)
      ∧ sigmaAt s0 d (m + n)
          = sigmaAt (sigmaAt s0 d m) d n
      ∧ margin g H (sigmaAt s0 d (t + 1)) s
          < margin g H (sigmaAt s0 d t) s := sigma_drift_evolution

theorem intact_mass_shedding_evolution_challenge :
    ∀ {x q : Rat} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (t m n : Nat),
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

theorem fragment_cascade_conservation_challenge :
    ∀ {M : Rat} (hM : 0 < M) (t : Nat),
      fragCount 0 = 1
      ∧ fragCount (t + 1) = 2 * fragCount t
      ∧ 1 ≤ fragCount t
      ∧ pieceMass M 0 = M
      ∧ pieceMass M (t + 1) = pieceMass M t / 2
      ∧ 0 < pieceMass M t
      ∧ pieceMass M t ≤ M
      ∧ pieceMass M (t + 1) < pieceMass M t
      ∧ fragCount t * pieceMass M t = M := fragment_cascade_conservation

theorem breakup_attainment_challenge :
    ∀ {g H s0 d s x q M eps : Rat} (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 < d) (hstress : 0 < s) (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 < M) (heps : 0 < eps),
      (∃ t : Nat, sigmaStar g H s < sigmaAt s0 d t)
      ∧ (∃ t : Nat, margin g H (sigmaAt s0 d t) s < 0)
      ∧ (s0 ≤ sigmaStar g H s
          → ∀ t : Nat, 0 ≤ margin g H (sigmaAt s0 0 t) s)
      ∧ (∃ t : Nat, intact x q t < eps)
      ∧ (∃ t : Nat, x - shed x q t < eps)
      ∧ (∃ t : Nat, pieceMass M t < eps)
      ∧ (∀ t : Nat, 0 < t → intact x q t ≠ 0) := breakup_attainment

theorem driven_attainment_challenge :
    ∀ {s0 sigmaTarget x intactTarget a distTarget : Rat} (hx : 0 < x) (ht0 : 0 ≤ intactTarget) (ht1 : intactTarget ≤ x) (ha : 0 < a) (hdt : 0 < distTarget),
      (∃ d : Rat, sigmaAt s0 d 1 = sigmaTarget
      ∧ ∀ d' : Rat, sigmaAt s0 d' 1 = sigmaTarget → d' = d)
      ∧ (∃ q : Rat, 0 ≤ q ∧ q ≤ 1
          ∧ intact x q 1 = intactTarget
          ∧ ∀ q' : Rat, intact x q' 1 = intactTarget
              → q' = q)
      ∧ (∃ p : Rat, 0 < p ∧ pushA a p 1 = distTarget
          ∧ ∀ p' : Rat, pushA a p' 1 = distTarget
              → p' = p) := driven_attainment

theorem retention_comparison_challenge :
    ∀ {g H s1 s2 s x q1 q2 : Rat} (hg : 0 < g) (hH : 0 < H) (hs1 : 0 ≤ s1) (h12s : s1 < s2) (hx : 0 < x) (hq1 : 0 < q1) (h12q : q1 < q2) {t : Nat} (ht : 0 < t),
      intact x q1 t < intact x q2 t
      ∧ shed x q2 t < shed x q1 t
      ∧ effGravity g H s2 < effGravity g H s1
      ∧ margin g H s2 s < margin g H s1 s := retention_comparison

theorem comet_channel_sign_distinction_challenge :
    ∀ {g G M L R H sigma s x q a b : Rat} (hG : 0 < G) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (ha : 0 < a) (hab : a < b) (t : Nat),
      solarFlux L b < solarFlux L a
      ∧ solarTide G M R b < solarTide G M R a
      ∧ solarGravity G M b < solarGravity G M a
      ∧ 1 < solarFlux L a / solarFlux L b
      ∧ 1 < solarTide G M R a / solarTide G M R b
      ∧ 1 < solarGravity G M a / solarGravity G M b
      ∧ tidalMargin g G M R a < tidalMargin g G M R b
      ∧ readout g H sigma s x q t
          = readout g H sigma s x q t := comet_channel_sign_distinction

theorem distance_identifiability_obstruction_challenge :
    ∀ (g H sigma s x q : Rat) (t : Nat),
      ¬ ∃ f : Rat × Rat → Rat,
        ∀ a : Rat, f (readout g H sigma s x q t) = a := distance_identifiability_obstruction

theorem sigma_identification_from_margin_challenge :
    ∀ {g H sigma s1 s2 s : Rat} (hg : 0 < g) (hH : 0 < H) (hs : 0 ≤ sigma) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2),
      sigma = H * (g / effGravity g H sigma - 1)
      ∧ sigma = H * (g / (margin g H sigma s + s) - 1)
      ∧ (margin g H s1 s = margin g H s2 s → s1 = s2)
      ∧ (effGravity g H s1 = effGravity g H s2
          → s1 = s2)
      ∧ (s1 < s2 → margin g H s2 s < margin g H s1 s) := sigma_identification_from_margin

theorem falsification_kill_criteria_challenge :
    ∀ {g G M L R H sigma s x q a b : Rat} (hG : 0 < G) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma) (hstress : 0 < s) (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hab : a < b) (t : Nat) (ht : 0 < t),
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
          ∀ d : Rat, f (readout g H sigma s x q t) = d := falsification_kill_criteria

theorem capstone_lost_planet_breakup_challenge :
    ∀ {g G M L R H s0 d s x q a b eps : Rat} (hg : 0 < g) (hG : 0 < G) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 < d) (hstress : 0 < s) (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hab : a < b) (heps : 0 < eps) (t : Nat) (ht : 0 < t),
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
          ∀ dist : Rat, f (readout g H s0 s x q t) = dist := capstone_lost_planet_breakup
