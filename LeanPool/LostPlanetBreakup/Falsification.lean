/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Regimes

/-! # Consistency tests for the prescribed formulas

The tests concern the tidal margin at fixed inputs, the width margin,
geometric retention, and the specified fragment cascade. The observed
pair of width margin and retained mass cannot distinguish positive
distances when the other inputs are held fixed.
-/

namespace LeanPool.LostPlanetBreakup

public section

/-! ## Main: kill criteria -/

/-- Incompatible signs, mass changes, and distance recovery for the specified model. -/
theorem falsification_kill_criteria
    {g G M L R H sigma s x q a b : Rat} (hG : 0 < G)
    (hM : 0 < M) (hL : 0 < L) (hR : 0 < R) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hstress : 0 < s) (hx : 0 < x)
    (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hab : a < b)
    (t : Nat) (ht : 0 < t) :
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
          ∀ d : Rat, 0 < d → f (distanceReadout g H sigma s x q t d) = d := by
  have hmargin : tidalMargin g G M R a
      < tidalMargin g G M R b :=
    tidalMargin_mono hG hM hR ha hab
  have hpos : 0 < margin g H sigma s
      ↔ sigma < sigmaStar g H s :=
    margin_pos_iff hH hs hstress
  have hneg : margin g H sigma s < 0
      ↔ sigmaStar g H s < sigma :=
    margin_neg_iff hH hs hstress
  have hintact := intact_strict_step hx hq0 hq1 t
  have hshed := shed_mono_step (by grind : 0 ≤ x)
    (by grind : 0 ≤ q) (by grind : q ≤ 1) t
  have hzero : intact x q t ≠ 0 := by
    intro hz
    have h := (intact_eq_zero_iff ht).mp hz
    cases h with
    | inl h1 => grind
    | inr h1 => grind
  have hpiece := pieceMass_strict_step hx t
  have hflux := solarFlux_anti hL ha hab
  refine ⟨fun h => by grind, fun h => by
      have := hpos.mpr h.1; grind, fun h => by
      have := hneg.mpr h.1; grind,
    fun h => by grind, fun h => by grind, hzero,
    frag_total x t, fun h => by grind,
    fun h => by grind,
    (positive_distance_identifiability_obstruction g H sigma s x q t
      ha (by grind : 0 < b) (by grind : a ≠ b)).2⟩

/-- Combined consequences of the tidal, width, retention, and observation formulas. -/
theorem capstone_lost_planet_breakup
    {g G M L R H s0 d s x q a b eps : Rat} (hg : 0 < g)
    (hG : 0 < G) (hM : 0 < M) (hL : 0 < L) (hR : 0 < R)
    (hH : 0 < H) (hs0 : 0 ≤ s0) (hd : 0 < d)
    (hstress : 0 < s) (hx : 0 < x) (hq0 : 0 < q)
    (hq1 : q < 1) (ha : 0 < a) (hab : a < b)
    (heps : 0 < eps) (t : Nat) (ht : 0 < t) :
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
          ∀ dist : Rat, 0 < dist → f (distanceReadout g H s0 s x q t dist) = dist := by
  have hzero : intact x q t ≠ 0 := by
    intro hz
    have h := (intact_eq_zero_iff ht).mp hz
    cases h with
    | inl h1 => grind
    | inr h1 => grind
  exact ⟨solarTide_anti hG hM hR ha hab,
    solarFlux_anti hL ha hab,
    tidalMargin_mono hG hM hR ha hab,
    margin_eventually_neg hH hs0 hd hstress,
    fun hle n => no_breakup_zero_drift hH hs0 hstress hle n,
    shed_add_intact x q t,
    intact_eventually_lt hx (by grind) hq1 heps,
    hzero,
    frag_total x t,
    flux_ratio_gt_one hL ha hab,
    sigma_eq_of_margin hg hH hs0,
    (positive_distance_identifiability_obstruction g H s0 s x q t
      ha (by grind : 0 < b) (by grind : a ≠ b)).2⟩

end

end LeanPool.LostPlanetBreakup
