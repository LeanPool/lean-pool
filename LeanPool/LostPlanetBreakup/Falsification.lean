/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic
public import LeanPool.LostPlanetBreakup.Evolution
public import LeanPool.LostPlanetBreakup.Attainment
public import LeanPool.LostPlanetBreakup.Regimes

/-! # Falsification kill criteria and capstone

Candidate model only. Claims only what Lean proves.
No added numbers. Each kill criterion is a proved
impossibility in the model, stated so an observation
matching it kills the candidate with no refit: breakup
by distance alone, margin sign on the wrong side of
threshold, intact mass rising without a source, shed
mass falling, finite complete breakup at positive
retention, fragment mass not conserved, pieces growing
under splitting, flux rising outward, or distance
recovered from breakup readout alone. -/

namespace LeanPool.LostPlanetBreakup

public section

/-! ## Main: kill criteria -/

/-- Main declaration: falsification kill criteria.
Every listed observation is impossible in the model:
tide-bound near but tide-unbound far; negative margin
below threshold or positive margin above it; intact
mass rising or shed mass falling across a shedding
step; intact mass zero at a positive finite step from
positive start and retention; fragment count times
piece mass different from the total; piece mass rising
across a split; flux rising outward; distance recovered
from readout alone. Any one kills the candidate. -/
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
          ∀ d : Rat, f (readout g H sigma s x q t) = d := by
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
    distance_identifiability_obstruction g H sigma s x q t⟩

/-- Main declaration: capstone. A lost planet pushed
farther out is protected from its sun, not broken by
it: tide, flux, and solar gravity fall and tidal margin
rises with distance. Breakup in the candidate is a
hesitance width crossing the exact threshold, attained
in finite steps under positive drift and never under
zero drift from below threshold. Shedding conserves
mass, attains every tolerance, and never finishes in
finite steps at positive retention. Inward-rising
activity has the comet-channel sign, opposite to
far-loss breakup. Margin identifies width exactly and
readout cannot identify distance. Candidate only;
whether any comet or meteor is a dead planet fragment
is not claimed and remains open. -/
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
          ∀ dist : Rat, f (readout g H s0 s x q t) = dist := by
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
    distance_identifiability_obstruction g H s0 s x q t⟩

end

end LeanPool.LostPlanetBreakup
