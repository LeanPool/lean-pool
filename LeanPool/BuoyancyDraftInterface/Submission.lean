/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module
meta import LeanPoolLinters.Challenge
public import LeanPool.BuoyancyDraftInterface.Attainment
public import LeanPool.BuoyancyDraftInterface.Basic
public import LeanPool.BuoyancyDraftInterface.Evolution
public import LeanPool.BuoyancyDraftInterface.Falsification
public import LeanPool.BuoyancyDraftInterface.Interval
public import LeanPool.BuoyancyDraftInterface.Regimes

/-! # Buoyancy draft exercises -/

open LeanPool.BuoyancyDraftInterface
open LeanPool.PreparedStability

challenge_pair

public theorem buoyancy_profile_exact_challenge :
    ∀ {a c f H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0 < f) (_hH : 0 < H) (_hs0 : 0 ≤
      sigma) (_hsH : sigma ≤ H) (_h1 : a < f) (_h2 : f < c) (_hlt : sigma < critWidth a c f H), 0
      < massPerArea a c H sigma ∧ 0 < draft a c f H sigma ∧ draft a c f H sigma < H ∧ 0 <
      freeboard a c f H sigma ∧ 0 < reserve a c f H sigma ∧ f * draft a c f H sigma = massPerArea
      a c H sigma ∧ meanDensity a c H sigma < f ∧ widthOfMass a c H (massPerArea a c H sigma) =
      sigma ∧ imbalance a c f H sigma (draft a c f H sigma) = 0 ∧ 0 < critWidth a c f H ∧
      critWidth a c f H < H :=
  buoyancy_profile_exact

public theorem derived_draft_law_challenge :
    ∀ {a c f H sigma d lam : Rat} (_hf : f ≠ 0) (_hH : H ≠ 0) (_hca : c ≠ a), (f * d = massPerArea
      a c H sigma ↔ d = draft a c f H sigma) ∧ massPerArea a c H sigma = a * H + (c - a) * sigma ∧
      meanDensity a c H sigma = a + (c - a) * sigma / H ∧ imbalance a c f H sigma d = f * (draft a
      c f H sigma - d) ∧ draftStep a c f H sigma lam (draft a c f H sigma) = draft a c f H sigma ∧
      draftStep a c f H sigma lam d - draft a c f H sigma = (1 - lam) * (d - draft a c f H sigma)
      ∧ imbalance a c f H sigma (draftStep a c f H sigma lam d) = (1 - lam) * imbalance a c f H
      sigma d ∧ draftStep a c f H sigma 1 d = draft a c f H sigma ∧ widthOfMass a c H (massPerArea
      a c H sigma) = sigma ∧ draft a c f H (critWidth a c f H) = H :=
  derived_draft_law

public theorem threshold_regime_exact_challenge :
    ∀ {a c f H sigma : Rat} (_hf : 0 < f) (_hca : a < c), (draft a c f H sigma < H ↔ sigma <
      critWidth a c f H) ∧ (H < draft a c f H sigma ↔ critWidth a c f H < sigma) ∧ (draft a c f H
      sigma = H ↔ sigma = critWidth a c f H) ∧ (0 < reserve a c f H sigma ↔ sigma < critWidth a c
      f H) ∧ (reserve a c f H sigma < 0 ↔ critWidth a c f H < sigma) ∧ (0 < freeboard a c f H
      sigma ↔ sigma < critWidth a c f H) ∧ draft a c f H (critWidth a c f H) = H :=
  threshold_regime_exact

public theorem width_flips_float_challenge :
    ∀ {a c f H s1 s2 : Rat} (_hf : 0 < f) (_hH : 0 < H) (_h1 : a < f) (_h2 : f < c) (_hlt1 : s1 <
      critWidth a c f H) (_hlt2 : critWidth a c f H < s2), draft a c f H s1 < H ∧ H < draft a c f
      H s2 ∧ 0 < reserve a c f H s1 ∧ reserve a c f H s2 < 0 ∧ f * draft a c f H s1 = massPerArea
      a c H s1 ∧ f * draft a c f H s2 = massPerArea a c H s2 ∧ 0 < critWidth a c f H ∧ critWidth a
      c f H < H :=
  width_flips_float

public theorem cross_readout_consistency_challenge :
    ∀ {a c f1 f2 H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf1 : 0 < f1) (_hf2 : 0 < f2) (_hH :
      0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_hca : c ≠ a), f1 * draft a c f1 H sigma = f2
      * draft a c f2 H sigma ∧ widthOfDraft a c f1 H (draft a c f1 H sigma) = sigma ∧ widthOfDraft
      a c f2 H (draft a c f2 H sigma) = sigma ∧ (f1 < f2 → draft a c f2 H sigma < draft a c f1 H
      sigma) ∧ reserve a c f2 H sigma - reserve a c f1 H sigma = (f2 - f1) * H ∧ meanDensity a c H
      sigma = f1 * draft a c f1 H sigma / H :=
  cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {a c f H s1 s2 : Rat} (_hf : f ≠ 0) (_hH : H ≠ 0) (_hca : c ≠ a), (massPerArea a c H s1 =
      massPerArea a c H s2 → s1 = s2) ∧ (draft a c f H s1 = draft a c f H s2 → s1 = s2) ∧
      (freeboard a c f H s1 = freeboard a c f H s2 → s1 = s2) ∧ (reserve a c f H s1 = reserve a c
      f H s2 → s1 = s2) ∧ (meanDensity a c H s1 = meanDensity a c H s2 → s1 = s2) ∧ widthOfMass a
      c H (massPerArea a c H s1) = s1 ∧ widthOfDraft a c f H (draft a c f H s1) = s1 :=
  width_identification

public theorem interval_readout_bounds_challenge :
    ∀ {a c f H sigma lo hi : Rat} (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H) (_hs0 : 0 ≤ sigma)
      (_hsH : sigma ≤ H) (_hlo : lo ≤ draft a c f H sigma) (_hhi : draft a c f H sigma ≤ hi),
      widthLo a c f H lo ≤ sigma ∧ sigma ≤ widthHi a c f H hi ∧ lo ≤ draft a c f H (widthLo a c f
      H lo) ∧ draft a c f H (widthLo a c f H lo) ≤ hi ∧ lo ≤ draft a c f H (widthHi a c f H hi) ∧
      draft a c f H (widthHi a c f H hi) ≤ hi ∧ (∀ w : Rat, widthLo a c f H lo ≤ w → w ≤ widthHi a
      c f H hi → lo ≤ draft a c f H w ∧ draft a c f H w ≤ hi ∧ 0 ≤ w ∧ w ≤ H) :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {a c f H s1 s2 : Rat} (_hf : 0 < f) (_hca : a < c) (_h : s1 ≤ s2), draft a c f H s1 ≤ draft
      a c f H s2 ∧ massPerArea a c H s1 ≤ massPerArea a c H s2 ∧ reserve a c f H s2 ≤ reserve a c
      f H s1 ∧ freeboard a c f H s2 ≤ freeboard a c f H s1 ∧ (s2 < critWidth a c f H → draft a c f
      H s2 < H) ∧ (critWidth a c f H < s1 → H < draft a c f H s1) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {a c f H sigma lo1 hi1 lo2 hi2 : Rat} (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H) (_hs0 : 0 ≤
      sigma) (_hsH : sigma ≤ H) (_hlo1 : lo1 ≤ draft a c f H sigma) (_hhi1 : draft a c f H sigma ≤
      hi1) (_hlo2 : lo2 ≤ draft a c f H sigma) (_hhi2 : draft a c f H sigma ≤ hi2), max (widthLo a
      c f H lo1) (widthLo a c f H lo2) ≤ sigma ∧ sigma ≤ min (widthHi a c f H hi1) (widthHi a c f
      H hi2) ∧ max (widthLo a c f H lo1) (widthLo a c f H lo2) ≤ min (widthHi a c f H hi1)
      (widthHi a c f H hi2) ∧ ¬ (widthHi a c f H hi1 < widthLo a c f H lo2) ∧ ¬ (widthHi a c f H
      hi2 < widthLo a c f H lo1) :=
  interval_common_width

public theorem draft_evolution_challenge :
    ∀ {a c f H sigma lam d0 : Rat} (_hf : f ≠ 0), (∀ n : Nat, draftAt a c f H sigma lam d0 n -
      draft a c f H sigma = (1 - lam) ^ n * (d0 - draft a c f H sigma)) ∧ (∀ n : Nat, imbalance a
      c f H sigma (draftAt a c f H sigma lam d0 n) = (1 - lam) ^ n * imbalance a c f H sigma d0) ∧
      (∀ n : Nat, draftAt a c f H sigma lam (draft a c f H sigma) n = draft a c f H sigma) ∧ (∀ n
      : Nat, draftAt a c f H sigma 0 d0 n = d0) ∧ (∀ n : Nat, 1 ≤ n → draftAt a c f H sigma 1 d0 n
      = draft a c f H sigma) ∧ (∀ n : Nat, draftAt a c f H sigma lam d0 n = (relaxIter lam n (d0,
      2 * draft a c f H sigma - d0)).1) ∧ (∀ n : Nat, draftAt a c f H sigma 2 d0 (n + 2) = draftAt
      a c f H sigma 2 d0 n) ∧ draftAt a c f H sigma 2 d0 1 = 2 * draft a c f H sigma - d0 :=
  draft_evolution

public theorem direction_evolution_challenge :
    ∀ {a c f H sigma lam d0 s0 delta : Rat} (_hf : 0 < f) (_hca : a < c) (_hd : 0 < delta), (0 ≤
      lam → lam ≤ 1 → ∀ n : Nat, d0 ≤ draft a c f H sigma → d0 ≤ draftAt a c f H sigma lam d0 n ∧
      draftAt a c f H sigma lam d0 n ≤ draft a c f H sigma) ∧ (0 ≤ lam → lam ≤ 1 → ∀ n : Nat,
      draft a c f H sigma ≤ d0 → draft a c f H sigma ≤ draftAt a c f H sigma lam d0 n ∧ draftAt a
      c f H sigma lam d0 n ≤ d0) ∧ (∃ n : Nat, critWidth a c f H < widthRamp s0 delta n) ∧ (∀ m n
      : Nat, m ≤ n → critWidth a c f H < widthRamp s0 delta m → critWidth a c f H < widthRamp s0
      delta n) ∧ (1 < lam → d0 < draft a c f H sigma → draft a c f H sigma < draftStep a c f H
      sigma lam d0) ∧ (lam < 0 → d0 < draft a c f H sigma → draftStep a c f H sigma lam d0 < d0) ∧
      (∃ n : Nat, critWidth a c f H < widthRamp s0 delta n ∧ H < draft a c f H (widthRamp s0 delta
      n) ∧ ∀ m : Nat, n ≤ m → H < draft a c f H (widthRamp s0 delta m)) :=
  direction_evolution

public theorem accumulation_exact_challenge :
    ∀ {a c f H sigma lam d0 s0 delta : Rat} (_hf : f ≠ 0) (_hlam : lam ≠ 0), (∀ n : Nat, accDraft
      a c f H sigma lam d0 n = n * draft a c f H sigma + (d0 - draft a c f H sigma) * (1 - (1 -
      lam) ^ n) / lam) ∧ (∀ n : Nat, accImbalance a c f H sigma lam d0 n = imbalance a c f H sigma
      d0 * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat, accWidth s0 delta n = n * s0 + delta * ((n :
      Rat) * ((n : Rat) - 1) / 2)) ∧ (∀ n : Nat, accDraft a c f H sigma lam d0 (n + 1) = accDraft
      a c f H sigma lam d0 n + draftAt a c f H sigma lam d0 n) ∧ (∀ n : Nat, geomSum (1 - lam) n =
      (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat, accDraft a c f H sigma lam d0 n = n * draft a c f H
      sigma + (d0 - draft a c f H sigma) * geomSum (1 - lam) n) ∧ (∀ n : Nat, accImbalance a c f H
      sigma lam d0 n = imbalance a c f H sigma d0 * geomSum (1 - lam) n) :=
  accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {a c f H eps : Rat} (_hf : 0 < f) (_hca : a < c) (_heps : 0 < eps), (∃ sigma : Rat, eps <
      draft a c f H sigma) ∧ (∃ sigma : Rat, reserve a c f H sigma < -eps) ∧ (∃ sigma : Rat, 0 <
      sigma ∧ draft a c f H sigma < draft a c f H 0 + eps) ∧ (∃ sigma : Rat, eps < freeboard a c f
      H sigma) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {a c f H sigma lam d0 : Rat} (_hf : f ≠ 0), ((∀ n : Nat, 1 ≤ n → draftAt a c f H sigma lam
      d0 n = draft a c f H sigma) ↔ (lam = 1 ∨ d0 = draft a c f H sigma)) ∧ draftAt a c f H sigma
      lam d0 0 = d0 ∧ (lam ≠ 1 → d0 ≠ draft a c f H sigma → ∀ n : Nat, draftAt a c f H sigma lam
      d0 n ≠ draft a c f H sigma) :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {a c f H t : Rat} (_hf : f ≠ 0) (_hca : c ≠ a), (∃ sigma : Rat, draft a c f H sigma = t ∧ ∀
      y : Rat, draft a c f H y = t → y = sigma) ∧ (∃ sigma : Rat, massPerArea a c H sigma = t ∧ ∀
      y : Rat, massPerArea a c H y = t → y = sigma) ∧ (∃ sigma : Rat, reserve a c f H sigma = t ∧
      ∀ y : Rat, reserve a c f H y = t → y = sigma) ∧ (∃ sigma : Rat, freeboard a c f H sigma = t
      ∧ ∀ y : Rat, freeboard a c f H y = t → y = sigma) :=
  driven_attainment

public theorem admissible_regimes_challenge :
    ∀ {a c f H sigma : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0 < f) (_hH : 0 < H) (_hs0 : 0 ≤
      sigma) (_hsH : sigma ≤ H), (a ≤ c → a * H ≤ massPerArea a c H sigma ∧ massPerArea a c H
      sigma ≤ c * H) ∧ (c ≤ a → c * H ≤ massPerArea a c H sigma ∧ massPerArea a c H sigma ≤ a * H)
      ∧ (a < f → c ≤ f → sigma < H → draft a c f H sigma < H) ∧ (f ≤ a → f ≤ c → H ≤ draft a c f H
      sigma) ∧ (c < f → f < a → critWidth a c f H < sigma → draft a c f H sigma < H) ∧ (c < f → f
      < a → sigma < critWidth a c f H → H < draft a c f H sigma) ∧ (sigma = 0 → draft a c f H
      sigma = a * H / f) ∧ (sigma = H → draft a c f H sigma = c * H / f) ∧ (∀ d : Rat, (0 : Rat) *
      d ≠ massPerArea a c H sigma) :=
  admissible_regimes

public theorem scaling_regimes_challenge :
    ∀ {a c f H sigma k : Rat} (_hk : k ≠ 0) (_hf : f ≠ 0) (_hH : H ≠ 0), massPerArea (k * a) (k *
      c) H sigma = k * massPerArea a c H sigma ∧ draft (k * a) (k * c) (k * f) H sigma = draft a c
      f H sigma ∧ critWidth (k * a) (k * c) (k * f) H = critWidth a c f H ∧ massPerArea a c (k *
      H) (k * sigma) = k * massPerArea a c H sigma ∧ draft a c f (k * H) (k * sigma) = k * draft a
      c f H sigma ∧ critWidth a c f (k * H) = k * critWidth a c f H ∧ meanDensity (k * a) (k * c)
      H sigma = k * meanDensity a c H sigma ∧ draft a c (k * f) H sigma = draft a c f H sigma / k
      :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ g : Rat → Rat, ∀ a c f H sigma : Rat, 0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma → sigma ≤
      H → g (draft a c f H sigma) = sigma) ∧ (¬ ∃ g : Rat → Rat, ∀ a c H sigma : Rat, 0 < a → 0 <
      c → 0 < H → 0 ≤ sigma → sigma ≤ H → g (massPerArea a c H sigma) = sigma) ∧ (¬ ∃ g : Rat →
      Rat, ∀ a c f H sigma : Rat, 0 < a → 0 < c → 0 < f → 0 < H → 0 ≤ sigma → sigma ≤ H → g
      (reserve a c f H sigma) = sigma) ∧ draft 1 2 3 2 1 = draft 1 3 3 2 (1 / 2) :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {a c f H sigma : Rat} (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H), (critWidth a c f H < sigma
      → ¬ draft a c f H sigma < H) ∧ (sigma < critWidth a c f H → ¬ H < draft a c f H sigma) ∧ ¬
      (0 < massPerArea a c H sigma ∧ draft a c f H sigma ≤ 0) ∧ (widthOfMass a c H (massPerArea a
      c H sigma) ≠ sigma → False) ∧ (∀ lo1 hi1 lo2 hi2 : Rat, lo1 ≤ draft a c f H sigma → draft a
      c f H sigma ≤ hi1 → lo2 ≤ draft a c f H sigma → draft a c f H sigma ≤ hi2 → 0 ≤ sigma →
      sigma ≤ H → ¬ (widthHi a c f H hi1 < widthLo a c f H lo2)) :=
  falsification_kill_criteria

public theorem capstone_buoyancy_draft_challenge :
    ∀ {a c f H sigma lam d0 : Rat} (_ha : 0 < a) (_hc : 0 < c) (_hf : 0 < f) (_hH : 0 < H) (_hs0 :
      0 ≤ sigma) (_hsH : sigma ≤ H) (_h1 : a < f) (_h2 : f < c) (_hlt : sigma < critWidth a c f
      H), draft a c f H sigma < H ∧ f * draft a c f H sigma = massPerArea a c H sigma ∧ draft a c
      f H (critWidth a c f H) = H ∧ (∀ n : Nat, draftAt a c f H sigma lam d0 n - draft a c f H
      sigma = (1 - lam) ^ n * (d0 - draft a c f H sigma)) ∧ draftStep a c f H sigma 1 d0 = draft a
      c f H sigma ∧ widthOfMass a c H (massPerArea a c H sigma) = sigma ∧ meanDensity a c H sigma
      < f ∧ draft 1 2 3 2 1 = draft 1 3 3 2 (1 / 2) :=
  capstone_buoyancy_draft

public theorem physical_draft_target_iff_challenge :
    ∀ {a c f H target : Rat} (_fluidPositive : 0 < f) (_denserLayer : a < c),
    (∃! sigma : Rat, 0 ≤ sigma ∧ sigma ≤ H ∧
      0 ≤ draft a c f H sigma ∧ draft a c f H sigma ≤ H ∧
      draft a c f H sigma = target) ↔
    0 ≤ target ∧ target ≤ H ∧ draft a c f H 0 ≤ target ∧ target ≤ draft a c f H H :=
  physical_draft_target_iff

public theorem tapered_equilibrium_iff_challenge :
    ∀ {area gradient fluid height load : ℝ} (_areaPositive : 0 < area)
    (_gradientPositive : 0 < gradient) (_fluidPositive : 0 < fluid)
    (_heightNonnegative : 0 ≤ height),
    (∃! depth : ℝ, depth ∈ Set.Icc 0 height ∧ displacedMass area gradient fluid depth = load) ↔
      0 ≤ load ∧ load ≤ displacedMass area gradient fluid height :=
  tapered_equilibrium_iff
