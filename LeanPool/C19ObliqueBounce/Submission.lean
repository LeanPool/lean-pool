/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.C19ObliqueBounce.Basic
public import LeanPool.C19ObliqueBounce.Dispersion
public import LeanPool.C19ObliqueBounce.Falsification
public import LeanPool.C19ObliqueBounce.Impedance
public import LeanPool.C19ObliqueBounce.Prepared

open LeanPool.BounceInterface
open LeanPool.C19ObliqueBounce

challenge_pair

public section

/-! Exercise statements are generated restatements of the core
mains and non-evidence. Challenge and Submission differ only in
proof terms; each Submission proof is the single existing core
theorem identifier. -/


public theorem edge_plane_pair_challenge :
    ∀ (cx cy p1 p2 p3 p4 : Rat)
      (_h1 : p1 + p2 = 2 * cx * cy)
      (_h2 : p3 + p4 = 2 * cx * cy) ,
    (1 - p1) + (1 - p2) + (1 - p3) + (1 - p4)
      = 4 * (1 - cx * cy) := edge_plane_pair

public theorem symbol_bounds_challenge :
    ∀ (cx cy cz : Rat)
      (_hx : cx ≤ 1)
      (_hy : cy ≤ 1)
      (_hz : cz ≤ 1) ,
    12 * ((1 - cx) + (1 - cy) + (1 - cz))
        - (4 / 3) * ((1 - cx) + (1 - cy) + (1 - cz)) ^ 2
      ≤ symbol cx cy cz
    ∧ symbol cx cy cz
      ≤ 12 * ((1 - cx) + (1 - cy) + (1 - cz)) := symbol_bounds

public theorem symbol_eq_zero_iff_challenge :
    ∀ (cx cy cz : Rat)
      (_hx1 : -1 ≤ cx)
      (_hx2 : cx ≤ 1)
      (_hy1 : -1 ≤ cy)
      (_hy2 : cy ≤ 1)
      (_hz1 : -1 ≤ cz)
      (_hz2 : cz ≤ 1) ,
    symbol cx cy cz = 0 ↔ cx = 1 ∧ cy = 1 ∧ cz = 1 := symbol_eq_zero_iff

public theorem symbol_profile_exact_challenge :
    ∀ (cx cy cz : Rat) ,
    symbol cx cy cz
        = 4 * (6 - (cx + cy + cz)
            - (cx * cy + cx * cz + cy * cz))
    ∧ symbol cx 1 1 = 12 * (1 - cx)
    ∧ symbol cx cy cz
        = 12 * ((1 - cx) + (1 - cy) + (1 - cz))
          - 4 * ((1 - cx) * (1 - cy) + (1 - cx) * (1 - cz)
              + (1 - cy) * (1 - cz))
    ∧ symbol cx cy cz
        = 4 * (transverseA cy cz - transverseB cy cz * cx)
    ∧ uniformSymbol cx cy cz = 2 * symbol cx cy cz := symbol_profile_exact

public theorem band_iff_challenge :
    ∀ (E rho cy cz : Rat)
      (_hrho : 0 < rho)
      (_hB : 0 < transverseB cy cz) ,
    (-1 ≤ cxOf E rho cy cz ∧ cxOf E rho cy cz ≤ 1)
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) := band_iff

public theorem no_propagating_outside_band_challenge :
    ∀ (E rho cx cy cz : Rat)
      (_hrho : 0 < rho)
      (_hB : 0 < transverseB cy cz)
      (_hout : E < rho * (transverseA cy cz - transverseB cy cz)
        ∨ rho * (transverseA cy cz + transverseB cy cz) < E)
      (_hcx : -1 ≤ cx ∧ cx ≤ 1) ,
    E ≠ rho * (transverseA cy cz - transverseB cy cz * cx) := no_propagating_outside_band

public theorem dispersion_profile_exact_challenge :
    ∀ (S E rho cy cz : Rat)
      (_hrho : 0 < rho)
      (_hB : 0 < transverseB cy cz) ,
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
              + transverseB cy cz)) := dispersion_profile_exact

public theorem zSq_order_iff_challenge :
    ∀ (E rho1 rho2 cy cz : Rat)
      (_hrho : rho1 < rho2)
      (_hB : transverseB cy cz ≠ 0) ,
    (zSq E rho1 cy cz < zSq E rho2 cy cz
        ↔ 0 < signBracket E rho1 rho2 cy cz)
    ∧ (zSq E rho1 cy cz = zSq E rho2 cy cz
        ↔ signBracket E rho1 rho2 cy cz = 0)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0) := zSq_order_iff

public theorem zSq_axial_order_challenge :
    ∀ (E rho1 rho2 : Rat)
      (_hrho : rho1 < rho2)
      (_hE : 0 < E) ,
    zSq E rho1 1 1 < zSq E rho2 1 1 := zSq_axial_order

public theorem sign_flip_witness_challenge :
    cxOf 6 1 0 0 = 0
    ∧ cxOf 6 (10 / 9) 0 0 = 3 / 5
    ∧ zSq 6 1 0 0 = 1
    ∧ zSq 6 (10 / 9) 0 0 = 64 / 81
    ∧ zSq 6 (10 / 9) 0 0 < zSq 6 1 0 0
    ∧ (1 : Rat) < 10 / 9
    ∧ (0 < (1 : Rat) ∧ 0 < (8 / 9 : Rat)
        ∧ (1 : Rat) ^ 2 = 1 ∧ (8 / 9 : Rat) ^ 2 = 64 / 81
        ∧ reflect 1 (8 / 9) = -1 / 17) := sign_flip_witness

public theorem zSq_nonneg_iff_band_challenge :
    ∀ (E rho cy cz : Rat)
      (_hrho : 0 < rho)
      (_hB : 0 < transverseB cy cz) ,
    0 ≤ zSq E rho cy cz
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) := zSq_nonneg_iff_band

public theorem impedance_profile_exact_challenge :
    ∀ (E rho1 rho2 cy cz : Rat)
      (_hrho : rho1 < rho2)
      (_hB : transverseB cy cz ≠ 0) ,
    zSq E rho2 cy cz - zSq E rho1 cy cz
        = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
            / (transverseB cy cz ^ 2)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0)
    ∧ signBracket E rho1 rho2 1 1 = 6 * E := impedance_profile_exact

public theorem prepared_reflect_sign_challenge :
    ∀ (P : PreparedStep)
      (E cy cz z1 z2 : Rat)
      (_hrho : P.rho1 < P.rho2)
      (_hB : transverseB cy cz ≠ 0)
      (_hz1 : 0 < z1)
      (_hz2 : 0 < z2)
      (_hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
      (_hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) ,
    (0 < reflect z1 z2
        ↔ 0 < signBracket E P.rho1 P.rho2 cy cz)
    ∧ (reflect z1 z2 = 0
        ↔ signBracket E P.rho1 P.rho2 cy cz = 0)
    ∧ (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 := prepared_reflect_sign

public theorem witness_prepared_flip_challenge :
    reflect 1 (8 / 9) = -1 / 17
    ∧ reflect 1 (8 / 9) < 0
    ∧ (1 : Rat) ^ 2 = zSq 6 witnessStep.rho1 0 0
    ∧ (8 / 9 : Rat) ^ 2 = zSq 6 witnessStep.rho2 0 0
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 := witness_prepared_flip

public theorem prepared_profile_exact_challenge :
    ∀ (P : PreparedStep)
      (E cy cz z1 z2 : Rat)
      (_hrho : P.rho1 < P.rho2)
      (_hB : transverseB cy cz ≠ 0)
      (_hz1 : 0 < z1)
      (_hz2 : 0 < z2)
      (_hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
      (_hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) ,
    (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ signBracket E P.rho1 P.rho2 1 1 = 6 * E
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 := prepared_profile_exact

public theorem axial_only_sign_prediction_false_challenge :
    zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
    ∧ zSq 6 witnessStep.rho2 0 0 < zSq 6 witnessStep.rho1 0 0
    ∧ witnessStep.rho1 < witnessStep.rho2 := axial_only_sign_prediction_false

public theorem oblique_bands_can_be_disjoint_challenge :
    ∀ (E : Rat) ,
    ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
      ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2)) := oblique_bands_can_be_disjoint

public theorem sign_flip_regime_interval_challenge :
    ∀ (E : Rat)
      (_hlo : 50 / 9 ≤ E)
      (_hhi : E ≤ 6) ,
    zSq E (10 / 9) 0 0 < zSq E 1 0 0
    ∧ 5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1
    ∧ 5 * (10 / 9) ≤ E ∧ E ≤ 7 * (10 / 9) := sign_flip_regime_interval

public theorem falsification_profile_exact_challenge :
    (zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
      ∧ zSq 6 witnessStep.rho2 0 0
          < zSq 6 witnessStep.rho1 0 0)
    ∧ transverseB (-1 / 2) (-1 / 2) = 0
    ∧ (∀ E, ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
        ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2))) := falsification_profile_exact

public theorem capstone_c19_oblique_bounce_challenge :
    (∀ cx cy cz, symbol cx cy cz
      = 4 * (transverseA cy cz - transverseB cy cz * cx))
    ∧ (∀ cx, symbol cx 1 1 = 12 * (1 - cx))
    ∧ (∀ cx cy cz, uniformSymbol cx cy cz = 2 * symbol cx cy cz)
    ∧ (∀ E rho1 rho2 cy cz,
        zSq E rho2 cy cz - zSq E rho1 cy cz
          = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
              / (transverseB cy cz ^ 2))
    ∧ signBracket 6 1 (10 / 9) 0 0 < 0
    ∧ zSq 6 (10 / 9) 0 0 < zSq 6 1 0 0
    ∧ zSq 6 1 1 1 < zSq 6 (10 / 9) 1 1
    ∧ reflect 1 (8 / 9) = -1 / 17
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 := capstone_c19_oblique_bounce
