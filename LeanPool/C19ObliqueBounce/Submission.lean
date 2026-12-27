/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.C19ObliqueBounce.Falsification

namespace LeanPool.C19ObliqueBounce

public section

open LeanPool.BounceInterface

/-! Submission statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Challenge only in proof terms. -/

public theorem edge_plane_pair_submission (cx cy p1 p2 p3 p4 : Rat)
    (_h1 : p1 + p2 = 2 * cx * cy)
    (_h2 : p3 + p4 = 2 * cx * cy) :
    (1 - p1) + (1 - p2) + (1 - p3) + (1 - p4)
      = 4 * (1 - cx * cy) :=
  edge_plane_pair cx cy p1 p2 p3 p4 _h1 _h2

public theorem symbol_bounds_submission (cx cy cz : Rat)
    (_hx : cx ≤ 1) (_hy : cy ≤ 1) (_hz : cz ≤ 1) :
    12 * ((1 - cx) + (1 - cy) + (1 - cz))
        - (4 / 3) * ((1 - cx) + (1 - cy) + (1 - cz)) ^ 2
      ≤ symbol cx cy cz
    ∧ symbol cx cy cz
      ≤ 12 * ((1 - cx) + (1 - cy) + (1 - cz)) :=
  symbol_bounds cx cy cz _hx _hy _hz

public theorem symbol_eq_zero_iff_submission (cx cy cz : Rat)
    (_hx1 : -1 ≤ cx) (_hx2 : cx ≤ 1)
    (_hy1 : -1 ≤ cy) (_hy2 : cy ≤ 1)
    (_hz1 : -1 ≤ cz) (_hz2 : cz ≤ 1) :
    symbol cx cy cz = 0 ↔ cx = 1 ∧ cy = 1 ∧ cz = 1 :=
  symbol_eq_zero_iff cx cy cz _hx1 _hx2 _hy1 _hy2 _hz1 _hz2

public theorem symbol_profile_exact_submission (cx cy cz : Rat) :
    symbol cx cy cz
        = 4 * (6 - (cx + cy + cz)
            - (cx * cy + cx * cz + cy * cz))
    ∧ symbol cx 1 1 = 12 * (1 - cx)
    ∧ symbol cx cy cz
        = 12 * ((1 - cx) + (1 - cy) + (1 - cz))
          - 4 * ((1 - cx) * (1 - cy) + (1 - cx) * (1 - cz)
              + (1 - cy) * (1 - cz))
    ∧ symbol cx cy cz
        = 4 * (transverseA cy cz - transverseB cy cz * cx) :=
  symbol_profile_exact cx cy cz

public theorem band_iff_submission (E rho cy cz : Rat)
    (_hrho : 0 < rho) (_hB : 0 < transverseB cy cz) :
    (-1 ≤ cxOf E rho cy cz ∧ cxOf E rho cy cz ≤ 1)
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) :=
  band_iff E rho cy cz _hrho _hB

public theorem no_propagating_outside_band_submission (E rho cx cy cz : Rat)
    (_hrho : 0 < rho) (_hB : 0 < transverseB cy cz)
    (_hout : E < rho * (transverseA cy cz - transverseB cy cz)
      ∨ rho * (transverseA cy cz + transverseB cy cz) < E)
    (_hcx : -1 ≤ cx ∧ cx ≤ 1) :
    E ≠ rho * (transverseA cy cz - transverseB cy cz * cx) :=
  no_propagating_outside_band E rho cx cy cz _hrho _hB _hout _hcx

public theorem dispersion_profile_exact_submission (S E rho cy cz : Rat)
    (_hrho : 0 < rho) (_hB : 0 < transverseB cy cz) :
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
  dispersion_profile_exact S E rho cy cz _hrho _hB

public theorem zSq_order_iff_submission (E rho1 rho2 cy cz : Rat)
    (_hrho : rho1 < rho2) (_hB : transverseB cy cz ≠ 0) :
    (zSq E rho1 cy cz < zSq E rho2 cy cz
        ↔ 0 < signBracket E rho1 rho2 cy cz)
    ∧ (zSq E rho1 cy cz = zSq E rho2 cy cz
        ↔ signBracket E rho1 rho2 cy cz = 0)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0) :=
  zSq_order_iff E rho1 rho2 cy cz _hrho _hB

public theorem zSq_axial_order_submission (E rho1 rho2 : Rat)
    (_hrho : rho1 < rho2) (_hE : 0 < E) :
    zSq E rho1 1 1 < zSq E rho2 1 1 :=
  zSq_axial_order E rho1 rho2 _hrho _hE

public theorem sign_flip_witness_submission :
    cxOf 6 1 0 0 = 0
    ∧ cxOf 6 (11 / 10) 0 0 = 6 / 11
    ∧ zSq 6 1 0 0 = 1
    ∧ zSq 6 (11 / 10) 0 0 = 85 / 100
    ∧ zSq 6 (11 / 10) 0 0 < zSq 6 1 0 0
    ∧ (1 : Rat) < 11 / 10 :=
  sign_flip_witness

public theorem zSq_nonneg_iff_band_submission (E rho cy cz : Rat)
    (_hrho : 0 < rho) (_hB : 0 < transverseB cy cz) :
    0 ≤ zSq E rho cy cz
      ↔ rho * (transverseA cy cz - transverseB cy cz) ≤ E
        ∧ E ≤ rho * (transverseA cy cz + transverseB cy cz) :=
  zSq_nonneg_iff_band E rho cy cz _hrho _hB

public theorem impedance_profile_exact_submission (E rho1 rho2 cy cz : Rat)
    (_hrho : rho1 < rho2) (_hB : transverseB cy cz ≠ 0) :
    zSq E rho2 cy cz - zSq E rho1 cy cz
        = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
            / (transverseB cy cz ^ 2)
    ∧ (zSq E rho2 cy cz < zSq E rho1 cy cz
        ↔ signBracket E rho1 rho2 cy cz < 0)
    ∧ signBracket E rho1 rho2 1 1 = 6 * E :=
  impedance_profile_exact E rho1 rho2 cy cz _hrho _hB

public theorem prepared_reflect_sign_submission (P : PreparedStep)
    (E cy cz z1 z2 : Rat)
    (_hrho : P.rho1 < P.rho2)
    (_hB : transverseB cy cz ≠ 0)
    (_hz1 : 0 < z1) (_hz2 : 0 < z2)
    (_hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
    (_hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) :
    (0 < reflect z1 z2
        ↔ 0 < signBracket E P.rho1 P.rho2 cy cz)
    ∧ (reflect z1 z2 = 0
        ↔ signBracket E P.rho1 P.rho2 cy cz = 0)
    ∧ (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 :=
  prepared_reflect_sign P E cy cz z1 z2 _hrho _hB _hz1 _hz2 _hsq1 _hsq2

public theorem witness_prepared_flip_submission (z1 z2 : Rat)
    (_hz1 : 0 < z1) (_hz2 : 0 < z2)
    (_hsq1 : z1 ^ 2 = 1) (_hsq2 : z2 ^ 2 = 85 / 100) :
    reflect z1 z2 < 0
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 :=
  witness_prepared_flip z1 z2 _hz1 _hz2 _hsq1 _hsq2

public theorem prepared_profile_exact_submission (P : PreparedStep)
    (E cy cz z1 z2 : Rat)
    (_hrho : P.rho1 < P.rho2)
    (_hB : transverseB cy cz ≠ 0)
    (_hz1 : 0 < z1) (_hz2 : 0 < z2)
    (_hsq1 : z1 ^ 2 = zSq E P.rho1 cy cz)
    (_hsq2 : z2 ^ 2 = zSq E P.rho2 cy cz) :
    (reflect z1 z2 < 0
        ↔ signBracket E P.rho1 P.rho2 cy cz < 0)
    ∧ signBracket E P.rho1 P.rho2 1 1 = 6 * E
    ∧ P.rho1 + P.p1 = P.rho2 + P.p2
    ∧ c19K P.rho2 / c19K P.rho1 = P.rho2 / P.rho1 :=
  prepared_profile_exact P E cy cz z1 z2 _hrho _hB _hz1 _hz2 _hsq1 _hsq2

public theorem axial_only_sign_prediction_false_submission :
    zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
    ∧ zSq 6 witnessStep.rho2 0 0 < zSq 6 witnessStep.rho1 0 0
    ∧ witnessStep.rho1 < witnessStep.rho2 :=
  axial_only_sign_prediction_false

public theorem oblique_bands_can_be_disjoint_submission (E : Rat) :
    ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
      ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2)) :=
  oblique_bands_can_be_disjoint E

public theorem sign_flip_regime_interval_submission (E : Rat)
    (_hlo : 11 / 2 ≤ E) (_hhi : E ≤ 6) :
    zSq E (11 / 10) 0 0 < zSq E 1 0 0
    ∧ 5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1
    ∧ 5 * (11 / 10) ≤ E ∧ E ≤ 7 * (11 / 10) :=
  sign_flip_regime_interval E _hlo _hhi

public theorem falsification_profile_exact_submission :
    (zSq 6 witnessStep.rho1 1 1 < zSq 6 witnessStep.rho2 1 1
      ∧ zSq 6 witnessStep.rho2 0 0
          < zSq 6 witnessStep.rho1 0 0)
    ∧ transverseB (-1 / 2) (-1 / 2) = 0
    ∧ (∀ E, ¬ ((5 * (1 : Rat) ≤ E ∧ E ≤ 7 * 1)
        ∧ (5 * 2 ≤ E ∧ E ≤ 7 * 2))) :=
  falsification_profile_exact

public theorem capstone_c19_oblique_bounce_submission :
    (∀ cx cy cz, symbol cx cy cz
      = 4 * (transverseA cy cz - transverseB cy cz * cx))
    ∧ (∀ cx, symbol cx 1 1 = 12 * (1 - cx))
    ∧ (∀ E rho1 rho2 cy cz,
        zSq E rho2 cy cz - zSq E rho1 cy cz
          = (rho2 - rho1) * signBracket E rho1 rho2 cy cz
              / (transverseB cy cz ^ 2))
    ∧ signBracket 6 1 (11 / 10) 0 0 < 0
    ∧ zSq 6 (11 / 10) 0 0 < zSq 6 1 0 0
    ∧ zSq 6 1 1 1 < zSq 6 (11 / 10) 1 1
    ∧ witnessStep.rho1 < witnessStep.rho2
    ∧ witnessStep.rho1 + witnessStep.p1
        = witnessStep.rho2 + witnessStep.p2 :=
  capstone_c19_oblique_bounce

end

end LeanPool.C19ObliqueBounce
