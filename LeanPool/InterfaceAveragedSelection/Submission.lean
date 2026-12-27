/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.InterfaceAveragedSelection.Attainment
public import LeanPool.InterfaceAveragedSelection.Basic
public import LeanPool.InterfaceAveragedSelection.Evolution
public import LeanPool.InterfaceAveragedSelection.Falsification
public import LeanPool.InterfaceAveragedSelection.Interval
public import LeanPool.InterfaceAveragedSelection.Regimes

open LeanPool.InterfaceAveragedSelection

challenge_pair

public section

public theorem averaged_profile_exact_challenge :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_hlt : sigma < critSigma a b c H),
    effFit a c H sigma = (H * a + sigma * c) / (H + sigma) ∧
    c < effFit a c H sigma ∧ effFit a c H sigma ≤ a ∧
    b < effFit a c H sigma ∧ 1 < fitRatio a b c H sigma ∧
    0 < selMargin a b c H sigma ∧
    1 / 2 < balanceShare a b c H sigma ∧
    balanceShare a b c H sigma ≤ sharpBalance a b ∧
    balanceShare a b c H sigma < 1 ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    effFit a c H sigma * (1 - balanceShare a b c H sigma)
      = b * balanceShare a b c H sigma ∧
    recSigma a c H (effFit a c H sigma) = sigma ∧
    recSigmaRatio a b c H (fitRatio a b c H sigma)
      = sigma ∧
    recSigmaBalance a b c H (balanceShare a b c H sigma)
      = sigma ∧
    0 < widthMargin a b c H sigma := averaged_profile_exact

public theorem selection_regime_exact_challenge :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma),
    (b < effFit a c H sigma ↔ sigma < critSigma a b c H) ∧
    (effFit a c H sigma = b ↔ sigma = critSigma a b c H) ∧
    (effFit a c H sigma < b ↔ critSigma a b c H < sigma) ∧
    (1 < fitRatio a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (fitRatio a b c H sigma = 1
      ↔ sigma = critSigma a b c H) ∧
    (fitRatio a b c H sigma < 1
      ↔ critSigma a b c H < sigma) ∧
    (1 / 2 < balanceShare a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (balanceShare a b c H sigma = 1 / 2
      ↔ sigma = critSigma a b c H) ∧
    (balanceShare a b c H sigma < 1 / 2
      ↔ critSigma a b c H < sigma) ∧
    (0 < selMargin a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (selMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H) ∧
    (selMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma) ∧
    (0 < widthMargin a b c H sigma
      ↔ sigma < critSigma a b c H) ∧
    (widthMargin a b c H sigma = 0
      ↔ sigma = critSigma a b c H) ∧
    (widthMargin a b c H sigma < 0
      ↔ critSigma a b c H < sigma) ∧
    (0 < critSigma a b c H ↔ b < a) := selection_regime_exact

public theorem width_flips_selection_challenge :
    ∀ {a b c H sigma : Rat}
    (_hc : 0 ≤ c) (_hcb : c < b) (_hab : b < a)
    (_hb : 0 < b) (_hH : 0 < H)
    (_hbelow : 0 ≤ sigma) (_hlt : sigma < critSigma a b c H),
    b < effFit a c H sigma ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    selMargin a b c H (critSigma a b c H) = 0 ∧
    widthMargin a b c H (critSigma a b c H) = 0 ∧
    (∀ w : Rat, 0 ≤ w → critSigma a b c H < w →
      effFit a c H w < b ∧ fitRatio a b c H w < 1 ∧
      balanceShare a b c H w < 1 / 2 ∧
      selMargin a b c H w < 0 ∧
      fitRatio a b c H w * (1 - balanceShare a b c H w)
        = balanceShare a b c H w) ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    0 < critSigma a b c H := width_flips_selection

public theorem cross_readout_consistency_challenge :
    ∀ {a1 a2 b c H sigma : Rat}
    (_h1 : 0 < a1) (_h2 : 0 < a2) (_hb : 0 < b)
    (_hc : 0 ≤ c) (_hca1 : c < a1) (_hca2 : c < a2)
    (_hH : 0 < H) (_hs : 0 ≤ sigma),
    recSigma a1 c H (effFit a1 c H sigma) = sigma ∧
    recSigma a2 c H (effFit a2 c H sigma) = sigma ∧
    recSigmaBalance a1 b c H (balanceShare a1 b c H sigma)
      = sigma ∧
    recSigmaBalance a2 b c H (balanceShare a2 b c H sigma)
      = sigma ∧
    (effFit a1 c H sigma - c) / (effFit a2 c H sigma - c)
      = (a1 - c) / (a2 - c) ∧
    balanceShare a1 b c H sigma
        - balanceShare a2 b c H sigma
      = b * H * (a1 - a2)
        / ((effFit a1 c H sigma + b)
          * (effFit a2 c H sigma + b) * (H + sigma)) ∧
    fitRatio a1 b c H sigma
        * (1 - balanceShare a1 b c H sigma)
      = balanceShare a1 b c H sigma ∧
    fitRatio a2 b c H sigma
        * (1 - balanceShare a2 b c H sigma)
      = balanceShare a2 b c H sigma := cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {a b c H s1 s2 r q p : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c < a) (_hH : 0 < H)
    (_h1 : 0 ≤ s1) (_h2 : 0 ≤ s2) (_hrc : r ≠ c)
    (_hqc : b * q ≠ c) (_hp : p ≠ 0) (_hp1 : p ≠ 1)
    (_hden : b * p - c * (1 - p) ≠ 0)
    (_htotr : H + recSigma a c H r ≠ 0)
    (_htotq : H + recSigmaRatio a b c H q ≠ 0)
    (_htotp : H + recSigmaBalance a b c H p ≠ 0),
    (effFit a c H s1 = effFit a c H s2 → s1 = s2) ∧
    (balanceShare a b c H s1 = balanceShare a b c H s2
      → s1 = s2) ∧
    recSigma a c H (effFit a c H s1) = s1 ∧
    effFit a c H (recSigma a c H r) = r ∧
    recSigmaRatio a b c H (fitRatio a b c H s1) = s1 ∧
    fitRatio a b c H (recSigmaRatio a b c H q) = q ∧
    recSigmaBalance a b c H (balanceShare a b c H s1)
      = s1 ∧
    balanceShare a b c H (recSigmaBalance a b c H p)
      = p := width_identification

public theorem monotonicity_exact_challenge :
    ∀ {a a1 a2 b c c1 c2 H H1 H2 s1 s2 r1 r2 : Rat}
    (_ha : 0 < a) (_h1 : 0 < a1) (_hb : 0 < b)
    (_hc : 0 ≤ c) (_hca : c < a) (_hcb : c < b)
    (_hab : b < a) (_hH : 0 < H) (_hs1 : 0 < s1)
    (_hs : s1 < s2) (_har : a1 < a2) (_hcr : c1 < c2)
    (_hc2 : c2 < b) (_hHr : H1 < H2)
    (_hr1 : c < r1) (_hr : r1 ≤ r2),
    effFit a c H s2 < effFit a c H s1 ∧
    fitRatio a b c H s2 < fitRatio a b c H s1 ∧
    balanceShare a b c H s2 < balanceShare a b c H s1 ∧
    selMargin a b c H s2 < selMargin a b c H s1 ∧
    effFit a1 c H s1 < effFit a2 c H s1 ∧
    effFit a c1 H s1 < effFit a c2 H s1 ∧
    recSigma a c H r2 ≤ recSigma a c H r1 ∧
    critSigma a1 b c H < critSigma a2 b c H ∧
    critSigma a b c H1 < critSigma a b c H2 ∧
    critSigma a b c1 H < critSigma a b c2 H ∧
    widthMargin a b c H s2 < widthMargin a b c H s1 := monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {a c H lo hi : Rat}
    (_hca : c < a) (_hH : 0 < H) (_hlo : c < lo)
    (_hlohi : lo ≤ hi) (_hfeas : lo ≤ a),
    (∀ sigma, 0 ≤ sigma → lo ≤ effFit a c H sigma →
      effFit a c H sigma ≤ hi →
      max 0 (recSigma a c H hi) ≤ sigma ∧
      sigma ≤ recSigma a c H lo) ∧
    (∀ w, max 0 (recSigma a c H hi) ≤ w →
      w ≤ recSigma a c H lo →
      ∃ r, lo ≤ r ∧ r ≤ hi ∧ c < r ∧ r ≤ a ∧
        recSigma a c H r = w) ∧
    (hi ≤ a → recSigma a c H lo - recSigma a c H hi
      = H * (a - c) * (hi - lo) / ((lo - c) * (hi - c))) ∧
    (a ≤ hi → max 0 (recSigma a c H hi) = 0) ∧
    (a ≤ hi → ∃ r, lo ≤ r ∧ r ≤ hi ∧ c < r ∧ r ≤ a ∧
      recSigma a c H r = 0) := interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {a b c H x y sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c ≤ a) (_hH : 0 < H) (_hx : 0 ≤ x)
    (_h1 : x ≤ sigma) (_h2 : sigma ≤ y),
    effFit a c H y ≤ effFit a c H sigma ∧
    effFit a c H sigma ≤ effFit a c H x ∧
    fitRatio a b c H y ≤ fitRatio a b c H sigma ∧
    fitRatio a b c H sigma ≤ fitRatio a b c H x ∧
    balanceShare a b c H y ≤ balanceShare a b c H sigma ∧
    balanceShare a b c H sigma ≤ balanceShare a b c H x ∧
    selMargin a b c H y ≤ selMargin a b c H sigma ∧
    selMargin a b c H sigma ≤ selMargin a b c H x ∧
    widthMargin a b c H y ≤ widthMargin a b c H sigma ∧
    widthMargin a b c H sigma ≤ widthMargin a b c H x := interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {a1 a2 c H sigma lo1 hi1 lo2 hi2 : Rat}
    (_hca1 : c < a1) (_hca2 : c < a2) (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_hlo1 : c < lo1) (_hlo2 : c < lo2)
    (_ha1 : lo1 ≤ effFit a1 c H sigma)
    (_hb1 : effFit a1 c H sigma ≤ hi1)
    (_ha2 : lo2 ≤ effFit a2 c H sigma)
    (_hb2 : effFit a2 c H sigma ≤ hi2),
    max 0 (recSigma a1 c H hi1) ≤ sigma ∧
    sigma ≤ recSigma a1 c H lo1 ∧
    max 0 (recSigma a2 c H hi2) ≤ sigma ∧
    sigma ≤ recSigma a2 c H lo2 ∧
    max 0 (recSigma a1 c H hi1) ≤ recSigma a2 c H lo2 ∧
    max 0 (recSigma a2 c H hi2) ≤ recSigma a1 c H lo1 := interval_common_width

public theorem width_ramp_evolution_challenge :
    ∀ {a b c H s0 d : Rat}
    (_hc : 0 ≤ c) (_hcb : c < b) (_hab : b < a)
    (_hb : 0 < b) (_hH : 0 < H) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d),
    (∃ n : Nat, critSigma a b c H < ramp s0 d n ∧
      ∀ m : Nat, n ≤ m →
        critSigma a b c H < ramp s0 d m ∧
        effFit a c H (ramp s0 d m) < b ∧
        fitRatio a b c H (ramp s0 d m) < 1 ∧
        balanceShare a b c H (ramp s0 d m) < 1 / 2 ∧
        selMargin a b c H (ramp s0 d m) < 0) ∧
    (∀ n : Nat,
      effFit a c H (ramp s0 d (n + 1))
        < effFit a c H (ramp s0 d n)) ∧
    (∀ n : Nat,
      balanceShare a b c H (ramp s0 d (n + 1))
        < balanceShare a b c H (ramp s0 d n)) ∧
    (∀ n : Nat, widthMargin a b c H (ramp s0 d (n + 1))
      = widthMargin a b c H (ramp s0 d n) - d) := width_ramp_evolution

public theorem mixing_and_replicator_evolution_challenge :
    ∀ {a b c H sigma lam u0 v0 x0 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1)
    (_hu0 : 0 ≤ u0) (_hv0 : 0 ≤ v0)
    (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat,
      H * uAt H sigma lam u0 v0 n
          + sigma * vAt H sigma lam u0 v0 n
        = H * u0 + sigma * v0 ∧
      uAt H sigma lam u0 v0 n - vAt H sigma lam u0 v0 n
        = (1 - lam) ^ n * (u0 - v0) ∧
      uAt H sigma lam u0 v0 n
        = (H * u0 + sigma * v0) / (H + sigma)
          + sigma / (H + sigma)
            * ((1 - lam) ^ n * (u0 - v0)) ∧
      vAt H sigma lam u0 v0 n
        = (H * u0 + sigma * v0) / (H + sigma)
          - H / (H + sigma)
            * ((1 - lam) ^ n * (u0 - v0)) ∧
      0 ≤ uAt H sigma lam u0 v0 n ∧
      0 ≤ vAt H sigma lam u0 v0 n ∧
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n)
          (vAt H sigma lam u0 v0 n)
        = effFit a c H sigma
          + H * sigma * (a - c)
            / ((H + sigma) * (H * u0 + sigma * v0))
            * ((1 - lam) ^ n * (u0 - v0))) ∧
    (∀ n : Nat,
      0 ≤ shareAt (effFit a c H sigma) b x0 n ∧
      shareAt (effFit a c H sigma) b x0 n ≤ 1 ∧
      0 < shareAt (effFit a c H sigma) b x0 n ∧
      shareAt (effFit a c H sigma) b x0 n < 1) ∧
    (∀ n : Nat,
      shareRatio (shareAt (effFit a c H sigma) b x0 n)
        = shareRatio x0 * (effFit a c H sigma / b) ^ n) ∧
    (∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n
        = x0 * (effFit a c H sigma) ^ n
          / (x0 * (effFit a c H sigma) ^ n
            + (1 - x0) * b ^ n)) ∧
    (sigma < critSigma a b c H → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n
        < shareAt (effFit a c H sigma) b x0 (n + 1)) ∧
    (critSigma a b c H < sigma → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 (n + 1)
        < shareAt (effFit a c H sigma) b x0 n) ∧
    (sigma = critSigma a b c H → ∀ n : Nat,
      shareAt (effFit a c H sigma) b x0 n = x0) := mixing_and_replicator_evolution

public theorem accumulation_exact_challenge :
    ∀ {a b c H sigma lam u0 v0 x0 sr d : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hP : 0 < H * u0 + sigma * v0) (_hlam : lam ≠ 0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat,
      sumTo (fun k => shareAt (effFit a c H sigma) b x0 (k + 1)
        - shareAt (effFit a c H sigma) b x0 k) n
        = shareAt (effFit a c H sigma) b x0 n - x0) ∧
    (effFit a c H sigma / b ≠ 1 → ∀ n : Nat,
      sumTo (fun k =>
        shareRatio (shareAt (effFit a c H sigma) b x0 k)) n
        = shareRatio x0
          * ((effFit a c H sigma / b) ^ n - 1)
          / (effFit a c H sigma / b - 1)) ∧
    (∀ n : Nat,
      sumTo (fun k => avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 k) (vAt H sigma lam u0 v0 k)
        - effFit a c H sigma) n
        = H * sigma * (a - c)
            / ((H + sigma) * (H * u0 + sigma * v0))
          * (u0 - v0)
          * (((1 - lam) ^ n - 1) / ((1 - lam) - 1))) ∧
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n
      ≤ shareRatio x0 * (effFit a c H sigma / b) ^ n) ∧
    (∀ n : Nat, 1 - shareAt (effFit a c H sigma) b x0 n
      ≤ (1 - x0) / x0 * (b / effFit a c H sigma) ^ n) ∧
    (∀ n : Nat, sumTo (ramp sr d) n
      = n * sr + d * (n * ((n : Rat) - 1) / 2)) := accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {a b c H sigma lam u0 v0 x0 eps : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam ≤ 1)
    (_huv : v0 < u0) (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1) (_he : 0 < eps),
    (∃ w, 0 ≤ w ∧ effFit a c H w < c + eps) ∧
    (∃ w, 0 < w ∧ a - eps < effFit a c H w) ∧
    (∃ w, 0 ≤ w ∧ w < critSigma a b c H ∧
      b < effFit a c H w ∧ effFit a c H w < b + eps) ∧
    (∃ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma < eps ∧
      0 ≤ avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        - effFit a c H sigma) ∧
    (effFit a c H sigma < b → ∃ n : Nat,
      shareAt (effFit a c H sigma) b x0 n < eps) ∧
    (b < effFit a c H sigma → ∃ n : Nat,
      1 - shareAt (effFit a c H sigma) b x0 n < eps) := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {a b c H sigma lam u0 v0 x0 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hlam0 : 0 < lam) (_hlam1 : lam < 1)
    (_huv : v0 < u0) (_hP : 0 < H * u0 + sigma * v0)
    (_hx0 : 0 < x0) (_hx1 : x0 < 1),
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n ≠ 0) ∧
    (∀ n : Nat, shareAt (effFit a c H sigma) b x0 n ≠ 1) ∧
    (∀ n : Nat,
      avgFitnessState H sigma a c
          (uAt H sigma lam u0 v0 n) (vAt H sigma lam u0 v0 n)
        ≠ effFit a c H sigma) ∧
    c < effFit a c H sigma ∧
    (effFit a c H sigma = a ↔ sigma = 0) ∧
    (balanceShare a b c H sigma = sharpBalance a b
      ↔ sigma = 0) ∧
    (effFit a c H sigma = b ↔ sigma = critSigma a b c H) ∧
    (fitRatio a b c H sigma = 1
      ↔ sigma = critSigma a b c H) ∧
    (balanceShare a b c H sigma = 1 / 2
      ↔ sigma = critSigma a b c H) := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {a b c H r q p m : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hr1 : c < r) (_hr2 : r ≤ a)
    (_hq1 : c / b < q) (_hq2 : q ≤ a / b)
    (_hp1 : c / (c + b) < p) (_hp2 : p ≤ sharpBalance a b),
    (∃ sigma, 0 ≤ sigma ∧ effFit a c H sigma = r ∧
      ∀ s, 0 ≤ s → effFit a c H s = r → s = sigma) ∧
    (∃ sigma, 0 ≤ sigma ∧ fitRatio a b c H sigma = q ∧
      ∀ s, 0 ≤ s → fitRatio a b c H s = q → s = sigma) ∧
    (∃ sigma, 0 ≤ sigma ∧ balanceShare a b c H sigma = p ∧
      ∀ s, 0 ≤ s → balanceShare a b c H s = p → s = sigma) ∧
    (∃ sigma, widthMargin a b c H sigma = m ∧
      ∀ s, widthMargin a b c H s = m → s = sigma) ∧
    (m ≤ critSigma a b c H →
      ∃ sigma, 0 ≤ sigma ∧ widthMargin a b c H sigma = m) := driven_attainment

public theorem admissible_regimes_challenge :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : 0 ≤ sigma),
    effFit a c H 0 = a ∧
    balanceShare a b c H 0 = sharpBalance a b ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    selMargin a b c H (critSigma a b c H) = 0 ∧
    effFit a c H H = (a + c) / 2 ∧
    effFit a c H (2 * H) = (a + 2 * c) / 3 ∧
    widthMargin a b c H 0 = critSigma a b c H ∧
    widthMargin a b c H (critSigma a b c H) = 0 ∧
    c ≤ effFit a c H sigma ∧ effFit a c H sigma ≤ a ∧
    (∀ w : Rat, 0 ≤ w → b ≤ c → b ≤ a →
      b ≤ effFit a c H w) ∧
    (∀ w : Rat, 0 ≤ w → a ≤ b → c ≤ b →
      effFit a c H w ≤ b) ∧
    (0 < critSigma a b c H ↔ b < a) := admissible_regimes

public theorem scaling_regimes_challenge :
    ∀ {a b c H sigma lam r : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlam : 0 < lam) (_hr : r ≠ c),
    effFit a c (lam * H) (lam * sigma)
      = effFit a c H sigma ∧
    fitRatio a b c (lam * H) (lam * sigma)
      = fitRatio a b c H sigma ∧
    balanceShare a b c (lam * H) (lam * sigma)
      = balanceShare a b c H sigma ∧
    critSigma a b c (lam * H) = lam * critSigma a b c H ∧
    recSigma a c (lam * H) r = lam * recSigma a c H r ∧
    widthMargin a b c (lam * H) (lam * sigma)
      = lam * widthMargin a b c H sigma ∧
    effFit (lam * a) (lam * c) H sigma
      = lam * effFit a c H sigma ∧
    fitRatio (lam * a) (lam * b) (lam * c) H sigma
      = fitRatio a b c H sigma ∧
    balanceShare (lam * a) (lam * b) (lam * c) H sigma
      = balanceShare a b c H sigma ∧
    critSigma (lam * a) (lam * b) (lam * c) H
      = critSigma a b c H := scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (effFit a c H sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (fitRatio a b c H sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ a b c H sigma : Rat,
      0 < a → 0 < b → 0 ≤ c → 0 < H → 0 ≤ sigma →
      f (balanceShare a b c H sigma) = sigma) := degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {a a1 a2 b c H sigma r q p u v lo1 hi1 lo2 hi2 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hca : c < a) (_hcb : c < b) (_hH : 0 < H)
    (_hs : 0 ≤ sigma),
    (c < r → a < r → recSigma a c H r < 0) ∧
    (r ≤ c → effFit a c H sigma ≠ r) ∧
    (a / b < q → c / b < q → recSigmaRatio a b c H q < 0) ∧
    (sharpBalance a b < p → c / (c + b) < p →
      recSigmaBalance a b c H p < 0) ∧
    (critSigma a b c H < sigma →
      ¬ b < effFit a c H sigma ∧
      fitRatio a b c H sigma < 1 ∧
      balanceShare a b c H sigma < 1 / 2) ∧
    (0 ≤ u → 0 ≤ v → 0 < H * u + sigma * v →
      min a c ≤ avgFitnessState H sigma a c u v ∧
      avgFitnessState H sigma a c u v ≤ max a c) ∧
    (c < a1 → c < a2 → c < lo1 → c < lo2 →
      lo1 ≤ effFit a1 c H sigma → effFit a1 c H sigma ≤ hi1 →
      lo2 ≤ effFit a2 c H sigma → effFit a2 c H sigma ≤ hi2 →
      recSigma a1 c H lo1 < max 0 (recSigma a2 c H hi2) →
      False) := falsification_kill_criteria

public theorem capstone_interface_averaged_selection_challenge :
    ∀ {a b c H sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (_hcb : c < b) (_hab : b < a) (_hH : 0 < H)
    (_hs : critSigma a b c H < sigma),
    effFit a c H sigma
        = (H * a + sigma * c) / (H + sigma) ∧
    effFit a c H sigma < b ∧
    effFit a c H (critSigma a b c H) = b ∧
    fitRatio a b c H (critSigma a b c H) = 1 ∧
    balanceShare a b c H (critSigma a b c H) = 1 / 2 ∧
    fitRatio a b c H sigma
        * (1 - balanceShare a b c H sigma)
      = balanceShare a b c H sigma ∧
    (∀ r : Rat, c < r → a < r → recSigma a c H r < 0) ∧
    (∀ u v : Rat, 0 ≤ u → 0 ≤ v →
      0 < H * u + sigma * v →
      min a c ≤ avgFitnessState H sigma a c u v ∧
      avgFitnessState H sigma a c u v ≤ max a c) ∧
    (¬ ∃ f : Rat → Rat, ∀ a' b' c' H' sigma' : Rat,
      0 < a' → 0 < b' → 0 ≤ c' → 0 < H' → 0 ≤ sigma' →
      f (effFit a' c' H' sigma') = sigma') := capstone_interface_averaged_selection
