/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LandauOrderInterface.Attainment
public import LeanPool.LandauOrderInterface.Basic
public import LeanPool.LandauOrderInterface.Evolution
public import LeanPool.LandauOrderInterface.Falsification
public import LeanPool.LandauOrderInterface.Interval
public import LeanPool.LandauOrderInterface.Regimes

open LeanPool.LandauOrderInterface

challenge_pair

theorem free_energy_profile_exact_challenge :
    ∀ {t C H sigma b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) ,
    (∀ u : Rat, freeEnergy (quadCoeff t C H sigma) b u
      = b / 4 * (u + quadCoeff t C H sigma / b)
          * (u + quadCoeff t C H sigma / b)
        - (quadCoeff t C H sigma
            * quadCoeff t C H sigma) / (4 * b))
    ∧ freeEnergy (quadCoeff t C H sigma) b 0 = 0
    ∧ (∀ m : Rat,
        freeEnergyM (quadCoeff t C H sigma) b (-m)
          = freeEnergyM (quadCoeff t C H sigma) b m)
    ∧ hes H sigma + soft H sigma = 1
    ∧ t ≤ quadCoeff t C H sigma
    ∧ quadCoeff t C H sigma < t + C
    ∧ quadCoeff t C H 0 = t := free_energy_profile_exact

theorem minimizer_exact_challenge :
    ∀ {a b : Rat} (_hb : 0 < b) ,
    (∀ u : Rat, 0 ≤ u →
      minEnergy a b ≤ freeEnergy a b u)
    ∧ (∀ u : Rat, 0 ≤ u →
      (freeEnergy a b u = minEnergy a b
        ↔ u = orderSq a b))
    ∧ 0 ≤ orderSq a b
    ∧ minEnergy a b ≤ 0
    ∧ (a < 0 →
        freeEnergy a b (orderSq a b) = minEnergy a b)
    ∧ (0 ≤ a → orderSq a b = 0 ∧ minEnergy a b = 0)
    ∧ (a < 0 → ∀ u : Rat,
        freeEnergy a b u - minEnergy a b
          = b / 4 * (u - orderSq a b)
            * (u - orderSq a b)) := minimizer_exact

theorem threshold_regime_exact_challenge :
    ∀ {t C H sigma b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ht1 : -C < t) (_ht2 : t < 0) ,
    (sigma < critWidth t C H
      ↔ quadCoeff t C H sigma < 0)
    ∧ (sigma = critWidth t C H
      ↔ quadCoeff t C H sigma = 0)
    ∧ (critWidth t C H < sigma
      ↔ 0 < quadCoeff t C H sigma)
    ∧ (sigma < critWidth t C H
      ↔ 0 < orderSq (quadCoeff t C H sigma) b)
    ∧ 0 < critWidth t C H
    ∧ quadCoeff t C H (critWidth t C H) = 0 := threshold_regime_exact

theorem cross_readout_consistency_challenge :
    ∀ {t C H sigma b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ha : quadCoeff t C H sigma < 0) ,
    quadCoeff t C H sigma
      = -b * orderSq (quadCoeff t C H sigma) b
    ∧ minEnergy (quadCoeff t C H sigma) b
      = -(b / 4) * orderSq (quadCoeff t C H sigma) b
          * orderSq (quadCoeff t C H sigma) b
    ∧ curvature (quadCoeff t C H sigma) b
      = 2 * b * orderSq (quadCoeff t C H sigma) b
    ∧ curvature (quadCoeff t C H sigma) b
      = -2 * quadCoeff t C H sigma
    ∧ recoverWidth t C H (quadCoeff t C H sigma)
      = sigma
    ∧ (b * orderSq (quadCoeff t C H sigma) b)
        * (b * orderSq (quadCoeff t C H sigma) b)
      = -4 * b * minEnergy (quadCoeff t C H sigma) b := cross_readout_consistency

theorem width_identification_challenge :
    ∀ {t C H s1 s2 b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_h1 : 0 ≤ s1) (_h2 : 0 ≤ s2) (_hb : 0 < b) ,
    (quadCoeff t C H s1 = quadCoeff t C H s2
      ↔ s1 = s2)
    ∧ recoverWidth t C H (quadCoeff t C H s1) = s1
    ∧ (s1 < s2
      ↔ quadCoeff t C H s1 < quadCoeff t C H s2)
    ∧ (quadCoeff t C H s1 < 0 →
        quadCoeff t C H s2 < 0 →
        (orderSq (quadCoeff t C H s1) b
            = orderSq (quadCoeff t C H s2) b
          ↔ s1 = s2)) := width_identification

theorem monotonicity_exact_challenge :
    ∀ {t C H s1 s2 b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_h1 : 0 ≤ s1) (_h12 : s1 ≤ s2) (_hb : 0 < b) ,
    quadCoeff t C H s1 ≤ quadCoeff t C H s2
    ∧ orderSq (quadCoeff t C H s2) b
      ≤ orderSq (quadCoeff t C H s1) b
    ∧ minEnergy (quadCoeff t C H s1) b
      ≤ minEnergy (quadCoeff t C H s2) b
    ∧ (∀ t2 : Rat, t ≤ t2 →
        quadCoeff t C H s1 ≤ quadCoeff t2 C H s1)
    ∧ (∀ C2 : Rat, C ≤ C2 →
        quadCoeff t C H s1 ≤ quadCoeff t C2 H s1)
    ∧ (0 < s1 → ∀ H2 : Rat, H < H2 →
        quadCoeff t C H2 s1 < quadCoeff t C H s1) := monotonicity_exact

theorem interval_readout_bounds_challenge :
    ∀ {t C H sigma b lo hi : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ha : quadCoeff t C H sigma < 0) (_hlo : lo ≤ orderSq (quadCoeff t C H sigma) b) (_hhi : orderSq (quadCoeff t C H sigma) b ≤ hi) (_hlo0 : 0 < lo) (_hloC : -b * lo < t + C) ,
    -b * hi ≤ quadCoeff t C H sigma
    ∧ quadCoeff t C H sigma ≤ -b * lo
    ∧ recoverWidth t C H (-b * hi) ≤ sigma
    ∧ sigma ≤ recoverWidth t C H (-b * lo)
    ∧ recoverWidth t C H (-b * lo)
        - recoverWidth t C H (-b * hi)
      = H * C * (b * (hi - lo))
        / ((C - (-b * lo - t)) * (C - (-b * hi - t)))
    ∧ quadCoeff t C H (recoverWidth t C H (-b * hi))
        = -b * hi
    ∧ quadCoeff t C H (recoverWidth t C H (-b * lo))
        = -b * lo := interval_readout_bounds

theorem interval_width_bounds_challenge :
    ∀ {t C H b lo hi : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hb : 0 < b) (_hlo : 0 ≤ lo) (_h12 : lo ≤ hi) ,
    ∀ sigma : Rat, lo ≤ sigma → sigma ≤ hi →
      quadCoeff t C H lo ≤ quadCoeff t C H sigma
      ∧ quadCoeff t C H sigma ≤ quadCoeff t C H hi
      ∧ orderSq (quadCoeff t C H hi) b
        ≤ orderSq (quadCoeff t C H sigma) b
      ∧ orderSq (quadCoeff t C H sigma) b
        ≤ orderSq (quadCoeff t C H lo) b
      ∧ minEnergy (quadCoeff t C H lo) b
        ≤ minEnergy (quadCoeff t C H sigma) b
      ∧ minEnergy (quadCoeff t C H sigma) b
        ≤ minEnergy (quadCoeff t C H hi) b := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {t1 t2 C H sigma a1lo a1hi a2lo a2hi : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_h1lo : a1lo ≤ quadCoeff t1 C H sigma) (_h1hi : quadCoeff t1 C H sigma ≤ a1hi) (_h2lo : a2lo ≤ quadCoeff t2 C H sigma) (_h2hi : quadCoeff t2 C H sigma ≤ a2hi) (_hb1 : t1 ≤ a1lo) (_hb2 : a1hi < t1 + C) (_hb3 : t2 ≤ a2lo) (_hb4 : a2hi < t2 + C) ,
    recoverWidth t1 C H a1lo ≤ sigma
    ∧ sigma ≤ recoverWidth t1 C H a1hi
    ∧ recoverWidth t2 C H a2lo ≤ sigma
    ∧ sigma ≤ recoverWidth t2 C H a2hi
    ∧ ¬ (recoverWidth t1 C H a1hi
          < recoverWidth t2 C H a2lo
        ∨ recoverWidth t2 C H a2hi
          < recoverWidth t1 C H a1lo) := interval_common_width

theorem relaxation_evolution_challenge :
    ∀ {a b h u0 : Rat} (_hb : 0 < b) (_hq0 : 0 ≤ 1 - h * b) (_hq1 : 1 - h * b ≤ 1) ,
    (∀ n : Nat, relaxIter a b h u0 n
      = -a / b + (1 - h * b) ^ n * (u0 - (-a / b)))
    ∧ (∀ n : Nat, relaxIter a b h u0 (n + 1) - (-a / b)
      = (1 - h * b) * (relaxIter a b h u0 n - (-a / b)))
    ∧ (a < 0 → 0 ≤ u0 → ∀ n : Nat,
        0 ≤ relaxIter a b h u0 n)
    ∧ (a < 0 → ∀ n : Nat,
        relaxIter a b h (orderSq a b) n = orderSq a b)
    ∧ (∀ n : Nat, relaxIter a b h u0 n - u0
      = ((1 - h * b) ^ n - 1) * (u0 - (-a / b))) := relaxation_evolution

theorem limit_attainment_evolution_challenge :
    ∀ {t C H sigma b h u0 tol d : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ht1 : -C < t) (_ht2 : t < 0) (_hq0 : 0 ≤ 1 - h * b) (_hq1 : 1 - h * b < 1) (_htol : 0 < tol) (_hd : 0 < d) ,
    (∃ n : Nat,
      -(tol) ≤ relaxIter (quadCoeff t C H sigma) b h u0 n
          - (-(quadCoeff t C H sigma) / b)
      ∧ relaxIter (quadCoeff t C H sigma) b h u0 n
          - (-(quadCoeff t C H sigma) / b) ≤ tol)
    ∧ (∃ n : Nat, ∀ m : Nat, n ≤ m →
        critWidth t C H < sigma + m * d
        ∧ 0 < quadCoeff t C H (sigma + m * d)
        ∧ orderSq (quadCoeff t C H (sigma + m * d)) b
          = 0) := limit_attainment_evolution

theorem accumulation_exact_challenge :
    ∀ {a b h u0 : Rat} (_hb : 0 < b) (_ha : a < 0) (_hq : (1 - h * b) * (1 - h * b) ≠ 1) ,
    (∀ n : Nat, errSum (1 - h * b) (u0 - (-a / b)) n
      = (u0 - (-a / b)) * (1 - (1 - h * b) ^ n)
        / (1 - (1 - h * b)))
    ∧ (∀ n : Nat, gapSum a b h u0 n
      = (b / 4) * (u0 - (-a / b)) * (u0 - (-a / b))
        * (1 - ((1 - h * b) * (1 - h * b)) ^ n)
        / (1 - (1 - h * b) * (1 - h * b)))
    ∧ (∀ n : Nat, relaxIter a b h u0 n - u0
      = ((1 - h * b) ^ n - 1) * (u0 - (-a / b))) := accumulation_exact

theorem tolerance_attainment_challenge :
    ∀ {t C H b tol : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hb : 0 < b) (_ht : t < 0) (_htol : 0 < tol) ,
    (∃ sigma : Rat, 0 < sigma
      ∧ quadCoeff t C H sigma < 0
      ∧ orderSq (quadCoeff t C H 0) b
          - orderSq (quadCoeff t C H sigma) b ≤ tol)
    ∧ (∃ sigma : Rat, 0 < sigma
      ∧ (t + C) - quadCoeff t C H sigma ≤ tol)
    ∧ (∀ h u0 : Rat, 0 ≤ 1 - h * b → 1 - h * b < 1 →
        ∃ n : Nat,
          -(tol) ≤ relaxIter t b h u0 n - (-t / b)
          ∧ relaxIter t b h u0 n - (-t / b) ≤ tol) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {t C H sigma b h u0 : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_hq : 1 - h * b ≠ 0) ,
    quadCoeff t C H sigma < t + C
    ∧ (quadCoeff t C H sigma = t ↔ sigma = 0)
    ∧ (orderSq (quadCoeff t C H sigma) b = 0
        ↔ 0 ≤ quadCoeff t C H sigma)
    ∧ (minEnergy (quadCoeff t C H sigma) b = 0
        ↔ 0 ≤ quadCoeff t C H sigma)
    ∧ (∀ n : Nat,
        relaxIter (quadCoeff t C H sigma) b h u0 n
            = -(quadCoeff t C H sigma) / b
          ↔ u0 = -(quadCoeff t C H sigma) / b) := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {t C H sigma b u : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 < sigma) (_hb : 0 < b) (_hu : 0 < u) (_hlo : t < -b * u) (_hhi : -b * u < t + C) ,
    (orderSq (quadCoeff t C H
        (recoverWidth t C H (-b * u))) b = u
      ∧ ∀ s2 : Rat, 0 ≤ s2 →
          orderSq (quadCoeff t C H s2) b = u →
          s2 = recoverWidth t C H (-b * u))
    ∧ (orderSq (quadCoeff (-b * u - C * hes H sigma)
          C H sigma) b = u
      ∧ ∀ t2 : Rat,
          orderSq (quadCoeff t2 C H sigma) b = u →
          t2 = -b * u - C * hes H sigma)
    ∧ (orderSq (quadCoeff t
          ((-b * u - t) / hes H sigma) H sigma) b = u
      ∧ ∀ C2 : Rat, 0 < C2 →
          orderSq (quadCoeff t C2 H sigma) b = u →
          C2 = (-b * u - t) / hes H sigma) := driven_attainment

theorem width_regimes_challenge :
    ∀ {t C H b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hb : 0 < b) ,
    quadCoeff t C H 0 = t
    ∧ quadCoeff t C H H = t + C / 2
    ∧ quadCoeff t C H (H / 2) = t + C / 3
    ∧ critWidth (-(C / 2)) C H = H
    ∧ (∀ sigma : Rat, 0 ≤ sigma →
        t ≤ quadCoeff t C H sigma
        ∧ quadCoeff t C H sigma < t + C)
    ∧ (t < 0 → orderSq (quadCoeff t C H 0) b = -t / b)
    ∧ (0 ≤ t → ∀ sigma : Rat, 0 ≤ sigma →
        orderSq (quadCoeff t C H sigma) b = 0)
    ∧ (t ≤ -C → ∀ sigma : Rat, 0 ≤ sigma →
        0 < orderSq (quadCoeff t C H sigma) b) := width_regimes

theorem scaling_regimes_challenge :
    ∀ {t C H sigma b k : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_hk : 0 < k) ,
    quadCoeff t C (k * H) (k * sigma)
      = quadCoeff t C H sigma
    ∧ orderSq (quadCoeff t C (k * H) (k * sigma)) b
      = orderSq (quadCoeff t C H sigma) b
    ∧ minEnergy (quadCoeff t C (k * H) (k * sigma)) b
      = minEnergy (quadCoeff t C H sigma) b
    ∧ recoverWidth t C (k * H) (quadCoeff t C H sigma)
      = k * sigma
    ∧ (quadCoeff t C H sigma < 0 →
        orderSq (quadCoeff t C H sigma) (k * b)
          = orderSq (quadCoeff t C H sigma) b / k)
    ∧ quadCoeff (k * t) (k * C) H sigma
      = k * quadCoeff t C H sigma
    ∧ (quadCoeff t C H sigma < 0 →
        orderSq (k * quadCoeff t C H sigma) b
          = k * orderSq (quadCoeff t C H sigma) b) := scaling_regimes

theorem degeneracy_obstruction_challenge :
    ∀ {t C H sigma b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 < sigma) (_hb : 0 < b) ,
    (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (orderSq (quadCoeff t C H' s') b) = s')
    ∧ (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (quadCoeff t C H' s') = s')
    ∧ (¬ ∃ f : Rat → Rat, ∀ H' s' : Rat,
        0 < H' → 0 ≤ s' →
        f (minEnergy (quadCoeff t C H' s') b) = s')
    ∧ quadCoeff t C (2 * H) (2 * sigma)
      = quadCoeff t C H sigma := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {t C H sigma b : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ht1 : -C < t) (_ht2 : t < 0) ,
    (quadCoeff t C H sigma < 0 →
      minEnergy (quadCoeff t C H sigma) b
        = -(b / 4) * orderSq (quadCoeff t C H sigma) b
            * orderSq (quadCoeff t C H sigma) b)
    ∧ (quadCoeff t C H sigma < 0 →
        curvature (quadCoeff t C H sigma) b
          = 2 * b * orderSq (quadCoeff t C H sigma) b)
    ∧ (critWidth t C H < sigma →
        orderSq (quadCoeff t C H sigma) b = 0)
    ∧ ¬ orderSq (quadCoeff t C H sigma) b < 0
    ∧ ¬ 0 < minEnergy (quadCoeff t C H sigma) b
    ∧ (∀ u : Rat, 0 ≤ u →
        minEnergy (quadCoeff t C H sigma) b
          ≤ freeEnergy (quadCoeff t C H sigma) b u) := falsification_kill_criteria

theorem capstone_landau_order_interface_challenge :
    ∀ {t C H sigma b h u0 : Rat} (_hC : 0 < C) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hb : 0 < b) (_ht1 : -C < t) (_ht2 : t < 0) (_hq0 : 0 ≤ 1 - h * b) (_hq1 : 1 - h * b < 1) ,
    (sigma < critWidth t C H
      ↔ 0 < orderSq (quadCoeff t C H sigma) b)
    ∧ (∀ u : Rat, 0 ≤ u →
        minEnergy (quadCoeff t C H sigma) b
          ≤ freeEnergy (quadCoeff t C H sigma) b u)
    ∧ recoverWidth t C H (quadCoeff t C H sigma)
      = sigma
    ∧ (∃ n : Nat,
        -(1 : Rat) ≤ relaxIter (quadCoeff t C H sigma)
            b h u0 n - (-(quadCoeff t C H sigma) / b)
        ∧ relaxIter (quadCoeff t C H sigma) b h u0 n
            - (-(quadCoeff t C H sigma) / b) ≤ 1)
    ∧ (quadCoeff t C H sigma < 0 →
        curvature (quadCoeff t C H sigma) b
          = -2 * quadCoeff t C H sigma) := capstone_landau_order_interface

