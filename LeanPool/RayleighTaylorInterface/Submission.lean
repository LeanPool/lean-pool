/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.RayleighTaylorInterface.Attainment
public import LeanPool.RayleighTaylorInterface.Basic
public import LeanPool.RayleighTaylorInterface.Evolution
public import LeanPool.RayleighTaylorInterface.Falsification
public import LeanPool.RayleighTaylorInterface.Interval
public import LeanPool.RayleighTaylorInterface.Regimes

open LeanPool.RayleighTaylorInterface

challenge_pair

theorem mixing_profile_exact_challenge :
    ∀ {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    mixHeavy h l H sigma + mixLight h l H sigma
        = h + l
      ∧ mixHeavy h l H sigma - mixLight h l H sigma
        = (h - l) * soft H sigma
      ∧ atwood (mixHeavy h l H sigma)
          (mixLight h l H sigma)
        = atwoodEff h l H sigma
      ∧ l < mixLight h l H sigma
      ∧ mixLight h l H sigma < mixHeavy h l H sigma
      ∧ mixHeavy h l H sigma < h
      ∧ soft H sigma + hes H sigma = 1
      ∧ 0 < soft H sigma ∧ soft H sigma < 1
      ∧ soft H H = 1 / 2 := mixing_profile_exact

theorem sign_regime_exact_challenge :
    ∀ {h l H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l)
    (_hH : 0 < H) (_hs : 0 < sigma) ,
    (l < h → 0 < atwoodEff h l H sigma
      ∧ atwoodEff h l H sigma < atwood h l)
      ∧ (h = l → atwoodEff h l H sigma = 0)
      ∧ (h < l → atwood h l < atwoodEff h l H sigma
        ∧ atwoodEff h l H sigma < 0)
      ∧ -1 < atwood h l ∧ atwood h l < 1
      ∧ atwoodEff h l H sigma
        = atwood h l * soft H sigma := sign_regime_exact

theorem growth_band_threshold_challenge :
    ∀ {h l g T H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k) ,
    (0 < growthSq h l g T H sigma k
      ↔ k * k < critKsq h l g T H sigma)
      ∧ (growthSq h l g T H sigma k = 0
        ↔ k * k = critKsq h l g T H sigma)
      ∧ (growthSq h l g T H sigma k < 0
        ↔ critKsq h l g T H sigma < k * k)
      ∧ 0 < critKsq h l g T H sigma
      ∧ growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k
      ∧ sharpGrowthSq h l g T k
          - growthSq h l g T H sigma k
        = sharpBuoy h l g * hes H sigma * k := growth_band_threshold

theorem width_elimination_threshold_challenge :
    ∀ {h l g T H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k) ,
    (growthSq h l g T H sigma k < 0
      ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma)
      ∧ (0 < growthSq h l g T H sigma k
        ↔ sigma
          < H * (sharpBuoy h l g / (T * k * k) - 1))
      ∧ 0 < growthSq h l g 0 H sigma k
      ∧ growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k := width_elimination_threshold

theorem cross_readout_consistency_challenge :
    ∀ {h l g T H sigma k1 k2 : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (_hk1 : 0 < k1) (_hk2 : 0 < k2) (_hne : k1 ≠ k2) ,
    buoyRec (growthSq h l g T H sigma k1) k1
        (growthSq h l g T H sigma k2) k2
      = buoy h l g H sigma
      ∧ tensionRec (growthSq h l g T H sigma k1) k1
          (growthSq h l g T H sigma k2) k2
        = T
      ∧ recoveredWidth (sharpBuoy h l g) H
          (buoy h l g H sigma)
        = sigma
      ∧ recoveredSoft (sharpBuoy h l g)
          (buoy h l g H sigma)
        = soft H sigma := cross_readout_consistency

theorem width_identification_challenge :
    ∀ {h l g H s1 s2 : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H)
    (_h1 : 0 < s1) (_h2 : 0 < s2) ,
    recoveredWidth (sharpBuoy h l g) H
        (buoy h l g H s1)
      = s1
      ∧ (buoy h l g H s1 = buoy h l g H s2
        ↔ s1 = s2)
      ∧ (soft H s1 = soft H s2 ↔ s1 = s2)
      ∧ (s1 < s2 → buoy h l g H s2
          < buoy h l g H s1) := width_identification

theorem monotonicity_exact_challenge :
    ∀ {h1 h2 l1 l2 g1 g2 T1 T2 H s1 s2 k : Rat}
    (_hh1 : 0 < h1) (_hh2 : h1 < h2)
    (_hl1 : 0 < l1) (_hl2 : l1 < l2)
    (_hg1 : 0 < g1) (_hg2 : g1 < g2)
    (_hT : T1 < T2) (_hH : 0 < H)
    (_hs1 : 0 < s1) (_hs2 : s1 < s2) (_hk : 0 < k)
    (_hlt : l1 < h1) ,
    buoy h1 l1 g1 H s2 < buoy h1 l1 g1 H s1
      ∧ growthSq h1 l1 g1 T1 H s2 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ growthSq h1 l1 g1 T2 H s1 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ buoy h1 l1 g1 H s1 < buoy h2 l1 g1 H s1
      ∧ buoy h1 l2 g1 H s1 < buoy h1 l1 g1 H s1
      ∧ buoy h1 l1 g1 H s1 < buoy h1 l1 g2 H s1 := monotonicity_exact

theorem interval_readout_bounds_challenge :
    ∀ {a H y ylo yhi : Rat}
    (_ha : 0 < a) (_hH : 0 < H)
    (_hlo : 0 < ylo) (_hle : ylo ≤ yhi)
    (_hy1 : ylo ≤ y) (_hy2 : y ≤ yhi) ,
    recoveredWidth a H yhi ≤ recoveredWidth a H y
      ∧ recoveredWidth a H y ≤ recoveredWidth a H ylo
      ∧ recoveredWidth a H ylo
          - recoveredWidth a H yhi
        = H * a * (yhi - ylo) / (ylo * yhi)
      ∧ (∃ z : Rat, ylo ≤ z ∧ z ≤ yhi
          ∧ recoveredWidth a H z
            = recoveredWidth a H ylo)
      ∧ (∃ z : Rat, ylo ≤ z ∧ z ≤ yhi
          ∧ recoveredWidth a H z
            = recoveredWidth a H yhi) := interval_readout_bounds

theorem interval_width_bounds_challenge :
    ∀ {h l g T H slo shi sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T) (_hH : 0 < H)
    (_hlo : 0 < slo) (_hle : slo ≤ shi)
    (_h1 : slo ≤ sigma) (_h2 : sigma ≤ shi)
    (_hk : 0 < k) ,
    buoy h l g H shi ≤ buoy h l g H sigma
      ∧ buoy h l g H sigma ≤ buoy h l g H slo
      ∧ growthSq h l g T H shi k
          ≤ growthSq h l g T H sigma k
      ∧ growthSq h l g T H sigma k
          ≤ growthSq h l g T H slo k
      ∧ buoy h l g H slo - buoy h l g H shi
        = sharpBuoy h l g * H * (shi - slo)
          / ((H + slo) * (H + shi)) := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {h1 l1 g1 h2 l2 g2 H sigma
      y1lo y1hi y2lo y2hi : Rat}
    (_hh1 : 0 < h1) (_hl1 : 0 < l1) (_hlt1 : l1 < h1)
    (_hg1 : 0 < g1)
    (_hh2 : 0 < h2) (_hl2 : 0 < l2) (_hlt2 : l2 < h2)
    (_hg2 : 0 < g2)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hlo1 : 0 < y1lo) (_hlo2 : 0 < y2lo)
    (_hy11 : y1lo ≤ buoy h1 l1 g1 H sigma)
    (_hy12 : buoy h1 l1 g1 H sigma ≤ y1hi)
    (_hy21 : y2lo ≤ buoy h2 l2 g2 H sigma)
    (_hy22 : buoy h2 l2 g2 H sigma ≤ y2hi) ,
    ¬ recoveredWidth (sharpBuoy h1 l1 g1) H y1lo
        < recoveredWidth (sharpBuoy h2 l2 g2) H y2hi
      ∧ ¬ recoveredWidth (sharpBuoy h2 l2 g2) H y2lo
          < recoveredWidth (sharpBuoy h1 l1 g1) H y1hi
      ∧ recoveredWidth (sharpBuoy h1 l1 g1) H y1hi
          ≤ sigma
      ∧ sigma
          ≤ recoveredWidth (sharpBuoy h1 l1 g1) H y1lo
      ∧ recoveredWidth (sharpBuoy h2 l2 g2) H y2hi
          ≤ sigma
      ∧ sigma
          ≤ recoveredWidth (sharpBuoy h2 l2 g2) H y2lo := interval_common_width

theorem evolution_closed_form_challenge :
    ∀ {h l g T H sigma k s0 d u0 du a0 f : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k)
    (_hs0 : 0 < s0) (_hd : 0 < d) (_hdu : 0 < du)
    (_ha0 : 0 < a0) (_hf : 0 < f) ,
    (∃ n : Nat, critKsq h l g T H sigma < uRamp u0 du n
      ∧ ∀ m : Nat, n ≤ m
        → critKsq h l g T H sigma < uRamp u0 du m)
      ∧ (∃ n : Nat,
          H * (sharpBuoy h l g / (T * k * k) - 1)
            < widthRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m
            → growthSq h l g T H (widthRamp s0 d m) k
              < 0)
      ∧ (∀ n : Nat, ampIter a0 f n = a0 * f ^ n)
      ∧ (∀ n : Nat, 0 < ampIter a0 f n)
      ∧ (∀ n : Nat,
          uRamp u0 du (n + 1) = uRamp u0 du n + du) := evolution_closed_form

theorem accumulation_exact_challenge :
    ∀ {h l g T H sigma u0 d a0 f target tol : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_hd : 0 < d) (_ha0 : 0 < a0)
    (_hf : 1 < f) (_htol : 0 < tol) ,
    (∀ n : Nat,
      2 * marginSum h l g T H sigma u0 d n
        = 2 * n * (critKsq h l g T H sigma - u0)
          - d * n * ((n : Rat) - 1))
      ∧ (∃ n : Nat, marginSum h l g T H sigma u0 d n < 0)
      ∧ (∃ n : Nat, target < ampIter a0 f n)
      ∧ (∃ n : Nat, ampIter a0 (f⁻¹) n < tol) := accumulation_exact

theorem tolerance_attainment_challenge :
    ∀ {h l g T H k tol : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T) (_hH : 0 < H)
    (_hk : 0 < k) (_htol : 0 < tol) ,
    (∃ sigma : Rat, 0 < sigma
      ∧ buoy h l g H sigma < tol
      ∧ growthSq h l g T H sigma k < tol * k)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ growthSq h l g T H sigma k < 0)
      ∧ (∀ sigma : Rat, 0 < sigma
          → 0 < growthSq h l g 0 H sigma k) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {h l g H sigma : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma) ,
    buoy h l g H sigma ≠ 0
      ∧ buoy h l g H sigma ≠ sharpBuoy h l g
      ∧ soft H sigma ≠ 0
      ∧ soft H sigma ≠ 1
      ∧ atwoodEff h l H sigma ≠ 0
      ∧ atwoodEff h l H sigma ≠ atwood h l := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {h l g H sigma k y yg : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (_hk : 0 < k)
    (_hy0 : 0 < y) (_hy1 : y < sharpBuoy h l g)
    (_hyg : 0 < yg)
    (_hyk : yg < buoy h l g H sigma * k) ,
    (∃ s2 : Rat, 0 < s2
      ∧ buoy h l g H s2 = y
      ∧ ∀ s3 : Rat, 0 < s3
          → buoy h l g H s3 = y → s3 = s2)
      ∧ (∃ g2 : Rat, 0 < g2
          ∧ buoy h l g2 H sigma = yg
          ∧ ∀ g3 : Rat, buoy h l g3 H sigma = yg
              → g3 = g2)
      ∧ (∃ T : Rat, 0 < T
          ∧ growthSq h l g T H sigma k = yg
          ∧ ∀ T2 : Rat,
              growthSq h l g T2 H sigma k = yg
              → T2 = T) := driven_attainment

theorem width_regimes_challenge :
    ∀ {h l g T H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 ≤ T) (_hH : 0 < H)
    (_hs : 0 < sigma) (_hk : 0 < k) ,
    buoy h l g H 0 = sharpBuoy h l g
      ∧ growthSq h l g T H 0 k
        = sharpGrowthSq h l g T k
      ∧ buoy h l g H H = sharpBuoy h l g / 2
      ∧ buoy h l g H sigma
          < sharpBuoy h l g * H / sigma
      ∧ growthSq h h g T H sigma k = -T * k * k * k
      ∧ growthSq l h g T H sigma k < 0 := width_regimes

theorem scaling_regimes_challenge :
    ∀ {c h l g T H sigma k : Rat}
    (_hc : 0 < c) (_hh : 0 < h) (_hl : 0 < l)
    (_hlt : l < h) (_hg : 0 < g)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k) ,
    atwood (c * h) (c * l) = atwood h l
      ∧ soft (c * H) (c * sigma) = soft H sigma
      ∧ buoy h l g (c * H) (c * sigma)
        = buoy h l g H sigma
      ∧ buoy (c * h) (c * l) g H sigma
        = buoy h l g H sigma
      ∧ buoy h l (c * g) H sigma
        = c * buoy h l g H sigma
      ∧ growthSq h l g T H sigma (c * k)
        = c * (buoy h l g H sigma * k)
          - T * (c * k) * (c * k) * (c * k) := scaling_regimes

theorem degeneracy_obstruction_challenge :
    ∀ {h l g H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hH : 0 < H) (_hs : 0 < sigma)
    (_hk : 0 < k) ,
    (buoy h l g (2 * H) (2 * sigma)
        = buoy h l g H sigma
      ∧ (2 : Rat) * sigma ≠ sigma)
      ∧ (¬ ∃ F : Rat -> Rat,
          ∀ H2 s2 : Rat, 0 < H2 → 0 < s2
            → F (buoy h l g H2 s2) = s2)
      ∧ (∃ T1 T2 s2 : Rat, 0 < s2 ∧ s2 ≠ sigma
          ∧ growthSq h l g T1 H sigma k
            = growthSq h l g T2 H s2 k) := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {h l g T H sigma k k1 k2 k3 G1 G2 G3 : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k)
    (_hk1 : 0 < k1) (_hk2 : 0 < k2) (_hne : k1 ≠ k2) ,
    (sharpGrowthSq h l g T k
        ≤ growthSq h l g T H sigma k → False)
      ∧ (0 ≤ growthSq l h g T H sigma k → False)
      ∧ (G3 ≠ buoyRec G1 k1 G2 k2 * k3
            - tensionRec G1 k1 G2 k2 * k3 * k3 * k3
          → ¬ (G1 = growthSq h l g T H sigma k1
              ∧ G2 = growthSq h l g T H sigma k2
              ∧ G3 = growthSq h l g T H sigma k3))
      ∧ (growthSq h l g T H sigma k < 0
          → H * (sharpBuoy h l g / (T * k * k) - 1)
            < sigma) := falsification_kill_criteria

theorem capstone_rayleigh_taylor_interface_challenge :
    ∀ {h l g T H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma) (_hk : 0 < k) ,
    mixHeavy h l H sigma + mixLight h l H sigma
        = h + l
      ∧ atwood (mixHeavy h l H sigma)
          (mixLight h l H sigma)
        = atwood h l * soft H sigma
      ∧ buoy h l g H sigma
        = sharpBuoy h l g * soft H sigma
      ∧ buoy h l g H sigma < sharpBuoy h l g
      ∧ (growthSq h l g T H sigma k < 0
          ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
            < sigma)
      ∧ 0 < growthSq h l g 0 H sigma k
      ∧ growthSq l h g T H sigma k < 0
      ∧ recoveredWidth (sharpBuoy h l g) H
          (buoy h l g H sigma)
        = sigma := capstone_rayleigh_taylor_interface
