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
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hH : 0 < H) (hs : 0 < sigma) ,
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
      ∧ soft H H = 1 / 2 := sorry

theorem sign_regime_exact_challenge :
    ∀ {h l H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l)
    (hH : 0 < H) (hs : 0 < sigma) ,
    (l < h → 0 < atwoodEff h l H sigma
      ∧ atwoodEff h l H sigma < atwood h l)
      ∧ (h = l → atwoodEff h l H sigma = 0)
      ∧ (h < l → atwood h l < atwoodEff h l H sigma
        ∧ atwoodEff h l H sigma < 0)
      ∧ -1 < atwood h l ∧ atwood h l < 1
      ∧ atwoodEff h l H sigma
        = atwood h l * soft H sigma := sorry

theorem growth_band_threshold_challenge :
    ∀ {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) ,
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
        = sharpBuoy h l g * hes H sigma * k := sorry

theorem width_elimination_threshold_challenge :
    ∀ {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) ,
    (growthSq h l g T H sigma k < 0
      ↔ H * (sharpBuoy h l g / (T * k * k) - 1)
        < sigma)
      ∧ (0 < growthSq h l g T H sigma k
        ↔ sigma
          < H * (sharpBuoy h l g / (T * k * k) - 1))
      ∧ 0 < growthSq h l g 0 H sigma k
      ∧ growthSq h l g T H sigma k
        < sharpGrowthSq h l g T k := sorry

theorem cross_readout_consistency_challenge :
    ∀ {h l g T H sigma k1 k2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) ,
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
        = soft H sigma := sorry

theorem width_identification_challenge :
    ∀ {h l g H s1 s2 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H)
    (h1 : 0 < s1) (h2 : 0 < s2) ,
    recoveredWidth (sharpBuoy h l g) H
        (buoy h l g H s1)
      = s1
      ∧ (buoy h l g H s1 = buoy h l g H s2
        ↔ s1 = s2)
      ∧ (soft H s1 = soft H s2 ↔ s1 = s2)
      ∧ (s1 < s2 → buoy h l g H s2
          < buoy h l g H s1) := sorry

theorem monotonicity_exact_challenge :
    ∀ {h1 h2 l1 l2 g1 g2 T1 T2 H s1 s2 k : Rat}
    (hh1 : 0 < h1) (hh2 : h1 < h2)
    (hl1 : 0 < l1) (hl2 : l1 < l2)
    (hg1 : 0 < g1) (hg2 : g1 < g2)
    (hT : T1 < T2) (hH : 0 < H)
    (hs1 : 0 < s1) (hs2 : s1 < s2) (hk : 0 < k)
    (hlt : l1 < h1) ,
    buoy h1 l1 g1 H s2 < buoy h1 l1 g1 H s1
      ∧ growthSq h1 l1 g1 T1 H s2 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ growthSq h1 l1 g1 T2 H s1 k
        < growthSq h1 l1 g1 T1 H s1 k
      ∧ buoy h1 l1 g1 H s1 < buoy h2 l1 g1 H s1
      ∧ buoy h1 l2 g1 H s1 < buoy h1 l1 g1 H s1
      ∧ buoy h1 l1 g1 H s1 < buoy h1 l1 g2 H s1 := sorry

theorem interval_readout_bounds_challenge :
    ∀ {a H y ylo yhi : Rat}
    (ha : 0 < a) (hH : 0 < H)
    (hlo : 0 < ylo) (hle : ylo ≤ yhi)
    (hy1 : ylo ≤ y) (hy2 : y ≤ yhi) ,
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
            = recoveredWidth a H yhi) := sorry

theorem interval_width_bounds_challenge :
    ∀ {h l g T H slo shi sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (_hT : 0 < T) (hH : 0 < H)
    (hlo : 0 < slo) (hle : slo ≤ shi)
    (h1 : slo ≤ sigma) (h2 : sigma ≤ shi)
    (hk : 0 < k) ,
    buoy h l g H shi ≤ buoy h l g H sigma
      ∧ buoy h l g H sigma ≤ buoy h l g H slo
      ∧ growthSq h l g T H shi k
          ≤ growthSq h l g T H sigma k
      ∧ growthSq h l g T H sigma k
          ≤ growthSq h l g T H slo k
      ∧ buoy h l g H slo - buoy h l g H shi
        = sharpBuoy h l g * H * (shi - slo)
          / ((H + slo) * (H + shi)) := sorry

theorem interval_common_width_challenge :
    ∀ {h1 l1 g1 h2 l2 g2 H sigma
      y1lo y1hi y2lo y2hi : Rat}
    (hh1 : 0 < h1) (hl1 : 0 < l1) (hlt1 : l1 < h1)
    (hg1 : 0 < g1)
    (hh2 : 0 < h2) (hl2 : 0 < l2) (hlt2 : l2 < h2)
    (hg2 : 0 < g2)
    (hH : 0 < H) (hs : 0 < sigma)
    (hlo1 : 0 < y1lo) (hlo2 : 0 < y2lo)
    (hy11 : y1lo ≤ buoy h1 l1 g1 H sigma)
    (hy12 : buoy h1 l1 g1 H sigma ≤ y1hi)
    (hy21 : y2lo ≤ buoy h2 l2 g2 H sigma)
    (hy22 : buoy h2 l2 g2 H sigma ≤ y2hi) ,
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
          ≤ recoveredWidth (sharpBuoy h2 l2 g2) H y2lo := sorry

theorem evolution_closed_form_challenge :
    ∀ {h l g T H sigma k s0 d u0 du a0 f : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (_hs : 0 < sigma) (hk : 0 < k)
    (hs0 : 0 < s0) (hd : 0 < d) (hdu : 0 < du)
    (ha0 : 0 < a0) (hf : 0 < f) ,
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
          uRamp u0 du (n + 1) = uRamp u0 du n + du) := sorry

theorem accumulation_exact_challenge :
    ∀ {h l g T H sigma u0 d a0 f target tol : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (_hT : 0 < T)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (hd : 0 < d) (ha0 : 0 < a0)
    (hf : 1 < f) (htol : 0 < tol) ,
    (∀ n : Nat,
      2 * marginSum h l g T H sigma u0 d n
        = 2 * n * (critKsq h l g T H sigma - u0)
          - d * n * ((n : Rat) - 1))
      ∧ (∃ n : Nat, marginSum h l g T H sigma u0 d n < 0)
      ∧ (∃ n : Nat, target < ampIter a0 f n)
      ∧ (∃ n : Nat, ampIter a0 (f⁻¹) n < tol) := sorry

theorem tolerance_attainment_challenge :
    ∀ {h l g T H k tol : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T) (hH : 0 < H)
    (hk : 0 < k) (htol : 0 < tol) ,
    (∃ sigma : Rat, 0 < sigma
      ∧ buoy h l g H sigma < tol
      ∧ growthSq h l g T H sigma k < tol * k)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ growthSq h l g T H sigma k < 0)
      ∧ (∀ sigma : Rat, 0 < sigma
          → 0 < growthSq h l g 0 H sigma k) := sorry

theorem finite_arrival_obstruction_challenge :
    ∀ {h l g H sigma : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma) ,
    buoy h l g H sigma ≠ 0
      ∧ buoy h l g H sigma ≠ sharpBuoy h l g
      ∧ soft H sigma ≠ 0
      ∧ soft H sigma ≠ 1
      ∧ atwoodEff h l H sigma ≠ 0
      ∧ atwoodEff h l H sigma ≠ atwood h l := sorry

theorem driven_attainment_challenge :
    ∀ {h l g H sigma k y yg : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k)
    (hy0 : 0 < y) (hy1 : y < sharpBuoy h l g)
    (hyg : 0 < yg)
    (hyk : yg < buoy h l g H sigma * k) ,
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
              → T2 = T) := sorry

theorem width_regimes_challenge :
    ∀ {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 ≤ T) (hH : 0 < H)
    (hs : 0 < sigma) (hk : 0 < k) ,
    buoy h l g H 0 = sharpBuoy h l g
      ∧ growthSq h l g T H 0 k
        = sharpGrowthSq h l g T k
      ∧ buoy h l g H H = sharpBuoy h l g / 2
      ∧ buoy h l g H sigma
          < sharpBuoy h l g * H / sigma
      ∧ growthSq h h g T H sigma k = -T * k * k * k
      ∧ growthSq l h g T H sigma k < 0 := sorry

theorem scaling_regimes_challenge :
    ∀ {c h l g T H sigma k : Rat}
    (hc : 0 < c) (hh : 0 < h) (hl : 0 < l)
    (_hlt : l < h) (_hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma) (_hk : 0 < k) ,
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
          - T * (c * k) * (c * k) * (c * k) := sorry

theorem degeneracy_obstruction_challenge :
    ∀ {h l g H sigma k : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hk : 0 < k) ,
    (buoy h l g (2 * H) (2 * sigma)
        = buoy h l g H sigma
      ∧ (2 : Rat) * sigma ≠ sigma)
      ∧ (¬ ∃ F : Rat -> Rat,
          ∀ H2 s2 : Rat, 0 < H2 → 0 < s2
            → F (buoy h l g H2 s2) = s2)
      ∧ (∃ T1 T2 s2 : Rat, 0 < s2 ∧ s2 ≠ sigma
          ∧ growthSq h l g T1 H sigma k
            = growthSq h l g T2 H s2 k) := sorry

theorem falsification_kill_criteria_challenge :
    ∀ {h l g T H sigma k k1 k2 k3 G1 G2 G3 : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2) ,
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
            < sigma) := sorry

theorem capstone_rayleigh_taylor_interface_challenge :
    ∀ {h l g T H sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) (hk : 0 < k) ,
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
        = sigma := sorry
