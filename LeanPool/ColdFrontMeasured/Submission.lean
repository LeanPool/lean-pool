/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ColdFrontMeasured.Attenuation
public import LeanPool.ColdFrontMeasured.Basic
public import LeanPool.ColdFrontMeasured.Falsification
public import LeanPool.ColdFrontMeasured.Intervals
public import LeanPool.ColdFrontMeasured.Precision
public import LeanPool.ColdFrontMeasured.SignDecisiveness

namespace LeanPool.ColdFrontMeasured

challenge_pair

theorem zOf_image_exact_challenge {clo chi qlo qhi z : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi)
    (hz1 : clo * qlo ≤ z) (hz2 : z ≤ chi * qhi) :
    ∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ zOf c q = z := zOf_image_exact hclo hqlo hc hq hz1 hz2

theorem bounce_image_exact_challenge {clo chi qlo qhi r : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (bounceOf (clo * qlo) ≤ r
      ∧ r ≤ bounceOf (chi * qhi))
    ↔ ∃ c q : Rat, InBox clo chi qlo qhi c q
      ∧ bounceOf (zOf c q) = r := bounce_image_exact hclo hqlo hc hq

theorem sign_decisive_pos_iff_challenge {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisivePos clo chi qlo qhi ↔ 1 < clo * qlo := sign_decisive_pos_iff hclo hqlo hc hq

theorem sign_decisive_neg_iff_challenge {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    SignDecisiveNeg clo chi qlo qhi ↔ chi * qhi < 1 := sign_decisive_neg_iff hclo hqlo hc hq

theorem box_trichotomy_challenge {clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc : clo ≤ chi) (hq : qlo ≤ qhi) :
    (SignDecisivePos clo chi qlo qhi ∧ 1 < clo * qlo)
    ∨ (SignDecisiveNeg clo chi qlo qhi
      ∧ chi * qhi < 1)
    ∨ ((∃ c q : Rat, InBox clo chi qlo qhi c q
        ∧ bounceOf (zOf c q) = 0)
      ∧ clo * qlo ≤ 1 ∧ 1 ≤ chi * qhi) := box_trichotomy hclo hqlo hc hq

theorem a3667_measured_tight_challenge {c q : Rat}
    (h : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) c q) :
    362 / 1000 < bounceOf (zOf c q)
    ∧ bounceOf (zOf c q) < 566 / 1000
    ∧ 131 / 1000 < reflected (bounceOf (zOf c q))
    ∧ reflected (bounceOf (zOf c q)) < 321 / 1000
    ∧ 679 / 1000 < transmitted (bounceOf (zOf c q))
    ∧ transmitted (bounceOf (zOf c q)) < 869 / 1000 := a3667_measured_tight h

theorem rxcj_measured_tight_challenge {c q : Rat}
    (h : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) c q) :
    -56 / 1000 < bounceOf (zOf c q)
    ∧ bounceOf (zOf c q) < 102 / 1000
    ∧ reflected (bounceOf (zOf c q)) < 2601 / 250000
    ∧ 247399 / 250000
        < transmitted (bounceOf (zOf c q)) := rxcj_measured_tight h

theorem rxcj_sign_not_determined_challenge :
    (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ bounceOf (zOf c q) < 0)
    ∧ (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ 0 < bounceOf (zOf c q))
    ∧ (∃ c q : Rat,
      InBox (132 / 100) (142 / 100) (678 / 1000)
        (864 / 1000) c q
      ∧ bounceOf (zOf c q) = 0) := rxcj_sign_not_determined

theorem rel_halfwidth_threshold_challenge {z0 delta : Rat}
    (hz0 : 1 < z0) :
    1 < z0 * (1 - delta) ↔ delta < 1 - 1 / z0 := rel_halfwidth_threshold hz0

theorem rxcj_precision_threshold_challenge {q : Rat}
    (hq : 0 < q) (h : q ^ 2 = 201 / 345) :
    (∀ delta : Rat, delta ≤ 43 / 1000 →
      1 < zOf (137 / 100) q * (1 - delta))
    ∧ (∀ delta : Rat, 45 / 1000 ≤ delta →
      ¬ 1 < zOf (137 / 100) q * (1 - delta)) := rxcj_precision_threshold hq h

theorem allocation_iff_challenge {c0 q0 u v : Rat}
    (hc0 : 0 < c0) (hq0 : 0 < q0)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    SignDecisivePos (c0 * (1 - u)) (c0 * (1 + u))
        (q0 * (1 - v)) (q0 * (1 + v))
    ↔ 1 < zOf c0 q0 * (1 - u) * (1 - v) := allocation_iff hc0 hq0 hu0 hu1 hv0 hv1

theorem a3667_robustness_challenge (delta : Rat) :
    1 < (2139 / 1000 : Rat) * (1 - delta)
    ↔ delta < 1139 / 2139 := a3667_robustness delta

theorem attenuation_degeneracy_challenge {z y : Rat}
    (hz : 1 < z) (hy : 0 < y) (hyle : y ≤ bounceOf z) :
    ∃ t : Rat, 0 ≤ t ∧ rEff z t = y
      ∧ ∀ t' : Rat, 0 ≤ t' → rEff z t' = y → t' = t := attenuation_degeneracy hz hy hyle

theorem rEff_image_exact_challenge {zlo zhi T y : Rat}
    (hzlo : 1 ≤ zlo) (hz : zlo ≤ zhi) (hT : 0 ≤ T) :
    (bounceOf zlo / (1 + T) ≤ y ∧ y ≤ bounceOf zhi)
    ↔ ∃ z t : Rat, zlo ≤ z ∧ z ≤ zhi
      ∧ 0 ≤ t ∧ t ≤ T ∧ rEff z t = y := rEff_image_exact hzlo hz hT

theorem measured_57_forces_challenge {z alpha : Rat}
    (hz : 0 < z) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (h : 57 / 100 ≤ alpha * bounceOf z) :
    157 / 43 ≤ z ∧ 3619 / 1000 < z
    ∧ (alpha < 1 → 157 / 43 < z) := measured_57_forces hz ha0 ha1 h

theorem front_ordering_challenge {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX) :
    bounceOf (zOf cX qX) < bounceOf (zOf cA qA)
    ∧ reflected (bounceOf (zOf cX qX))
      < reflected (bounceOf (zOf cA qA))
    ∧ 260 / 1000
      < bounceOf (zOf cA qA) - bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cA qA) - bounceOf (zOf cX qX)
      < 622 / 1000
    ∧ 306 / 1000
      < bounceOf (zOf cA qA) + bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cA qA) + bounceOf (zOf cX qX)
      < 668 / 1000 := front_ordering hA hX

theorem capstone_measured_fronts_challenge {cA qA cX qX : Rat}
    (hA : InBox (31 / 10) (47 / 10) (69 / 100)
      (767 / 1000) cA qA)
    (hX : InBox (132 / 100) (142 / 100) (678 / 1000)
      (864 / 1000) cX qX) :
    SignDecisivePos (31 / 10) (47 / 10) (69 / 100)
        (767 / 1000)
    ∧ ¬ SignDecisivePos (132 / 100) (142 / 100)
        (678 / 1000) (864 / 1000)
    ∧ 362 / 1000 < bounceOf (zOf cA qA)
    ∧ bounceOf (zOf cA qA) < 566 / 1000
    ∧ -56 / 1000 < bounceOf (zOf cX qX)
    ∧ bounceOf (zOf cX qX) < 102 / 1000
    ∧ reflected (bounceOf (zOf cX qX)) < 2601 / 250000
    ∧ bounceOf (zOf cX qX) < bounceOf (zOf cA qA)
    ∧ ∀ alpha : Rat, 0 < alpha → alpha ≤ 1 →
        alpha * bounceOf (zOf cA qA) < 57 / 100 := capstone_measured_fronts hA hX

end LeanPool.ColdFrontMeasured
