/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CarbonAnchor.Basic
public import LeanPool.CarbonAnchor.Replication
public import LeanPool.CarbonAnchor.Anchor
public import LeanPool.CarbonAnchor.Impedance
public import LeanPool.CarbonAnchor.Falsification

namespace LeanPool.CarbonAnchor

challenge_pair

theorem carbon_density_order_spread_challenge :
    0 < densityAmorphous
      ∧ densityAmorphous < densityGraphite
      ∧ densityGraphite < densityDiamond
      ∧ densityDiamond / densityAmorphous = 351 / 200
      ∧ densityGraphite / densityAmorphous = 113 / 100
      ∧ 7 / 4 < densityDiamond / densityAmorphous := carbon_density_order_spread

theorem carbon_count_mass_inverse_bounds_challenge :
    (∀ n a : Rat, a ≠ 0 →
      atomsForMass (massFromAtoms n a) a = n)
      ∧ (∀ m a : Rat, a ≠ 0 →
        massFromAtoms (atomsForMass m a) a = m)
      ∧ InInterval (29 / 10 * 10 ^ 50) (31 / 10 * 10 ^ 50)
          earthCarbonAtomsGate
      ∧ (earthCarbonAtomsRounded - earthCarbonAtomsGate)
          / earthCarbonAtomsRounded = 1 / 1000 := carbon_count_mass_inverse_bounds

theorem replication_scaling_challenge {d k c r s a : Rat}
    (hk : k ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) :
    girthOf c (s * r) = s * girthOf c r
      ∧ areaOf k (s * r) = s ^ 2 * areaOf k r
      ∧ volumeOf k (s * r) = s ^ 3 * volumeOf k r
      ∧ massOf d k (s * r) = s ^ 3 * massOf d k r
      ∧ atomsForMass (massOf d k (s * r)) a
          = s ^ 3 * atomsForMass (massOf d k r) a
      ∧ densityOf (massOf d k (s * r)) k (s * r) = d := replication_scaling hk hr hs ha

theorem density_invariance_characterization_challenge
    {d k c r s t : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hc : c ≠ 0)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    (densityOf (t * massOf d k r) k (s * r) = d ↔ t = s ^ 3)
      ∧ massOf d k r / (girthOf c r) ^ 3 = d * k / c ^ 3
      ∧ massOf d k (s * r) / (girthOf c (s * r)) ^ 3
          = massOf d k r / (girthOf c r) ^ 3 := density_invariance_characterization hd hk hc hr hs

theorem anchor_equal_mass_characterization_challenge
    {d d' k r r' : Rat}
    (hk : k ≠ 0) (hd' : d' ≠ 0) (hr : r ≠ 0) :
    (massOf d k r = massOf d' k r' ↔ d * r ^ 3 = d' * r' ^ 3)
      ∧ (massOf d k r = massOf d' k r' ↔ d / d' = (r' / r) ^ 3) := anchor_equal_mass_characterization hk hd' hr

theorem anchor_conditional_uniqueness_challenge
    {d d' k c r r' : Rat}
    (hd : d ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0)
    (h : massOf d k r = massOf d k r')
    (h' : massOf d k r = massOf d' k r) :
    r = r' ∧ girthOf c r = girthOf c r' ∧ d = d' := anchor_conditional_uniqueness hd hk hr h h'

theorem girth_alone_cannot_fix_mass_challenge {k c r : Rat}
    (hk : 0 < k) (hr : 0 < r) :
    massOf densityDiamond k r
        / massOf densityAmorphous k r = 351 / 200
      ∧ 7 / 4 < massOf densityDiamond k r
          / massOf densityAmorphous k r
      ∧ ¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (girthOf c r') = massOf d k r' := girth_alone_cannot_fix_mass hk hr

theorem mass_alone_cannot_fix_girth_challenge {k c : Rat}
    (hk : k ≠ 0) (hc : c ≠ 0) :
    massOf 1 k 2 = massOf 8 k 1
      ∧ girthOf c 2 ≠ girthOf c 1
      ∧ ¬ ∃ f : Rat → Rat, ∀ d r : Rat,
          f (massOf d k r) = girthOf c r := mass_alone_cannot_fix_girth hk hc

theorem density_interval_radius_bounds_challenge
    {m k r d : Rat}
    (hm : 0 < m) (hk : 0 < k)
    (hd : InInterval densityAmorphous densityDiamond d)
    (h : massOf d k r = m) :
    InInterval (m / (k * densityDiamond))
        (m / (k * densityAmorphous)) (r ^ 3)
      ∧ (m / (k * densityAmorphous))
          / (m / (k * densityDiamond)) = 351 / 200
      ∧ 7 / 4 < (m / (k * densityAmorphous))
          / (m / (k * densityDiamond)) := density_interval_radius_bounds hm hk hd h

theorem declared_earth_readings_consistent_challenge :
    radiusDiamondKm < radiusGraphiteKm
      ∧ radiusGraphiteKm < radiusAmorphousKm
      ∧ densityGraphite * radiusGraphiteKm ^ 3
          < densityAmorphous * radiusAmorphousKm ^ 3
            * (1001 / 1000)
      ∧ absRat ((radiusDiamondKm / radiusAmorphousKm) ^ 3
          - densityAmorphous / densityDiamond) < 1 / 1000
      ∧ 82 / 100 < radiusDiamondKm / radiusAmorphousKm
      ∧ radiusDiamondKm / radiusAmorphousKm < 84 / 100 := declared_earth_readings_consistent

theorem three_percent_iff_challenge {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := three_percent_iff hz

theorem proxy_far_above_three_percent_challenge {z : Rat}
    (hlo : 43 < z) (hhi : z < 44) :
    95 / 100 < rSharp z
      ∧ rSharp z - 3 / 100 > 92 / 100
      ∧ z ≠ 103 / 97 := proxy_far_above_three_percent hlo hhi

theorem attenuation_load_to_three_percent_challenge {r t : Rat}
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (ht : 0 ≤ t) (h : attenuated r t = 3 / 100) :
    11 ≤ t ∧ t ≤ 18
      ∧ loadFor (36 / 100) (3 / 100) = 11
      ∧ loadFor (463 / 1000) (3 / 100) = 433 / 30
      ∧ loadFor (57 / 100) (3 / 100) = 18 := attenuation_load_to_three_percent hr1 hr2 ht h

theorem kw_self_similar_and_sharpening_challenge
    {c w lam s r : Rat}
    (hc : 0 < c) (hw : 0 < w) (hlam : 0 < lam)
    (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    kwOf c (s * w) (s * lam) = kwOf c w lam
      ∧ attenuatedKw r (kwOf c (s * w) (s * lam))
          = attenuatedKw r (kwOf c w lam)
      ∧ kwOf c (s * w) lam < kwOf c w lam
      ∧ attenuatedKw r (kwOf c w lam)
          < attenuatedKw r (kwOf c (s * w) lam) := kw_self_similar_and_sharpening hc hw hlam hs hs1 hr

theorem lambda_missing_obstruction_challenge
    {d k cshape c r w lam lam' refl s : Rat}
    (hc : 0 < c) (hw : 0 < w)
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (hll : lam < lam') (hrefl : 0 < refl)
    (hs : s ≠ 0) :
    (massOf d k r = massOf d k r
      ∧ girthOf cshape r = girthOf cshape r
      ∧ attenuatedKw refl (kwOf c w lam)
          < attenuatedKw refl (kwOf c w lam'))
      ∧ attenuatedKw refl (kwOf c (s * w) (s * lam))
          = attenuatedKw refl (kwOf c w lam) := lambda_missing_obstruction hc hw hlam hlam' hll hrefl hs

theorem falsification_thresholds_challenge {z r t lo hi : Rat}
    (hz : 0 < z) (hzlo : 43 < z) (hzhi : z < 44)
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (ht : 0 ≤ t)
    (hband1 : InInterval lo hi (3 / 100))
    (hband2 : InInterval lo hi (rSharp z)) :
    ((rSharp z < 2 / 100 ∨ 4 / 100 < rSharp z)
        ↔ (z < 51 / 49 ∨ 13 / 12 < z))
      ∧ (t ≤ 10 → 3 / 100 < attenuated r t)
      ∧ (19 ≤ t → attenuated r t < 3 / 100)
      ∧ 92 / 100 < bandWidth lo hi := falsification_thresholds hz hzlo hzhi hr1 hr2 ht hband1 hband2

theorem carbon_capstone_fence_challenge {k c r z t refl w lam lam' : Rat}
    (hk : 0 < k) (hc : 0 < c) (hr : 0 < r)
    (hzlo : 43 < z) (hzhi : z < 44)
    (ht : 0 ≤ t) (hrefl : 0 < refl)
    (hw : 0 < w) (hlam : 0 < lam) (hlam' : 0 < lam')
    (hll : lam < lam') :
    densityDiamond / densityAmorphous = 351 / 200
      ∧ (¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (girthOf c r') = massOf d k r')
      ∧ (¬ ∃ f : Rat → Rat, ∀ d r' : Rat,
          f (massOf d k r') = girthOf c r')
      ∧ (∀ z' : Rat, 0 < z' →
          (rSharp z' = 3 / 100 ↔ z' = 103 / 97))
      ∧ 95 / 100 < rSharp z
      ∧ (∀ r' : Rat, 36 / 100 ≤ r' → r' ≤ 57 / 100 →
          attenuated r' t = 3 / 100 → 11 ≤ t ∧ t ≤ 18)
      ∧ attenuatedKw refl (kwOf c w lam)
          < attenuatedKw refl (kwOf c w lam')
      ∧ girthOf c (2 * r) = 2 * girthOf c r
      ∧ massOf densityGraphite k (2 * r)
          = 8 * massOf densityGraphite k r := carbon_capstone_fence hk hc hr hzlo hzhi ht hrefl hw hlam hlam' hll

end LeanPool.CarbonAnchor
