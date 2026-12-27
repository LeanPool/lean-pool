/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.BounceInterface.Imports

namespace LeanPool.BounceInterface

challenge_pair

theorem matching_unique_challenge (z1 z2 : Rat) (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) (r t : Rat) (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2 := matching_unique z1 z2 h1 h2 hsum r t hm

theorem energy_conservation_challenge (z1 z2 : Rat) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) :
    reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := energy_conservation z1 z2 h2 hsum

theorem reflect_swap_challenge (z1 z2 : Rat) (_hsum : z2 + z1 ≠ 0) :
    reflect z2 z1 = -reflect z1 z2 := reflect_swap z1 z2 _hsum

theorem slab_zero_thickness_challenge (z1 z2 z3 r a b t : Rat) (h1 : z1 ≠ 0) (_h2 : z2 ≠ 0) (h3 : z3 ≠ 0) (hsum : z3 + z1 ≠ 0) (hm : SlabMatching z1 z2 z3 r a b t) :
    r = reflect z1 z3 ∧ t = transmit z1 z3 := slab_zero_thickness z1 z2 z3 r a b t h1 _h2 h3 hsum hm

theorem series_energy_conservation_challenge (e1 e2 : Rat) (h : 1 - e1 * e2 ≠ 0) :
    seriesReflectedEnergy e1 e2 + seriesTransmittedEnergy e1 e2 = 1 := series_energy_conservation e1 e2 h

theorem rFromZRatio_lipschitz_challenge (a b m : Rat) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    - (2 * (b - a) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a
      ∧ rFromZRatio b - rFromZRatio a ≤ 2 * (b - a) / (m + 1) ^ 2
      ∨ - (2 * (a - b) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a
      ∧ rFromZRatio b - rFromZRatio a ≤ 2 * (a - b) / (m + 1) ^ 2 := rFromZRatio_lipschitz a b m hm ha hb

theorem telescoping_challenge (f : Nat → Rat) : ∀ n : Nat,
    sumDiff f n = f n - f 0 := telescoping f

theorem step_bounce_eq_reflect_challenge (zLight zDense r t : Rat) (hl : zLight ≠ 0) (hd : zDense ≠ 0) (hsum : zDense + zLight ≠ 0) (hm : Matching zLight zDense r t) :
    r = bounce zDense zLight ∧ t = transmit zLight zDense := step_bounce_eq_reflect zLight zDense r t hl hd hsum hm

theorem prediction_contrast_390_challenge (s : Rat) (hlo : 1974 / 1000 < s) (hhi : s < 1975 / 1000) :
    327 / 1000 < rFromZRatio s ∧ rFromZRatio s < 329 / 1000 := prediction_contrast_390 s hlo hhi

theorem prediction_a3667_challenge (q : Rat) (hlo : 729 / 1000 < q) (hhi : q < 731 / 1000) :
    479 / 1000 < rFromZRatio (zRatioTemp (39 / 10) q)
      ∧ rFromZRatio (zRatioTemp (39 / 10) q) < 481 / 1000 := prediction_a3667 q hlo hhi

theorem PreparedStep_board_challenge (P : PreparedStep) (s : Rat) (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) (h : s ^ 2 = P.rho2 / P.rho1) :
    ((1 + rFromZRatio s) / (1 - rFromZRatio s)) ^ 2
      = P.rho2 / P.rho1 := PreparedStep.board P s hs hs1 h

theorem a3667_sign_stable_challenge :
    0 < rFromZRatio (351/100 * (69/100)) := a3667_sign_stable

theorem rxcj0352_sign_not_determined_challenge :
    rFromZRatio (1233/1000 * (724/1000)) < 0
    ∧ 0 < rFromZRatio (1507/1000 * (801/1000)) := rxcj0352_sign_not_determined


theorem stackOf_flux_conservation_challenge (ls : List Layer) (z1 z3 : Rat) (h1 : 0 < z1) (h3 : 0 < z3) (hv : ∀ l ∈ ls, 0 < l.z ∧ l.c ^ 2 + l.s ^ 2 = 1) :
    stackReflectedEnergy (stackOf ls) z1 z3 + stackTransmittedFlux (stackOf ls) z1 z3 = 1
      ∧ stackReflectedEnergy (stackOf ls) z1 z3 < 1
      ∧ 0 < stackTransmittedFlux (stackOf ls) z1 z3 := stackOf_flux_conservation ls z1 z3 h1 h3 hv

theorem quarter_wave_antireflection_challenge (z1 z2 z3 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) (h3 : 0 < z3) (hm : z2 ^ 2 = z1 * z3) :
    stackReflectedEnergy (layerMatrix ⟨z2, 0, 1⟩) z1 z3 = 0 := quarter_wave_antireflection z1 z2 z3 h1 h2 h3 hm

theorem a3667_measured_box_challenge {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100) :
    36 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 57 / 100
    ∧ 12 / 100 < reflected (rFromZRatio (zRatioTemp c q))
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 33 / 100 := a3667_measured_box hc1 hc2 hq1 hq2

theorem rxcj_measured_box_challenge {c q : Rat}
    (hc1 : 132 / 100 ≤ c) (hc2 : c ≤ 142 / 100)
    (hq1 : 67 / 100 ≤ q) (hq2 : q ≤ 87 / 100) :
    -7 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 11 / 100
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 121 / 10000 := rxcj_measured_box hc1 hc2 hq1 hq2

theorem a3667_measured_sign_decisive_challenge {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100) :
    0 < rFromZRatio (zRatioTemp c q) := a3667_measured_sign_decisive hc1 hc2 hq1 hq2

theorem rxcj_measured_sign_not_determined_challenge :
    rFromZRatio (132 / 100 * (70 / 100)) < 0
    ∧ 0 < rFromZRatio (142 / 100 * (80 / 100)) := rxcj_measured_sign_not_determined

theorem a3667_rEff_lt_57_challenge {z t : Rat} (hz1 : 1 ≤ z)
    (hz2 : z ≤ 3619 / 1000) (ht : 0 ≤ t) :
    rEff z t < 57 / 100 := a3667_rEff_lt_57 hz1 hz2 ht

theorem measured_57_forces_above_box_challenge {z t : Rat}
    (hz1 : 1 ≤ z) (ht : 0 ≤ t) (h : 57 / 100 ≤ rEff z t) :
    3619 / 1000 < z := measured_57_forces_above_box hz1 ht h


theorem lattice_step_scattering_challenge (z1 z2 r t : Rat) (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) (hsum : z2 + z1 ≠ 0) (hm : Matching z1 z2 r t) :
    r = reflect z1 z2 ∧ t = transmit z1 z2
    ∧ reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 := lattice_step_scattering z1 z2 r t h1 h2 hsum hm

theorem lattice_step_no_total_reflection_challenge (z1 z2 : Rat) (h1 : 0 < z1) (h2 : 0 < z2) :
    reflectedEnergy z1 z2 < 1 ∧ 0 < transmittedEnergy z1 z2 := lattice_step_no_total_reflection z1 z2 h1 h2

end LeanPool.BounceInterface
