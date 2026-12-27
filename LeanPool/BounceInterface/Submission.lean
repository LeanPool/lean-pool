/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open LeanPool.BounceInterface

challenge_pair

public theorem matching_unique_challenge :
    ∀ (z1 z2 : Rat), z1 ≠ 0 → z2 ≠ 0 → z2 + z1 ≠ 0 → ∀ (r t : Rat),
      Matching z1 z2 r t → r = reflect z1 z2 ∧ t = transmit z1 z2 :=
  matching_unique

public theorem energy_conservation_challenge :
    ∀ (z1 z2 : Rat), z2 ≠ 0 → z2 + z1 ≠ 0 →
      reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 :=
  energy_conservation

public theorem reflect_swap_challenge :
    ∀ (z1 z2 : Rat), z2 + z1 ≠ 0 → reflect z2 z1 = -reflect z1 z2 :=
  reflect_swap

public theorem slab_zero_thickness_challenge :
    ∀ (z1 z2 z3 r a b t : Rat), z1 ≠ 0 → z2 ≠ 0 → z3 ≠ 0 → z3 + z1 ≠ 0 →
      SlabMatching z1 z2 z3 r a b t → r = reflect z1 z3 ∧ t = transmit z1 z3 :=
  slab_zero_thickness

public theorem series_energy_conservation_challenge :
    ∀ (e1 e2 : Rat), 1 - e1 * e2 ≠ 0 →
      seriesReflectedEnergy e1 e2 + seriesTransmittedEnergy e1 e2 = 1 :=
  series_energy_conservation

public theorem step_bounce_eq_reflect_challenge :
    ∀ (zLight zDense r t : Rat), zLight ≠ 0 → zDense ≠ 0 → zDense + zLight ≠ 0 →
      Matching zLight zDense r t → r = bounce zDense zLight ∧ t = transmit zLight zDense :=
  step_bounce_eq_reflect

public theorem prediction_contrast_390_challenge :
    327 / 1000 < realRFromZRatio (Real.sqrt (39 / 10)) ∧
      realRFromZRatio (Real.sqrt (39 / 10)) < 329 / 1000 :=
  prediction_contrast_390

public theorem prediction_a3667_challenge :
    479 / 1000 < realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) ∧
      realRFromZRatio ((39 / 10) * Real.sqrt (41 / 77)) < 481 / 1000 :=
  prediction_a3667

public theorem a3667_sign_stable_challenge :
    0 < rFromZRatio (351 / 100 * (69 / 100)) :=
  a3667_sign_stable

public theorem rxcj0352_sign_not_determined_challenge :
    rFromZRatio (1233 / 1000 * (724 / 1000)) < 0 ∧
      0 < rFromZRatio (1507 / 1000 * (801 / 1000)) :=
  rxcj0352_sign_not_determined

public theorem stack_append_challenge :
    ∀ (left middle right : Coherent.Medium) (before after : List Coherent.Layer),
      Coherent.stack left (before ++ after) right =
        (Coherent.stack left before middle).compose (Coherent.stack middle after right) :=
  Coherent.stack_append

public theorem stack_scattering_challenge :
    ∀ (left right : Coherent.Medium) (layers : List Coherent.Layer),
      ∃! amplitudes : ℂ × ℂ,
        (Coherent.stack left layers right).act (amplitudes.2, 0) = (1, amplitudes.1) ∧
          Complex.normSq amplitudes.1 + Complex.normSq amplitudes.2 = 1 :=
  Coherent.stack_scattering

public theorem single_layer_reflection_zero_iff_challenge :
    ∀ (lead : Coherent.Medium) (layer : Coherent.Layer), lead.impedance ≠ layer.medium.impedance →
      ((Coherent.stack lead [layer] lead).reflected = 0 ↔
        Real.sin (layer.wavenumber * layer.thickness) = 0) :=
  Coherent.single_layer_reflection_zero_iff

public theorem lattice_step_scattering_challenge :
    ∀ (temporal left right : LatticeMode) (r t : ℂ),
      SolvesStepEvolution (stepInertia temporal left right)
        (harmonicField temporal (stepTravelingField left right r t)) ↔
        r = latticeReflection left right ∧ t = latticeTransmission left right :=
  lattice_step_scattering

public theorem lattice_reflection_finite_wavelength_challenge :
    ∀ (left right : LatticeMode), 1 / 2 ≤ left.cosine → 1 / 2 ≤ right.cosine →
      |latticeCenteredReflection left right - latticeLongWaveReflection left right| ≤
        |left.sine ^ 2 - right.sine ^ 2| :=
  lattice_reflection_finite_wavelength

public theorem rFromZRatio_lipschitz_challenge :
    ∀ (a b m : Rat), 0 < m → m ≤ a → m ≤ b →
      (-(2 * (b - a) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a ∧
        rFromZRatio b - rFromZRatio a ≤ 2 * (b - a) / (m + 1) ^ 2) ∨
      (-(2 * (a - b) / (m + 1) ^ 2) ≤ rFromZRatio b - rFromZRatio a ∧
        rFromZRatio b - rFromZRatio a ≤ 2 * (a - b) / (m + 1) ^ 2) :=
  rFromZRatio_lipschitz

public theorem telescoping_challenge :
    ∀ (f : Nat → Rat) (n : Nat), sumDiff f n = f n - f 0 :=
  telescoping

public theorem PreparedStep_board_challenge :
    ∀ (P : PreparedStep) (s : Rat), s ≠ 0 → s + 1 ≠ 0 → s ^ 2 = P.rho2 / P.rho1 →
      ((1 + rFromZRatio s) / (1 - rFromZRatio s)) ^ 2 = P.rho2 / P.rho1 :=
  PreparedStep.board

public theorem a3667_measured_box_challenge : ∀ {c q : Rat},
    31 / 10 ≤ c → c ≤ 47 / 10 → 69 / 100 ≤ q → q ≤ 77 / 100 →
      36 / 100 < rFromZRatio (zRatioTemp c q) ∧
      rFromZRatio (zRatioTemp c q) < 57 / 100 ∧
      12 / 100 < reflected (rFromZRatio (zRatioTemp c q)) ∧
      reflected (rFromZRatio (zRatioTemp c q)) < 33 / 100 :=
  a3667_measured_box

public theorem rxcj_measured_box_challenge : ∀ {c q : Rat},
    132 / 100 ≤ c → c ≤ 142 / 100 → 67 / 100 ≤ q → q ≤ 87 / 100 →
      -7 / 100 < rFromZRatio (zRatioTemp c q) ∧
      rFromZRatio (zRatioTemp c q) < 11 / 100 ∧
      reflected (rFromZRatio (zRatioTemp c q)) < 121 / 10000 :=
  rxcj_measured_box

public theorem a3667_measured_sign_decisive_challenge : ∀ {c q : Rat},
    31 / 10 ≤ c → c ≤ 47 / 10 → 69 / 100 ≤ q → q ≤ 77 / 100 →
      0 < rFromZRatio (zRatioTemp c q) :=
  a3667_measured_sign_decisive

public theorem rxcj_measured_sign_not_determined_challenge :
    (∃ c q : Rat, c ∈ Set.Icc (132 / 100) (142 / 100) ∧ 0 < q ∧
      q ^ 2 ∈ Set.Icc (182 / 395) (44 / 59) ∧ rFromZRatio (zRatioTemp c q) < 0) ∧
    (∃ c q : Rat, c ∈ Set.Icc (132 / 100) (142 / 100) ∧ 0 < q ∧
      q ^ 2 ∈ Set.Icc (182 / 395) (44 / 59) ∧ 0 < rFromZRatio (zRatioTemp c q)) :=
  rxcj_measured_sign_not_determined

public theorem a3667_rEff_lt_57_challenge : ∀ {z t : Rat},
    1 ≤ z → z ≤ 3605 / 1000 → 0 ≤ t → rEff z t < 57 / 100 :=
  a3667_rEff_lt_57

public theorem measured_57_forces_above_box_challenge : ∀ {z t : Rat},
    1 ≤ z → 0 ≤ t → 57 / 100 ≤ rEff z t → 3605 / 1000 < z :=
  measured_57_forces_above_box

public theorem a3667_measured_rEff_lt_57_challenge : ∀ {c q t : Rat},
    31 / 10 ≤ c → c ≤ 47 / 10 → 0 < q → 10 / 21 ≤ q ^ 2 → q ^ 2 ≤ 10 / 17 →
      0 ≤ t → rEff (zRatioTemp c q) t < 57 / 100 :=
  a3667_measured_rEff_lt_57

public theorem stackOf_flux_conservation_challenge :
    ∀ (layers : List Layer) (z1 z3 : Rat), 0 < z1 → 0 < z3 →
      (∀ l ∈ layers, 0 < l.z ∧ l.c ^ 2 + l.s ^ 2 = 1) →
      stackReflectedEnergy (stackOf layers) z1 z3 +
        stackTransmittedFlux (stackOf layers) z1 z3 = 1 ∧
      stackReflectedEnergy (stackOf layers) z1 z3 < 1 ∧
      0 < stackTransmittedFlux (stackOf layers) z1 z3 :=
  stackOf_flux_conservation

public theorem quarter_wave_antireflection_challenge :
    ∀ (z1 z2 z3 : Rat), 0 < z1 → 0 < z2 → 0 < z3 → z2 ^ 2 = z1 * z3 →
      stackReflectedEnergy (layerMatrix ⟨z2, 0, 1⟩) z1 z3 = 0 :=
  quarter_wave_antireflection

public theorem lattice_step_matching_flux_challenge :
    ∀ (z1 z2 r t : Rat), z1 ≠ 0 → z2 ≠ 0 → z2 + z1 ≠ 0 → Matching z1 z2 r t →
      r = reflect z1 z2 ∧ t = transmit z1 z2 ∧
        reflectedEnergy z1 z2 + transmittedEnergy z1 z2 = 1 :=
  lattice_step_matching_flux

public theorem lattice_step_no_total_reflection_challenge :
    ∀ (z1 z2 : Rat), 0 < z1 → 0 < z2 →
      reflectedEnergy z1 z2 < 1 ∧ 0 < transmittedEnergy z1 z2 :=
  lattice_step_no_total_reflection
