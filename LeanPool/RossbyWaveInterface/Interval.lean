/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.RossbyWaveInterface.Basic

/-! # Rossby wave interface: interval readouts

Interval feasibility built in: an interval
phase-speed readout forces sharp recovered
squared-width bounds with exact span and the
readout itself attaining the width; a width
interval traps phase speed, group velocity, and
frequency between endpoint values; two
wavenumbers sharing one width have overlapping
recovered intervals, and disjoint recovered
intervals falsify a common width with errors
included. Candidate model only; claims only what
Lean proves; no added numbers, declared inputs
only.
-/

namespace LeanPool.RossbyWaveInterface

public section

theorem phaseSpeed_le_sigma {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1) (h : s1 ≤ s2) :
    phaseSpeed B k l mu s1
      ≤ phaseSpeed B k l mu s2 := by
  by_cases he : s1 = s2
  · rw [he]; grind
  · have hlt : s1 < s2 := by grind
    have h2 : phaseSpeed B k l mu s1
          < phaseSpeed B k l mu s2 :=
      phaseSpeed_mono_sigma hB hmu hs1 hlt
    grind

theorem recSigmaSq_le_readout {B c1 c2 k l mu : Rat}
    (hB : 0 < B) (hc2 : c2 < 0) (h : c1 ≤ c2) :
    recSigmaSq B c1 k l mu
      ≤ recSigmaSq B c2 k l mu := by
  by_cases he : c1 = c2
  · rw [he]; grind
  · have hlt : c1 < c2 := by grind
    have h2 : recSigmaSq B c1 k l mu
          < recSigmaSq B c2 k l mu :=
      recSigmaSq_mono_readout hB hc2 hlt
    grind

theorem recSigmaSq_span {B clo chi k l mu : Rat} :
    recSigmaSq B chi k l mu
        - recSigmaSq B clo k l mu
      = -B / chi + B / clo := by
  unfold recSigmaSq
  grind

theorem recSigmaSq_lower_of_interval
    {B k l mu sigma clo chi : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (_hchi : chi < 0)
    (hlo : clo ≤ phaseSpeed B k l mu sigma)
    (_hhi : phaseSpeed B k l mu sigma ≤ chi) :
    recSigmaSq B clo k l mu ≤ sigma * sigma := by
  have hphase : phaseSpeed B k l mu sigma < 0 :=
    phaseSpeed_neg hB hmu (by grind)
  have hle : recSigmaSq B clo k l mu
        ≤ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu :=
    recSigmaSq_le_readout hB hphase hlo
  have hrec : recSigmaSq B (phaseSpeed B k l mu sigma)
        k l mu = sigma * sigma :=
    recSigmaSq_phase hB hmu (by grind)
  grind

theorem recSigmaSq_upper_of_interval
    {B k l mu sigma clo chi : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi : chi < 0)
    (_hlo : clo ≤ phaseSpeed B k l mu sigma)
    (hhi : phaseSpeed B k l mu sigma ≤ chi) :
    sigma * sigma ≤ recSigmaSq B chi k l mu := by
  have hle : recSigmaSq B (phaseSpeed B k l mu sigma)
        k l mu ≤ recSigmaSq B chi k l mu :=
    recSigmaSq_le_readout hB hchi hhi
  have hrec : recSigmaSq B (phaseSpeed B k l mu sigma)
        k l mu = sigma * sigma :=
    recSigmaSq_phase hB hmu (by grind)
  grind

theorem recBeta_bounds_of_interval
    {B k l mu sigma clo chi : Rat}
    (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hlo : clo ≤ phaseSpeed B k l mu sigma)
    (hhi : phaseSpeed B k l mu sigma ≤ chi) :
    -chi * denom k l mu sigma ≤ B
      ∧ B ≤ -clo * denom k l mu sigma := by
  have hd : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu (by grind)
  have hrec : recBeta (phaseSpeed B k l mu sigma)
        k l mu sigma = B :=
    recBeta_phase hmu (by grind)
  unfold recBeta at hrec
  constructor
  · have h := Rat.mul_le_mul_of_nonneg_right
      (show -chi ≤ -phaseSpeed B k l mu sigma by grind)
      (by grind : (0:Rat) ≤ denom k l mu sigma)
    grind
  · have h := Rat.mul_le_mul_of_nonneg_right
      (show -phaseSpeed B k l mu sigma ≤ -clo by grind)
      (by grind : (0:Rat) ≤ denom k l mu sigma)
    grind

theorem group_pos_throughout_interval
    {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs1 : 0 < s1)
    (h2 : s2 * s2 < thresholdSq k l mu) :
    ∀ s : Rat, s1 ≤ s → s ≤ s2
      → 0 < groupVel B k l mu s := by
  intro s hs1s hss2
  have hspos : 0 < s := by grind
  have hsq : s * s ≤ s2 * s2 :=
    sq_le_sq_of_nonneg (by grind) hss2
  exact groupVel_pos_of_long hB hmu (by grind)
    (by grind)

theorem group_neg_throughout_interval
    {B k l mu s1 s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs1 : 0 < s1)
    (h1 : thresholdSq k l mu < s1 * s1) :
    ∀ s : Rat, s1 ≤ s → s ≤ s2
      → groupVel B k l mu s < 0 := by
  intro s hs1s _hss2
  have hspos : 0 < s := by grind
  have hsq : s1 * s1 ≤ s * s :=
    sq_le_sq_of_nonneg (by grind) hs1s
  exact groupVel_neg_of_wide hB hmu (by grind)
    (by grind)

theorem phase_bounds_of_width_interval
    {B k l mu s1 sigma s2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs1 : 0 < s1)
    (h1 : s1 ≤ sigma) (h2 : sigma ≤ s2) :
    phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
        ≤ phaseSpeed B k l mu s2 := by
  have hspos : 0 < sigma := by grind
  exact ⟨phaseSpeed_le_sigma hB hmu hs1 h1,
    phaseSpeed_le_sigma hB hmu hspos h2⟩

theorem group_trap_of_width_interval
    {B k l mu s1 sigma s2 : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1)
    (h1 : s1 ≤ sigma) (_h2 : sigma ≤ s2) :
    phaseSpeed B k l mu s1
        < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
        < -phaseSpeed B k l mu s1 := by
  have hspos : 0 < sigma := by grind
  have hphase_le : phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma :=
    phaseSpeed_le_sigma hB hmu hs1 h1
  have hlt1 : phaseSpeed B k l mu sigma
      < groupVel B k l mu sigma :=
    phase_lt_group hB hk hmu (by grind)
  have hlt2 : groupVel B k l mu sigma
      < -phaseSpeed B k l mu sigma :=
    group_lt_neg_phase hB hmu (by grind)
  constructor <;> grind

theorem omega_bounds_of_width_interval
    {B k l mu s1 sigma s2 : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1)
    (h1 : s1 ≤ sigma) (h2 : sigma ≤ s2) :
    k * phaseSpeed B k l mu s1
        ≤ omega B k l mu sigma
      ∧ omega B k l mu sigma
        ≤ k * phaseSpeed B k l mu s2 := by
  have hspos : 0 < sigma := by grind
  have hb : phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
        ≤ phaseSpeed B k l mu s2 :=
    phase_bounds_of_width_interval hB hmu hs1 h1 h2
  rw [omega_eq_k_mul_phase hmu (by grind)]
  constructor
  · exact Rat.mul_le_mul_of_nonneg_left hb.1
      (by grind)
  · exact Rat.mul_le_mul_of_nonneg_left hb.2
      (by grind)

theorem recovered_overlap_of_common_width
    {B k1 k2 l mu sigma clo1 chi1 clo2 chi2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi1 : chi1 < 0) (hchi2 : chi2 < 0)
    (hlo1 : clo1 ≤ phaseSpeed B k1 l mu sigma)
    (hhi1 : phaseSpeed B k1 l mu sigma ≤ chi1)
    (hlo2 : clo2 ≤ phaseSpeed B k2 l mu sigma)
    (hhi2 : phaseSpeed B k2 l mu sigma ≤ chi2) :
    recSigmaSq B clo1 k1 l mu
        ≤ recSigmaSq B chi2 k2 l mu
      ∧ recSigmaSq B clo2 k2 l mu
        ≤ recSigmaSq B chi1 k1 l mu := by
  have ha1 := recSigmaSq_lower_of_interval hB hmu hs
    hchi1 hlo1 hhi1
  have ha2 := recSigmaSq_upper_of_interval hB hmu hs
    hchi1 hlo1 hhi1
  have hb1 := recSigmaSq_lower_of_interval hB hmu hs
    hchi2 hlo2 hhi2
  have hb2 := recSigmaSq_upper_of_interval hB hmu hs
    hchi2 hlo2 hhi2
  constructor <;> grind

theorem disjoint_recovered_impossible
    {B k1 k2 l mu sigma clo1 chi1 clo2 chi2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi1 : chi1 < 0) (hchi2 : chi2 < 0)
    (hlo1 : clo1 ≤ phaseSpeed B k1 l mu sigma)
    (hhi1 : phaseSpeed B k1 l mu sigma ≤ chi1)
    (hlo2 : clo2 ≤ phaseSpeed B k2 l mu sigma)
    (hhi2 : phaseSpeed B k2 l mu sigma ≤ chi2) :
    ¬ recSigmaSq B chi1 k1 l mu
        < recSigmaSq B clo2 k2 l mu
      ∧ ¬ recSigmaSq B chi2 k2 l mu
        < recSigmaSq B clo1 k1 l mu := by
  have h := recovered_overlap_of_common_width hB hmu
    hs hchi1 hchi2 hlo1 hhi1 hlo2 hhi2
  constructor <;> grind

/-! ## Main declarations: Interval -/

theorem interval_readout_bounds
    {B k l mu sigma clo chi : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi : chi < 0)
    (hlo : clo ≤ phaseSpeed B k l mu sigma)
    (hhi : phaseSpeed B k l mu sigma ≤ chi) :
    recSigmaSq B clo k l mu ≤ sigma * sigma
      ∧ sigma * sigma ≤ recSigmaSq B chi k l mu
      ∧ recSigmaSq B chi k l mu
          - recSigmaSq B clo k l mu
        = -B / chi + B / clo
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ -chi * denom k l mu sigma ≤ B
      ∧ B ≤ -clo * denom k l mu sigma := by
  have hb := recBeta_bounds_of_interval hmu hs hlo hhi
  exact ⟨recSigmaSq_lower_of_interval hB hmu hs
      hchi hlo hhi,
    recSigmaSq_upper_of_interval hB hmu hs
      hchi hlo hhi,
    recSigmaSq_span,
    recSigmaSq_phase hB hmu (by grind),
    hb.1, hb.2⟩

theorem interval_width_bounds
    {B k l mu s1 sigma s2 : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs1 : 0 < s1)
    (h1 : s1 ≤ sigma) (h2 : sigma ≤ s2) :
    phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
        ≤ phaseSpeed B k l mu s2
      ∧ phaseSpeed B k l mu s1
        < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
        < -phaseSpeed B k l mu s1
      ∧ k * phaseSpeed B k l mu s1
        ≤ omega B k l mu sigma
      ∧ omega B k l mu sigma
        ≤ k * phaseSpeed B k l mu s2
      ∧ (s2 * s2 < thresholdSq k l mu
          → ∀ s : Rat, s1 ≤ s → s ≤ s2
            → 0 < groupVel B k l mu s)
      ∧ (thresholdSq k l mu < s1 * s1
          → ∀ s : Rat, s1 ≤ s → s ≤ s2
            → groupVel B k l mu s < 0) := by
  have hb : phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
        ≤ phaseSpeed B k l mu s2 :=
    phase_bounds_of_width_interval hB hmu hs1 h1 h2
  have hg : phaseSpeed B k l mu s1
        < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
        < -phaseSpeed B k l mu s1 :=
    group_trap_of_width_interval hB
      (by grind : k ≠ 0) hmu hs1 h1 h2
  have ho : k * phaseSpeed B k l mu s1
        ≤ omega B k l mu sigma
      ∧ omega B k l mu sigma
        ≤ k * phaseSpeed B k l mu s2 :=
    omega_bounds_of_width_interval hB hk hmu hs1 h1 h2
  exact ⟨hb.1, hb.2, hg.1, hg.2, ho.1, ho.2,
    fun h => group_pos_throughout_interval hB hmu
      hs1 h,
    fun h => group_neg_throughout_interval hB hmu
      hs1 h⟩

theorem interval_common_width
    {B k1 k2 l mu sigma clo1 chi1 clo2 chi2 : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma)
    (hchi1 : chi1 < 0) (hchi2 : chi2 < 0)
    (hlo1 : clo1 ≤ phaseSpeed B k1 l mu sigma)
    (hhi1 : phaseSpeed B k1 l mu sigma ≤ chi1)
    (hlo2 : clo2 ≤ phaseSpeed B k2 l mu sigma)
    (hhi2 : phaseSpeed B k2 l mu sigma ≤ chi2) :
    recSigmaSq B clo1 k1 l mu
        ≤ recSigmaSq B chi2 k2 l mu
      ∧ recSigmaSq B clo2 k2 l mu
        ≤ recSigmaSq B chi1 k1 l mu
      ∧ ¬ recSigmaSq B chi1 k1 l mu
          < recSigmaSq B clo2 k2 l mu
      ∧ ¬ recSigmaSq B chi2 k2 l mu
          < recSigmaSq B clo1 k1 l mu
      ∧ recSigmaSq B (phaseSpeed B k1 l mu sigma)
          k1 l mu = sigma * sigma
      ∧ recSigmaSq B (phaseSpeed B k2 l mu sigma)
          k2 l mu = sigma * sigma := by
  have h := recovered_overlap_of_common_width hB hmu
    hs hchi1 hchi2 hlo1 hhi1 hlo2 hhi2
  have hd := disjoint_recovered_impossible hB hmu
    hs hchi1 hchi2 hlo1 hhi1 hlo2 hhi2
  exact ⟨h.1, h.2, hd.1, hd.2,
    recSigmaSq_phase hB hmu (by grind),
    recSigmaSq_phase hB hmu (by grind)⟩
