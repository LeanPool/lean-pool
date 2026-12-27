/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.RossbyWaveInterface.Basic
public import LeanPool.RossbyWaveInterface.Evolution

/-! # Rossby wave interface: attainment

Every tolerance is attained: by wide width for
phase speed and group velocity, by narrow width
for the sharp phase speed, and by enough steps
for accumulated phase. Exact arrival at zero
phase speed, at the sharp phase speed from
positive width, or at group velocity equal to
phase speed is obstructed. Driven beta, driven
deformation term, and driven group-zero targets
are attained uniquely under exact admissibility.
Candidate model only; claims only what Lean
proves; no added numbers, declared inputs only.
-/

namespace LeanPool.RossbyWaveInterface

public section

theorem exists_small_pos {x : Rat} (hx : 0 < x) :
    ∃ sigma : Rat, 0 < sigma ∧ sigma < 1
      ∧ sigma < x := by
  refine ⟨x / (1 + x), ?_, ?_, ?_⟩
  · exact div_pos_of_pos_of_pos hx (by grind)
  · rw [div_lt_iff_of_pos (by grind : (0:Rat) < 1 + x)]
    grind
  · rw [div_lt_iff_of_pos (by grind : (0:Rat) < 1 + x)]
    have h := Rat.mul_pos hx hx
    grind

theorem exists_wide_phase_small {B k l mu eps : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ -eps < phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma < 0
      ∧ -eps < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma < eps := by
  have hdiv : (0:Rat) < B / eps :=
    div_pos_of_pos_of_pos hB heps
  have hspos : (0:Rat) < B / eps + 1 := by grind
  have hsne : B / eps + 1 ≠ 0 := by grind
  have hbound : -phaseSpeed B k l mu (B / eps + 1)
      ≤ B / ((B / eps + 1) * (B / eps + 1)) :=
    neg_phaseSpeed_le hB hmu hsne
  have hsq : B / eps
      < (B / eps + 1) * (B / eps + 1) := by
    have h2 := Rat.mul_pos hdiv hdiv
    grind
  have hlt : B / ((B / eps + 1) * (B / eps + 1))
      < eps := by
    rw [div_lt_iff_of_pos (sq_pos_of_ne hsne)]
    have hmul := Rat.mul_lt_mul_of_pos_left hsq heps
    have heq : eps * (B / eps) = B := by
      have hne : eps ≠ 0 := by grind
      grind
    grind
  have hphase : phaseSpeed B k l mu (B / eps + 1)
      < 0 := phaseSpeed_neg hB hmu hsne
  have hgroup_gt : phaseSpeed B k l mu (B / eps + 1)
      ≤ groupVel B k l mu (B / eps + 1) := by
    have hsub := groupVel_sub_phase (B := B) (k := k)
      (l := l) (mu := mu) (sigma := B / eps + 1)
      hmu hsne
    have hnn : (0:Rat) ≤ 2 * B * (k * k)
        / (denom k l mu (B / eps + 1)
          * denom k l mu (B / eps + 1)) := by
      rw [le_div_iff_of_pos (by
        have hd : 0 < denom k l mu (B / eps + 1) :=
          denom_pos_of_sigma hmu hsne
        exact Rat.mul_pos hd hd)]
      have h1 := sq_nonneg k
      have h2 := Rat.mul_nonneg
        (by grind : (0:Rat) ≤ 2 * B) h1
      grind
    grind
  have hgroup_lt : groupVel B k l mu (B / eps + 1)
      < -phaseSpeed B k l mu (B / eps + 1) :=
    group_lt_neg_phase hB hmu hsne
  exact ⟨B / eps + 1, hspos, by grind, hphase,
    by grind, by grind⟩

theorem exists_narrow_phase_close_sharp
    {B k l mu eps : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (heps : 0 < eps) :
    ∃ sigma : Rat, 0 < sigma
      ∧ phaseSpeed B k l mu sigma
          - phaseSpeed B k l mu 0 < eps
      ∧ phaseSpeed B k l mu 0
          < phaseSpeed B k l mu sigma := by
  have hsharp : 0 < sharpDenom k l mu :=
    sharpDenom_pos_of_k hmu hk
  have hx : (0:Rat)
      < eps * (sharpDenom k l mu * sharpDenom k l mu)
        / B := by
    apply div_pos_of_pos_of_pos _ hB
    exact Rat.mul_pos heps (Rat.mul_pos hsharp hsharp)
  obtain ⟨sigma, hspos, hs1, hsx⟩ := exists_small_pos hx
  refine ⟨sigma, hspos, ?_,
    phaseSpeed_gt_sharp hB hk hmu (by grind)⟩
  rw [phaseSpeed_diff_sharp hk hmu (by grind)]
  have hden_ge : sharpDenom k l mu
      ≤ denom k l mu sigma := denom_ge_sharp
  have hden_pos : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu (by grind)
  have hbound : B * (sigma * sigma)
        / (sharpDenom k l mu * denom k l mu sigma)
      ≤ B * (sigma * sigma)
        / (sharpDenom k l mu * sharpDenom k l mu) := by
    rw [div_le_div_of_pos
      (Rat.mul_pos hsharp hden_pos)
      (Rat.mul_pos hsharp hsharp)]
    have hnum : (0:Rat) ≤ B * (sigma * sigma) := by
      have h := sq_nonneg sigma
      exact Rat.mul_nonneg (by grind) h
    have hmul := Rat.mul_le_mul_of_nonneg_left
      (show sharpDenom k l mu * sharpDenom k l mu
        ≤ sharpDenom k l mu * denom k l mu sigma from
        Rat.mul_le_mul_of_nonneg_left hden_ge
          (by grind)) hnum
    grind
  have hsq_lt : sigma * sigma
      < eps * (sharpDenom k l mu * sharpDenom k l mu)
        / B := by
    have h1 : sigma * sigma < sigma := by
      have h := Rat.mul_lt_mul_of_pos_left hs1 hspos
      grind
    grind
  have hlt : B * (sigma * sigma)
        / (sharpDenom k l mu * sharpDenom k l mu)
      < eps := by
    rw [div_lt_iff_of_pos (Rat.mul_pos hsharp hsharp)]
    have hmul := Rat.mul_lt_mul_of_pos_left hsq_lt hB
    have heq : B * (eps
          * (sharpDenom k l mu * sharpDenom k l mu)
          / B)
        = eps * (sharpDenom k l mu
          * sharpDenom k l mu) := by
      have hne : B ≠ 0 := by grind
      grind
    grind
  grind

theorem driven_beta_attains {c k l mu sigma : Rat}
    (hc : c < 0) (hmu : 0 ≤ mu) (hs : sigma ≠ 0) :
    ∃ B : Rat, 0 < B
      ∧ phaseSpeed B k l mu sigma = c
      ∧ ∀ B2 : Rat, phaseSpeed B2 k l mu sigma = c
          → B2 = B := by
  refine ⟨-c * denom k l mu sigma, ?_, ?_, ?_⟩
  · exact Rat.mul_pos (by grind)
      (denom_pos_of_sigma hmu hs)
  · unfold phaseSpeed
    have hd : denom k l mu sigma ≠ 0 := by
      have h : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs
      grind
    grind
  · intro B2 h2
    have hrec : recBeta c k l mu sigma
        = -c * denom k l mu sigma := rfl
    have hB2 : B2 = recBeta c k l mu sigma := by
      have h := recBeta_eq_of_phase h2 hmu hs
      grind
    grind

theorem driven_mu_attains {B c k l sigma : Rat}
    (hB : 0 < B) (hc : c < 0) (hs : sigma ≠ 0)
    (hadm : 0 ≤ -B / c - k * k - l * l
      - sigma * sigma) :
    ∃ mu : Rat, 0 ≤ mu
      ∧ phaseSpeed B k l mu sigma = c
      ∧ ∀ mu2 : Rat, 0 ≤ mu2
          → phaseSpeed B k l mu2 sigma = c
          → mu2 = mu := by
  refine ⟨-B / c - k * k - l * l - sigma * sigma,
    hadm, ?_, ?_⟩
  · unfold phaseSpeed denom
    have hcne : c ≠ 0 := by grind
    have hBne : B ≠ 0 := by grind
    grind
  · intro mu2 hmu2 h2
    have hrec : recSigmaSq B c k l mu2
        = sigma * sigma := by
      rw [← h2]
      exact recSigmaSq_phase hB hmu2 hs
    unfold recSigmaSq sharpDenom at hrec
    grind

theorem driven_group_zero_mu {B k l sigma : Rat}
    (hB : 0 < B) (hs : sigma ≠ 0)
    (hadm : 0 ≤ k * k - l * l - sigma * sigma) :
    ∃ mu : Rat, 0 ≤ mu
      ∧ groupVel B k l mu sigma = 0
      ∧ ∀ mu2 : Rat, 0 ≤ mu2
          → groupVel B k l mu2 sigma = 0
          → mu2 = mu := by
  refine ⟨k * k - l * l - sigma * sigma, hadm, ?_, ?_⟩
  · rw [groupVel_eq_zero_iff hB hadm hs]
    unfold thresholdSq
    grind
  · intro mu2 hmu2 h2
    have h := (groupVel_eq_zero_iff hB hmu2 hs).mp h2
    unfold thresholdSq at h
    grind

/-! ## Main declarations: Attainment -/

theorem tolerance_attainment
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    (∀ eps : Rat, 0 < eps
        → ∃ s : Rat, 0 < s
          ∧ -eps < phaseSpeed B k l mu s
          ∧ -eps < groupVel B k l mu s
          ∧ groupVel B k l mu s < eps)
      ∧ (∀ eps : Rat, 0 < eps
          → ∃ s : Rat, 0 < s
            ∧ phaseSpeed B k l mu s
                - phaseSpeed B k l mu 0 < eps)
      ∧ (∀ target : Rat, ∃ n : Nat,
          phaseAccum B k l mu sigma n < target)
      ∧ (∀ eps : Rat, 0 < eps
          → ∃ s : Rat, 0 < s
            ∧ phaseSpeed B k l mu s < 0) := by
  refine ⟨fun eps heps => ?_, fun eps heps => ?_,
    fun target => phaseAccum_eventually_lt hB hk hmu
      (by grind) target,
    fun eps heps => ?_⟩
  · obtain ⟨s, hspos, h1, _h2, h3, h4⟩ :=
      exists_wide_phase_small hB hmu heps
    exact ⟨s, hspos, h1, h3, h4⟩
  · obtain ⟨s, hspos, h1, _h2⟩ :=
      exists_narrow_phase_close_sharp hB
        (show k ≠ 0 by grind) hmu heps
    exact ⟨s, hspos, h1⟩
  · obtain ⟨s, hspos, _h1, h2, _h3, _h4⟩ :=
      exists_wide_phase_small hB hmu heps
    exact ⟨s, hspos, h2⟩

theorem finite_arrival_obstruction
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    phaseSpeed B k l mu sigma ≠ 0
      ∧ phaseSpeed B k l mu sigma
          ≠ phaseSpeed B k l mu 0
      ∧ groupVel B k l mu sigma
          ≠ phaseSpeed B k l mu sigma
      ∧ groupVel B k l mu sigma
          ≠ -phaseSpeed B k l mu sigma
      ∧ (omega B k l mu sigma = 0 ↔ k = 0)
      ∧ (groupVel B k l mu sigma = 0
          ↔ sigma * sigma = thresholdSq k l mu)
      ∧ (omega B k l mu sigma * omega B k l mu sigma
            = B * B / (4 * transverse l mu sigma)
          ↔ k * k = transverse l mu sigma) := by
  have hsne : sigma ≠ 0 := by grind
  have ht : 0 < transverse l mu sigma :=
    transverse_pos_of_sigma hmu hsne
  refine ⟨phaseSpeed_ne_zero hB hmu hsne, ?_, ?_, ?_,
    omega_eq_zero_iff hB hmu hsne,
    groupVel_eq_zero_iff hB hmu hsne,
    omega_sq_eq_bound_iff hB hmu hsne ht⟩
  · have h : phaseSpeed B k l mu 0
          < phaseSpeed B k l mu sigma :=
      phaseSpeed_gt_sharp hB hk hmu hsne
    grind
  · have h : phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma :=
      phase_lt_group hB hk hmu hsne
    grind
  · have h : groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma :=
      group_lt_neg_phase hB hmu hsne
    grind

theorem driven_attainment
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) :
    (∀ c : Rat, c < 0
        → ∃ B2 : Rat, 0 < B2
          ∧ phaseSpeed B2 k l mu sigma = c
          ∧ ∀ B3 : Rat,
              phaseSpeed B3 k l mu sigma = c
              → B3 = B2)
      ∧ (∀ c : Rat, c < 0
          → 0 ≤ -B / c - k * k - l * l - sigma * sigma
          → ∃ mu2 : Rat, 0 ≤ mu2
            ∧ phaseSpeed B k l mu2 sigma = c
            ∧ ∀ mu3 : Rat, 0 ≤ mu3
                → phaseSpeed B k l mu3 sigma = c
                → mu3 = mu2)
      ∧ (0 ≤ k * k - l * l - sigma * sigma
          → ∃ mu2 : Rat, 0 ≤ mu2
            ∧ groupVel B k l mu2 sigma = 0
            ∧ ∀ mu3 : Rat, 0 ≤ mu3
                → groupVel B k l mu3 sigma = 0
                → mu3 = mu2)
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨fun c hc => driven_beta_attains hc hmu hsne,
    fun c hc hadm => driven_mu_attains hB hc hsne hadm,
    fun hadm => driven_group_zero_mu hB hsne hadm,
    recSigmaSq_phase hB hmu hsne⟩
