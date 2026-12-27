/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.RossbyWaveInterface.Basic
public import LeanPool.RossbyWaveInterface.Interval

/-! # Rossby wave interface: evolution

Specified dynamics, exact: accumulated phase and
packet displacement grow step by step at the
frequency and group velocity; a width ramp
crosses the reversal threshold in finite steps
and the group velocity stays westward past it,
while a zonal wavenumber ramp crosses back and
the group velocity stays eastward; accumulated
frequency under a beta ramp has an exact
quadratic closed form. The phase stays westward
along every ramp. Candidate model only; claims
only what Lean proves; no added numbers, declared
inputs only.
-/

namespace LeanPool.RossbyWaveInterface

public section

theorem nat_cast_le_of_le {m n : Nat} (h : m ≤ n) :
    (m : Rat) ≤ n := by
  obtain ⟨t, ht⟩ := Nat.le.dest h
  have hcast : ((m + t : Nat) : Rat)
      = (m : Rat) + (t : Rat) := by simp
  have hnn := nat_cast_nonneg t
  rw [← ht, hcast]
  grind

theorem phaseAccum_zero {B k l mu sigma : Rat} :
    phaseAccum B k l mu sigma 0 = 0 := by
  unfold phaseAccum; grind

theorem phaseAccum_succ {B k l mu sigma : Rat}
    (n : Nat) :
    phaseAccum B k l mu sigma (n + 1)
      = phaseAccum B k l mu sigma n
        + omega B k l mu sigma := by
  unfold phaseAccum
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem packetDisp_zero {B k l mu sigma : Rat} :
    packetDisp B k l mu sigma 0 = 0 := by
  unfold packetDisp; grind

theorem packetDisp_succ {B k l mu sigma : Rat}
    (n : Nat) :
    packetDisp B k l mu sigma (n + 1)
      = packetDisp B k l mu sigma n
        + groupVel B k l mu sigma := by
  unfold packetDisp
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem phaseAccum_add {B k l mu sigma : Rat}
    (m n : Nat) :
    phaseAccum B k l mu sigma (m + n)
      = phaseAccum B k l mu sigma m
        + phaseAccum B k l mu sigma n := by
  unfold phaseAccum
  have hcast : (((m + n : Nat)) : Rat)
      = (m : Rat) + (n : Rat) := by simp
  rw [hcast]; grind

theorem packetDisp_add {B k l mu sigma : Rat}
    (m n : Nat) :
    packetDisp B k l mu sigma (m + n)
      = packetDisp B k l mu sigma m
        + packetDisp B k l mu sigma n := by
  unfold packetDisp
  have hcast : (((m + n : Nat)) : Rat)
      = (m : Rat) + (n : Rat) := by simp
  rw [hcast]; grind

theorem phaseAccum_neg {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) {n : Nat} (hn : 0 < n) :
    phaseAccum B k l mu sigma n < 0 := by
  unfold phaseAccum
  have homega : omega B k l mu sigma < 0 :=
    omega_neg_of_k_pos hB hk hmu hs
  have hncast : (0:Rat) < n := nat_cast_pos hn
  have h := Rat.mul_pos hncast
    (show (0:Rat) < -omega B k l mu sigma by grind)
  grind

theorem packetDisp_pos {B k l mu sigma : Rat}
    (hgroup : 0 < groupVel B k l mu sigma)
    {n : Nat} (hn : 0 < n) :
    0 < packetDisp B k l mu sigma n := by
  unfold packetDisp
  exact Rat.mul_pos (nat_cast_pos hn) hgroup

theorem packetDisp_neg {B k l mu sigma : Rat}
    (hgroup : groupVel B k l mu sigma < 0)
    {n : Nat} (hn : 0 < n) :
    packetDisp B k l mu sigma n < 0 := by
  unfold packetDisp
  have h := Rat.mul_pos (nat_cast_pos hn)
    (show (0:Rat) < -groupVel B k l mu sigma by grind)
  grind

theorem phaseAccum_eventually_lt
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : sigma ≠ 0) (target : Rat) :
    ∃ n : Nat, phaseAccum B k l mu sigma n < target := by
  have homega : omega B k l mu sigma < 0 :=
    omega_neg_of_k_pos hB hk hmu hs
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((-target) / (-omega B k l mu sigma))
  refine ⟨n, ?_⟩
  unfold phaseAccum
  have hpos : (0:Rat) < -omega B k l mu sigma := by
    grind
  have hmul := Rat.mul_lt_mul_of_pos_right hn hpos
  have heq : (-target) / (-omega B k l mu sigma)
        * (-omega B k l mu sigma) = -target := by
    have hne : -omega B k l mu sigma ≠ 0 := by grind
    grind
  grind

theorem packetDisp_eventually_gt
    {B k l mu sigma : Rat}
    (hgroup : 0 < groupVel B k l mu sigma)
    (target : Rat) :
    ∃ n : Nat, target < packetDisp B k l mu sigma n := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (target / groupVel B k l mu sigma)
  refine ⟨n, ?_⟩
  unfold packetDisp
  have hmul := Rat.mul_lt_mul_of_pos_right hn hgroup
  have heq : target / groupVel B k l mu sigma
        * groupVel B k l mu sigma = target := by
    have hne : groupVel B k l mu sigma ≠ 0 := by grind
    grind
  grind

theorem widthRamp_pos {s0 d : Rat}
    (hs0 : 0 < s0) (hd : 0 ≤ d) (n : Nat) :
    0 < widthRamp s0 d n := by
  unfold widthRamp
  have h := Rat.mul_nonneg (nat_cast_nonneg n) hd
  grind

theorem widthRamp_mono {s0 d : Rat} (hd : 0 ≤ d)
    {m n : Nat} (h : m ≤ n) :
    widthRamp s0 d m ≤ widthRamp s0 d n := by
  unfold widthRamp
  have hcast := nat_cast_le_of_le h
  have hmul := Rat.mul_le_mul_of_nonneg_right hcast hd
  grind

theorem widthRamp_succ {s0 d : Rat} (n : Nat) :
    widthRamp s0 d (n + 1) = widthRamp s0 d n + d := by
  unfold widthRamp
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem waveRamp_succ {k0 d : Rat} (n : Nat) :
    waveRamp k0 d (n + 1) = waveRamp k0 d n + d := by
  unfold waveRamp
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]; grind

theorem waveRamp_mono {k0 d : Rat} (hd : 0 ≤ d)
    {m n : Nat} (h : m ≤ n) :
    waveRamp k0 d m ≤ waveRamp k0 d n := by
  unfold waveRamp
  have hcast := nat_cast_le_of_le h
  have hmul := Rat.mul_le_mul_of_nonneg_right hcast hd
  grind

theorem exists_widthRamp_sq_gt {s0 d T : Rat}
    (hs0 : 0 < s0) (hd : 0 < d) :
    ∃ n : Nat, T < widthRamp s0 d n
        * widthRamp s0 d n
      ∧ ∀ m : Nat, n ≤ m
          → T < widthRamp s0 d m * widthRamp s0 d m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T + 2 - s0) / d)
  have hw : T + 2 < widthRamp s0 d n := by
    unfold widthRamp
    have hmul := Rat.mul_lt_mul_of_pos_right hn hd
    have heq : (T + 2 - s0) / d * d = T + 2 - s0 := by
      have hne : d ≠ 0 := by grind
      grind
    grind
  have hwpos : 0 < widthRamp s0 d n :=
    widthRamp_pos (d := d) hs0 (by grind) n
  refine ⟨n, ?_, ?_⟩
  · by_cases hT : T < 0
    · have hsq := sq_pos_of_ne (show widthRamp s0 d n
          ≠ 0 by grind)
      grind
    · have hw1 : (1:Rat) ≤ widthRamp s0 d n := by grind
      have hsq : widthRamp s0 d n
          ≤ widthRamp s0 d n * widthRamp s0 d n := by
        have h := Rat.mul_le_mul_of_nonneg_left hw1
          (by grind : (0:Rat) ≤ widthRamp s0 d n)
        grind
      grind
  · intro m hm
    have hmono := widthRamp_mono (s0 := s0) (d := d)
      (by grind) hm
    have hmpos : 0 < widthRamp s0 d m :=
      widthRamp_pos (d := d) hs0 (by grind) m
    have hsqle : widthRamp s0 d n * widthRamp s0 d n
        ≤ widthRamp s0 d m * widthRamp s0 d m :=
      sq_le_sq_of_nonneg (by grind) hmono
    by_cases hT : T < 0
    · have hsq := sq_pos_of_ne (show widthRamp s0 d m
          ≠ 0 by grind)
      grind
    · have hw1 : (1:Rat) ≤ widthRamp s0 d n := by grind
      have hsq : widthRamp s0 d n
          ≤ widthRamp s0 d n * widthRamp s0 d n := by
        have h := Rat.mul_le_mul_of_nonneg_left hw1
          (by grind : (0:Rat) ≤ widthRamp s0 d n)
        grind
      grind

theorem exists_waveRamp_sq_gt {k0 d A : Rat}
    (hd : 0 < d) (hA : 0 ≤ A) :
    ∃ n : Nat, A < waveRamp k0 d n * waveRamp k0 d n
      ∧ 0 < waveRamp k0 d n
      ∧ ∀ m : Nat, n ≤ m
          → A < waveRamp k0 d m * waveRamp k0 d m
            ∧ 0 < waveRamp k0 d m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((A + 2 - k0) / d)
  have hw : A + 2 < waveRamp k0 d n := by
    unfold waveRamp
    have hmul := Rat.mul_lt_mul_of_pos_right hn hd
    have heq : (A + 2 - k0) / d * d = A + 2 - k0 := by
      have hne : d ≠ 0 := by grind
      grind
    grind
  have hwpos : 0 < waveRamp k0 d n := by grind
  have hsqn : A < waveRamp k0 d n * waveRamp k0 d n := by
    have hw1 : (1:Rat) ≤ waveRamp k0 d n := by grind
    have hsq : waveRamp k0 d n
        ≤ waveRamp k0 d n * waveRamp k0 d n := by
      have h := Rat.mul_le_mul_of_nonneg_left hw1
        (by grind : (0:Rat) ≤ waveRamp k0 d n)
      grind
    grind
  refine ⟨n, hsqn, hwpos, ?_⟩
  intro m hm
  have hmono := waveRamp_mono (k0 := k0) (d := d)
    (by grind) hm
  have hmpos : 0 < waveRamp k0 d m := by grind
  have hsqle : waveRamp k0 d n * waveRamp k0 d n
      ≤ waveRamp k0 d m * waveRamp k0 d m :=
    sq_le_sq_of_nonneg (by grind) hmono
  exact ⟨by grind, hmpos⟩

theorem width_ramp_group_eventually_neg
    {B k l mu s0 d : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs0 : 0 < s0) (hd : 0 < d) :
    ∃ n : Nat, groupVel B k l mu (widthRamp s0 d n) < 0
      ∧ (∀ m : Nat, n ≤ m
          → groupVel B k l mu (widthRamp s0 d m) < 0)
      ∧ (∀ m : Nat,
          phaseSpeed B k l mu (widthRamp s0 d m) < 0) := by
  obtain ⟨n, hn, hstay⟩ := exists_widthRamp_sq_gt
    (s0 := s0) (d := d) (T := thresholdSq k l mu)
    hs0 hd
  refine ⟨n, ?_, ?_, ?_⟩
  · exact groupVel_neg_of_wide hB hmu
      (by have h := widthRamp_pos (d := d) hs0 (by grind) n
          grind) hn
  · intro m hm
    exact groupVel_neg_of_wide hB hmu
      (by have h := widthRamp_pos (d := d) hs0 (by grind) m
          grind) (hstay m hm)
  · intro m
    exact phaseSpeed_neg hB hmu
      (by have h := widthRamp_pos (d := d) hs0 (by grind) m
          grind)

theorem wave_ramp_group_eventually_pos
    {B k0 d l mu sigma : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    (hd : 0 < d) :
    ∃ n : Nat,
        0 < groupVel B (waveRamp k0 d n) l mu sigma
      ∧ (∀ m : Nat, n ≤ m
          → 0 < groupVel B (waveRamp k0 d m) l mu sigma)
      ∧ (∀ m : Nat,
          phaseSpeed B (waveRamp k0 d m) l mu sigma
            < 0) := by
  obtain ⟨n, hn, _hnpos, hstay⟩ :=
    exists_waveRamp_sq_gt (k0 := k0) (d := d)
      (A := transverse l mu sigma) hd
      (transverse_nonneg hmu)
  have hthresh : ∀ m : Nat,
      transverse l mu sigma
          < waveRamp k0 d m * waveRamp k0 d m
        → sigma * sigma
          < thresholdSq (waveRamp k0 d m) l mu := by
    intro m hm
    unfold transverse at hm
    unfold thresholdSq
    grind
  refine ⟨n, ?_, ?_, ?_⟩
  · exact groupVel_pos_of_long hB hmu hs
      (hthresh n hn)
  · intro m hm
    exact groupVel_pos_of_long hB hmu hs
      (hthresh m (hstay m hm).1)
  · intro m
    exact phaseSpeed_neg hB hmu hs

theorem phaseSpeed_widthRamp_step
    {B k l mu s0 d : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs0 : 0 < s0) (hd : 0 < d) (n : Nat) :
    phaseSpeed B k l mu (widthRamp s0 d n)
      < phaseSpeed B k l mu (widthRamp s0 d (n + 1)) := by
  rw [widthRamp_succ]
  exact phaseSpeed_mono_sigma hB hmu
    (widthRamp_pos (d := d) hs0 (by grind) n) (by
      have h := widthRamp_pos (d := d) hs0 (by grind) n
      grind)

theorem betaRampAccum_closed_form
    {B d k l mu sigma : Rat}
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0) (n : Nat) :
    betaRampAccum B d k l mu sigma n
      = -((n : Rat) * B
          + d * ((n : Rat) * ((n : Rat) - 1) / 2)) * k
        / denom k l mu sigma := by
  induction n with
  | zero =>
    rw [betaRampAccum_zero]
    grind
  | succ m ih =>
    rw [betaRampAccum_succ, ih]
    unfold omega
    have hd : denom k l mu sigma ≠ 0 := by
      have h : 0 < denom k l mu sigma :=
        denom_pos_of_sigma hmu hs
      grind
    have hcast : (((m + 1 : Nat)) : Rat)
        = (m : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem betaRampAccum_step {B d k l mu sigma : Rat}
    (n : Nat) :
    betaRampAccum B d k l mu sigma (n + 1)
        - betaRampAccum B d k l mu sigma n
      = omega (B + (n : Rat) * d) k l mu sigma := by
  rw [betaRampAccum_succ]
  grind

theorem betaRampAccum_neg {B d k l mu sigma : Rat}
    (hB : 0 < B) (hd : 0 ≤ d) (hk : 0 < k)
    (hmu : 0 ≤ mu) (hs : sigma ≠ 0)
    {n : Nat} (hn : 0 < n) :
    betaRampAccum B d k l mu sigma n < 0 := by
  rw [betaRampAccum_closed_form hmu hs]
  have hncast : (0:Rat) < n := nat_cast_pos hn
  have hquad : (0:Rat)
      ≤ d * ((n : Rat) * ((n : Rat) - 1) / 2) := by
    apply Rat.mul_nonneg hd
    by_cases h1 : n = 1
    · rw [h1]; grind
    · have hn2 : (2:Rat) ≤ n := by
        have h2 : 2 ≤ n := by omega
        have h3 := nat_cast_le_of_le h2
        grind
      have h := Rat.mul_nonneg (by grind : (0:Rat) ≤ n)
        (by grind : (0:Rat) ≤ (n : Rat) - 1)
      grind
  have hsum : (0:Rat) < (n : Rat) * B
      + d * ((n : Rat) * ((n : Rat) - 1) / 2) := by
    have h := Rat.mul_pos hncast hB
    grind
  have hden : 0 < denom k l mu sigma :=
    denom_pos_of_sigma hmu hs
  apply div_neg_of_neg_of_pos _ hden
  have h := Rat.mul_pos hsum hk
  grind

/-! ## Main declarations: Evolution -/

theorem phase_packet_evolution
    {B k l mu sigma : Rat}
    (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu)
    (hs : 0 < sigma) :
    phaseAccum B k l mu sigma 0 = 0
      ∧ (∀ n : Nat, phaseAccum B k l mu sigma (n + 1)
          = phaseAccum B k l mu sigma n
            + omega B k l mu sigma)
      ∧ packetDisp B k l mu sigma 0 = 0
      ∧ (∀ n : Nat, packetDisp B k l mu sigma (n + 1)
          = packetDisp B k l mu sigma n
            + groupVel B k l mu sigma)
      ∧ (∀ n : Nat, 0 < n
          → phaseAccum B k l mu sigma n < 0)
      ∧ (∀ target : Rat, ∃ n : Nat,
          phaseAccum B k l mu sigma n < target)
      ∧ (sigma * sigma < thresholdSq k l mu
          → ∀ n : Nat, 0 < n
            → 0 < packetDisp B k l mu sigma n)
      ∧ (thresholdSq k l mu < sigma * sigma
          → ∀ n : Nat, 0 < n
            → packetDisp B k l mu sigma n < 0) := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨phaseAccum_zero,
    fun n => phaseAccum_succ n,
    packetDisp_zero,
    fun n => packetDisp_succ n,
    fun n hn => phaseAccum_neg hB hk hmu hsne hn,
    fun target => phaseAccum_eventually_lt hB hk hmu
      hsne target,
    fun h n hn => packetDisp_pos
      (groupVel_pos_of_long hB hmu hsne h) hn,
    fun h n hn => packetDisp_neg
      (groupVel_neg_of_wide hB hmu hsne h) hn⟩

theorem threshold_crossing_evolution
    {B k l mu s0 d : Rat}
    (hB : 0 < B) (hmu : 0 ≤ mu)
    (hs0 : 0 < s0) (hd : 0 < d) :
    (∃ n : Nat,
        groupVel B k l mu (widthRamp s0 d n) < 0
        ∧ ∀ m : Nat, n ≤ m
            → groupVel B k l mu (widthRamp s0 d m) < 0)
      ∧ (∀ m : Nat,
          phaseSpeed B k l mu (widthRamp s0 d m) < 0)
      ∧ (∀ n : Nat,
          phaseSpeed B k l mu (widthRamp s0 d n)
            < phaseSpeed B k l mu
              (widthRamp s0 d (n + 1)))
      ∧ (∃ n : Nat,
          0 < groupVel B (waveRamp k d n) l mu s0
          ∧ ∀ m : Nat, n ≤ m
              → 0 < groupVel B (waveRamp k d m) l mu s0) := by
  obtain ⟨n, hn, hstay, hphase⟩ :=
    width_ramp_group_eventually_neg (k := k) (l := l)
      hB hmu hs0 hd
  obtain ⟨n2, hn2, hstay2, _hphase2⟩ :=
    wave_ramp_group_eventually_pos (k0 := k) hB hmu
      (by grind : s0 ≠ 0) hd
  exact ⟨⟨n, hn, hstay⟩, hphase,
    fun n => phaseSpeed_widthRamp_step hB hmu hs0 hd n,
    ⟨n2, hn2, hstay2⟩⟩

theorem accumulation_exact
    {B d k l mu sigma : Rat}
    (hB : 0 < B) (hd : 0 ≤ d) (hk : 0 < k)
    (hmu : 0 ≤ mu) (hs : 0 < sigma) :
    (∀ n : Nat, betaRampAccum B d k l mu sigma n
        = -((n : Rat) * B
            + d * ((n : Rat) * ((n : Rat) - 1) / 2)) * k
          / denom k l mu sigma)
      ∧ (∀ n : Nat,
          betaRampAccum B d k l mu sigma (n + 1)
              - betaRampAccum B d k l mu sigma n
            = omega (B + (n : Rat) * d) k l mu sigma)
      ∧ (∀ n : Nat, 0 < n
          → betaRampAccum B d k l mu sigma n < 0)
      ∧ (∀ m n : Nat,
          phaseAccum B k l mu sigma (m + n)
            = phaseAccum B k l mu sigma m
              + phaseAccum B k l mu sigma n)
      ∧ (∀ m n : Nat,
          packetDisp B k l mu sigma (m + n)
            = packetDisp B k l mu sigma m
              + packetDisp B k l mu sigma n)
      ∧ betaRampAccum B d k l mu sigma 0 = 0 := by
  have hsne : sigma ≠ 0 := by grind
  exact ⟨fun n => betaRampAccum_closed_form hmu hsne n,
    fun n => betaRampAccum_step n,
    fun n hn => betaRampAccum_neg hB hd hk hmu hsne hn,
    fun m n => phaseAccum_add m n,
    fun m n => packetDisp_add m n,
    betaRampAccum_zero B d k l mu sigma⟩
