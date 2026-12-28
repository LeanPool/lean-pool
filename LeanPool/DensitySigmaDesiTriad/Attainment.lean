/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DensitySigmaDesiTriad.Evolution

/-! # Consensus attainment and driven attainment

Candidate model only. Claims only what Lean proves.
At stable gain every channel attains consensus
within every declared tolerance; exact finite-step
arrival happens only from agreement or at the
critical gain; a common declared drive shifts
consensus by exactly the drive and a unique drive
attains any declared consensus target in one step.
No added numbers: tolerances, targets, and drives
are declared inputs.
-/

namespace LeanPool.DensitySigmaDesiTriad

public section

theorem factor_abs_lt_one {g : Rat}
    (hg0 : 0 < g) (hg1 : g < 2 / 3) :
    absR (factor g) < 1 := by
  unfold factor
  by_cases h : 0 ≤ 1 - 3 * g
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem deviation_abs_le (g : Rat) (s : Triad)
    (n : Nat) :
    absR ((evolve g s n).1 - consensus s)
        ≤ powR (absR (factor g)) n
          * absR (s.1 - consensus s)
      ∧ absR ((evolve g s n).2.1 - consensus s)
        ≤ powR (absR (factor g)) n
          * absR (s.2.1 - consensus s)
      ∧ absR ((evolve g s n).2.2 - consensus s)
        ≤ powR (absR (factor g)) n
          * absR (s.2.2 - consensus s) := by
  have h1 := evolve_fst_sub_consensus g s n
  have h2 := evolve_snd_sub_consensus g s n
  have h3 := evolve_thd_sub_consensus g s n
  rw [h1, h2, h3, absR_mul, absR_mul, absR_mul,
    absR_powR]
  refine ⟨by grind, by grind, by grind⟩

/-- Main: for signed rational estimates and gain `0 < g < 2 / 3` all three
channels attain consensus within every declared
tolerance, and the deviation factor has absolute
value below one. -/
theorem consensus_attainment
    {g : Rat} (hg0 : 0 < g) (hg1 : g < 2 / 3)
    (s : Triad) {eps : Rat} (heps : 0 < eps) :
    absR (factor g) < 1
      ∧ ∃ n : Nat,
        absR ((evolve g s n).1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.1 - consensus s) < eps
        ∧ absR ((evolve g s n).2.2 - consensus s)
          < eps := by
  have hf := factor_abs_lt_one hg0 hg1
  refine ⟨hf, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : Rat, D
      = absR (s.1 - consensus s)
        + absR (s.2.1 - consensus s)
        + absR (s.2.2 - consensus s) + 1 :=
    ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    have h1 := absR_nonneg (s.1 - consensus s)
    have h2 := absR_nonneg (s.2.1 - consensus s)
    have h3 := absR_nonneg (s.2.2 - consensus s)
    grind
  have hD1 : absR (s.1 - consensus s) ≤ D := by
    rw [hD]
    have h2 := absR_nonneg (s.2.1 - consensus s)
    have h3 := absR_nonneg (s.2.2 - consensus s)
    grind
  have hD2 : absR (s.2.1 - consensus s) ≤ D := by
    rw [hD]
    have h1 := absR_nonneg (s.1 - consensus s)
    have h3 := absR_nonneg (s.2.2 - consensus s)
    grind
  have hD3 : absR (s.2.2 - consensus s) ≤ D := by
    rw [hD]
    have h1 := absR_nonneg (s.1 - consensus s)
    have h2 := absR_nonneg (s.2.1 - consensus s)
    grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero
    (absR_nonneg (factor g)) hf
    (show (0 : Rat) < eps / D from
      div_pos_of_pos_of_pos heps hDpos)
  refine ⟨n, ?_, ?_, ?_⟩
  · have hle := (deviation_abs_le g s n).1
    have hpow : 0 ≤ powR (absR (factor g)) n :=
      powR_nonneg (absR_nonneg _) n
    have hmul : powR (absR (factor g)) n
        * absR (s.1 - consensus s)
        ≤ powR (absR (factor g)) n * D :=
      Rat.mul_le_mul_of_nonneg_left hD1 hpow
    have hlt : powR (absR (factor g)) n * D < eps := by
      have h := (Rat.mul_lt_mul_right hDpos).mpr hn
      have e : eps / D * D = eps := by grind
      grind
    grind
  · have hle := (deviation_abs_le g s n).2.1
    have hpow : 0 ≤ powR (absR (factor g)) n :=
      powR_nonneg (absR_nonneg _) n
    have hmul : powR (absR (factor g)) n
        * absR (s.2.1 - consensus s)
        ≤ powR (absR (factor g)) n * D :=
      Rat.mul_le_mul_of_nonneg_left hD2 hpow
    have hlt : powR (absR (factor g)) n * D < eps := by
      have h := (Rat.mul_lt_mul_right hDpos).mpr hn
      have e : eps / D * D = eps := by grind
      grind
    grind
  · have hle := (deviation_abs_le g s n).2.2
    have hpow : 0 ≤ powR (absR (factor g)) n :=
      powR_nonneg (absR_nonneg _) n
    have hmul : powR (absR (factor g)) n
        * absR (s.2.2 - consensus s)
        ≤ powR (absR (factor g)) n * D :=
      Rat.mul_le_mul_of_nonneg_left hD3 hpow
    have hlt : powR (absR (factor g)) n * D < eps := by
      have h := (Rat.mul_lt_mul_right hDpos).mpr hn
      have e : eps / D * D = eps := by grind
      grind
    grind

/-- Main: exact finite-step arrival at consensus
holds iff the channels already agree, or the gain
is critical and at least one step is taken. -/
theorem finite_arrival_characterization
    {g : Rat} {s : Triad} {n : Nat} :
    ((evolve g s n).1 = consensus s
      ∧ (evolve g s n).2.1 = consensus s
      ∧ (evolve g s n).2.2 = consensus s)
    ↔ (s.1 = s.2.1 ∧ s.2.1 = s.2.2)
      ∨ (g = 1 / 3 ∧ n ≠ 0) := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hagree : s.1 = s.2.1 ∧ s.2.1 = s.2.2
    · exact Or.inl hagree
    · right
      have hv : variance s ≠ 0 := by
        intro hc
        exact hagree (variance_eq_zero.mp hc)
      have hve : variance (evolve g s n) = 0 := by
        unfold variance
        rw [consensus_evolve, h1, h2, h3]
        grind
      rw [variance_evolve] at hve
      have hpow : powR (factor g * factor g) n = 0 := by
        rcases Rat.mul_eq_zero.mp hve with hc | hc
        · exact hc
        · exact absurd hc hv
      constructor
      · by_cases hn : n = 0
        · rw [hn] at hpow
          grind [powR]
        · have hf : factor g * factor g = 0 :=
            (powR_eq_zero hn).mp hpow
          rcases Rat.mul_eq_zero.mp hf with hc | hc
          · unfold factor at hc; grind
          · unfold factor at hc; grind
      · intro hn
        rw [hn] at hpow
        grind [powR]
  · intro h
    rcases h with hagree | ⟨hg, hn⟩
    · obtain ⟨h1, h2⟩ := hagree
      have hc : consensus s = s.1 := by
        unfold consensus
        grind
      have e1 := evolve_fst_sub_consensus g s n
      have e2 := evolve_snd_sub_consensus g s n
      have e3 := evolve_thd_sub_consensus g s n
      refine ⟨by grind, by grind, by grind⟩
    · have hf : factor g = 0 := by
        unfold factor
        grind
      have hpow : powR (factor g) n = 0 := by
        rw [hf]
        exact (powR_eq_zero hn).mpr rfl
      have e1 := evolve_fst_sub_consensus g s n
      have e2 := evolve_snd_sub_consensus g s n
      have e3 := evolve_thd_sub_consensus g s n
      rw [hpow] at e1 e2 e3
      refine ⟨by grind, by grind, by grind⟩

/-- Common drive: the same declared drive added to
every channel after one coupled step. -/
@[expose] def drivenStep (g d : Rat) (s : Triad) :
    Triad :=
  ((step g s).1 + d, (step g s).2.1 + d,
   (step g s).2.2 + d)

theorem consensus_drivenStep (g d : Rat) (s : Triad) :
    consensus (drivenStep g d s)
      = consensus s + d := by
  unfold consensus drivenStep step
  grind

theorem drivenStep_deviation (g d : Rat) (s : Triad) :
    (drivenStep g d s).1
        - consensus (drivenStep g d s)
      = factor g * (s.1 - consensus s)
    ∧ (drivenStep g d s).2.1
        - consensus (drivenStep g d s)
      = factor g * (s.2.1 - consensus s)
    ∧ (drivenStep g d s).2.2
        - consensus (drivenStep g d s)
      = factor g * (s.2.2 - consensus s) := by
  have hc : consensus (drivenStep g d s)
      = consensus s + d := consensus_drivenStep g d s
  unfold drivenStep at hc ⊢
  rw [hc]
  have e1 := step_fst_sub_consensus g s
  have e2 := step_snd_sub_consensus g s
  have e3 := step_thd_sub_consensus g s
  refine ⟨by grind, by grind, by grind⟩

/-- Main: a common drive shifts consensus by
exactly the drive, leaves every deviation evolution
unchanged, and a unique drive attains any declared
consensus target in one driven step. -/
theorem driven_attainment
    (g : Rat) (s : Triad) (target : Rat) :
    (∀ d : Rat, consensus (drivenStep g d s)
        = consensus s + d)
      ∧ (∀ d : Rat,
        (drivenStep g d s).1
            - consensus (drivenStep g d s)
          = factor g * (s.1 - consensus s)
        ∧ (drivenStep g d s).2.1
            - consensus (drivenStep g d s)
          = factor g * (s.2.1 - consensus s)
        ∧ (drivenStep g d s).2.2
            - consensus (drivenStep g d s)
          = factor g * (s.2.2 - consensus s))
      ∧ ∃ d : Rat,
        consensus (drivenStep g d s) = target
        ∧ ∀ e : Rat,
          consensus (drivenStep g e s) = target
          → e = d := by
  refine ⟨fun d => consensus_drivenStep g d s,
    fun d => drivenStep_deviation g d s, ?_⟩
  refine ⟨target - consensus s, ?_, ?_⟩
  · rw [consensus_drivenStep]
    grind
  · intro d hd
    rw [consensus_drivenStep] at hd
    grind

end

end LeanPool.DensitySigmaDesiTriad
