/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Padding

public import LeanPool.ThreeFourStateParity.ThreeState.GlobalT5Partition

/-! # Original C153 v0.11 Theorem 5, exact Fourier sup-norm floor (19) -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace C153.GlobalT5
open C153.FiniteSampleCH C153.ThreeStateC1 C153.BoundedPhysical
open C153.PhysicalTimeK C153.PMFFourierRecursion

/-- The printed pₙ: actual integer-displacement characteristic function
of the range-one model, at natural time n with the original preparation. -/
def physicalFourierSample {q : ℕ} (m : Model q 1) (n : ℕ) (z : ℂ) : ℂ :=
  pmfFourier (physicalTimeLaw m n) z

theorem physicalFourierSample_eq_endpoint {q : ℕ} (m : Model q 1) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    physicalFourierSample m n z = m.endpoint z n :=
  physicalTimeLaw_fourier m n z hz

theorem padToThree_fourier {q : ℕ} (m : Model q 1) (hq : q ≤ 3) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    physicalFourierSample (padToThree m hq) n z = physicalFourierSample m n z := by
  simp only [physicalFourierSample_eq_endpoint _ _ hz, padToThree_endpoint]

theorem real_physicalFourierSample_at_parity {q : ℕ} (m : Model q 1) (n : ℕ) :
    (physicalFourierSample m n (-1)).im = 0 := by
  rw [physicalFourierSample, pmfFourier]
  have h (k : ℤ) : (-1 : ℂ)^k = (((-1 : ℝ)^k : ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [h]
  rw [integral_complex_ofReal, Complex.ofReal_im]

/-- Supremum of the complex norm on the entire Fourier circle. -/
def fourierCircleSupNorm (g : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖g z‖) '' {z : ℂ | ‖z‖ = 1})

/-- The printed maximum is exactly the two samples n=2 and n=3,
with the same model's first sample raised to the corresponding power. -/
def physicalFourierDefect {q : ℕ} (m : Model q 1) : ℝ :=
  max (fourierCircleSupNorm (fun z => physicalFourierSample m 2 z -
    physicalFourierSample m 1 z ^ 2))
    (fourierCircleSupNorm (fun z => physicalFourierSample m 3 z - physicalFourierSample m 1 z ^ 3))

theorem pmf_fourier_norm_le_one (p : PMF ℤ) {z : ℂ} (hz : ‖z‖ = 1) : ‖pmfFourier p z‖ ≤ 1 := by
  unfold pmfFourier
  have h : ∀ᵐ k : ℤ ∂p.toMeasure, ‖z ^ k‖ ≤ (1:ℝ) :=
    Filter.Eventually.of_forall fun k => by simp [norm_zpow, hz]
  simpa using norm_integral_le_of_norm_le_const h

theorem physical_fourier_error_pointwise_le_two {q : ℕ} (m : Model q 1) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖physicalFourierSample m n z - physicalFourierSample m 1 z ^ n‖ ≤ 2 := by
  have hp : ‖physicalFourierSample m 1 z ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (pmf_fourier_norm_le_one (physicalTimeLaw m 1) hz)
  have hn : ‖physicalFourierSample m n z‖ ≤ 1 :=
    pmf_fourier_norm_le_one (physicalTimeLaw m n) hz
  exact (norm_sub_le _ _).trans (by linarith)

theorem physical_fourier_error_bddAbove {q : ℕ} (m : Model q 1) (n : ℕ) :
    BddAbove ((fun z => ‖physicalFourierSample m n z - physicalFourierSample m 1 z ^ n‖) ''
      {z : ℂ | ‖z‖ = 1}) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact physical_fourier_error_pointwise_le_two m n hz

theorem pointwise_two_sample_error_le_fourier_defect {q : ℕ} (m : Model q 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    max ‖physicalFourierSample m 2 z - physicalFourierSample m 1 z ^ 2‖
      ‖physicalFourierSample m 3 z - physicalFourierSample m 1 z ^ 3‖ ≤
        physicalFourierDefect m := by
  unfold physicalFourierDefect fourierCircleSupNorm
  apply max_le
  · exact le_max_of_le_left (le_csSup (physical_fourier_error_bddAbove m 2) ⟨z,hz,rfl⟩)
  · exact le_max_of_le_right (le_csSup (physical_fourier_error_bddAbove m 3) ⟨z,hz,rfl⟩)

theorem fourier_defect_le_iff {q : ℕ} (m : Model q 1) (d : ℝ) :
    physicalFourierDefect m ≤ d ↔ ∀ z : ℂ, ‖z‖ = 1 →
      max ‖physicalFourierSample m 2 z - physicalFourierSample m 1 z ^ 2‖
        ‖physicalFourierSample m 3 z - physicalFourierSample m 1 z ^ 3‖ ≤ d := by
  constructor
  · exact fun h _ hz => (pointwise_two_sample_error_le_fourier_defect m hz).trans h
  · intro h
    unfold physicalFourierDefect fourierCircleSupNorm
    apply max_le
    · apply csSup_le
      · exact Set.Nonempty.image _ ⟨(1:ℂ), by norm_num⟩
      · rintro _ ⟨z,hz,rfl⟩
        exact (le_max_left _ _).trans (h z hz)
    · apply csSup_le
      · exact Set.Nonempty.image _ ⟨(1:ℂ), by norm_num⟩
      · rintro _ ⟨z,hz,rfl⟩
        exact (le_max_right _ _).trans (h z hz)

/-- **Original C153 v0.11, Theorem 5 (Eq. 19).**
For each fixed r₀ in (0,1], one positive constant c₃(r₀) works for
every range-one model with at most three hidden states and arbitrary
physical initial preparation whose real parity value is at most −r₀.
The defect is the printed maximum of the two full-circle Fourier
sup norms, not an auxiliary bound or a parity-only statistic. -/
theorem original_theorem5 (r₀ : ℝ) (hr₀ : r₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (q : ℕ), q ≤ 3 → ∀ m : Model q 1,
      (physicalFourierSample m 1 (-1)).re ≤ -r₀ → c₃ ≤ physicalFourierDefect m := by
  obtain ⟨c,hc,hfloor⟩ := physical_three_positive_witness_floor r₀ hr₀.1
  refine ⟨c,hc,?_⟩
  intro q hq m hp
  have hp' : ((padToThree m hq).endpoint (-1) 1).re ≤ -r₀ := by
    rw [padToThree_endpoint, ← physicalFourierSample_eq_endpoint m 1 (by norm_num)]
    exact hp
  obtain ⟨z,hz,hdef⟩ := hfloor (padToThree m hq) hp'
  have heq : sampleDefect (padToThree m hq) z =
      max ‖physicalFourierSample m 2 z - physicalFourierSample m 1 z ^ 2‖
        ‖physicalFourierSample m 3 z - physicalFourierSample m 1 z ^ 3‖ := by
    simp only [sampleDefect, padToThree_endpoint, physicalFourierSample_eq_endpoint _ _ hz]
  rw [heq] at hdef
  exact hdef.trans (pointwise_two_sample_error_le_fourier_defect m hz)

/-- Completely unfolded Fourier-norm conclusion for source-to-manuscript
readback, without relying on the names of the score or sample definitions. -/
theorem original_theorem5_literal (r₀ : ℝ) (hr₀ : r₀ ∈ Ioc (0 : ℝ) 1) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (q : ℕ), q ≤ 3 → ∀ m : Model q 1,
      let p : ℕ → ℂ → ℂ := fun n z => pmfFourier (physicalTimeLaw m n) z
      (p 1 (-1)).re ≤ -r₀ →
        c₃ ≤ max
          (sSup ((fun z => ‖p 2 z - p 1 z ^ 2‖) '' {z : ℂ | ‖z‖ = 1}))
          (sSup ((fun z => ‖p 3 z - p 1 z ^ 3‖) '' {z : ℂ | ‖z‖ = 1})) :=
  original_theorem5 r₀ hr₀

end C153.GlobalT5
