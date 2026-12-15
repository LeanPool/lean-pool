/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PhysicalTVFloor
public import Mathlib.Tactic

/-! Bounded StatesTV for the selected C153 scope. -/

@[expose] public section

noncomputable section

open C153.FiniteSampleCH C153.FourierTV

namespace C153.BoundedStatesTV

private def dimensionFloor (R : ℕ) (D : ℝ) (hD : 0 < D) (q : ℕ) : ℝ :=
  if hq : 0 < q then
    Classical.choose (C153.PhysicalTVFloor.noisy_shift_positive_tv_floor
      (R := R) hq D hD)
  else 1

private theorem dimensionFloor_pos (R : ℕ) (D : ℝ) (hD : 0 < D)
    (q : ℕ) (hq : 0 < q) : 0 < dimensionFloor R D hD q := by
  simp only [dimensionFloor, dite_eq_left hq]
  exact (Classical.choose_spec
    (C153.PhysicalTVFloor.noisy_shift_positive_tv_floor (R := R) hq D hD)).1

/-- A single positive error floor works for every physical model whose
hidden-state count lies between one and a fixed finite cap. The witness time
may depend on the model and lies among its first `q` samples. -/
theorem noisy_shift_bounded_states_tv_floor (Q R : ℕ) (hQ : 0 < Q)
    (D : ℝ) (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 0 < q → q ≤ Q → ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ε < tvDistance
          (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
          (C153.PhysicalTimeK.physicalTimeLaw m k) := by
  classical
  let s : Finset ℕ := Finset.Icc 1 Q
  have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  let ε : ℝ := s.inf' hs (dimensionFloor R D hD)
  have hε : 0 < ε := by
    apply (Finset.lt_inf'_iff hs).2
    intro q hqs
    have hq : 0 < q := by
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqs).1
      omega
    exact dimensionFloor_pos R D hD q hq
  refine ⟨ε, hε, ?_⟩
  intro q hq hqQ m
  have hqs : q ∈ s := Finset.mem_Icc.mpr ⟨by omega, hqQ⟩
  have hεq : ε ≤ dimensionFloor R D hD q :=
    Finset.inf'_le (dimensionFloor R D hD) hqs
  have hqfloor := (Classical.choose_spec
    (C153.PhysicalTVFloor.noisy_shift_positive_tv_floor (R := R) hq D hD)).2 m
  obtain ⟨k, hk, hk0, hgap⟩ := hqfloor
  refine ⟨k, hk, hk0, ?_⟩
  have hδ : dimensionFloor R D hD q < tvDistance
      (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
      (C153.PhysicalTimeK.physicalTimeLaw m k) := by
    simpa only [dimensionFloor, dite_eq_left hq] using hgap
  exact lt_of_le_of_lt hεq hδ

/-- Bounded hidden-state count cannot make all first-`Q` physical one-time
displacement laws converge in total variation to the exact noisy-shift laws.
This formulation does not construct a coupled path process or a minimizer. -/
theorem no_bounded_state_approx_sequence (Q R : ℕ) (hQ : 0 < Q)
    (D : ℝ) (hD : 0 < D)
    (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) (hqQ : ∀ j, q j ≤ Q)
    (m : ∀ j, Model (q j) R) (e : ℕ → ℝ)
    (he0 : Filter.Tendsto e Filter.atTop (nhds 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (Q + 1), k ≠ 0 →
      tvDistance
        (C153.NoisyTargetPMF.noisyShiftLaw D (le_of_lt hD) k)
        (C153.PhysicalTimeK.physicalTimeLaw (m j) k) ≤ e j) : False := by
  obtain ⟨ε, hε, hfloor⟩ :=
    noisy_shift_bounded_states_tv_floor Q R hQ D hD
  have hevent : ∀ᶠ j : ℕ in Filter.atTop, e j < ε :=
    he0.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj⟩ := hevent.exists
  obtain ⟨k, hk, hk0, hgap⟩ := hfloor (q j) (hq j) (hqQ j) (m j)
  have hkQ : k ∈ Finset.range (Q + 1) := by
    have hkq : k < q j + 1 := Finset.mem_range.mp hk
    have hqjQ : q j ≤ Q := hqQ j
    exact Finset.mem_range.mpr (by omega)
  have hbound := happrox j k hkQ hk0
  exact (lt_asymm (lt_of_lt_of_le hgap hbound) hj)


end C153.BoundedStatesTV
