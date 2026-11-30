/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C145.C145GraphSpectralRealization

/-! The ordinary kernel comparisons supply both transfer identities
and the coincident pulse in the rooted-six graph proof. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace C145.RootedSix

open C145.DelayKernel

theorem transfer_data_of_delay {m n : ℕ}
    (Q0 : Fin (m + 1) → Fin (m + 1) → ℝ)
    (Q1 : Fin (n + 1) → Fin (n + 1) → ℝ)
    (rates0 b0 : Fin (m + 1) → ℝ)
    (rates1 b1 : Fin (n + 1) → ℝ)
    (hPos0 : ∀ i, 0 < rates0 i) (hPos1 : ∀ i, 0 < rates1 i)
    (hK1 : ∀ r : ℝ, 0 ≤ r →
        firstKernel Q0 rates0 b0 r = firstKernel Q1 rates1 b1 r)
    (hK2 : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
        delayKernel Q0 rates0 b0 r s = delayKernel Q1 rates1 b1 r s) :
    (∀ s : ℝ, 0 < s →
      C145.H1.firstTransfer rates0 (C145.Pulse.modalOverlap Q0 b0) s =
        C145.H1.firstTransfer rates1 (C145.Pulse.modalOverlap Q1 b1) s) ∧
    (∀ t : ℝ, 0 ≤ t →
      C145.Pulse.coincidentPulse Q0 rates0 b0 t =
        C145.Pulse.coincidentPulse Q1 rates1 b1 t) ∧
    (∀ s t : ℝ, 0 < s → 0 < t →
      C145.H2.H rates0 (C145PhysicalFrame.T Q0 (C145.Pulse.modalOverlap Q0 b0)) s t =
        C145.H2.H rates1 (C145PhysicalFrame.T Q1 (C145.Pulse.modalOverlap Q1 b1)) s t) := by
  constructor
  · intro s hs
    rw [← (firstKernel_transform Q0 rates0 b0 hPos0 s hs).2,
      ← (firstKernel_transform Q1 rates1 b1 hPos1 s hs).2]
    unfold laplace
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    rw [mem_Ioi] at hr
    simp only [hK1 r hr.le]
  constructor
  · intro t ht
    rw [← delayKernel_diagonal Q0 rates0 b0 t,
      ← delayKernel_diagonal Q1 rates1 b1 t]
    exact hK2 t t ht ht
  · intro s t hs ht
    rw [← (delayKernel_transform Q0 rates0 b0 hPos0 s t hs ht).2,
      ← (delayKernel_transform Q1 rates1 b1 hPos1 s t hs ht).2]
    unfold doubleLaplace
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    rw [mem_Ioi] at hr hu
    simp only [hK2 r u hr.le hu.le]

end C145.RootedSix

end
