/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.C153PhysicalMemory
public import LeanPool.FixedTargetFourierLimits.C153ClockMemoryUpper

/-!
# Existence and the least physical phase count

The prepared radius-one clock remains the identical physical model after enlarging the allowed
jump band. Its endpoint guarantee supplies feasibility for the least-count lower bound.
-/

@[expose] public section

namespace C153.Memory

open C153.FiniteSampleCH C153.PhysicalTimeK C153.PhysicalEndpointLaw
open Filter Finset
open scoped ENNReal Topology

private theorem widen_band {S R : ℕ} (h : S ≤ R) :
    Icc (-(S : ℤ)) (S : ℤ) ⊆ Icc (-(R : ℤ)) (R : ℤ) := by
  intro z hz
  have hs := mem_Icc.mp hz
  have hc : (S : ℤ) ≤ R := by exact_mod_cast h
  exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- The same rates and preparation viewed under a larger allowed jump radius. -/
def widenRange {q S R : ℕ} (m : Model q S) (h : S ≤ R) : Model q R where
  rates := m.rates
  rates_nonneg := m.rates_nonneg
  rates_support := by
    intro a b r hr
    apply m.rates_support a b r
    have hc : (S : ℤ) ≤ R := by exact_mod_cast h
    omega
  preparation := m.preparation
  preparation_nonneg := m.preparation_nonneg
  preparation_sum := m.preparation_sum

private theorem outside_small_zero {q S : ℕ} (m : Model q S) (a b : Fin q) (r : ℤ)
    (hr : r ∉ Icc (-(S : ℤ)) (S : ℤ)) : m.rates a b r = 0 := by
  apply m.rates_support a b r
  simpa only [mem_Icc, not_and_or, not_le] using hr

private theorem widen_exitRate {q S R : ℕ} (m : Model q S) (h : S ≤ R) (b : Fin q) :
    (widenRange m h).exitRate b = m.exitRate b := by
  unfold Model.exitRate
  apply sum_congr rfl
  intro a _
  symm
  exact sum_subset (widen_band h) (fun r _ hr => outside_small_zero m a b r hr)

private theorem widen_stepPMF {q S R : ℕ} (m : Model q S) (h : S ≤ R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ b, m.exitRate b ≤ Ω) (hR : ∀ b, (widenRange m h).exitRate b ≤ Ω)
    (b : Fin q) : stepPMF (widenRange m h) Ω hΩ hR b = stepPMF m Ω hΩ hS b := by
  ext ⟨a, r⟩
  by_cases hsmall : r ∈ Icc (-(S : ℤ)) (S : ℤ)
  · rw [stepPMF_apply _ _ _ _ _ _ _ (widen_band h hsmall), stepPMF_apply _ _ _ _ _ _ _ hsmall]
    rw [stepMass, stepMass, widen_exitRate]
    rfl
  · rw [stepPMF_outside _ _ _ _ _ _ _ hsmall]
    by_cases hlarge : r ∈ Icc (-(R : ℤ)) (R : ℤ)
    · rw [stepPMF_apply _ _ _ _ _ _ _ hlarge]
      have hr : r ≠ 0 := by
        intro he
        subst r
        exact hsmall (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [stepMass, widenRange, outside_small_zero m a b r hsmall, hr,
        and_false, ite_false, zero_div, add_zero, ENNReal.ofReal_zero]
    · exact stepPMF_outside _ _ _ _ _ _ _ hlarge

private theorem widen_ticks {q S R : ℕ} (m : Model q S) (h : S ≤ R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ b, m.exitRate b ≤ Ω) (hR : ∀ b, (widenRange m h).exitRate b ≤ Ω)
    (k : ℕ) : tickStateLaw (widenRange m h) Ω hΩ hR k = tickStateLaw m Ω hΩ hS k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [tickStateLaw, ih]
      congr 1
      funext s
      unfold uniformizedStep
      rw [widen_stepPMF m h Ω hΩ hS hR]

private theorem widen_poissonized {q S R : ℕ} (m : Model q S) (h : S ≤ R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hS : ∀ b, m.exitRate b ≤ Ω) (hR : ∀ b, (widenRange m h).exitRate b ≤ Ω) :
    poissonizedDisplacementLaw (widenRange m h) Ω hΩ hR =
      poissonizedDisplacementLaw m Ω hΩ hS := by
  simp only [poissonizedDisplacementLaw, widen_ticks m h Ω hΩ hS hR]

private theorem poissonized_congr_rate {q S : ℕ} (m : Model q S) {Ω Ω' : ℝ} (h : Ω = Ω')
    (hx : 0 < Ω) (hy : 0 < Ω') (hx' : ∀ b, m.exitRate b ≤ Ω) (hy' : ∀ b, m.exitRate b ≤ Ω') :
    poissonizedDisplacementLaw m Ω hx hx' = poissonizedDisplacementLaw m Ω' hy hy' := by
  subst Ω'
  rfl

private theorem widen_physical_displacement {q S R : ℕ} (m : Model q S) (h : S ≤ R) :
    physicalDisplacementLaw (widenRange m h) = physicalDisplacementLaw m := by
  let M := widenRange m h
  have hrate : physicalUniformRate M = physicalUniformRate m := by
    simp only [physicalUniformRate, M, widen_exitRate]
  have hsmall (b : Fin q) : m.exitRate b ≤ physicalUniformRate M := by
    rw [hrate]
    exact physicalUniformRate_exit_le m b
  unfold physicalDisplacementLaw
  refine (widen_poissonized m h (physicalUniformRate M) (physicalUniformRate_pos M) hsmall
    (physicalUniformRate_exit_le M)).trans ?_
  exact poissonized_congr_rate m hrate _ _ _ _

/-- Widening the allowed jump band preserves the full sampled displacement law. -/
theorem widen_physicalTimeLaw {q S R : ℕ} (m : Model q S) (h : S ≤ R) (n : ℕ) :
    physicalTimeLaw (widenRange m h) n = physicalTimeLaw m n := by
  have he : scaledModel (widenRange m h) n = widenRange (scaledModel m n) h := rfl
  simp only [physicalTimeLaw, he, widen_physical_displacement]

/-- The literal prepared clock supplies a physical model at each positive accuracy and radius. -/
theorem exists_feasible_phases {R : ℕ} (hR : 0 < R) {D ε : ℝ}
    (hD : 0 < D) (hε : 0 < ε) : ∃ q, PhaseFeasible R D hD.le ε q := by
  obtain ⟨q, hq3, _, _, m, hm⟩ := C153.PreparedRing.exists_ring_with_memory_upper D ε hD hε
  refine ⟨q, by omega, widenRange m hR, ?_⟩
  intro n hn
  rw [widen_physicalTimeLaw]
  exact hm n hn

/-- Eq. (11) at the manuscript's least physical phase count for every positive radius and `D`. -/
theorem minimum_phases_memory_lower_bound {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal ((minimumPhases R D hD.le ε : ℝ) *
        Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε)))) (𝓝[>] (0 : ℝ)) := by
  apply minimum_phases_memory_liminf hR hD
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact hpos.mono (fun _ hε => exists_feasible_phases hR hD hε)

end C153.Memory
