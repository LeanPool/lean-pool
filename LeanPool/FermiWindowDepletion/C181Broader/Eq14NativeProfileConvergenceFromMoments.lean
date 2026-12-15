/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeProfileHellyMoments
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14RightAntitoneProfileUniqueness
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! # Eq14 Native Profile Convergence From Moments -/

public section
noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace C181Broader

/-- A real-R limit follows if every diverging real sequence has a
subsequence with the proposed limit. This controls the whole R filter,
not just natural or rational R. -/
theorem eq14_real_radius_tendsto_of_every_subsequence (F : ℝ → ℝ) (a : ℝ)
    (h : ∀ r : ℕ → ℝ, Tendsto r atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j : ℕ => F (r (φ j))) atTop (𝓝 a)) :
    Tendsto F atTop (𝓝 a) := by
  by_contra hNo
  have hBad : ∃ ε > 0, ∀ X : ℝ, ∃ y : ℝ, X ≤ y ∧ ε ≤ dist (F y) a := by
    by_contra! hGood
    apply hNo
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨X, hX⟩ := hGood ε hε
    exact eventually_atTop.2 ⟨X, hX⟩
  obtain ⟨ε, hε, hB⟩ := hBad
  classical
  choose r hr hFar using (fun n : ℕ => hB (n : ℝ))
  have hR : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨φ, -, hLim⟩ := h r hR
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 hLim ε hε).exists
  exact (not_lt_of_ge (hFar (φ j))) hj

/-- Given all the original fixed-power moment limits, the whole real-R
profile converges, in every finite-p discrepancy integral and at all
positive continuity depths. The right-continuous limiting version is
unique on nonnegative depths. No height or threshold asymptotic at zero
has been included in these assumptions or inferred here. -/
theorem eq14_native_profile_convergence_from_moments (B C : ℝ)
    (f : ℝ → ℝ → ℝ) (J : ℕ → ℝ)
    (hB : ∀ R t, f R t ∈ Icc (0 : ℝ) B) (hf : ∀ R, Antitone (f R))
    (hCut : ∀ R t, C ≤ t → f R t = 0)
    (hMom : ∀ n : ℕ, Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, (f R t)^(n + 1)) atTop (𝓝 (J
      n))) :
    ∃ h : ℝ → ℝ, Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) B) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧
      (∀ n : ℕ, (∫ t in Ioc (0 : ℝ) C, (h t)^(n + 1)) = J n) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => f R t) atTop (𝓝 (h t))) ∧
      ∀ p : ℝ, 0 < p →
        Tendsto (fun R : ℝ => ∫ t in Ioc (0 : ℝ) C, |f R t - h t|^p) atTop (𝓝 0) := by
  have hSeq (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
      ∃ (h : ℝ → ℝ) (φ : ℕ → ℕ),
        StrictMono φ ∧ Antitone h ∧ (∀ t, h t ∈ Icc (0 : ℝ) B) ∧
        (∀ t, C ≤ t → h t = 0) ∧ (∀ t, ContinuousWithinAt h (Ici t) t) ∧
        (∀ t, ContinuousAt h t → Tendsto (fun j : ℕ => f (r (φ j)) t) atTop (𝓝 (h t))) ∧
        (∀ p : ℝ, 0 < p →
          Tendsto (fun j : ℕ => ∫ t in Ioc (0 : ℝ) C, |f (r (φ j)) t-h t|^p) atTop (𝓝 0)) ∧
        ∀ n : ℕ, (∫ t in Ioc (0 : ℝ) C, (h t)^(n + 1)) = J n := by
    obtain ⟨h, φ, hφ, ha, hb, hc, hRight, hPoint, hPow, hLp⟩ :=
      eq14_profile_helly_moments_and_Lp B C (fun j => f (r j))
        (fun j => hB (r j)) (fun j => hf (r j)) (fun j => hCut (r j))
    refine ⟨h, φ, hφ, ha, hb, hc, hRight, hPoint, hLp, fun n => ?_⟩
    have hRφ : Tendsto (fun j : ℕ => r (φ j)) atTop atTop := hr.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique (hPow (n + 1)) ((hMom n).comp hRφ)
  obtain ⟨h, -, -, ha, hb, hc, hRight, -, -, hVal⟩ :=
    hSeq (fun j : ℕ => (j : ℝ)) tendsto_natCast_atTop_atTop
  have hUnique (v : ℝ → ℝ) (hva : Antitone v) (hvb : ∀ t, v t ∈ Icc (0 : ℝ) B)
      (hvc : ∀ t, C ≤ t → v t = 0) (hvr : ∀ t, ContinuousWithinAt v (Ici t) t)
      (hv : ∀ n : ℕ, (∫ t in Ioc (0 : ℝ) C, (v t)^(n + 1)) = J n) :
      ∀ t, 0 ≤ t → v t = h t :=
    eq14_right_antitone_profile_eq_of_moments B C v h hva ha hvb hb hvr hRight hvc hc
      (fun n => (hv n).trans (hVal n).symm)
  refine ⟨h, ha, hb, hc, hRight, hVal, ?_, ?_⟩
  · intro t ht htCont
    apply eq14_real_radius_tendsto_of_every_subsequence
    intro r hr
    obtain ⟨v, φ, hφ, hva, hvb, hvc, hvr, hvp, -, hv⟩ := hSeq r hr
    have hEq := hUnique v hva hvb hvc hvr hv
    have hNear : h =ᶠ[𝓝 t] v := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hEq s (le_of_lt hs)).symm
    have htV : ContinuousAt v t := htCont.congr hNear
    have hSub := hvp t htV
    rw [hEq t ht.le] at hSub
    exact ⟨φ, hφ, hSub⟩
  · intro p hp
    apply eq14_real_radius_tendsto_of_every_subsequence
    intro r hr
    obtain ⟨v, φ, hφ, hva, hvb, hvc, hvr, -, hLp, hv⟩ := hSeq r hr
    have hEq := hUnique v hva hvb hvc hvr hv
    refine ⟨φ, hφ, (hLp p hp).congr' (Eventually.of_forall fun j => ?_)⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ))
      (b := C))] with t ht
    rw [hEq t ht.1.le]

end C181Broader
