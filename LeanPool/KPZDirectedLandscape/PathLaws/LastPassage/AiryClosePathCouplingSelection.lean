/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Order
import Mathlib.Tactic

/-! # Airy close path coupling selection -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PathLaws.DL

/-- In the joint coupling before DOV L:sheet-lem, continuity from below on
tail intersections derives the limit failure bound in E:cvge. The union of
the limit meeting events then has full measure. -/
theorem eventually_meeting_of_coupled_events {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ℕ → ℕ → Set Ω) (L : ℕ → Set Ω)
    (hagree : ∀ j, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, (ω ∈ E n j ↔ ω ∈ L j))
    (hsmall : ∀ η : ℝ≥0∞, 0 < η → ∃ j, ∀ᶠ n in atTop, μ (E n j)ᶜ ≤ η) :
    ∀ᵐ ω ∂μ, ∃ j, ∀ᶠ n in atTop, ω ∈ E n j := by
  -- Eventual agreement identifies a limit failure with failure on some rank tail.
  have hbound : ∀ (η : ℝ≥0∞) (j : ℕ),
      (∀ᶠ n in atTop, μ (E n j)ᶜ ≤ η) → μ (L j)ᶜ ≤ η := by
    intro η j hj
    let A : ℕ → Set Ω := fun N => ⋂ n : ℕ, ⋂ (_ : N ≤ n), (E n j)ᶜ
    have hA : Monotone A := by
      intro N M hNM ω hω
      simp only [A, mem_iInter] at hω ⊢
      intro n hMn
      exact hω n (hNM.trans hMn)
    have hA_le : ∀ N, μ (A N) ≤ η := by
      intro N
      rw [eventually_atTop] at hj
      obtain ⟨M, hM⟩ := hj
      calc
        μ (A N) ≤ μ (E (max N M) j)ᶜ := measure_mono (by
          intro ω hω
          simp only [A, mem_iInter] at hω
          exact hω (max N M) (le_max_left _ _))
        _ ≤ η := hM _ (le_max_right _ _)
    have hsets : (L j)ᶜ =ᵐ[μ] ⋃ N, A N := by
      filter_upwards [hagree j] with ω hω
      simp only [mem_compl_iff, mem_iUnion, A, mem_iInter]
      apply propext
      constructor
      · intro hnot
        rw [eventually_atTop] at hω
        obtain ⟨N, hN⟩ := hω
        refine ⟨N, ?_⟩
        intro n hn hEn
        exact hnot ((hN n hn).mp hEn)
      · rintro ⟨N, hN⟩ hLmem
        rw [eventually_atTop] at hω
        obtain ⟨M, hM⟩ := hω
        have hEn : ω ∈ E (max N M) j :=
          (hM _ (le_max_right _ _)).mpr hLmem
        exact hN (max N M) (le_max_left _ _) hEn
    calc
      μ (L j)ᶜ = μ (⋃ N, A N) := measure_congr hsets
      _ = ⨆ N, μ (A N) := hA.measure_iUnion
      _ ≤ η := iSup_le hA_le
  let Z : Set Ω := ⋂ j, (L j)ᶜ
  -- The event of failing at every spacing has arbitrarily small mass.
  have hZzero : μ Z = 0 := by
    apply le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    obtain ⟨j, hj⟩ := hsmall ε (by exact_mod_cast hε)
    calc
      μ Z ≤ μ (L j)ᶜ := measure_mono (iInter_subset _ j)
      _ ≤ ε := hbound ε j hj
      _ = 0 + ε := by simp
  have hLj : ∀ᵐ ω ∂μ, ∃ j, ω ∈ L j := by
    rw [ae_iff]
    have hset : {ω | ¬ ∃ j, ω ∈ L j} = Z := by
      ext ω
      simp [Z]
    rw [hset]
    exact hZzero
  -- Use agreement at all spacings on a common full-measure set, then choose one.
  filter_upwards [hLj, ae_all_iff.2 hagree] with ω hω hagreeω
  obtain ⟨j, hjL⟩ := hω
  refine ⟨j, (hagreeω j).mono ?_⟩
  intro n hn
  exact hn.mpr hjL

/-- Property 4 of the DOV coupling before L:sheet-lem. For a fixed rational
triple, the caller indexes admissible rational spacings εⱼ. The coupling
supplies convergence of the indicators, and L:close-not-dj supplies the
finite failure bound for the meeting events. The selected j gives
X₁ = x − εⱼ and X₂ = x + εⱼ for the entire rank tail. -/
theorem eventually_meeting_of_coupled_indicators {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (I : ℕ → ℕ → Ω → Bool) (J : ℕ → Ω → Bool)
    (hlim : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun n => I n j ω) atTop (𝓝 (J j ω)))
    (hsmall : ∀ η : ℝ≥0∞, 0 < η → ∃ j, ∀ᶠ n in atTop, μ {ω | I n j ω = false} ≤ η) :
    ∀ᵐ ω ∂μ, ∃ j, ∀ᶠ n in atTop, I n j ω = true := by
  let E (n j : ℕ) := {ω | I n j ω = true}
  let L (j : ℕ) := {ω | J j ω = true}
  apply eventually_meeting_of_coupled_events μ E L
  · intro j
    filter_upwards [hlim j] with ω hω
    -- Convergence into the discrete indicator space gives literal agreement.
    rw [nhds_discrete, tendsto_pure] at hω
    exact hω.mono fun n hn => by simp [E, L, hn]
  · intro η hη
    obtain ⟨j, hj⟩ := hsmall η hη
    refine ⟨j, hj.mono fun n hn => ?_⟩
    have he : (E n j)ᶜ = {ω | I n j ω = false} := by
      ext ω
      cases I n j ω <;> simp [E]
    simpa only [he] using hn

end PathLaws.DL
