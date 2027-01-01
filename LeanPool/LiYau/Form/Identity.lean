/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Dirichlet

/-! # The unbundled space-time test identity, Definition `def:weak-solution` -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  {I J : Set ℝ} {O U : Set X} {u : ℝ → X → ℝ} {f : ℝ → F}

omit [BorelSpace X] in
/-- The ambient space integral uses the original solution on U.
Only the energy term needs a representative in the global domain. -/
lemma Lift.test_iff (hf : D.Lift u J O f) (hsJ : MeasurableSet J) (hU : MeasurableSet U)
    (ho : O ⊆ U) :
    D.Equation J O f ↔
      ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ interior J →
        ∀ φ : F, D.Test O φ →
        (∫ s in J, deriv ζ s * ∫ x in U, u s x * D.j φ x ∂μ) =
          ∫ s in J, ζ s * D.energy (f s) φ := by
  unfold Equation
  refine forall_congr' fun ζ => forall_congr' fun _ => forall_congr' fun hs =>
    forall_congr' fun φ => forall_congr' fun hφ => ?_
  obtain ⟨K,_,hk,hz⟩ := hφ
  have hm : ∀ᵐ s ∂(volume : Measure ℝ).restrict J,
      D.mass φ (f s) = ∫ x in U, u s x * D.j φ x ∂μ := by
    filter_upwards [ae_restrict_of_ae hf.2,ae_restrict_mem hsJ] with s h hj
    rw [mass_eq,← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [h hj,hz] with x hx hx'
    by_cases hK : x ∈ K
    · simp [hx (hk hK),ho (hk hK)]
    · by_cases h : x ∈ U <;> simp [hx' hK,h]
  have h1 : (∫ s, deriv ζ s * D.mass φ (f s)) =
      ∫ s in J, deriv ζ s * ∫ x in U, u s x * D.j φ x ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (fun s h => by
      have hd : deriv ζ s = 0 := by
        by_contra hn
        exact h (interior_subset (hs (tsupport_deriv_subset (subset_closure hn))))
      simp [hd])]
    exact integral_congr_ae (hm.mono fun s h => congrArg (deriv ζ s * ·) h)
  rw [h1,setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := fun s => ζ s * D.energy (f s) φ) (fun s h => by
      have hd : ζ s = 0 := by
        by_contra hn
        exact h (interior_subset (hs (subset_closure hn)))
      simp [hd])]

/-- Equivalence with local L²-time membership and the integrated weak
equation for every choice of local lift, separating clauses (a) and (b). -/
theorem weak_iff_tests (hl : D.Local) (hU : IsOpen U) :
    D.Weak I U u ↔
    Measurable ((I ×ˢ U).indicator (fun q : ℝ × X => u q.1 q.2)) ∧
    ∀ K : Set ℝ, IsCompact K → OrdConnected K → K ⊆ I →
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      (∃ w, D.Lift u K V w) ∧
      ∀ w, D.Lift u K V w → ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → tsupport ζ ⊆ interior K →
        ∀ φ : F, D.Test V φ →
        (∫ s in K, deriv ζ s * ∫ x in U, u s x * D.j φ x ∂μ) =
          ∫ s in K, ζ s * D.energy (w s) φ := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro K hk hj hi V hv hc hs
    obtain ⟨w,hw,he⟩ := h.2 K hk hj hi V hv hc hs
    exact ⟨⟨w,hw⟩,fun g hg => (hg.test_iff hk.measurableSet hU.measurableSet
      (subset_closure.trans hs)).mp (he.changeLift hl hv hw hg)⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro K hk hj hi V hv hc hs
    obtain ⟨⟨w,hw⟩,he⟩ := h.2 K hk hj hi V hv hc hs
    exact ⟨w,hw,(hw.test_iff hk.measurableSet hU.measurableSet
      (subset_closure.trans hs)).mpr (he w hw)⟩

omit [MetricSpace X] [BorelSpace X] in
/-- Extension by zero makes global MemLp of the lift equivalent to the
usual local L²(J;F) requirement. -/
theorem lift_iff_local (hj : MeasurableSet J) :
    (∃ w, D.Lift u J O w) ↔
      ∃ w : ℝ → F, MemLp w 2 ((volume : Measure ℝ).restrict J) ∧
        ∀ᵐ s ∂(volume : Measure ℝ).restrict J, ∀ᵐ x ∂μ, x ∈ O → D.j (w s) x = u s x := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw.restrict J,(ae_restrict_iff' hj).mpr he⟩
  · rintro ⟨w,hw,he⟩
    refine ⟨J.indicator w,(memLp_indicator_iff_restrict hj.nullMeasurableSet).mpr hw,?_⟩
    filter_upwards [(ae_restrict_iff' hj).mp he] with s h
    intro hs
    rw [indicator_of_mem hs]
    exact h hs

end LiYau.FormData
