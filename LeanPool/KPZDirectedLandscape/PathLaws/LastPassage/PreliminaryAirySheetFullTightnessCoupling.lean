/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetCompactLawNormTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.AirySheetCoupledEventualExponential
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodFullRepresentation

/-! # Preliminary airy sheet full tightness coupling -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace PathLaws.DL

/-- DOV L:Sn-tight and E:super-exp: the literal preliminary sheet laws are
plane-tight and every convergent subsequence has one trajectory law on which
the exponential error expectation converges on every compact. The compact tail
uses `preliminary_sheet_compact_law_norm_tail`, based on the accepted corrected
modulus estimate, and the coupling uses `exists_full_almostSure_representation`
and `tendsto_exp_compactNorm_sub_of_eventually_stretched_tail`. -/
theorem preliminary_sheet_tightness_and_exponential_coupled_limits
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (hind : iIndepFun B μ) :
    let E := C(ℝ × ℝ, ℝ)
    ∃ Q : ℕ → ProbabilityMeasure E,
      (∀ n, (Q n : Measure E) =
        μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n+1) => B (-(i.val : ℤ)) ω))) ∧
      IsTightMeasureSet (range fun n => (Q n : Measure E)) ∧
      ∀ (φ : ℕ → ℕ) (_hφ : StrictMono φ) (P : ProbabilityMeasure E),
        Tendsto (fun n => Q (φ n)) atTop (𝓝 P) →
        ∃ ρ : Measure (ℕ → E), IsProbabilityMeasure ρ ∧
          ρ.map (fun x => x 0) = (P : Measure E) ∧
          (∀ n, ρ.map (fun x => x (n+1)) = (Q (φ n) : Measure E)) ∧
          ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K),
            let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
            let e : C(K, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
            ∃ a : ℝ, 1 < a ∧
              Tendsto (fun n => ∫ x, a ^ (‖((x (n+1)) - x 0).comp e‖ ^ ((3 : ℝ)/2)) ∂ρ)
                atTop (𝓝 1) := by
  classical
  -- Use the literal plane laws and their tightness.
  obtain ⟨Q, hQ, ht, _, _⟩ := preliminary_sheet_plane_tightness_and_stationary_limits μ B hB hind
  refine ⟨Q, hQ, ht, ?_⟩
  intro φ hφ P hlim
  -- Represent the entire convergent subsequence on one trajectory space.
  obtain ⟨ρ, hρ, hρ0, hρn, hconv⟩ := exists_full_almostSure_representation hlim
  let : IsProbabilityMeasure ρ := hρ
  refine ⟨ρ, hρ, hρ0, hρn, ?_⟩
  intro K hK inst e
  -- Restriction to K is continuous, hence preserves sample convergence.
  let R : C(ℝ × ℝ, ℝ) → C(K, ℝ) := fun f => f.comp e
  have hR : Continuous R := ContinuousMap.continuous_precomp e
  have hU (n : ℕ) : Measurable (fun x : ℕ → C(ℝ × ℝ, ℝ) => R (x (n+1))) :=
    hR.measurable.comp (measurable_pi_apply (n+1))
  have hV : Measurable (fun x : ℕ → C(ℝ × ℝ, ℝ) => R (x 0)) :=
    hR.measurable.comp (measurable_pi_apply 0)
  have hconvK : ∀ᵐ x ∂ρ, Tendsto (fun n => R (x (n+1))) atTop (𝓝 (R (x 0))) := by
    filter_upwards [hconv] with x hx
    exact hR.continuousAt.tendsto.comp hx
  -- Transfer the eventual compact norm tail through the prescribed marginals.
  obtain ⟨A, b, hA, hb, htail⟩ := preliminary_sheet_compact_law_norm_tail μ B hB hind Q hQ K hK
  have htail' : ∀ᶠ n : ℕ in atTop, ∀ t, 0 < t →
      ρ {x | t < ‖R (x (n+1))‖} ≤ ENNReal.ofReal (A * Real.exp (-b*t^((3 : ℝ)/2))) := by
    filter_upwards [hφ.tendsto_atTop.eventually htail] with n hn
    intro t ht'
    have hs : MeasurableSet {f : C(ℝ × ℝ, ℝ) | t < ‖R f‖} :=
      measurableSet_lt measurable_const hR.measurable.norm
    have heq : ρ {x | t < ‖R (x (n+1))‖} =
        (Q (φ n) : Measure C(ℝ × ℝ, ℝ)) {f | t < ‖R f‖} := by
      rw [← hρn n, Measure.map_apply (measurable_pi_apply (n+1)) hs]
      rfl
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hn t ht')
  -- The eventual-tail helper keeps the same trajectory measure and marginals.
  obtain ⟨a, ha, _, hlimexp⟩ :=
    tendsto_exp_compactNorm_sub_of_eventually_stretched_tail ρ
      (fun n x => R (x (n+1))) (fun x => R (x 0)) hU hV hconvK A b hA hb htail'
  refine ⟨a, ha, ?_⟩
  simpa only [R, ContinuousMap.sub_comp] using hlimexp

end PathLaws.DL
