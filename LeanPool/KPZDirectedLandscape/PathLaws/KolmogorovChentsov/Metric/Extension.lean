/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.RpowBasic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Modification
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Extension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# KC-21b: the modification of the metric theorem

Interface of helper item KC-21b.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- `Y` agrees with `X` a.s. at every point, has continuous paths, and for every `ω` either is
constant or agrees with `X` on `D` with every supremum over `D` finite
(Krätschmer–Urusov, Theorem 1.1, modification step). -/
theorem kc_metric_exists_extension {Θ : Type*} [MetricSpace Θ] {D : Set Θ} (hD : Dense D)
    (hDc : D.Countable) {S Ω : Type*} [MetricSpace S] [CompleteSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Θ → Ω → S) (hX : ∀ u, Measurable (X u)) {A ν q : ℝ} (hν : 0 < ν)
    (hq : 0 < q)
    (hmom : ∀ u v : Θ, ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
      ENNReal.ofReal (A * dist u v ^ q))
    (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (hfin : ∀ j, ∫⁻ ω, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
        ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ j * ν))) ∂μ ≠ ⊤) :
    ∃ Y : Θ → Ω → S, (∀ u, Measurable (Y u)) ∧ (∀ u, ∀ᵐ ω ∂μ, Y u ω = X u ω) ∧
      (∀ ω, Continuous fun u => Y u ω) ∧
      ∀ ω, (∀ u v, Y u ω = Y v ω) ∨
        ((∀ u : ↥D, Y u ω = X u ω) ∧ ∀ j, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
          ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ j * ν))) ≠ ⊤) :=
  by
  classical
  cases isEmpty_or_nonempty Θ with
  | inl he =>
    let Y : Θ → Ω → S := X
    refine ⟨Y, hX, fun u => isEmptyElim u, ?_, ?_⟩
    · intro ω
      exact continuous_iff_continuousAt.mpr fun u => isEmptyElim u
    · intro ω
      exact Or.inl fun u => isEmptyElim u
  | inr hn =>
    let Z : ℕ → Ω → ℝ≥0∞ := fun j ω => ⨆ (u : D) (v : D) (_ : u ≠ v),
      ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ j * ν))
    have : Countable D := hDc.to_subtype
    have hmZ : ∀ j, Measurable (Z j) := by
      intro j
      exact Measurable.iSup fun u => Measurable.iSup fun v => Measurable.iSup fun _ =>
        ((hX u).dist (hX v) |>.pow_const ν |>.div_const _).ennreal_ofReal
    let Ω₀ : Set Ω := {ω | ∀ j, Z j ω < ⊤}
    have hmΩ : MeasurableSet Ω₀ := by
      simp only [Ω₀, Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt (hmZ j) measurable_const
    have haeΩ : ∀ᵐ ω ∂μ, ω ∈ Ω₀ :=
      ae_all_iff.mpr fun j => ae_lt_top (hmZ j) (hfin j)
    have huc : ∀ ω ∈ Ω₀, UniformContinuous fun u : D => X u ω := by
      intro ω hω
      apply uniformContinuous_of_dist_le_mul_rpow (hθ 0)
        (K := (Z 0 ω).toReal ^ ν⁻¹)
      intro u v
      by_cases huv : u = v
      · subst v
        simp only [dist_self, Real.zero_rpow (hθ 0).ne', mul_zero, le_refl]
      · have hd : 0 < dist (u : Θ) v := dist_pos.mpr (Subtype.coe_ne_coe.mpr huv)
        have hb : ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν /
            dist (u : Θ) v ^ (θ 0 * ν)) ≤ Z 0 ω :=
          le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))
        have hr := (ENNReal.ofReal_le_iff_le_toReal (hω 0).ne).mp hb
        have hp : dist (X u ω) (X v ω) ^ ν ≤
            (Z 0 ω).toReal * dist (u : Θ) v ^ (θ 0 * ν) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp hr
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hp (inv_pos.mpr hν).le
        rw [Real.rpow_rpow_inv dist_nonneg hν.ne', Real.mul_rpow ENNReal.toReal_nonneg
          (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le] at hh
        have hexp : (θ 0 * ν) * ν⁻¹ = θ 0 := by field_simp
        rw [hexp] at hh
        exact hh
    obtain ⟨u₀⟩ := hn
    obtain ⟨Y, hYc, hYm, hYD, hYoff⟩ := exists_measurable_continuous_extension hD
      (fun u : D => X u) (fun u => hX u) hmΩ huc (X u₀) (hX u₀)
    have haeD : ∀ u : D, ∀ᵐ ω ∂μ, Y u ω = X u ω := by
      intro u
      filter_upwards [haeΩ] with ω hω
      exact hYD u ω hω
    refine ⟨Y, hYm, ?_, hYc, ?_⟩
    · intro u
      obtain ⟨v, hv, hvu⟩ := mem_closure_iff_seq_limit.mp (hD u)
      apply ae_eq_of_tendstoInMeasure_of_continuous hYc hvu
        (fun n => haeD ⟨v n, hv n⟩)
      apply tendstoInMeasure_of_lintegral_rpow
        (fun n => ((hX (v n)).edist (hX u)).aemeasurable) hν
      have hdist : Filter.Tendsto (fun n => dist (v n) u) Filter.atTop (nhds 0) := by
        simpa only [dist_self] using hvu.dist (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => u)
          Filter.atTop (nhds u))
      have hpow := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp hdist
      rw [Real.zero_rpow hq.ne'] at hpow
      have hbound := ENNReal.tendsto_ofReal ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => A)
        Filter.atTop (nhds A)).mul hpow)
      rw [mul_zero, ENNReal.ofReal_zero] at hbound
      have hupper : ∀ n, (∫⁻ ω, edist (X (v n) ω) (X u ω) ^ ν ∂μ) ≤
          ENNReal.ofReal (A * dist (v n) u ^ q) := by
        intro n
        simpa only [ofReal_dist_rpow _ _ hν.le] using hmom (v n) u
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ => zero_le)
      intro n
      exact hupper n
    · intro ω
      by_cases hω : ω ∈ Ω₀
      · exact Or.inr ⟨fun u => hYD u ω hω, fun j => (hω j).ne⟩
      · exact Or.inl fun u v => (hYoff ω hω u).trans (hYoff ω hω v).symm

end PathLaws

end
