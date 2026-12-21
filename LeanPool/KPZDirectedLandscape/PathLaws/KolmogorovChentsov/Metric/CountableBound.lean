/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Metric.FiniteBound
import Mathlib.Tactic

/-!
# KC-20: the Krätschmer–Urusov bound on countable sets

Interface of helper item KC-20 (monotone convergence over finite subsets).
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

/-- Monotone convergence extends the uniform finite-set moment bound to
countable sets (Krätschmer–Urusov, Theorem 1.1). -/
theorem kc_metric_countable_bound (C₀ Q ν q : ℝ) (hC₀ : 0 < C₀) (hQ : 0 < Q) (hν : 0 < ν)
    (hQq : Q < q) :
    ∃ L : ℝ → ℝ → ℝ,
    ∀ (Θ : Type u) [MetricSpace Θ], TotallyBounded (Set.univ : Set Θ) →
      (∀ η : ℝ≥0, 0 < η → (η : ℝ) ≤ Metric.diam (Set.univ : Set Θ) →
        (Metric.coveringNumber η (Set.univ : Set Θ) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₀ * (η : ℝ) ^ (-Q))) →
    ∀ (S : Type v) [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S]
      [BorelSpace S],
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω),
    ∀ X : Θ → Ω → S, (∀ u, Measurable (X u)) →
    ∀ A : ℝ, 0 < A →
      (∀ u v : Θ,
        ∫⁻ ω, ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν) ∂μ ≤
          ENNReal.ofReal (A * dist u v ^ q)) →
      ∀ θ ∈ Set.Ioo 0 ((q - Q) / ν), ∀ D : Set Θ, D.Countable →
        ∫⁻ ω, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v),
            ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) ∂μ ≤
          ENNReal.ofReal (A * L θ (Metric.diam (Set.univ : Set Θ))) :=
by
  classical
  obtain ⟨L, hL⟩ := kc_metric_finite_bound C₀ Q ν q hC₀ hQ hν hQq
  refine ⟨L, ?_⟩
  intro Θ instΘ htb hcov S instS sepS measS borelS Ω measΩ μ X hX A hA hmom θ hθ D hD
  have : Countable ↥D := hD.to_subtype
  let R : ↥D → ↥D → Ω → ℝ≥0∞ := fun u v ω =>
    ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))
  let f : Finset ↥D → Ω → ℝ≥0∞ := fun F ω =>
    ⨆ (u : ↥D) (_ : u ∈ F) (v : ↥D) (_ : v ∈ F) (_ : u ≠ v), R u v ω
  have hf : ∀ F, Measurable (f F) := by
    intro F
    apply Measurable.iSup
    intro u
    apply Measurable.iSup
    intro _
    apply Measurable.iSup
    intro v
    apply Measurable.iSup
    intro _
    apply Measurable.iSup
    intro _
    exact (((hX u).dist (hX v)).pow_const ν |>.div_const _).ennreal_ofReal
  have hmono : Monotone f := by
    intro F G hFG ω
    refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => iSup_le fun huv
      => ?_
    exact le_iSup_of_le u (le_iSup_of_le (hFG hu) (le_iSup_of_le v
      (le_iSup_of_le (hFG hv) (le_iSup_of_le huv le_rfl))))
  have hdir : Directed (· ≤ ·) f := by
    intro F G
    exact ⟨F ∪ G, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have hpoint : ∀ ω, (⨆ (u : ↥D) (v : ↥D) (_ : u ≠ v), R u v ω) ≤ ⨆ F, f F ω := by
    intro ω
    refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    apply le_iSup_of_le ({u, v} : Finset ↥D)
    exact le_iSup_of_le u (le_iSup_of_le (by simp) (le_iSup_of_le v
      (le_iSup_of_le (by simp) (le_iSup_of_le huv le_rfl))))
  calc
    _ ≤ ∫⁻ ω, ⨆ F, f F ω ∂μ := lintegral_mono hpoint
    _ = ⨆ F, ∫⁻ ω, f F ω ∂μ := lintegral_iSup_directed (fun F => (hf F).aemeasurable) hdir
    _ ≤ _ := by
      refine iSup_le fun (F : Finset D) => ?_
      let J : Finset Θ := F.map (Function.Embedding.subtype (fun x => x ∈ D))
      calc
        _ ≤ ∫⁻ ω, (⨆ (u : ↥J) (v : ↥J) (_ : u ≠ v),
            ENNReal.ofReal (dist (X u ω) (X v ω) ^ ν / dist (u : Θ) v ^ (θ * ν))) ∂μ := by
          apply lintegral_mono
          intro ω
          refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv => iSup_le fun
            huv => ?_
          let u' : ↥J := ⟨u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩
          let v' : ↥J := ⟨v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
          have hne : u' ≠ v' := fun he => huv (Subtype.ext (congrArg (fun z : ↥J => (z : Θ)) he))
          exact le_iSup_of_le u' (le_iSup_of_le v' (le_iSup_of_le hne le_rfl))
        _ ≤ _ := hL Θ htb hcov S Ω μ X hX A hA hmom θ hθ J

end PathLaws

end
