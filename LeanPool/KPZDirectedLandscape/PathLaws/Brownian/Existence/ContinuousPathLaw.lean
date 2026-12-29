/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Extension.Provider.KolmogorovExtension
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.WindowModification
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence.ContinuousWindowGlue
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Continuous realization of projective laws -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set Filter Topology
open scoped ENNReal
universe u

/-- Consistent finite laws on a closed real time set with window-local increment
moments determine one continuous path law, as used in `prop:polyexist`. -/
theorem existsUnique_continuousPathLaw :
    ∀ (I : Set ℝ), IsClosed I →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (P : ∀ F : Finset ↥I, Measure (F → S)) [∀ F, IsProbabilityMeasure (P F)],
      IsProjectiveMeasureFamily (α := fun _ : ↥I => S) P →
      (∀ R : ℝ, 0 < R → ∃ A ν q : ℝ, 0 ≤ A ∧ 0 < ν ∧ 1 < q ∧
        ∀ u v : ↥I, |(u : ℝ)| ≤ R → |(v : ℝ)| ≤ R →
          (∫⁻ z, ENNReal.ofReal (dist (z ⟨u, by simp⟩) (z ⟨v, by simp⟩) ^ ν)
            ∂(P ({u, v} : Finset ↥I))) ≤ ENNReal.ofReal (A * dist u v ^ q)) →
      ∃! Q : ProbabilityMeasure C(↥I, S),
        ∀ F : Finset ↥I, (Q : Measure C(↥I, S)).map (fun f (u : F) => f u) = P F := by
  classical
  intro I hI S _ _ _ _ _ P _ hP hmom
  let : LocallyCompactSpace ↥I := hI.locallyCompactSpace
  -- Extend the finite laws to the raw coordinate process.
  obtain ⟨μ, ⟨hμprob, hμ⟩, _⟩ :=
    PathLaws.existsUnique_projective_limit_probability_measure_provider ↥I (fun _ => S) P hP
  let : IsProbabilityMeasure μ := hμprob
  let X : ↥I → (↥I → S) → S := fun u ω => ω u
  have hX : ∀ u, Measurable (X u) := fun u => measurable_pi_apply u
  -- Transfer two-coordinate moments and obtain each window modification.
  have hwin (n : ℕ) : ∃ Y : (↥I → S) →
      C(↥{u : ↥I | |(u : ℝ)| ≤ (n : ℝ) + 1}, S),
      Measurable Y ∧ ∀ u, ∀ᵐ ω ∂μ, Y ω u = X u.val ω := by
    have hR : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨A, ν, q, hA, hν, hq, hbound⟩ := hmom ((n : ℝ) + 1) hR
    apply exists_window_modification μ I hI ((n : ℝ) + 1) hR X hX A ν q hA hν hq
    intro u v
    have hm := hbound u.val v.val u.property v.property
    rw [← hμ ({u.val, v.val} : Finset ↥I),
      lintegral_map (by fun_prop) (Finset.measurable_restrict _)] at hm
    exact hm
  choose Y hY hYmod using hwin
  -- Glue on a measurable event of probability one, without off-event values.
  obtain ⟨E, hEm, hEone, H, hH, hHmod⟩ :=
    exists_glued_window_modification μ I hI X hX Y hY hYmod
  let μE := μ.comap (Subtype.val : E → (↥I → S))
  have hEae : ∀ᵐ ω ∂μ, ω ∈ E := by
    exact (prob_compl_eq_zero_iff hEm).2 hEone |> mem_ae_iff.mpr
  let : IsProbabilityMeasure μE :=
    (MeasurableEmbedding.subtypeVal hEm).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hEae)
  let Q : ProbabilityMeasure C(↥I, S) := ⟨μE.map H, inferInstance⟩
  -- Each finite collection of modification equalities transfers its marginal.
  have hQ (F : Finset ↥I) :
      (Q : Measure C(↥I, S)).map (fun f (u : F) => f u) = P F := by
    have heval : Measurable (fun f : C(↥I, S) => fun u : F => f u) :=
      .of_eval fun u => ContinuousMap.measurable_eval u.val
    change (μE.map H).map _ = _
    rw [Measure.map_map heval hH]
    have hae : (fun ω : E => fun u : F => H ω u) =ᵐ[μE]
        (fun ω : E => fun u : F => ω.val u) := by
      have hall := ae_all_iff.2 (fun u : F => hHmod u.val)
      filter_upwards [hall] with ω hω
      exact funext hω
    change μE.map (fun ω : E => fun u : F => H ω u) = P F
    rw [Measure.map_congr hae]
    have hraw : μE.map (Subtype.val : E → (↥I → S)) = μ := by
      exact (map_comap_subtypeVal hEm μ).trans
        (Measure.restrict_eq_self_of_ae_mem hEae)
    calc
      μE.map (fun ω : E => fun u : F => ω.val u) =
          (μE.map (Subtype.val : E → (↥I → S))).map F.restrict :=
        (Measure.map_map (Finset.measurable_restrict F) measurable_subtypeVal).symm
      _ = P F := by rw [hraw, hμ F]
  refine ⟨Q, hQ, ?_⟩
  -- Evaluations on the whole time set determine the continuous-path law.
  intro R hR
  apply Subtype.ext
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense R.toMeasure Q.toMeasure univ dense_univ
  intro F
  let G : Finset ↥I := F.image Subtype.val
  let e : (G → S) → (F → S) := fun z u =>
    z ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
  have he : Measurable e := .of_eval fun _ => measurable_pi_apply _
  have hRm := congrArg (Measure.map e) (hR G)
  have hQm := congrArg (Measure.map e) (hQ G)
  rw [Measure.map_map he (.of_eval fun u => ContinuousMap.measurable_eval u.val)] at hRm hQm
  exact hRm.trans hQm.symm

end PathLaws

end
