/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAiryOrderedGridWeakLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryLinePathLimitAssembly
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Brownian airy ordered path limit -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

/-- The actual padded melon law has the ordered rectangular evaluation law
at every shifted size. This is the readout identity for DOV `T:airy-line`,
using `orderedRectangleLaw`. -/
theorem orderedRectangleLaw_eq_padded_map
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
          (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    {k r N : ℕ} (y : Fin k → ℝ) (rank : Fin k → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) (m : ℕ) :
    orderedRectangleLaw y rank hN m =
      (Q (m + N)).map (fun f (a : Fin (k * r)) =>
        f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
          (y (finProdFinEquiv.symm a).1)) := by
  classical
  let e := fun (f : ℕ → C(ℝ, ℝ)) (a : Fin (k * r)) =>
    f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
      (y (finProdFinEquiv.symm a).1)
  let p := fun (f : Fin (m+N+1) → C(ℝ, ℝ)) (i : ℕ) =>
    if h : i < m+N+1 then f ⟨i,h⟩ else 0
  have he : Measurable e := .of_eval fun a =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
  have hp : Measurable p := .of_eval fun i => by
    dsimp only [p]
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  let μ : ProbabilityMeasure (Fin (m+N+1) → C(ℝ, ℝ)) :=
    rescaledBrownianMelonLaw ⟨m+N+1, Nat.zero_lt_succ _⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hQ (m+N)]
  change (orderedRectangleLaw y rank hN m).toMeasure = Measure.map e (Measure.map p μ.toMeasure)
  rw [Measure.map_map he hp]
  change (μ.map (orderedRectangleReadout y rank hN m)).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map]
  congr 1
  funext f a
  have hr := hN (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  have hr' : rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 < m+N+1 := by omega
  simp only [Function.comp_def, e, p, orderedRectangleReadout, dite_eq_left hr']

/-- Continuous rectangular evaluation transports a given padded path limit to
a limit of the actual grid laws by `orderedRectangleLaw_eq_padded_map`. -/
theorem orderedRectangleLaw_tendsto_of_padded_limit
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hP : Tendsto Q atTop (𝓝 P))
    {k r N : ℕ} (y : Fin k → ℝ) (rank : Fin k → Fin r → ℕ)
    (hN : ∀ i j, rank i j < N + 1) :
    Tendsto (orderedRectangleLaw y rank hN) atTop
      (𝓝 (P.map (fun f (a : Fin (k * r)) =>
        f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
          (y (finProdFinEquiv.symm a).1)))) := by
  have he : Continuous (fun (f : ℕ → C(ℝ, ℝ)) (a : Fin (k * r)) =>
      f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
        (y (finProdFinEquiv.symm a).1)) :=
    continuous_pi fun a => (continuous_eval_const _).comp (continuous_apply _)
  have hs := hP.comp (tendsto_add_atTop_nat N)
  have hm := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, ← orderedRectangleLaw_eq_padded_map Q hQ y rank hN] using hm


private theorem finite_observation_limit
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (A : Finset (ℕ × ℝ)) :
    ∃ ν : ProbabilityMeasure (A → ℝ), Tendsto (fun n =>
      (Q n).map (lineFiniteEval A)) atTop (𝓝 ν) := by
  classical
  -- Fit the observed times and ranks into a single finite rectangle.
  obtain ⟨k, r, y, i, j, hy, hij⟩ := exists_ordered_grid_for_lineFiniteEval A
  let rank : Fin k → Fin r → ℕ := fun _ j => j.val
  have hN : ∀ i j, rank i j < r+1 := fun _ j => Nat.lt_succ_of_lt j.isLt
  obtain ⟨G, hG, _⟩ := ordered_grid_weak_limit y hy rank hN
  let e := fun (f : ℕ → C(ℝ, ℝ)) (a : Fin (k * r)) =>
    f (rank (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
      (y (finProdFinEquiv.symm a).1)
  let p : (Fin (k * r) → ℝ) → A → ℝ := fun v a =>
    v (finProdFinEquiv (i a, j a))
  have hp : Continuous p := continuous_pi fun a => continuous_apply _
  have he : Continuous e := continuous_pi fun a =>
    (continuous_eval_const _).comp (continuous_apply _)
  have hfactor : p ∘ e = lineFiniteEval A := by
    funext f a
    simp only [Function.comp_def, p, e, Equiv.symm_apply_apply, rank,
      (hij a).1, (hij a).2, lineFiniteEval]
  -- Push forward the actual grid limit and remove the finite index shift.
  have hs : Tendsto (fun n => (Q (n+r)).map e) atTop (𝓝 G) := by
    simpa only [e, ← orderedRectangleLaw_eq_padded_map Q hQ y rank hN] using hG
  have hs' : Tendsto (fun n => (Q n).map e) atTop (𝓝 G) :=
    (tendsto_add_atTop_iff_nat r).1 hs
  have ht := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp hs'
  refine ⟨G.map p, ?_⟩
  have hm (M : ProbabilityMeasure (ℕ → C(ℝ, ℝ))) :
      (M.map e).map p = M.map (lineFiniteEval A) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hp.measurable he.measurable, hfactor]
  simpa only [Function.comp_def, hm] using ht


/-- Conditional path-law identification for DOV `T:airy-line`. Tightness of the
actual padded laws and the approved finite-grid input `ordered_grid_weak_limit`
give full weak convergence with the prescribed rectangular projections.
Simultaneous strict order is a separate obligation. -/
theorem ordered_melon_path_limit_of_tightness
    (Q : ℕ → ProbabilityMeasure (ℕ → C(ℝ, ℝ)))
    (hQ : ∀ n, (Q n : Measure (ℕ → C(ℝ, ℝ))) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))
    (hT : IsTightMeasureSet (range fun n => (Q n : Measure (ℕ → C(ℝ, ℝ))))) :
    ∃ P : ProbabilityMeasure (ℕ → C(ℝ, ℝ)),
      Tendsto Q atTop (𝓝 P) ∧
      ∀ (k r N : ℕ) (y : Fin k → ℝ) (_hy : StrictMono y)
        (rank : Fin k → Fin r → ℕ) (hN : ∀ i j, rank i j < N+1),
        Tendsto (orderedRectangleLaw y rank hN) atTop
          (𝓝 (P.map (fun f (i : Fin (k * r)) =>
            f (rank (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
              (y (finProdFinEquiv.symm i).1)))) := by
  classical
  -- Rectangular limits yield limits of every finite family of observations.
  choose ν hν using finite_observation_limit Q hQ
  -- Row selection and window restriction preserve tightness by continuous transport.
  have htight (i m : ℕ) : IsTightMeasureSet
      (range fun n => (((Q n).map (fun L => L i)).map
        (WholeLine.restrictToWindow m)).toMeasure) := by
    have hi : Continuous (fun L : ℕ → C(ℝ, ℝ) => L i) := continuous_apply i
    have hm := WholeLine.continuous_restrictToWindow_provider (E := ℝ) m
    simpa only [ProbabilityMeasure.toMeasure_map, ← Set.range_comp, Function.comp_def]
      using (hT.map hi).map hm
  -- Assemble the unique path law and full convergence from the joint limits.
  obtain ⟨P, ⟨_, hfull⟩, _⟩ := lineEnsemble_weak_limit Q ν htight hν
  refine ⟨P, hfull, ?_⟩
  -- Continuous evaluation transfers the full path limit to each grid.
  intro k r N y hy rank hN
  exact orderedRectangleLaw_tendsto_of_padded_limit Q hQ P hfull y rank hN

end PathLaws.DL
