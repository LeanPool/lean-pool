/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeSplitJointLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.BridgePiSplitRearrange

/-! # CH bridge vector split law -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
namespace PathLaws.DL

/-- For the vector conditioning step preceding (42)–(43) in Corwin–Hammond
Lemma 5.10, assemble the scalar bridge decomposition of Lemma 2.8 on the
literal product law. The observed centered residual pairs are independent of
the vector of actual split heights, whose Gaussian means retain the physical
endpoints and time scale. The scalar law is `ch_brownian_bridge_split_joint_law`;
`map_pi_split_triples` performs the product-law rearrangement. -/
theorem ch_brownian_bridge_vector_split_law
    {n : ℕ} {T s : NNReal} (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hst : s < T)
    (x y : Fin (n + 1) → ℝ) :
    let cut : Icc (0 : ℝ) (T : ℝ) := ⟨s, s.coe_nonneg, hst.le⟩
    let F := C(Icc (0 : ℝ) (T : ℝ), ℝ)
    let «prefix» := fun (i : Fin (n+1)) (p : F) =>
      prefixPath hst.le p - brownianBridgePath hs (x i) (p cut) (ContinuousMap.const NNReal 0)
    let suffix := fun (i : Fin (n+1)) (p : F) =>
      bridgeSuffix (c := s) p -
        brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst (p cut) (y i)
          (ContinuousMap.const NNReal 0)
    let μ : Measure (Fin (n+1) → F) := Measure.pi
      (fun i => (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw : Measure F))
    let μ₁ := (brownianBridgeLaw hs 0 0 standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (s : ℝ), ℝ))
    let μ₂ := (brownianBridgeLaw (s := (s : ℝ)) (t := (T : ℝ)) hst 0 0
      standardWienerPathLaw : Measure C(Icc (s : ℝ) (T : ℝ), ℝ))
    let ν := Measure.pi fun i : Fin (n+1) =>
      gaussianReal (x i + (s : ℝ) / T * (y i - x i))
        (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ)))
    μ.map (fun p => (fun i => («prefix» i (p i), suffix i (p i)), fun i => p i cut)) =
      (Measure.pi fun _ : Fin (n+1) => μ₁.prod μ₂).prod ν := by
  classical
  intro cut F «prefix» suffix μ μ₁ μ₂ ν
  let row := fun (i : Fin (n+1)) (p : F) => («prefix» i p, (p cut, suffix i p))
  let gather := fun (f : Fin (n+1) → C(Icc (0 : ℝ) (s : ℝ), ℝ) ×
      (ℝ × C(Icc (s : ℝ) (T : ℝ), ℝ))) =>
    (fun i => ((f i).1, (f i).2.2), fun i => (f i).2.1)
  -- Restrictions and the endpoint chords are measurable for every row.
  have hrow (i : Fin (n+1)) : Measurable (row i) := by
    have hp : Measurable («prefix» i) := by
      have hm : Measurable (fun p : F => brownianBridgePath hs (x i) (p cut)
          (ContinuousMap.const NNReal 0)) :=
        (continuous_brownianBridgePath_joint_provider hs).measurable.comp
          ((measurable_const.prodMk (ContinuousMap.measurable_eval cut)).prodMk measurable_const)
      exact (measurable_prefixPath hst.le).sub hm
    have hq : Measurable (suffix i) := by
      have hm : Measurable (fun p : F =>
          brownianBridgePath (s := (s : ℝ)) (t := (T : ℝ)) hst (p cut) (y i)
            (ContinuousMap.const NNReal 0)) :=
        (continuous_brownianBridgePath_joint_provider (s := (s : ℝ)) (t := (T : ℝ))
          hst).measurable.comp
          (((ContinuousMap.measurable_eval cut).prodMk measurable_const).prodMk measurable_const)
      exact measurable_bridgeSuffix.sub hm
    exact hp.prodMk ((ContinuousMap.measurable_eval cut).prodMk hq)
  have hrows : Measurable (fun p : Fin (n+1) → F => fun i => row i (p i)) :=
    Measurable.of_eval fun i => (hrow i).comp (measurable_pi_apply i)
  have hgather : Measurable gather := by
    dsimp [gather]
    fun_prop
  -- Apply the scalar decomposition independently to the literal product of bridges.
  have hpi : μ.map (fun p => fun i => row i (p i)) =
      Measure.pi (fun i : Fin (n+1) => μ₁.prod
        ((gaussianReal (x i + (s : ℝ) / T * (y i - x i))
          (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ)))).prod μ₂)) := by
    dsimp [μ]
    rw [Measure.pi_map_pi (fun i => (hrow i).aemeasurable)]
    congr 1
    funext i
    exact ch_brownian_bridge_split_joint_law hT hs hst (x i) (y i)
  -- Gather the residual pairs and the actual heights into separate vectors.
  change μ.map (gather ∘ (fun p => fun i => row i (p i))) = _
  rw [← Measure.map_map hgather hrows, hpi]
  exact map_pi_split_triples (fun _ : Fin (n+1) => μ₁)
    (fun i => gaussianReal (x i + (s : ℝ) / T * (y i - x i))
      (Real.toNNReal ((s : ℝ) * ((T : ℝ) - s) / (T : ℝ)))) (fun _ => μ₂)

end PathLaws.DL
