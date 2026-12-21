/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberTransition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegrationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeOccupationAux

/-! # Finite Brownian bridge endpoint disintegration

The independent bridge mixture used in the comparison preceding DOV T:airy-line.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

private theorem regroup_pi {ι A X : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : ι → ProbabilityMeasure A) (ν : ProbabilityMeasure X) :
    ((Measure.pi fun i => (μ i : Measure A)).prod
      (Measure.pi fun _ : ι => (ν : Measure X))).map
        (fun p i => (p.1 i, p.2 i)) =
      Measure.pi (fun i => (μ i : Measure A).prod (ν : Measure X)) := by
  -- Rectangles generate the product sigma algebra, including for an empty index set.
  symm
  apply Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod)
    (fun i => (μ i : Measure A).toFiniteSpanningSetsIn.prod
      (ν : Measure X).toFiniteSpanningSetsIn)
  intro s hs
  choose a ha b hb hab using hs
  have hm : Measurable (fun p : (ι → A) × (ι → X) => fun i => (p.1 i, p.2 i)) :=
    .of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hm (.univ_pi fun i => hab i ▸ (ha i).prod (hb i))]
  have he : (fun p : (ι → A) × (ι → X) => fun i => (p.1 i, p.2 i)) ⁻¹'
      (univ.pi s) = (univ.pi a) ×ˢ (univ.pi b) := by
    ext p
    simp only [mem_preimage, ← hab, mem_prod, mem_pi, mem_univ, forall_const, forall_and]
  rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hab i ▸ (Measure.prod_prod (a i) (b i)).symm

/-- Joint measurability of the finite bridge sampler, from `measurable_bridge_joint`,
for the DOV T:airy-line comparison. -/
theorem measurable_brownianBridge_product {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
      fun i => brownianBridgePath hT (x i) (p.1 i) (p.2 i)) := by
  -- Each coordinate is the jointly measurable scalar bridge sampler.
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun p : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
      (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  exact (measurable_bridge_joint hT (x i)).comp hi

/-- Independent compact Brownian paths disintegrate into independent bridges
against their terminal Gaussian vector, including zero paths, by
`map_segment_eq_bridge_product`, for the DOV T:airy-line comparison. -/
theorem lintegral_brownianBridge_product {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x : Fin n → ℝ)
    (F : (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (fun i => brownianChamberPath T (x i) (w i))
      ∂(brownianRowLaw n : Measure (Fin n → NonnegativePath))) =
    ∫⁻ y, ∫⁻ X, F X ∂(Measure.pi fun i =>
      (brownianBridgeLaw hT (x i) (y i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))
      ∂(Measure.pi fun i => gaussianReal (x i) T) := by
  classical
  let W := standardWienerPathLaw
  let a := fun z : Fin n → ℝ × NonnegativePath =>
    fun i => brownianBridgePath hT (x i) (z i).1 (z i).2
  have ha : Measurable a := .of_eval fun i => (measurable_bridge_joint hT (x i)).comp
    (measurable_pi_apply i)
  have hs (i : Fin n) := map_segment_eq_bridge_product W
    standardWienerPathLaw_isBrownian 1 T hT (x i)
  simp only [BridgeOccupationAux.scaledPathLaw_one, one_mul] at hs
  have hseg (i : Fin n) : Measurable (brownianSegment T (x i)) := measurable_segment T (x i)
  have hp : (Measure.pi fun _ : Fin n => (W : Measure NonnegativePath)).map
      (fun w i => brownianSegment T (x i) (w i)) =
      (Measure.pi fun i => (gaussianReal (x i) T).prod (W : Measure NonnegativePath)).map a := by
    -- Apply the scalar decomposition coordinatewise.
    rw [Measure.pi_map_pi (fun i => (hseg i).aemeasurable),
      Measure.pi_map_pi (fun i => (measurable_bridge_joint hT (x i)).aemeasurable)]
    exact congrArg Measure.pi (funext hs)
  have hr := regroup_pi (fun i =>
    (⟨gaussianReal (x i) T, inferInstance⟩ : ProbabilityMeasure ℝ)) W
  change ((Measure.pi fun i => gaussianReal (x i) T).prod
    (Measure.pi fun _ : Fin n => (W : Measure NonnegativePath))).map
      (fun p i => (p.1 i, p.2 i)) =
    Measure.pi (fun i => (gaussianReal (x i) T).prod (W : Measure NonnegativePath)) at hr
  rw [← hr, Measure.map_map ha (by fun_prop)] at hp
  have hm := measurable_brownianBridge_product T hT x
  -- Regroup endpoints and noises, then apply Tonelli and map each bridge law.
  calc
    _ = ∫⁻ X, F X ∂((Measure.pi fun _ : Fin n => (W : Measure NonnegativePath)).map
        (fun w i => brownianSegment T (x i) (w i))) := by
      rw [lintegral_map hF (by fun_prop)]
      rfl
    _ = ∫⁻ p : (Fin n → ℝ) × (Fin n → NonnegativePath),
        F (fun i => brownianBridgePath hT (x i) (p.1 i) (p.2 i))
        ∂((Measure.pi fun i => gaussianReal (x i) T).prod
          (Measure.pi fun _ : Fin n => (W : Measure NonnegativePath))) := by
      rw [hp]
      change (∫⁻ X, F X ∂Measure.map (fun p : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
        fun i => brownianBridgePath hT (x i) (p.1 i) (p.2 i)) _) = _
      rw [lintegral_map hF hm]
    _ = _ := by
      rw [lintegral_prod (fun p : (Fin n → ℝ) × (Fin n → NonnegativePath) =>
        F (fun i => brownianBridgePath hT (x i) (p.1 i) (p.2 i)))
        (hF.comp hm).aemeasurable]
      congr 1
      funext y
      have hy : Measurable (fun w : Fin n → NonnegativePath =>
          fun i => brownianBridgePath hT (x i) (y i) (w i)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hF hy]
      congr 1
      rw [Measure.pi_map_pi (fun i => (measurable_brownianBridgePath hT (x i) (y i)).aemeasurable)]
      rfl

end PathLaws.DL
