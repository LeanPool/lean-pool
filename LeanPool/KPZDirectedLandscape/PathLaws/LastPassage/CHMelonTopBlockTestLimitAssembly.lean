/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMelonTopBlockTestLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonGibbsBoundaryKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledBrownianMelon
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The bounded-test limit on the actual padded melon path space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace PathLaws.DL

open BrownianBridgeGibbs

/-- Define the physical variance-two bridge product conditioned on strict order
and lower-wall avoidance, as in Corwin–Hammond Definition 2.3. Its transport is
derived in `map_physical_topBlock_normalized_to_unit`. -/
noncomputable def physicalTopBlockBridgeLaw {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (w : C(Set.Icc a b, ℝ)) :=
  let G := Measure.pi fun i => (brownianBridgeLaw hab (x i) (y i)
    (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
  let A := {z : Fin (m + 1) → C(Set.Icc a b, ℝ) |
    (∀ i t, w t < z i t) ∧ ∀ t, StrictAnti (fun i => z i t)}
  (G A)⁻¹ • G.restrict A

private theorem physical_test_measurable {m : ℕ} {a b : ℝ} (hab : a < b)
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    Measurable (fun p : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × C(Set.Icc a b, ℝ) =>
      ∫ z, f z ∂physicalTopBlockBridgeLaw hab p.1.1 p.1.2 p.2) := by
  let U := C(Set.Icc (0 : ℝ) 1, ℝ)
  let r := Real.sqrt 2
  let X := fun v : Fin (m + 1) → ℝ => fun i : Fin (m + 1) => v i.rev / r
  let W := fun w : C(Set.Icc a b, ℝ) => r⁻¹ • bridgeTimeChange hab w
  let S := fun (z : Fin (m + 1) → U) (i : Fin (m + 1)) =>
    r • (z i.rev).comp (topBlockInverseClock hab)
  have hX : Continuous X := by
    apply continuous_pi
    intro i
    exact (continuous_apply i.rev : Continuous (fun v : Fin (m + 1) → ℝ => v i.rev)).div_const r
  have hW : Continuous W := (continuous_bridgeTimeChange hab).const_smul r⁻¹
  have hS : Continuous S := continuous_pi fun i =>
    ((ContinuousMap.continuous_precomp (topBlockInverseClock hab)).comp
      (continuous_apply i.rev)).const_smul r
  let d : {l : ℝ // 0 < l} := ⟨b - a, sub_pos.mpr hab⟩
  let params := fun p : ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) × C(Set.Icc a b, ℝ) =>
    ((d, (X p.1.1, X p.1.2)), W p.2)
  have hp : Continuous params := by fun_prop
  let κ := rescaledMelonProperBridgeKernel (m + 1)
  -- Transport the test to the measurable kernel of unit-clock bridges.
  have hm : Measurable (fun p => ∫ z, f (S z) ∂κ p) :=
    ((f.continuous.comp hS).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  convert hm.comp hp.measurable using 1
  funext p
  have he := physical_topBlock_test_eq_unit hab p.1.1 p.1.2 p.2 f
  simpa only [Function.comp_apply, params, κ, rescaledMelonProperBridgeKernel,
    normalizedSectionKernel, Kernel.coe_mk, Kernel.comap_apply,
    rescaledMelonFreeBridgeKernel_apply, rescaledMelonProperBridgeEvent,
    Set.preimage_ofPred_eq, physicalTopBlockBridgeLaw, X, W, S, r, d] using he

private theorem physical_test_integrable_bound {m : ℕ} {a b : ℝ} (hab : a < b)
    (x y : Fin (m + 1) → ℝ) (w : C(Set.Icc a b, ℝ))
    (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    Integrable f (physicalTopBlockBridgeLaw hab x y w) ∧
      ‖∫ z, f z ∂physicalTopBlockBridgeLaw hab x y w‖ ≤ ‖f‖ := by
  -- The literal normalized restriction has mass at most one, even at zero acceptance.
  have hmass : physicalTopBlockBridgeLaw hab x y w Set.univ ≤ 1 := by
    change (ProbabilityTheory.cond _ _) Set.univ ≤ 1
    exact MeasureTheory.prob_le_one
  let : IsFiniteMeasure (physicalTopBlockBridgeLaw hab x y w) :=
    ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  refine ⟨f.integrable (μ := physicalTopBlockBridgeLaw hab x y w),
    (norm_integral_le_of_norm_le_const (μ := physicalTopBlockBridgeLaw hab x y w) (f := fun z
    => f z)
    (ae_of_all _ f.norm_coe_le_norm)).trans ?_⟩
  have hreal : (physicalTopBlockBridgeLaw hab x y w).real Set.univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hmass
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hreal (norm_nonneg f)

/-- Finite weighted-test version of Corwin–Hammond Proposition 3.7 for the
actual padded melon laws. It carries the interior test and the exterior-weighted
Gibbs test to the same ordered path-law limit; hence an eventual finite test
identity passes to that limit. The padded laws are those of
`ordered_melon_path_limit_of_tightness`. -/
theorem rescaledMelon_topBlock_test_limit
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (hpad : ∀ n, (Q n : Measure LineEnsemble) =
      (rescaledBrownianMelonLaw (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)).toMeasure.map
        (fun L i => if h : i < n + 1 then L ⟨i, h⟩ else 0))
    (P : ProbabilityMeasure LineEnsemble) (hQ : Tendsto Q atTop (𝓝 P))
    (hstrict : ∀ᵐ L ∂(P : Measure LineEnsemble), ∀ t : ℝ,
      StrictAnti (fun i : ℕ => L i t))
    (m : ℕ) {a b : ℝ} (hab : a < b)
    (F : Finset (ExteriorIndex 0 m a b))
    (φ : (F → ℝ) →ᵇ ℝ) (f : (Fin (m + 1) → C(Set.Icc a b, ℝ)) →ᵇ ℝ) :
    let e := fun (L : LineEnsemble) => φ (fun p => L p.val.val.1 p.val.val.2)
    let x := fun (L : LineEnsemble) (i : Fin (m + 1)) => L i.val a
    let y := fun (L : LineEnsemble) (i : Fin (m + 1)) => L i.val b
    let w := fun (L : LineEnsemble) =>
      (L (m + 1)).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ))
    let K := fun L => physicalTopBlockBridgeLaw hab (x L) (y L) (w L)
    let H := fun L => e L * f (interiorRestriction 0 m a b L)
    let J := fun L => e L * ∫ z, f z ∂K L
    (∀ L, Integrable f (K L)) ∧
    (∀ n, Integrable H (Q n : Measure LineEnsemble) ∧ Integrable J (Q n : Measure LineEnsemble)) ∧
    Integrable H (P : Measure LineEnsemble) ∧ Integrable J (P : Measure LineEnsemble) ∧
    Tendsto (fun n => ∫ L, H L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, H L ∂(P : Measure LineEnsemble))) ∧
    Tendsto (fun n => ∫ L, J L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, J L ∂(P : Measure LineEnsemble))) ∧
    ((∀ᶠ n in atTop, ∫ L, H L ∂(Q n : Measure LineEnsemble) =
      ∫ L, J L ∂(Q n : Measure LineEnsemble)) →
      ∫ L, H L ∂(P : Measure LineEnsemble) = ∫ L, J L ∂(P : Measure LineEnsemble)) := by
  intro e x y w K H J
  -- The interior side is a bounded continuous test of the original path law.
  obtain ⟨hHn, hHP, hleft⟩ := tendsto_topBlock_exterior_interior_test Q P hQ m a b F φ f
  have he : Continuous e := φ.continuous.comp (continuous_pi fun p =>
    (continuous_eval_const p.val.val.2).comp (continuous_apply p.val.val.1))
  have hx : Continuous x := continuous_pi fun i =>
    (continuous_eval_const a).comp (continuous_apply i.val)
  have hy : Continuous y := continuous_pi fun i =>
    (continuous_eval_const b).comp (continuous_apply i.val)
  have hw : Continuous w := (ContinuousMap.continuous_precomp _).comp (continuous_apply (m + 1))
  have hK (L : LineEnsemble) := physical_test_integrable_bound hab (x L) (y L) (w L) f
  have hparams : Measurable (fun L : LineEnsemble => ((x L, y L), w L)) :=
    ((hx.prodMk hy).prodMk hw).measurable
  have htest := (physical_test_measurable (m := m) hab f).comp hparams
  have hJ : Measurable J := by
    change Measurable (fun L => e L * ∫ z, f z ∂physicalTopBlockBridgeLaw hab (x L) (y L) (w L))
    exact he.measurable.mul htest
  have hb (L : LineEnsemble) : ‖J L‖ ≤ ‖φ‖ * ‖f‖ := by
    change ‖e L * (∫ z, f z ∂K L)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (hK L).2 (norm_nonneg _) (norm_nonneg _)
  have hi (M : Measure LineEnsemble) [IsFiniteMeasure M] : Integrable J M :=
    (integrable_const (‖φ‖ * ‖f‖)).mono' hJ.aestronglyMeasurable (ae_of_all _ hb)
  -- Use one representation with the actual padded marginals and the ordered limit.
  obtain ⟨μ, hμ, hPmap, hQmap, hae⟩ := exists_topBlock_ordered_representation Q P hQ hstrict
  have hpoint : ∀ᵐ u ∂μ, Tendsto (fun n => J (u (n + 1))) atTop (𝓝 (J (u 0))) := by
    filter_upwards [hae] with u hu
    obtain ⟨hu, ho⟩ := hu
    -- Pins and the compact restriction of row m+1 converge in their actual topologies.
    have hpinA := hx.continuousAt.tendsto.comp hu
    have hpinB := hy.continuousAt.tendsto.comp hu
    have hwall := hw.continuousAt.tendsto.comp hu
    have hxa : StrictAnti (x (u 0)) := fun _ _ hij => ho a hij
    have hyb : StrictAnti (y (u 0)) := fun _ _ hij => ho b hij
    have hl (i : Fin (m + 1)) : w (u 0) ⟨a, le_rfl, hab.le⟩ < x (u 0) i :=
      ho a i.isLt
    have hr (i : Fin (m + 1)) : w (u 0) ⟨b, hab.le, le_rfl⟩ < y (u 0) i :=
      ho b i.isLt
    -- Strict order gives positive acceptance and the normalized test limit;
    -- acceptance stability follows on the same bridge-noise sample.
    have hk := tendsto_physical_topBlock_test hab (x (u 0)) (y (u 0))
        (fun n => x (u (n + 1))) (fun n => y (u (n + 1))) (w (u 0))
        (fun n => w (u (n + 1))) hpinA hpinB hwall hxa hyb hl hr f
    change Tendsto (fun n => ∫ z, f z ∂K (u (n + 1))) atTop (𝓝 (∫ z, f z ∂K (u 0))) at hk
    exact (he.continuousAt.tendsto.comp hu).mul hk
  -- The product of the sup norms dominates on the common probability space.
  have hdom : Tendsto (fun n => ∫ u, J (u (n + 1)) ∂μ) atTop (𝓝 (∫ u, J (u 0) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖ * ‖f‖)
      (fun n => (hJ.comp (measurable_pi_apply (n + 1))).aestronglyMeasurable)
      (integrable_const _) (fun _ => ae_of_all _ fun u => hb _) hpoint
  -- The two marginal identities transfer these expectations to Q n and P.
  have hread (j : ℕ) : (∫ u, J (u j) ∂μ) = ∫ L, J L ∂μ.map (fun u => u j) :=
    (integral_map (measurable_pi_apply j).aemeasurable hJ.aestronglyMeasurable).symm
  have hright : Tendsto (fun n => ∫ L, J L ∂(Q n : Measure LineEnsemble)) atTop
      (𝓝 (∫ L, J L ∂(P : Measure LineEnsemble))) := by
    simpa only [hread, hQmap, hPmap] using hdom
  refine ⟨fun L => (hK L).1, fun n => ⟨hHn n, hi _⟩, hHP, hi _, hleft, hright, ?_⟩
  intro hfinite
  -- The finite equality is for the padded laws specified in the hypothesis.
  simp only [hpad] at hfinite hleft hright
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright hfinite

end PathLaws.DL
