/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobSemigroup
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeOccupationAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgePath
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.UpdateAux
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Toda doob bridge -/

@[expose] public section

/-! # Fixed-start Toda Doob bridges

The full-vector bridge on a finite interval in Corwin–Hammond, `genthsec`,
`RNFKeqn` and `RNFKeqnSpec`, with the running integral on that interval.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private abbrev Arcs (N : ℕ) (t : ℝ≥0) :=
  Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)

private theorem continuous_segments (N : ℕ) (t : ℝ≥0) (x : TodaState N) :
    Continuous (fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)) := by
  apply continuous_pi
  intro i
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
    x i + p.1 i ⟨p.2.val, p.2.property.1⟩)
  fun_prop

private theorem continuous_bridge_sample (N : ℕ) (t : ℝ≥0)
    (ht : (0 : ℝ) < t) (x : TodaState N) :
    Continuous (fun p : TodaState N × InputPaths N =>
      fun i => brownianBridgePath ht (x i) (p.1 i) (p.2 i)) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun p : TodaState N × InputPaths N => ((x i, p.1 i), p.2 i)) :=
    (continuous_const.prodMk ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact (continuous_brownianBridgePath_joint_provider ht).comp hc

private theorem regroup_pi {ι A X : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : ι → ProbabilityMeasure A) (ν : ProbabilityMeasure X) :
    ((Measure.pi fun i => (μ i : Measure A)).prod
      (Measure.pi fun _ : ι => (ν : Measure X))).map
        (fun p i => (p.1 i, p.2 i)) =
      Measure.pi (fun i => (μ i : Measure A).prod (ν : Measure X)) := by
  -- Coordinate rectangles generate each pair's sigma-algebra.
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

private theorem free_joint_law (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) (t : ℝ≥0) (ht : (0 : ℝ) < t) :
    (brownianInputLaw N W).map (fun w =>
      ((fun i => x i + w i t), fun i => brownianSegment t (x i) (w i))) =
    ((Measure.pi fun i => gaussianReal (x i) t).prod (brownianInputLaw N W)).map
      (fun p => (p.1, fun i => brownianBridgePath ht (x i) (p.1 i) (p.2 i))) := by
  classical
  let e := fun p : Arcs N t => fun i => p i ⟨(t : ℝ), ht.le, le_rfl⟩
  let a := fun z : Fin (N + 1) → ℝ × C(ℝ≥0, ℝ) =>
    fun i => brownianBridgePath ht (x i) (z i).1 (z i).2
  have he : Measurable (fun p : Arcs N t => (e p, p)) := by fun_prop
  have hscalar (i : Fin (N + 1)) :
      Measurable (fun p : ℝ × C(ℝ≥0, ℝ) => brownianBridgePath ht (x i) p.1 p.2) :=
    ((continuous_brownianBridgePath_joint_provider ht).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).measurable
  have ha : Measurable a := .of_eval fun i => (hscalar i).comp (measurable_pi_apply i)
  have hs (i : Fin (N + 1)) := map_segment_eq_bridge_product W hW 1 t ht (x i)
  simp only [BridgeOccupationAux.scaledPathLaw_one, one_mul] at hs
  have hseg (i : Fin (N + 1)) : Measurable (brownianSegment t (x i)) :=
    ContinuousMap.measurable_iff_eval.mpr fun u =>
      measurable_const.add (ContinuousMap.measurable_eval (⟨u.val, u.property.1⟩ : ℝ≥0))
  have hp : (brownianInputLaw N W).map
      (fun w i => brownianSegment t (x i) (w i)) =
      (Measure.pi fun i => (gaussianReal (x i) t).prod W.toMeasure).map a := by
    change (Measure.pi fun _ : Fin (N + 1) => W.toMeasure).map _ = _
    rw [Measure.pi_map_pi (fun i => (hseg i).aemeasurable),
      Measure.pi_map_pi (fun i => (hscalar i).aemeasurable)]
    exact congrArg Measure.pi (funext hs)
  have hr := regroup_pi (fun i =>
    (⟨gaussianReal (x i) t, inferInstance⟩ : ProbabilityMeasure ℝ)) W
  change ((Measure.pi fun i => gaussianReal (x i) t).prod (brownianInputLaw N W)).map
    (fun p i => (p.1 i, p.2 i)) =
    Measure.pi (fun i => (gaussianReal (x i) t).prod W.toMeasure) at hr
  rw [← hr, Measure.map_map ha (by fun_prop)] at hp
  change (brownianInputLaw N W).map (fun w i => brownianSegment t (x i) (w i)) =
    ((Measure.pi fun i => gaussianReal (x i) t).prod (brownianInputLaw N W)).map
      (fun p i => brownianBridgePath ht (x i) (p.1 i) (p.2 i)) at hp
  have hj := congrArg (fun μ : Measure (Arcs N t) => μ.map (fun p => (e p, p))) hp
  rw [Measure.map_map he (continuous_segments N t x).measurable,
    Measure.map_map he ((continuous_bridge_sample N t ht x).measurable)] at hj
  convert hj using 1
  · congr 1
  · congr 1
    funext p
    congr 1
    funext i
    exact (brownianBridgePath_end ht (x i) (p.1 i) (p.2 i)).symm

private instance finite_arc_time (t : ℝ≥0) :
    IsFiniteMeasure (volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ)) := by
  constructor
  rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply,
    Subtype.coe_image_univ]
  exact isCompact_Icc.measure_lt_top

private theorem continuous_bridge_potential (N : ℕ) (t : ℝ≥0) :
    Continuous (fun q : Arcs N t × Icc (0 : ℝ) (t : ℝ) =>
      ∑ i : Fin N, Real.exp (q.1 i.succ q.2 - q.1 i.castSucc q.2)) := by
  apply continuous_finsetSum
  intro i _
  exact ((continuous_eval.comp (((continuous_apply i.succ).comp continuous_fst).prodMk
    continuous_snd)).sub (continuous_eval.comp
      (((continuous_apply i.castSucc).comp continuous_fst).prodMk continuous_snd))).rexp

private theorem bridge_time_integrable (N : ℕ) (t : ℝ≥0) (p : Arcs N t) :
    Integrable (fun u => ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u))
      (volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ)) := by
  exact ((continuous_bridge_potential N t).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private noncomputable def freeBridgeKernel (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x : TodaState N) (t : ℝ≥0)
    (ht : (0 : ℝ) < t) : Kernel (TodaState N) (Arcs N t) :=
  BrownianBridgeGibbs.sampleKernel ⟨brownianInputLaw N W, inferInstance⟩
    (fun y w i => brownianBridgePath ht (x i) (y i) (w i))
    (continuous_bridge_sample N t ht x).measurable

private instance freeBridgeKernel_markov (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x : TodaState N) (t : ℝ≥0)
    (ht : (0 : ℝ) < t) : IsMarkovKernel (freeBridgeKernel N W x t ht) :=
  BrownianBridgeGibbs.isMarkovKernel_sampleKernel _ _ _

private theorem freeBridgeKernel_apply (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x : TodaState N) (t : ℝ≥0)
    (ht : (0 : ℝ) < t) (y : TodaState N) :
    freeBridgeKernel N W x t ht y =
      Measure.pi (fun i => (brownianBridgeLaw ht (x i) (y i) W : Measure _)) :=
  Measure.pi_map_pi fun i => (measurable_brownianBridgePath ht (x i) (y i)).aemeasurable

private theorem free_joint_compProd (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) (t : ℝ≥0) (ht : (0 : ℝ) < t) :
    (brownianInputLaw N W).map (fun w =>
      ((fun i => x i + w i t), fun i => brownianSegment t (x i) (w i))) =
    (Measure.pi fun i => gaussianReal (x i) t) ⊗ₘ freeBridgeKernel N W x t ht := by
  rw [free_joint_law N W hW x t ht]
  ext A hA
  have hm := (measurable_fst.prodMk (continuous_bridge_sample N t ht x).measurable)
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), Measure.compProd_apply hA]
  apply lintegral_congr
  intro y
  exact (Measure.map_apply
    ((continuous_bridge_sample N t ht x).measurable.comp
      (measurable_const.prodMk measurable_id)) (measurable_prodMk_left hA)).symm

/-- Corwin–Hammond, `RNFKeqn` and `RNFKeqnSpec`: independent full-vector bridges
tilted by the coefficient-one Toda killing weight form a probability kernel.
The time integral is integrable on every continuous vector bridge, and every
endpoint has a strictly positive normalizing constant. -/
theorem exists_toda_killing_bridge (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (x : TodaState N) (t : ℝ≥0) (ht : (0 : ℝ) < t) :
    let ρ := fun p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ) =>
      Real.exp (-(∫ u : Icc (0 : ℝ) (t : ℝ),
        ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
        ∂volume.comap Subtype.val))
    (∀ p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ),
      Integrable (fun u => ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u))
      (volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ))) ∧
    ∃ B : Kernel (TodaState N) (Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)),
      IsMarkovKernel B ∧ ∀ y,
        let F := Measure.pi (fun i => (brownianBridgeLaw ht (x i) (y i) W : Measure _))
        Integrable ρ F ∧ 0 < (∫ p, ρ p ∂F) ∧
          B y = (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
            F.withDensity (fun p => ENNReal.ofReal (ρ p)) := by
  classical
  dsimp only
  let ρ := fun p : Arcs N t => Real.exp (-(∫ u : Icc (0 : ℝ) (t : ℝ),
    ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u) ∂volume.comap Subtype.val))
  have hm : Measurable ρ :=
    (continuous_bridge_potential N t).stronglyMeasurable.integral_prod_right'.measurable.neg.exp
  have hp (p : Arcs N t) : 0 < ρ p := Real.exp_pos _
  have hb (p : Arcs N t) : ρ p ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (integral_nonneg fun u =>
      Finset.sum_nonneg fun i _ => (Real.exp_pos _).le))
  let κ := freeBridgeKernel N W x t ht
  let f : TodaState N → Arcs N t → ℝ≥0 := fun _ p => ⟨ρ p, (hp p).le⟩
  have hf : Measurable (Function.uncurry f) :=
    (hm.comp measurable_snd).nnreal_mk
  have hpos : ∀ y p, 0 < f y p := fun _ p => hp p
  have hbound : ∀ y p, f y p ≤ 1 := fun _ p => hb p
  let B := BrownianBridgeGibbs.tiltedKernel κ f hf hpos 1 hbound
  refine ⟨bridge_time_integrable N t, B,
    BrownianBridgeGibbs.isMarkovKernel_tiltedKernel κ f hf hpos 1 hbound, ?_⟩
  intro y
  have hi : Integrable ρ (κ y) := Integrable.mono' (integrable_const (1 : ℝ))
    hm.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (hp p)]; exact hb p)
  have hz : 0 < ∫ p, ρ p ∂κ y := integral_exp_pos hi
  have he : (BrownianBridgeGibbs.tiltMass κ f hf hpos 1 hbound y).val =
      ENNReal.ofReal (∫ p, ρ p ∂κ y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => (hp p).le)]
    apply lintegral_congr
    intro p
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [← freeBridgeKernel_apply N W x t ht y]
  refine ⟨hi, hz, ?_⟩
  change BrownianBridgeGibbs.tiltedKernel κ f hf hpos 1 hbound y =
    (ENNReal.ofReal (∫ p, ρ p ∂κ y))⁻¹ • (κ y).withDensity (fun p => ENNReal.ofReal (ρ p))
  rw [BrownianBridgeGibbs.tiltedKernel_apply, he, ← withDensity_smul _ hm.ennreal_ofReal]
  congr 1
  funext p
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
  rfl

private theorem killing_integral_segments (N : ℕ) (t : ℝ≥0)
    (x : TodaState N) (w : InputPaths N) :
    Integrable (fun u : Icc (0 : ℝ) (t : ℝ) => ∑ i : Fin N,
      Real.exp (brownianSegment t (x i.succ) (w i.succ) u -
        brownianSegment t (x i.castSucc) (w i.castSucc) u)) (volume.comap Subtype.val) ∧
    IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ) ∧
    (∫ u : Icc (0 : ℝ) (t : ℝ), ∑ i : Fin N,
      Real.exp (brownianSegment t (x i.succ) (w i.succ) u -
        brownianSegment t (x i.castSucc) (w i.castSucc) u) ∂volume.comap Subtype.val) =
    ∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)) := by
  refine ⟨bridge_time_integrable N t (fun i => brownianSegment t (x i) (w i)),
    Continuous.intervalIntegrable (by fun_prop) _ _, ?_⟩
  -- Passing through the subtype gives Icc; the omitted endpoint is Lebesgue null.
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  simp only [brownianSegment, ContinuousMap.coe_mk, Real.toNNReal_of_nonneg u.property.1]
  rfl

private theorem reweight_joint {Ω A X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    (P : Measure Ω) (μ : Measure A) [SFinite μ]
    (κ B : Kernel A X) [IsMarkovKernel κ] [IsMarkovKernel B]
    (Y : Ω → A) (S : Ω → X) (hY : Measurable Y) (hS : Measurable S)
    (g : A → ℝ≥0∞) (ρ : X → ℝ≥0∞) (z : A → ℝ≥0∞)
    (hg : Measurable g) (hρ : Measurable ρ) (hz : Measurable z)
    (hz0 : ∀ y, z y ≠ 0) (hzt : ∀ y, z y ≠ (∞ : ℝ≥0∞))
    (hB : ∀ y, B y = (z y)⁻¹ • (κ y).withDensity ρ)
    (hfree : P.map (fun w => (Y w, S w)) = μ ⊗ₘ κ) :
    (P.withDensity (fun w => g (Y w) * ρ (S w))).map (fun w => (Y w, S w)) =
      (μ.withDensity (fun y => g y * z y)) ⊗ₘ B := by
  -- Push the change of density through the free endpoint/bridge joint law.
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : A × X => g p.1 * ρ p.2 * f p) :=
    ((hg.comp measurable_fst).mul (hρ.comp measurable_snd)).mul hf
  rw [lintegral_map hf (hY.prodMk hS),
    lintegral_withDensity_eq_lintegral_mul P (f := fun w => g (Y w) * ρ (S w))
      (g := fun w => f (Y w, S w)) ((hg.comp hY).mul (hρ.comp hS))
      (hf.comp (hY.prodMk hS))]
  simp only [Pi.mul_apply]
  rw [← lintegral_map hm (hY.prodMk hS), hfree, Measure.lintegral_compProd hm,
    Measure.lintegral_compProd hf,
    lintegral_withDensity_eq_lintegral_mul μ (f := fun y => g y * z y)
      (g := fun y => ∫⁻ p, f (y, p) ∂B y) (hg.mul hz)
      (hf.lintegral_kernel_prod_right' (κ := B))]
  simp only [Pi.mul_apply]
  apply lintegral_congr
  intro y
  -- The endpoint factor is constant on each bridge; only its mass is divided out.
  rw [hB, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul (κ y) (g := fun p => f (y, p)) hρ
      (hf.comp (measurable_const.prodMk measurable_id))]
  simp only [Pi.mul_apply]
  calc
    (∫⁻ p, g y * ρ p * f (y, p) ∂κ y) =
        g y * ∫⁻ p, ρ p * f (y, p) ∂κ y := by
      simp_rw [mul_assoc]
      exact lintegral_const_mul _
        (hρ.mul (hf.comp (measurable_const.prodMk measurable_id)))
    _ = g y * z y * ((z y)⁻¹ * ∫⁻ p, ρ p * f (y, p) ∂κ y) := by
      rw [mul_assoc, ← mul_assoc (z y), ENNReal.mul_inv_cancel (hz0 y) (hzt y), one_mul]

/-- Corwin–Hammond, `genthsec`, `RNFKeqn` and `RNFKeqnSpec`: the actual
finite-horizon killed Brownian Doob measure disintegrates into its accepted
Whittaker semigroup endpoint law and the normalized Toda killing bridge.
The smooth positive witness is chosen before the scalar Brownian law. -/
theorem exists_smooth_whittaker_doob_bridge (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittakerValue N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.val) -
                (x i.castSucc + w i.castSucc u.val))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          isConservativeTransitionSemigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (x : TodaState N) (t : ℝ≥0) (ht : (0 : ℝ) < t),
            let P := brownianInputLaw N W
            let Q := P.withDensity (fun w => ENNReal.ofReal (R t x w))
            let Y := fun w : InputPaths N => fun i => x i + w i t
            let S := fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)
            let ρ := fun p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ) =>
              Real.exp (-(∫ u : Icc (0 : ℝ) (t : ℝ),
                ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
                ∂volume.comap Subtype.val))
            (∀ p : Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ),
              Integrable (fun u => ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u))
                (volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ))) ∧
            ∃ hQ : IsProbabilityMeasure Q, letI := hQ
              ∃ B : Kernel (TodaState N) (Fin (N + 1) → C(Icc (0 : ℝ) (t : ℝ), ℝ)),
                IsMarkovKernel B ∧
                (∀ y, let F := Measure.pi (fun i =>
                    (brownianBridgeLaw ht (x i) (y i) W : Measure _))
                  Integrable ρ F ∧ 0 < (∫ p, ρ p ∂F) ∧
                    B y = (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
                      F.withDensity (fun p => ENNReal.ofReal (ρ p))) ∧
                Q.map Y = K t x ∧ Q.map (fun w => (Y w, S w)) = (K t x) ⊗ₘ B ∧
                condDistrib S Y Q =ᵐ[Q.map Y] B := by
  classical
  -- Retain the accepted witness, all density certificates, and the same semigroup.
  obtain ⟨ψ, hs, hψ, haccepted⟩ := exists_smooth_whittaker_doob_semigroup N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK⟩ := haccepted W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro x t ht
  let P := brownianInputLaw N W
  let Y := fun w : InputPaths N => fun i => x i + w i t
  let S := fun w : InputPaths N => fun i => brownianSegment t (x i) (w i)
  let R := fun w : InputPaths N =>
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) * ψ (Y w) / ψ x
  let Q := P.withDensity (fun w => ENNReal.ofReal (R w))
  let ρ := fun p : Arcs N t => Real.exp (-(∫ u : Icc (0 : ℝ) (t : ℝ),
    ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u) ∂volume.comap Subtype.val))
  have hY : Measurable Y := .of_eval fun i => measurable_const.add
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
  have hS : Measurable S := (continuous_segments N t x).measurable
  have hρ : Measurable ρ :=
    (continuous_bridge_potential N t).stronglyMeasurable.integral_prod_right'.measurable.neg.exp
  -- Identify the compact bridge running integral with the literal accepted integral.
  have hfactor (w : InputPaths N) : R w = (ψ (Y w) / ψ x) * ρ (S w) := by
    dsimp only [R, ρ, S]
    rw [(killing_integral_segments N t x w).2.2]
    ring
  have hQ : IsProbabilityMeasure Q := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hcert x t).2.2.1
        (ae_of_all _ fun w => ((hcert x t).2.1 w).le), (hcert x t).2.2.2,
      ENNReal.ofReal_one]
  let : IsProbabilityMeasure Q := hQ
  obtain ⟨htime, B, hB, hformula⟩ := exists_toda_killing_bridge N W x t ht
  let : IsMarkovKernel B := hB
  refine ⟨htime, hQ, B, hB, hformula, (hK t x).symm, ?_⟩
  suffices hdis : Q.map (fun w => (Y w, S w)) = (Q.map Y) ⊗ₘ B by
    refine ⟨?_, condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY hS hdis⟩
    rw [hK t x]
    exact hdis
  let κ := freeBridgeKernel N W x t ht
  let μ := Measure.pi (fun i => gaussianReal (x i) t)
  let g := fun y : TodaState N => ENNReal.ofReal (ψ y / ψ x)
  let z := fun y : TodaState N => ENNReal.ofReal (∫ p, ρ p ∂κ y)
  have hg : Measurable g := (hs.continuous.measurable.div_const (ψ x)).ennreal_ofReal
  have hform (y : TodaState N) : Integrable ρ (κ y) ∧
      0 < (∫ p, ρ p ∂κ y) ∧
      B y = (z y)⁻¹ • (κ y).withDensity (fun p => ENNReal.ofReal (ρ p)) := by
    simpa only [z, κ, freeBridgeKernel_apply, ρ] using hformula y
  have hnorm (y : TodaState N) : z y = ∫⁻ p, ENNReal.ofReal (ρ p) ∂κ y :=
    ofReal_integral_eq_lintegral_ofReal (hform y).1
      (ae_of_all _ fun p => (Real.exp_pos _).le)
  have hz : Measurable z := by
    simp_rw [show z = (fun y => ∫⁻ p, ENNReal.ofReal (ρ p) ∂κ y) from funext hnorm]
    exact hρ.ennreal_ofReal.lintegral_kernel
  have hz0 (y : TodaState N) : z y ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (hform y).2.1).ne'
  have hzt (y : TodaState N) : z y ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hdensity : (fun w => ENNReal.ofReal (R w)) =
      (fun w => g (Y w) * ENNReal.ofReal (ρ (S w))) := by
    funext w
    rw [hfactor, ENNReal.ofReal_mul (div_pos (hψ _).2.1 (hψ x).2.1).le]
  -- Tonelli separates the endpoint ground-state ratio and the bridge mass.
  have hjoint : Q.map (fun w => (Y w, S w)) =
      (μ.withDensity (fun y => g y * z y)) ⊗ₘ B := by
    change (P.withDensity (fun w => ENNReal.ofReal (R w))).map _ = _
    rw [hdensity]
    exact reweight_joint P μ κ B Y S hY hS g (fun p => ENNReal.ofReal (ρ p)) z
      hg hρ.ennreal_ofReal hz hz0 hzt (fun y => (hform y).2.2)
      (free_joint_compProd N W hW x t ht)
  -- The first marginal of the joint law is its normalized endpoint density.
  have hend : Q.map Y = μ.withDensity (fun y => g y * z y) := by
    have he := congrArg Measure.fst hjoint
    rw [Measure.fst_compProd] at he
    change (Q.map (fun w => (Y w, S w))).map Prod.fst = _ at he
    rw [Measure.map_map measurable_fst (hY.prodMk hS)] at he
    exact he
  rw [hjoint, hend]

end PathLaws.Polymer.OCY

end
