/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobTransition
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.ContinuousPaths
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.PathCalculus
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponentialAux
public import Mathlib.Probability.Kernel.Composition.Comp

/-! # Toda doob semigroup -/

@[expose] public section

/-! # The Toda Doob transition semigroup

The deterministic-time splitting of the normalized path density in
Corwin–Hammond, `genthsec`, gives Chapman–Kolmogorov for the Doob kernel.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private theorem measurable_toda_endpoint (N : ℕ) (t : ℝ≥0) :
    Measurable (fun p : TodaState N × C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) =>
      fun i => p.1 i + p.2 ⟨t, le_rfl⟩ i) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
      ((continuous_eval_const (⟨t, le_rfl⟩ : Iic t)).comp continuous_snd)).measurable)

/-- Corwin–Hammond, `genthsec`: the literal normalized killed Brownian path
density defines a conservative transition semigroup. The smooth Whittaker
witness is shared by all scalar Brownian input laws. -/
theorem exists_smooth_whittaker_doob_semigroup (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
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
              Real.exp ((x i.succ + w i.succ u.1) -
                (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          is_conservative_transition_semigroup N K ∧
          ∀ (t : ℝ≥0) (x : TodaState N), K t x =
            Measure.map (fun w : InputPaths N => fun i => x i + w i t)
              ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))) := by
  classical
  -- Keep the accepted witness, density certificates and kernels together.
  obtain ⟨ψ, hs, hψ, htransition⟩ := exists_smooth_whittaker_doob_transition N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hMarkov, hzero, hK⟩ := htransition W hW
  refine ⟨hcert, K, ⟨hMarkov, hzero, ?_⟩, hK⟩
  intro s q
  let P := brownianInputLaw N W
  let E := EuclideanSpace ℝ (Fin (N + 1))
  let X := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    fun i => x i + w i t
  let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ r.toNNReal) -
        (x i.castSucc + w i.castSucc r.toNNReal)))) * ψ (X t x w) / ψ x
  let J := fun (t : ℝ≥0) (y : TodaState N) (z : C(Iic t, E)) =>
    ∫ u : Iic t, ∑ i : Fin N,
      Real.exp ((y i.succ + z u i.succ) - (y i.castSucc + z u i.castSucc))
      ∂occupationTimeMeasure t
  let Y := fun (t : ℝ≥0) (y : TodaState N) (z : C(Iic t, E)) =>
    fun i => y i + z ⟨t, le_rfl⟩ i
  let D := fun (t : ℝ≥0) (y : TodaState N) (z : C(Iic t, E)) =>
    Real.exp (-J t y z) * ψ (Y t y z) / ψ y
  have hkernel (t : ℝ≥0) (x : TodaState N) : K t x =
      Measure.map (X t x) (P.withDensity (fun w => ENNReal.ofReal (R t x w))) := hK t x
  -- Convert the actual real interval integral to the compact time carrier.
  have hJR (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      J t x (FeynmanKacRegularityAux.vectorPathOn t w) =
        ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
          Real.exp ((x i.succ + w i.succ r.toNNReal) -
            (x i.castSucc + w i.castSucc r.toNNReal)) := by
    have he := (FeynmanKacRegularityAux.occupation_integral_eq_interval
      (fun r : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ r.toNNReal) -
          (x i.castSucc + w i.castSucc r.toNNReal))) (by fun_prop) t).2.2
    simpa only [J, FeynmanKacRegularityAux.vectorPathOn, brownianVectorEval,
      ContinuousMap.coe_mk, WithLp.ofLp_toLp, Real.toNNReal_coe] using he
  have hYpath (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      Y t x (FeynmanKacRegularityAux.vectorPathOn t w) = X t x w := rfl
  have hDR (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      D t x (FeynmanKacRegularityAux.vectorPathOn t w) = R t x w := by
    dsimp only [D]
    rw [hJR]
    rfl
  -- The suffix integral and endpoint are jointly measurable in state and path.
  have hY (t : ℝ≥0) : Measurable (fun p : TodaState N × C(Iic t, E) => Y t p.1 p.2) :=
    measurable_toda_endpoint N t
  have hJ (t : ℝ≥0) : Measurable (fun p : TodaState N × C(Iic t, E) => J t p.1 p.2) := by
    have he (i : Fin (N + 1)) : Continuous (fun p :
        (TodaState N × C(Iic t, E)) × Iic t => p.1.1 i + p.1.2 p.2 i) :=
      ((continuous_apply i).comp continuous_fst.fst).add
        ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
          (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
    have hc : Continuous (fun p : (TodaState N × C(Iic t, E)) × Iic t =>
        ∑ i : Fin N, Real.exp ((p.1.1 i.succ + p.1.2 p.2 i.succ) -
          (p.1.1 i.castSucc + p.1.2 p.2 i.castSucc))) :=
      continuous_finsetSum _ fun i _ => ((he i.succ).sub (he i.castSucc)).rexp
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  have hD (t : ℝ≥0) : Measurable (fun p : TodaState N × C(Iic t, E) => D t p.1 p.2) :=
    ((hJ t).neg.exp.mul (hs.continuous.measurable.comp (hY t))).div
      (hs.continuous.measurable.comp measurable_fst)
  have hpath (t : ℝ≥0) :=
    FeynmanKacRegularityAux.measurable_vectorPathOn (ι := Fin (N + 1)) t
  have hX (t : ℝ≥0) (x : TodaState N) : Measurable (X t x) :=
    Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))
  -- Evaluate the accepted path pushforward on a measurable endpoint set.
  have hKA (t : ℝ≥0) (x : TodaState N) (A : Set (TodaState N)) (hA : MeasurableSet A) :
      K t x A = ∫⁻ w, ENNReal.ofReal (R t x w) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) (X t x w) ∂P := by
    rw [hkernel, Measure.map_apply (hX t x) hA,
      withDensity_apply _ (hX t x hA), ← lintegral_indicator (hX t x hA)]
    apply lintegral_congr
    intro w
    by_cases hw : X t x w ∈ A <;>
      simp only [Set.indicator_apply, Set.mem_preimage, hw, ite_true, ite_false,
        mul_one, mul_zero]
  apply Kernel.ext
  intro x
  apply Measure.ext
  intro A hA
  let U := X s x
  let Z := FeynmanKacRegularityAux.vectorIncrementPathOn (ι := Fin (N + 1)) s q
  let g := fun w : InputPaths N => ENNReal.ofReal (R s x w)
  let f : TodaState N × C(Iic q, E) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (D q p.1 p.2) * A.indicator (fun _ => 1) (Y q p.1 p.2)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin (N + 1))
  have hB : IsBrownianVectorOn ℱ 1 (s + q)
      (fun u w => brownianVectorEval u.1 w) P :=
    isBrownianVectorOn_pi_provider (fun _ : Fin (N + 1) => W) (fun _ => hW) (s + q)
  have hZ : Measurable Z :=
    FeynmanKacRegularityAux.measurable_vectorIncrementPathOn s q
  obtain ⟨hlaw, hindep⟩ :=
    FeynmanKacRegularityAux.vectorIncrementPathOn_law_indep hB s q le_rfl
  -- Observe the whole prefix using adaptedness in the natural past.
  have hpast : Measurable[ℱ s]
      (FeynmanKacRegularityAux.vectorPathOn (ι := Fin (N + 1)) s) := by
    let : MeasurableSpace (InputPaths N) := ℱ s
    exact ContinuousMap.measurable_iff_eval.2 fun u =>
      (hB.adapted ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩).mono
        (ℱ.mono u.2) le_rfl
  have hU : Measurable[ℱ s] U := by
    let : MeasurableSpace (InputPaths N) := ℱ s
    change Measurable (fun w : InputPaths N => fun i => x i + w i s)
    apply Measurable.of_eval
    intro i
    exact measurable_const.add
      ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable.comp
        (hB.adapted ⟨s, (show s ≤ s + q from le_self_add)⟩))
  have hg : Measurable[ℱ s] g := by
    let V : C(E, ℝ) := ⟨fun z => ∑ i : Fin N, Real.exp (z i.succ - z i.castSucc),
      continuous_finsetSum _ fun i _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.succ).sub
          (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.castSucc)).rexp⟩
    have hi := (FeynmanKacRegularityAux.measurable_continuousPathIntegral V s
      (WithLp.toLp 2 x)).comp hpast
    have he : Measurable[ℱ s] (fun w => R s x w) := by
      have hm := (hi.neg.exp.mul (hs.continuous.measurable.comp hU)).div_const (ψ x)
      convert hm using 1
      funext w
      rw [← hDR]
      rfl
    exact he.ennreal_ofReal
  have hf : Measurable f :=
    (hD q).ennreal_ofReal.mul ((measurable_const.indicator hA).comp (hY q))
  -- Split the integrable potential at s on its actual compact time domain.
  have hsplit (w : InputPaths N) :
      J (s + q) x (FeynmanKacRegularityAux.vectorPathOn (s + q) w) =
        J s x (FeynmanKacRegularityAux.vectorPathOn s w) + J q (U w) (Z w) := by
    have hh := FeynmanKacRegularityAux.integral_prefix_add_interval
      (fun u : Iic (s + q) => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ u.1) - (x i.castSucc + w i.castSucc u.1)))
      ((hcert x (s + q)).1 w).1
      ⟨s, (show s ≤ s + q from le_self_add)⟩ ⟨s + q, le_rfl⟩
      (show s ≤ s + q from le_self_add)
    have htime :
        J (s + q) x (FeynmanKacRegularityAux.vectorPathOn (s + q) w) =
          J s x (FeynmanKacRegularityAux.vectorPathOn s w) +
          ∫ u : Iic q, ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ (s + u.1)) -
              (x i.castSucc + w i.castSucc (s + u.1))) ∂occupationTimeMeasure q := by
      convert! hh using 1
      simp only [OccupationExponential.prefixTime, OccupationExponential.intervalTime]
      exact congrArg (fun r : ℝ≥0 =>
        J s x (FeynmanKacRegularityAux.vectorPathOn s w) +
        ∫ u : Iic r, ∑ i : Fin N,
          Real.exp ((x i.succ + w i.succ (s + u.1)) -
            (x i.castSucc + w i.castSucc (s + u.1))) ∂occupationTimeMeasure r)
        (add_tsub_cancel_left s q).symm
    rw [htime]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro u
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change (x i.succ + w i.succ (s + u.1)) -
        (x i.castSucc + w i.castSucc (s + u.1)) =
      (x i.succ + w i.succ s + (w i.succ (s + u.1) - w i.succ s)) -
        (x i.castSucc + w i.castSucc s + (w i.castSucc (s + u.1) - w i.castSucc s))
    ring
  have hterminal (w : InputPaths N) : Y q (U w) (Z w) = X (s + q) x w := by
    funext i
    change x i + w i s + (w i (s + q) - w i s) = x i + w i (s + q)
    ring
  -- The intermediate positive Whittaker value cancels in the two densities.
  have hdensity (w : InputPaths N) : R (s + q) x w = R s x w * D q (U w) (Z w) := by
    rw [← hDR, ← hDR]
    dsimp only [D]
    rw [hsplit, neg_add, Real.exp_add, hterminal, hYpath]
    change _ = (_ * ψ (U w) / ψ x) * (_ * ψ (X (s + q) x w) / ψ (U w))
    field_simp [ne_of_gt (hψ (U w)).2.1]
  have hfactor (w : InputPaths N) :
      ENNReal.ofReal (R (s + q) x w) * A.indicator (fun _ => 1) (X (s + q) x w) =
        g w * f (U w, Z w) := by
    dsimp only [g, f]
    rw [hdensity, ENNReal.ofReal_mul ((hcert x s).2.1 w).le, hterminal, mul_assoc]
  -- Freeze the past and replace the increment law by the original finite path law.
  have hfreeze := OccupationExponentialAux.lintegral_freeze_independent
    (ℱ.le s) hU hZ hindep f hf g hg
  have hinner (y : TodaState N) :
      (∫⁻ z, f (y, z) ∂P.map Z) = K q y A := by
    rw [hlaw.map_eq, lintegral_map (μ := P) (f := fun z => f (y, z))
      (hf.comp (measurable_const.prodMk measurable_id)) (hpath q),
      hKA q y A hA]
    apply lintegral_congr
    intro w
    dsimp only [f]
    rw [hDR]
    rfl
  calc
    K (s + q) x A = ∫⁻ w, g w * f (U w, Z w) ∂P := by
      rw [hKA (s + q) x A hA]
      exact lintegral_congr hfactor
    _ = ∫⁻ w, g w * K q (U w) A ∂P := by
      rw [hfreeze]
      simp_rw [hinner]
    _ = ∫⁻ y, K q y A ∂K s x := by
      rw [hkernel, lintegral_map ((K q).measurable_coe hA) (hX s x),
        lintegral_withDensity_eq_lintegral_mul P (g := fun w => K q (X s x w) A)
          (hg.mono (ℱ.le s) le_rfl)
          (((K q).measurable_coe hA).comp (hX s x))]
      rfl
    _ = Kernel.comp (K q) (K s) x A := (Kernel.comp_apply' _ _ _ hA).symm

end PathLaws.Polymer.OCY

end
