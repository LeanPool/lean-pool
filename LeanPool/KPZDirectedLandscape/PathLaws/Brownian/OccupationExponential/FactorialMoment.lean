/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.Basic

/-!
# Weighted ordered-time induction

The factorial-moment argument of [BI-4.2], with a measurable path version
and the specified past sigma-algebras kept separate.
-/

@[expose] public section

namespace PathLaws.OccupationExponential

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

section Ordered

variable {I Ω : Type*} [LinearOrder I] [TopologicalSpace I] [OrderClosedTopology I]
    [SecondCountableTopology I] [MeasurableSpace I] [OpensMeasurableSpace I]
    {mΩ : MeasurableSpace Ω} (μ : Measure I) [SigmaFinite μ]

/-- Ordered occupation after a deterministic time, used for the induction
in [BI-4.2]. The empty product has integral one. -/
noncomputable def orderedAfter (X : I → Ω → ℝ≥0∞) (n : ℕ) (s : I) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ u in {u : Fin n → I | StrictMono u ∧ ∀ i, s < u i},
    ∏ i, X (u i) ω ∂Measure.pi (fun _ => μ)

private theorem measurableSet_after (n : ℕ) (s : I) :
    MeasurableSet {u : Fin n → I | StrictMono u ∧ ∀ i, s < u i} := by
  have hmono : MeasurableSet {u : Fin n → I | StrictMono u} := by
    simp only [StrictMono, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hrest : MeasurableSet {u : Fin n → I | ∀ i, s < u i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  exact hmono.inter hrest

/-- Joint measurability is preserved by ordered-time integration, as
needed for Tonelli in [BI-4.2]. -/
theorem measurable_orderedAfter (X : I → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) (n : ℕ) :
    Measurable (Function.uncurry (orderedAfter μ X n)) := by
  let S := {q : (Fin n → I) × (I × Ω) | StrictMono q.1 ∧ ∀ i, q.2.1 < q.1 i}
  have hS : MeasurableSet S := by
    have hmono : MeasurableSet {q : (Fin n → I) × (I × Ω) | StrictMono q.1} := by
      simp only [StrictMono, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt
          ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply j).comp
            measurable_fst)
    have hrest : MeasurableSet {q : (Fin n → I) × (I × Ω) | ∀ i, q.2.1 < q.1 i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_snd.fst
        ((measurable_pi_apply i).comp measurable_fst)
    exact hmono.inter hrest
  have hp : Measurable (fun q : (Fin n → I) × (I × Ω) => ∏ i, X (q.1 i) q.2.2) := by
    apply Finset.univ.measurable_prod
    intro i _
    exact hX.comp (show Measurable (fun q : (Fin n → I) × (I × Ω) => (q.1 i, q.2.2)) from
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd.snd))
  have heq : Function.uncurry (orderedAfter μ X n) =
      fun p : I × Ω => ∫⁻ u, S.indicator (fun q => ∏ i, X (q.1 i) q.2.2) (u, p)
        ∂Measure.pi (fun _ : Fin n => μ) := by
    funext p
    exact (lintegral_indicator (μ := Measure.pi fun _ : Fin n => μ)
      (measurableSet_after n p.1) (fun u => ∏ i, X (u i) p.2)).symm
  rw [heq]
  exact Measurable.lintegral_prod_left (hp.indicator hS)

omit [TopologicalSpace I] [OrderClosedTopology I] [SecondCountableTopology I]
    [OpensMeasurableSpace I] [SigmaFinite μ] in
/-- The ordered integral of order zero is one, including a zero time
horizon, as required in [BI-4.2]. -/
theorem orderedAfter_zero (X : I → Ω → ℝ≥0∞) (s : I) (ω : Ω) :
    orderedAfter μ X 0 s ω = 1 := by
  have hs : {u : Fin 0 → I | StrictMono u ∧ ∀ i, s < u i} = univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  simp only [orderedAfter, hs, Measure.restrict_univ, Finset.univ_eq_empty,
    Finset.prod_empty, lintegral_const, Measure.pi_empty_univ, one_mul]

/-- Split off the first ordered time, exactly as in the induction of
[BI-4.2]. -/
theorem orderedAfter_succ (X : I → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) (n : ℕ) (s : I) (ω : Ω) :
    orderedAfter μ X (n + 1) s ω =
      ∫⁻ t in Ioi s, X t ω * orderedAfter μ X n t ω ∂μ := by
  exact OccupationExponentialAux.lintegral_ordered_after_succ μ
    (fun t => X t ω) hX.of_uncurry_right s n

omit [TopologicalSpace I] [OrderClosedTopology I] [SecondCountableTopology I]
    [OpensMeasurableSpace I] in
/-- Removing the lower endpoint changes no ordered integral for an
atomless time measure. This supplies the initial step in [BI-4.2]. -/
theorem orderedAfter_bot [OrderBot I] [NullSingletonClass μ]
    (X : I → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    orderedAfter μ X n ⊥ ω =
      ∫⁻ u in {u : Fin n → I | StrictMono u}, ∏ i, X (u i) ω
        ∂Measure.pi (fun _ => μ) := by
  have hne : ∀ᵐ u : Fin n → I ∂Measure.pi (fun _ => μ), ∀ i, u i ≠ ⊥ :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => μ) i ⊥
  have hs : {u : Fin n → I | StrictMono u ∧ ∀ i, ⊥ < u i} =ᵐ[Measure.pi (fun _ => μ)]
      {u : Fin n → I | StrictMono u} := by
    filter_upwards [hne] with u hu
    exact propext ⟨fun h => h.1, fun h => ⟨h, fun i => bot_lt_iff_ne_bot.mpr (hu i)⟩⟩
  exact congrArg (fun ν => ∫⁻ u, ∏ i, X (u i) ω ∂ν) (Measure.restrict_congr_set hs)

omit [TopologicalSpace I] [OrderClosedTopology I] [SecondCountableTopology I]
    [OpensMeasurableSpace I] in
/-- Tonelli carries a nonnegative past weight inside a future time
integral. This is used at each induction step of [BI-4.2]. -/
theorem lintegral_weighted_future {P : Measure Ω} [SigmaFinite P]
    (X : I → Ω → ℝ≥0∞) (hX : Measurable (Function.uncurry X))
    (s : I) (g : Ω → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, g ω * (∫⁻ t in Ioi s, X t ω ∂μ) ∂P) =
      ∫⁻ t in Ioi s, ∫⁻ ω, g ω * X t ω ∂P ∂μ := by
  calc
    _ = ∫⁻ ω, ∫⁻ t in Ioi s, g ω * X t ω ∂μ ∂P := by
      exact lintegral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (lintegral_const_mul (g ω) hX.of_uncurry_right).symm)
    _ = _ := lintegral_lintegral_swap (f := fun ω t => g ω * X t ω)
      ((hg.comp measurable_fst).mul (hX.comp measurable_swap)).aemeasurable

/-- A uniform conditional first-occupation bound implies geometric
bounds on the ordered moments. The proof freezes the first time and
conditions on its past, as in [BI-4.2]. -/
theorem weighted_orderedAfter_le {P : Measure Ω} [SigmaFinite P]
    (F : Filtration I mΩ) (X A : I → Ω → ℝ≥0∞)
    (hX : Measurable (Function.uncurry X)) (hA : ∀ t, Measurable[F t] (A t))
    (heq : ∀ᵐ ω ∂P, ∀ t, X t ω = A t ω) (M : ℝ≥0∞)
    (hfirst : ∀ (s : I) (g : Ω → ℝ≥0∞), Measurable[F s] g →
      (∫⁻ t in Ioi s, ∫⁻ ω, g ω * X t ω ∂P ∂μ) ≤ M * ∫⁻ ω, g ω ∂P)
    (n : ℕ) (s : I) (g : Ω → ℝ≥0∞) (hg : Measurable[F s] g) :
    (∫⁻ ω, g ω * orderedAfter μ X n s ω ∂P) ≤ M ^ n * ∫⁻ ω, g ω ∂P := by
  induction n generalizing s g with
  | zero => simp only [orderedAfter_zero, mul_one, pow_zero, one_mul, le_refl]
  | succ n ih =>
    have hgm : Measurable g := hg.mono (F.le s) le_rfl
    have hJ := measurable_orderedAfter μ X hX n
    -- Expand at the first time and exchange the time and probability integrals.
    have hrec (ω : Ω) := orderedAfter_succ μ X hX n s ω
    calc
      _ = ∫⁻ t in Ioi s, ∫⁻ ω, (g ω * X t ω) * orderedAfter μ X n t ω ∂P ∂μ := by
        simp_rw [hrec]
        rw [lintegral_weighted_future μ (fun t ω => X t ω * orderedAfter μ X n t ω)
          (hX.mul hJ) s g hgm]
        simp only [mul_assoc]
      _ ≤ ∫⁻ t in Ioi s, M ^ n * (∫⁻ ω, g ω * X t ω ∂P) ∂μ := by
        apply lintegral_mono_ae
        apply ae_restrict_of_forall_mem measurableSet_Ioi
        intro t ht
        have hgt : Measurable[F t] (fun ω => g ω * A t ω) :=
          (hg.mono (F.mono ht.le) le_rfl).mul (hA t)
        have hleft : (∫⁻ ω, (g ω * X t ω) * orderedAfter μ X n t ω ∂P) =
            ∫⁻ ω, (g ω * A t ω) * orderedAfter μ X n t ω ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq] with ω hω
          rw [hω t]
        have hright : (∫⁻ ω, g ω * A t ω ∂P) = ∫⁻ ω, g ω * X t ω ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq] with ω hω
          rw [hω t]
        exact hleft.trans_le ((ih t _ hgt).trans_eq (congrArg (M ^ n * ·) hright))
      _ = M ^ n * (∫⁻ t in Ioi s, ∫⁻ ω, g ω * X t ω ∂P ∂μ) := by
        exact lintegral_const_mul _ (Measurable.lintegral_prod_right
          ((hgm.comp measurable_snd).mul hX))
      _ ≤ M ^ n * (M * ∫⁻ ω, g ω ∂P) :=
        mul_le_mul le_rfl (hfirst s g hg) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]

end Ordered
section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ≥0}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Iic T → Ω → EuclideanSpace ℝ (Fin 1)}

/-- The ordered Brownian occupation moments obey the geometric bound
obtained by conditioning at each first time in [BI-4.2]. -/
theorem brownian_ordered_moment_le
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => orderedPotentialOccupation V (fun u => d + B u ω 0) n) P ∧
      (∫⁻ ω, orderedPotentialOccupation V (fun u => d + B u ω 0) n ∂P) ≤
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ^ n := by
  let := hB.probability
  let μ := occupationTimeMeasure T
  let F : Filtration (Iic T) mΩ :=
    ⟨fun u => ℱ u.1, fun _ _ h => ℱ.mono h, fun u => ℱ.le u.1⟩
  -- The measurable version agrees with the entire original path on one full event.
  have hm (u : Iic T) : Measurable (fun ω => d + B u ω 0) :=
    measurable_const.add ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp
      ((hB.adapted u).mono (ℱ.le _) le_rfl))
  obtain ⟨Y, hYm, _, hYa⟩ := OccupationExponentialAux.exists_measurable_continuous_version
    (fun u ω => d + B u ω 0) hm (hB.continuous.mono fun ω hω =>
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp hω)
  let X := fun u ω => (V (Y u ω) : ℝ≥0∞)
  let A := fun u ω => (V (d + B u ω 0) : ℝ≥0∞)
  have hX : Measurable (Function.uncurry X) := hV.coe_nnreal_ennreal.comp hYm
  have hA (u : Iic T) : Measurable[F u] (A u) :=
    hV.coe_nnreal_ennreal.comp (measurable_const.add
      ((by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 1) => z 0).comp (hB.adapted u)))
  have heq : ∀ᵐ ω ∂P, ∀ u, X u ω = A u ω := by
    filter_upwards [hYa] with ω hω
    exact fun u => congrArg (fun x => (V x : ℝ≥0∞)) (hω u)
  let M := ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi))
  -- The uniform weighted first moment supplies the induction premise.
  have hfirst (s : Iic T) (g : Ω → ℝ≥0∞) (hg : Measurable[F s] g) :
      (∫⁻ t in Ioi s, ∫⁻ ω, g ω * X t ω ∂P ∂μ) ≤ M * ∫⁻ ω, g ω ∂P := by
    have hfuture := brownian_weighted_futureOccupation_le hB V hV hmass d s g hg
    have haefuture : (fun ω => g ω * (∫⁻ t in Ioi s, X t ω ∂μ)) =ᵐ[P]
        fun ω => g ω * (∫⁻ t in Ioi s, A t ω ∂μ) := by
      filter_upwards [heq] with ω hω
      congr 1
      exact lintegral_congr hω
    calc
      _ = ∫⁻ ω, g ω * (∫⁻ t in Ioi s, X t ω ∂μ) ∂P :=
        (lintegral_weighted_future μ X hX s g (hg.mono (F.le _) le_rfl)).symm
      _ = _ := lintegral_congr_ae haefuture
      _ ≤ _ := hfuture
  have hb := weighted_orderedAfter_le μ F X A hX hA heq M hfirst n ⊥
    (fun _ => 1) measurable_const
  have hordered : (fun ω => orderedPotentialOccupation V (fun u => d + B u ω 0) n) =ᵐ[P]
      fun ω => orderedAfter μ X n ⊥ ω := by
    filter_upwards [heq] with ω hω
    rw [orderedAfter_bot]
    apply lintegral_congr
    intro u
    exact Finset.prod_congr rfl fun i _ => (hω (u i)).symm
  have hJ : Measurable (fun ω => orderedAfter μ X n ⊥ ω) :=
    (measurable_orderedAfter μ X hX n).of_uncurry_left
  refine ⟨hJ.aemeasurable.congr hordered.symm, ?_⟩
  rw [lintegral_congr_ae hordered]
  simpa only [one_mul, lintegral_const, measure_univ, one_mul, mul_one] using hb


/-- Ordered-time expansion and deterministic-time Markov conditioning
give `E Oⁿ ≤ n! (sqrt(T/π))ⁿ`, including order zero and zero horizon.
These are the factorial moments proved in [BI-4.2]. -/
theorem _root_.PathLaws.brownian_potentialOccupation_factorial_moments_provider
    (hB : IsBrownianVectorOn ℱ
      ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) T B P)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (d : ℝ) (n : ℕ) :
    (∀ᵐ ω ∂P,
      potentialOccupation V (fun u => d + B u ω 0) ^ n =
        (n.factorial : ℝ≥0∞) *
          orderedPotentialOccupation V (fun u => d + B u ω 0) n) ∧
    (∫⁻ ω, orderedPotentialOccupation V (fun u => d + B u ω 0) n ∂P) ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ^ n ∧
    (∫⁻ ω, potentialOccupation V (fun u => d + B u ω 0) ^ n ∂P) ≤
      (n.factorial : ℝ≥0∞) *
        ENNReal.ofReal (Real.sqrt ((T : ℝ) / Real.pi)) ^ n := by
  let := hB.probability
  -- Expand the power on every continuous path outside the common null event.
  have hexp : ∀ᵐ ω ∂P,
      potentialOccupation V (fun u => d + B u ω 0) ^ n =
        (n.factorial : ℝ≥0∞) * orderedPotentialOccupation V (fun u => d + B u ω 0) n := by
    filter_upwards [hB.continuous] with ω hω
    exact potentialOccupation_pow_eq_ordered V hV _
      (((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) => d + z 0).comp hω).measurable)
        n
  -- First-time conditioning bounds the ordered moment; Tonelli restores the factorial.
  obtain ⟨hm, hb⟩ := brownian_ordered_moment_le hB V hV hmass d n
  refine ⟨hexp, hb, ?_⟩
  calc
    _ = (n.factorial : ℝ≥0∞) *
        ∫⁻ ω, orderedPotentialOccupation V (fun u => d + B u ω 0) n ∂P := by
      rw [lintegral_congr_ae hexp]
      exact lintegral_const_mul'' _ hm
    _ ≤ _ := mul_le_mul le_rfl hb (by positivity) (by positivity)


end Brownian
end PathLaws.OccupationExponential
