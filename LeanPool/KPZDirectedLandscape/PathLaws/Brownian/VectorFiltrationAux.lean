/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public import LeanPool.KPZDirectedLandscape.PathLaws.Independence.Join
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.CompleteLattice.Finset

/-! Finite-family independence arguments for the Brownian filtration in [BI-4.1]. -/

@[expose] public section
namespace PathLaws.VectorFiltrationAux
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- In [BI-4.1], independence of each increment from the specified past extends
by induction to all finitely many future observations. -/
theorem indep_finite_future {Ω J E : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder J] [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] (F : Filtration J mΩ) (X : J → Ω → E)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable[F t] (X t))
    (hi : ∀ s t, s ≤ t → Indep (.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P)
    (I : Finset J) (s : J) (hs : ∀ t ∈ I, s ≤ t) :
    Indep (⨆ t ∈ I, MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance)
      (F s) P := by
  classical
  induction I using Finset.induction_on_min generalizing s with
  | empty => simpa using
      (indep_bot_left (F s) : Indep ⊥ (F s) P)
  | insert a I ha ih =>
    have hsa : s ≤ a := hs a (Finset.mem_insert_self _ _)
    let m₁ := ⨆ t ∈ I, MeasurableSpace.comap (fun ω => X t ω - X a ω) inferInstance
    let m₂ := MeasurableSpace.comap (fun ω => X a ω - X s ω) inferInstance
    have h₁ : m₁ ≤ mΩ := iSup₂_le fun t _ =>
      ((hm t).mono (F.le t) le_rfl |>.sub ((hm a).mono (F.le a) le_rfl)).comap_le
    have h₂a : m₂ ≤ F a := ((hm a).sub ((hm s).mono (F.mono hsa) le_rfl)).comap_le
    have h₂ : m₂ ≤ mΩ := h₂a.trans (F.le a)
    have h₁a : Indep m₁ (F a) P := ih a (fun t ht => (ha t ht).le)
    have hj : Indep (m₁ ⊔ m₂) (F s) P := PathLaws.indep_sup_of_indep_sup_of_indep (mΩ := mΩ) P h₁ h₂
      (F.le s)
      (indep_of_indep_of_le_right h₁a (sup_le h₂a (F.mono hsa))) (hi s a hsa)
    apply indep_of_indep_of_le_left hj
    refine iSup₂_le fun t ht => ?_
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact le_sup_right
    · have htmem : MeasurableSpace.comap (fun ω => X t ω - X a ω) inferInstance ≤ m₁ := by
        dsimp only [m₁]
        exact le_iSup₂_of_le t ht le_rfl
      have ht₁ : Measurable[m₁ ⊔ m₂] (fun ω => X t ω - X a ω) :=
        (comap_measurable _).mono (htmem.trans le_sup_left) le_rfl
      have ha₂ : Measurable[m₁ ⊔ m₂] (fun ω => X a ω - X s ω) :=
        (comap_measurable _).mono le_sup_right le_rfl
      have heq : (fun ω => X t ω - X s ω) =
          (fun ω => (X t ω - X a ω) + (X a ω - X s ω)) := by
        funext ω
        abel
      rw [heq]
      exact (ht₁.add ha₂).comap_le

/-- In [BI-4.1], finite future independence extends to the product sigma-algebra
of the entire future increment family. -/
theorem indep_future {Ω J E : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder J] [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
    [MeasurableSub₂ E] (F : Filtration J mΩ) (X : J → Ω → E)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable[F t] (X t))
    (hi : ∀ s t, s ≤ t → Indep (.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P)
    (s : J) {K : Type*} (τ : K → J) (hs : ∀ k, s ≤ τ k) :
    Indep (.comap (fun ω k => X (τ k) ω - X s ω) inferInstance) (F s) P := by
  classical
  rw [MeasurableSpace.comap_process_pi, iSup_eq_iSup_finset]
  apply indep_iSup_of_directed_le
  · intro I
    have h := indep_finite_future F X P hm hi (I.image τ) s
      (by
        intro t ht
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
        exact hs u)
    simpa only [Finset.iSup_finset_image] using h
  · exact fun I => iSup₂_le fun t _ =>
      ((hm (τ t)).mono (F.le (τ t)) le_rfl |>.sub ((hm s).mono (F.le s) le_rfl)).comap_le
  · exact F.le s
  · intro I K
    refine ⟨I ∪ K, ?_, ?_⟩
    · exact iSup₂_le fun t ht => le_iSup₂_of_le t (Finset.mem_union_left K ht) le_rfl
    · exact iSup₂_le fun t ht => le_iSup₂_of_le t (Finset.mem_union_right I ht) le_rfl

/-- The independent scalar Gaussian coordinates used in [BI-4.1] have the
isotropic multivariate Gaussian law, including zero variance. -/
theorem map_gaussian_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℝ≥0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (WithLp.toLp 2) =
      multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  funext x
  have hv : ((v : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v.val_nonneg
  rw [charFun_pi, charFun_multivariateGaussian hv]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, mul_zero]
  rw [← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Coordinatewise independent pairs give independent vectors under the product
law, as used for the joint past filtration in [BI-4.1]. -/
theorem indepFun_pi_pairs {ι Ω E G : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace G]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ι → Ω → E) (Y : ι → Ω → G)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h : ∀ i, IndepFun (X i) (Y i) (μ i)) :
    IndepFun (fun w i => X i (w i)) (fun w i => Y i (w i)) (Measure.pi μ) := by
  classical
  have hpair (i : ι) : HasLaw (fun w => (X i w, Y i w))
      (((μ i).map (X i)).prod ((μ i).map (Y i))) (μ i) :=
    (h i).hasLaw_prod ⟨(hX i).aemeasurable, rfl⟩ ⟨(hY i).aemeasurable, rfl⟩
  have hjoint := (iIndepFun_pi (fun i => ((hX i).prodMk (hY i)).aemeasurable)).hasLaw_pi
    (fun i => (hpair i).comp (measurePreserving_eval μ i).hasLaw)
  have hsep := (measurePreserving_arrowProdEquivProdArrow E G ι
    (fun i => (μ i).map (X i)) (fun i => (μ i).map (Y i))).hasLaw.comp hjoint
  apply (indepFun_iff_hasLaw_prodMk_prod
    (show HasLaw (fun w i => X i (w i)) (Measure.pi fun i => (μ i).map (X i)) (Measure.pi μ) from
      ⟨(Measurable.of_eval fun i => (hX i).comp (measurable_pi_apply i)).aemeasurable,
        Measure.pi_map_pi (fun i => (hX i).aemeasurable)⟩)
    (show HasLaw (fun w i => Y i (w i)) (Measure.pi fun i => (μ i).map (Y i)) (Measure.pi μ) from
      ⟨(Measurable.of_eval fun i => (hY i).comp (measurable_pi_apply i)).aemeasurable,
        Measure.pi_map_pi (fun i => (hY i).aemeasurable)⟩)).mpr
  exact hsep

/-- The scalar weak Markov identity gives increment independence from all past
evaluations, as used for the full coordinate filtration in [BI-4.1]. -/
theorem scalar_indep_past {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (h : IsBrownianReal X P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => X t ω - X s ω) (fun ω (u : Set.Iic s) => X u ω) P := by
  have hi := (h.indepFun_shift s).comp (measurable_pi_apply (t - s)) measurable_id
  simpa only [Function.comp_def, id_eq, add_tsub_cancel_of_le hst] using hi

/-- The ordered scalar increment law in [BI-4.1] uses elapsed time as variance. -/
theorem scalar_hasLaw_sub {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (h : IsBrownianReal X P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω => X t ω - X s ω) (gaussianReal 0 (t - s)) P := by
  have hv : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [coe_nnDist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)),
      NNReal.coe_sub hst]
  convert! h.hasLaw_sub t s using 1
  exact congrArg (gaussianReal 0) hv.symm

/-- Independence from the specified past implies mutually independent ordered
increments, the scalar compatibility ingredient in [BI-4.1]. -/
theorem hasIndepIncrements_of_indep_past {Ω J E : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder J] [MeasurableSpace E] [AddCommGroup E] [MeasurableSub₂ E]
    (F : Filtration J mΩ) (X : J → Ω → E) (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable[F t] (X t))
    (hi : ∀ s t, s ≤ t → Indep (.comap (fun ω => X t ω - X s ω) inferInstance) (F s) P) :
    HasIndepIncrements X P := by
  classical
  intro n t ht
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I sets hsets
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a I ha ih =>
    have hnot : a ∉ I := fun h => lt_irrefl a (ha a h)
    have hma : MeasurableSet[MeasurableSpace.comap
        (fun ω => X (t a.succ) ω - X (t a.castSucc) ω) inferInstance]
        ((fun ω => X (t a.succ) ω - X (t a.castSucc) ω) ⁻¹' sets a) :=
      (comap_measurable _) (hsets a (Finset.mem_insert_self _ _))
    have hmp : MeasurableSet[F (t a.castSucc)]
        (⋂ i ∈ I, (fun ω => X (t i.succ) ω - X (t i.castSucc) ω) ⁻¹' sets i) := by
      apply I.measurableSet_biInter
      intro i hiI
      have hia : i.succ ≤ a.castSucc := by simpa using ha i hiI
      exact (((hm _).mono (F.mono (ht hia)) le_rfl).sub
        ((hm _).mono (F.mono (ht (Fin.castSucc_le_castSucc_iff.mpr (ha i hiI).le))) le_rfl))
          (hsets i (Finset.mem_insert_of_mem hiI))
    have hindep := hi (t a.castSucc) (t a.succ) (ht (Fin.castSucc_le_succ a))
    rw [Indep_iff] at hindep
    have hind := hindep _ _ hma hmp
    rw [Finset.set_biInter_insert, hind, Finset.prod_insert hnot,
      ih (fun i hiI => hsets i (Finset.mem_insert_of_mem hiI))]

/-- Embedding a scalar Gaussian as a one-coordinate Euclidean vector preserves
its law, the scalar compatibility in [BI-4.1]. -/
theorem hasLaw_scalar_vector {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {P : Measure Ω} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) :
    HasLaw (fun ω => WithLp.toLp 2 (fun _ : Fin 1 => X ω))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P := by
  have := h.isProbabilityMeasure
  have hi : iIndepFun (fun _ : Fin 1 => X) P := iIndepFun.of_subsingleton
  have hl := hi.hasLaw_pi (fun _ => h)
  exact (show HasLaw (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 v) from
    ⟨(WithLp.measurable_toLp _ _).aemeasurable, map_gaussian_pi v⟩).comp hl

/-- Continuity on every integer finite horizon gives global continuity, as
used to recover the scalar Brownian predicate in [BI-4.1]. -/
theorem continuous_of_nat_restriction (f : ℝ≥0 → ℝ)
    (h : ∀ n : ℕ, Continuous (fun u : Set.Iic (n : ℝ≥0) => f u)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hc : ContinuousOn f (Set.Iic (n : ℝ≥0)) := continuousOn_iff_continuous_domRestrict.mpr (h n)
  exact hc.continuousAt (Iic_mem_nhds hn)

end PathLaws.VectorFiltrationAux
end
