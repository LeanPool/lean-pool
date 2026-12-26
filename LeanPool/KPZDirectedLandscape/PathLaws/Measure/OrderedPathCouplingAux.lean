/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Lifting and compactness of couplings

Conditional laws lift couplings of measurable observations to the original spaces.
Fixed marginals then give compactness, allowing finite closed constraints to be imposed
simultaneously. This supplies the coupling extension step in `lm:Q-mono`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace PathLaws

private theorem comp_comap_eq_comp_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (κ : Kernel B C) {f : A → B} (hf : Measurable f) :
    κ.comap f hf ∘ₘ μ = κ ∘ₘ μ.map f := by
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map hf]

/-- Mapping the history and the next state of a kernel-generated joint law gives the
mapped history law and the corresponding mapped transition. This is the marginal-law
calculation used at each finite-mesh induction step in `lm:Q-mono`. -/
theorem map_compProd_of_map_kernel_eq {A B S T : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel S T) [IsSFiniteKernel η]
    {f : A → S} {g : B → T} (hf : Measurable f) (hg : Measurable g)
    (hκ : κ.map g = η.comap f hf) :
    (μ ⊗ₘ κ).map (Prod.map f g) = μ.map f ⊗ₘ η := by
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (hf.prodMap hg),
    ← Kernel.map_prod_map _ _ hf hg, hκ, Kernel.id_map hf,
    ← Kernel.id_comap hf, ← Kernel.comap_prod, comp_comap_eq_comp_map,
    ← Measure.compProd_eq_comp_prod]

private theorem graph_condKernel {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace A] [Nonempty A] [MeasurableEq B]
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → B} (hf : Measurable f) :
    let ρ := μ.map (fun x => (f x, x))
    ρ.condKernel ∘ₘ μ.map f = μ ∧
      ∀ᵐ b ∂μ.map f, ∀ᵐ x ∂ρ.condKernel b, f x = b := by
  let ρ := μ.map (fun x => (f x, x))
  have hfst : ρ.fst = μ.map f := by
    exact Measure.fst_map_prodMk hf measurable_id
  have hsnd : ρ.snd = μ := by
    simpa only [id_eq, Measure.map_id] using Measure.snd_map_prodMk hf measurable_id
  have hdis : μ.map f ⊗ₘ ρ.condKernel = ρ := by
    rw [← hfst, ρ.disintegrate ρ.condKernel]
  constructor
  · rw [← Measure.snd_compProd, hdis, hsnd]
  · apply Measure.ae_ae_of_ae_compProd (p := fun p : B × A => f p.2 = p.1)
    rw [hdis]
    apply (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).2
    exact ae_of_all μ fun _ => rfl

/- Internal Kimi Low attribution: this conditional-law lift is part of Lean's finite-label
formalization of the Skorokhod step before DOV L:sheet-lem. The draft supplied the
intermediate joint measure and its almost-everywhere observation equality. -/
/-- The conditional-law lift in Lean's finite-label formalization of the Skorokhod step
before DOV L:sheet-lem preserves the complete joint law of the observations. -/
theorem exists_joint_observation_coupling_lift {A B S T : Type*}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace S] [MeasurableEq S] [MeasurableSpace T] [MeasurableEq T]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → S} {g : B → T} (hf : Measurable f) (hg : Measurable g)
    (π : Measure (S × T)) [IsProbabilityMeasure π]
    (hfst : π.fst = μ.map f) (hsnd : π.snd = ν.map g)
    : ∃ Γ : Measure (A × B), IsProbabilityMeasure Γ ∧ Γ.fst = μ ∧ Γ.snd = ν ∧
      Γ.map (Prod.map f g) = π := by
  classical
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  have : Nonempty B := nonempty_of_isProbabilityMeasure ν
  let ρ := μ.map (fun x => (f x, x))
  let σ := ν.map (fun y => (g y, y))
  let κ : Kernel (S × T) A := ρ.condKernel.comap Prod.fst measurable_fst
  let η : Kernel (S × T) B := σ.condKernel.comap Prod.snd measurable_snd
  -- Sample the two conditional laws independently over each observation pair drawn from π.
  let Γ := (κ ×ₖ η) ∘ₘ π
  have hμ := graph_condKernel μ hf
  have hν := graph_condKernel ν hg
  -- The graph disintegrations recover the original laws and identify each observation.
  have hμ' : ∀ᵐ p ∂π, ∀ᵐ x ∂ρ.condKernel p.1, f x = p.1 := by
    apply ae_of_ae_map (μ := π) (p := fun s => ∀ᵐ x ∂ρ.condKernel s, f x = s)
      measurable_fst.aemeasurable
    change ∀ᵐ s ∂π.fst, ∀ᵐ x ∂ρ.condKernel s, f x = s
    rw [hfst]
    exact hμ.2
  have hν' : ∀ᵐ p ∂π, ∀ᵐ y ∂σ.condKernel p.2, g y = p.2 := by
    apply ae_of_ae_map (μ := π) (p := fun t => ∀ᵐ y ∂σ.condKernel t, g y = t)
      measurable_snd.aemeasurable
    change ∀ᵐ t ∂π.snd, ∀ᵐ y ∂σ.condKernel t, g y = t
    rw [hsnd]
    exact hν.2
  refine ⟨Γ, inferInstance, ?_, ?_, ?_⟩
  -- The first projection integrates out η and recovers μ from the first marginal of π.
  · change (Γ.map Prod.fst) = μ
    rw [Measure.map_comp _ _ measurable_fst]
    rw [← Kernel.fst_eq]
    rw [Kernel.fst_prod, comp_comap_eq_comp_map]
    change ρ.condKernel ∘ₘ π.fst = μ
    rw [hfst]
    exact hμ.1
  -- The second projection integrates out κ and recovers ν from the second marginal of π.
  · change (Γ.map Prod.snd) = ν
    rw [Measure.map_comp _ _ measurable_snd]
    rw [← Kernel.snd_eq]
    rw [Kernel.snd_prod, comp_comap_eq_comp_map]
    change σ.condKernel ∘ₘ π.snd = ν
    rw [hsnd]
    exact hν.1
  · let M := π ⊗ₘ (κ ×ₖ η)
    -- M retains the sampled observation pair alongside the conditionally sampled original pair.
    let : MeasurableEq (S × T) := ⟨by
      simpa only [Set.diagonal, Prod.ext_iff, Set.ofPred_and] using
        (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd) :
          MeasurableSet {p : (S × T) × (S × T) | p.1.1 = p.2.1}).inter
        (measurableSet_eq_fun (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd) :
          MeasurableSet {p : (S × T) × (S × T) | p.1.2 = p.2.2})⟩
    have hobs : ∀ᵐ q ∂M, Prod.map f g q.2 = q.1 := by
      apply Measure.ae_compProd_of_ae_ae
      · exact measurableSet_eq_fun ((hf.prodMap hg).comp measurable_snd) measurable_fst
      · filter_upwards [hμ', hν'] with p hp hq
        have hm : MeasurableSet {q : A × B | Prod.map f g q = p} :=
          measurableSet_eq_fun (hf.prodMap hg) measurable_const
        rw [Kernel.prod_apply]
        apply (Measure.ae_prod_iff_ae_ae hm).2
        filter_upwards [hp] with x hx
        filter_upwards [hq] with y hy
        simp only [Prod.map_apply, hx, hy]
    calc
      Γ.map (Prod.map f g) = M.snd.map (Prod.map f g) := by rw [Measure.snd_compProd]
      _ = M.map (Prod.map f g ∘ Prod.snd) := Measure.map_map (hf.prodMap hg) measurable_snd
      _ = M.map Prod.fst := by
        apply Measure.map_congr
        filter_upwards [hobs] with q hq
        simpa only [Function.comp_apply] using hq
      _ = π := Measure.fst_compProd π (κ ×ₖ η)

/-! The relation-preserving form follows by pulling the observation relation back
along the map whose law is preserved above. -/
/-- A coupling of measurable observations lifts to a coupling of the original probability
measures while preserving any measurable observation relation; this is the relation
corollary of the conditional-law lift before DOV L:sheet-lem. -/
theorem exists_coupling_lift {A B S T : Type*}
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace S] [MeasurableEq S] [MeasurableSpace T] [MeasurableEq T]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → S} {g : B → T} (hf : Measurable f) (hg : Measurable g)
    (π : Measure (S × T)) [IsProbabilityMeasure π]
    (hfst : π.fst = μ.map f) (hsnd : π.snd = ν.map g)
    {R : Set (S × T)} (hR : MeasurableSet R) (hπ : ∀ᵐ p ∂π, p ∈ R) :
    ∃ Γ : Measure (A × B), IsProbabilityMeasure Γ ∧ Γ.fst = μ ∧ Γ.snd = ν ∧
      ∀ᵐ p ∂Γ, (f p.1, g p.2) ∈ R := by
  obtain ⟨Γ, hprob, hfstΓ, hsndΓ, hmap⟩ :=
    exists_joint_observation_coupling_lift μ ν hf hg π hfst hsnd
  refine ⟨Γ, hprob, hfstΓ, hsndΓ, ?_⟩
  have hrel : ∀ᵐ q ∂Γ.map (Prod.map f g), q ∈ R := by simpa [hmap] using hπ
  -- Pull the relation on the observation law back along the observation map.
  exact (ae_map_iff (hf.prodMap hg).aemeasurable hR).1 hrel

/-- Finite ordered observation couplings extend to a coupling satisfying every observation
inequality on a countable index set. The observation functions are continuous on Polish
spaces. This is the compactness step of the dense-mesh construction in `lm:Q-mono`. -/
theorem exists_coupling_of_finite_ordered_observations {A B D : Type*}
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    [Countable D]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : D → A → ℝ) (g : D → B → ℝ)
    (hf : ∀ d, Continuous (f d)) (hg : ∀ d, Continuous (g d))
    (hfinite : ∀ F : Finset D, ∃ π : Measure ((F → ℝ) × (F → ℝ)),
      IsProbabilityMeasure π ∧
      π.fst = μ.map (fun x d => f d.val x) ∧
      π.snd = ν.map (fun y d => g d.val y) ∧
      ∀ᵐ p ∂π, p.1 ≤ p.2) :
    ∃ Γ : Measure (A × B), IsProbabilityMeasure Γ ∧ Γ.fst = μ ∧ Γ.snd = ν ∧
      ∀ᵐ p ∂Γ, ∀ d, f d p.1 ≤ g d p.2 := by
  classical
  -- Disintegrate the original laws over each finite set of observations.
  have hlift (F : Finset D) : ∃ Γ : Measure (A × B),
      IsProbabilityMeasure Γ ∧ Γ.fst = μ ∧ Γ.snd = ν ∧
      ∀ᵐ p ∂Γ, ∀ d ∈ F, f d p.1 ≤ g d p.2 := by
    obtain ⟨π, hπprob, hπfst, hπsnd, hπorder⟩ := hfinite F
    have hfm : Measurable (fun x : A => fun d : F => f d.val x) :=
      .of_eval fun d => (hf d.val).measurable
    have hgm : Measurable (fun y : B => fun d : F => g d.val y) :=
      .of_eval fun d => (hg d.val).measurable
    have hR : MeasurableSet {p : (F → ℝ) × (F → ℝ) | p.1 ≤ p.2} := by
      change MeasurableSet {p : (F → ℝ) × (F → ℝ) | ∀ d, p.1 d ≤ p.2 d}
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun d : F => (isClosed_le
        (show Continuous (fun p : (F → ℝ) × (F → ℝ) => p.1 d) from
          (continuous_apply d).comp continuous_fst)
        (show Continuous (fun p : (F → ℝ) × (F → ℝ) => p.2 d) from
          (continuous_apply d).comp continuous_snd)).measurableSet
    obtain ⟨Γ, hΓprob, hΓfst, hΓsnd, hΓorder⟩ :=
      exists_coupling_lift μ ν hfm hgm π hπfst hπsnd hR hπorder
    refine ⟨Γ, hΓprob, hΓfst, hΓsnd, ?_⟩
    filter_upwards [hΓorder] with p hp using fun d hd => hp ⟨d, hd⟩
  choose Γ hΓprob hΓfst hΓsnd hΓorder using hlift
  let Q : Finset D → ProbabilityMeasure (A × B) := fun F => ⟨Γ F, hΓprob F⟩
  -- The lifted couplings have fixed marginals, hence form a tight family.
  have ht : IsTightMeasureSet (range (fun F => (Q F : Measure (A × B)))) := by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := μ)).subset
      rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
      exact mem_singleton_iff.mpr (hΓfst F)
    · apply (isTightMeasureSet_singleton (μ := ν)).subset
      rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
      exact mem_singleton_iff.mpr (hΓsnd F)
  have hc : IsCompact (closure (range Q)) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa only [Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht)
  obtain ⟨P, _, hP⟩ := hc.exists_mapClusterPt (f := (atTop : Filter (Finset D))) (u := Q)
    (tendsto_principal.mpr (Eventually.of_forall fun F => subset_closure (mem_range_self F)))
  -- Work along a nontrivial filter converging to the cluster point and to larger meshes.
  let l : Filter (Finset D) := atTop ⊓ comap Q (𝓝 P)
  have : NeBot l := neBot_inf_comap_iff_map.mpr (by
    rw [inf_comm]
    exact hP)
  have hQl : Tendsto Q l (𝓝 P) := tendsto_comap.mono_left inf_le_right
  have hlf : l ≤ atTop := inf_le_left
  have hPf : (P : Measure (A × B)).fst = μ := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hQl continuous_fst
    have he : (fun F => (Q F).map Prod.fst) = fun _ => (⟨μ, inferInstance⟩ : ProbabilityMeasure A)
      := by
      funext F
      apply Subtype.ext
      exact hΓfst F
    rw [he] at hm
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm tendsto_const_nhds)
  have hPs : (P : Measure (A × B)).snd = ν := by
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q P hQl continuous_snd
    have he : (fun F => (Q F).map Prod.snd) = fun _ => (⟨ν, inferInstance⟩ : ProbabilityMeasure B)
      := by
      funext F
      apply Subtype.ext
      exact hΓsnd F
    rw [he] at hm
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm tendsto_const_nhds)
  refine ⟨P, inferInstance, hPf, hPs, ae_all_iff.mpr fun d => ?_⟩
  -- Each coordinate order is closed; portmanteau preserves its full mass.
  let C : Set (A × B) := {p | f d p.1 ≤ g d p.2}
  have hC : IsClosed C := isClosed_le ((hf d).comp continuous_fst)
    ((hg d).comp continuous_snd)
  have hevent : ∀ᶠ F in l, (Q F : Measure (A × B)) C = 1 := by
    apply Filter.Eventually.filter_mono hlf
    filter_upwards [eventually_ge_atTop ({d} : Finset D)] with F hF
    apply (mem_ae_iff_prob_eq_one hC.measurableSet).mp
    filter_upwards [hΓorder F] with p hp using hp d (hF (Finset.mem_singleton_self d))
  have hlimsup : l.limsup (fun F => (Q F : Measure (A × B)) C) = 1 := by
    rw [Filter.limsup_congr hevent, limsup_const]
  apply (mem_ae_iff_prob_eq_one hC.measurableSet).mpr
  exact le_antisymm prob_le_one (hlimsup ▸ P.limsup_measure_closed_le_of_tendsto hQl hC)

end PathLaws
