/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDisjointRowLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Airy sheet disjoint joint limit -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws.DL

/-- The positive scaling map of DOV Proposition 9.2 is jointly continuous in
its field and scaling parameter, using compact-open joint evaluation. -/
theorem continuous_scaleField_positive : Continuous
    (fun p : C(ℝ × ℝ, ℝ) × {c : ℝ // 0 < c} => scaleField p.2.val p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  dsimp [Function.uncurry, scaleField]
  have hp : Continuous (fun c : {c : ℝ // 0 < c} => c.val ^ (-(2 : ℝ) / 3)) := by
    apply continuous_iff_continuousAt.mpr
    intro c
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt c.property))).comp
      continuous_subtypeVal.continuousAt
  have hq : Continuous (fun c : {c : ℝ // 0 < c} => c.val ^ ((1 : ℝ) / 3)) :=
    (Real.continuous_rpow_const (by norm_num)).comp continuous_subtypeVal
  exact ((hq.comp (continuous_snd.comp continuous_fst)).mul
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_snd).mul (hp.comp (continuous_snd.comp
        continuous_fst))).prodMk
       ((continuous_snd.comp continuous_snd).mul (hp.comp (continuous_snd.comp continuous_fst)))))))

/-- DOV Proposition 9.2: deterministic positive scales converging to a positive
scale preserve weak convergence of preliminary fields. The deterministic pairing
is `brownian_fixed_slab_pair_deterministic`. -/
theorem scaleField_weak_transfer
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (U : ℕ → Ω → C(ℝ × ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (c : ℕ → {c : ℝ // 0 < c}) (d : {c : ℝ // 0 < c})
    (hU : TendstoInDistribution U atTop V (fun _ => μ) ν)
    (hc : Tendsto c atTop (𝓝 d)) :
    TendstoInDistribution (fun n ω => scaleField (c n).val (U n ω)) atTop
      (fun ω => scaleField d.val (V ω)) (fun _ => μ) ν := by
  -- Pair with Dirac laws and push forward by the joint scaling map.
  exact (brownian_fixed_slab_pair_deterministic μ ν U V c d hU hc).continuous_comp
    continuous_scaleField_positive

/-- DOV Proposition 9.2: the literal fields from disjoint affine row blocks
converge jointly to the product of the two scaled preliminary limits, by
`disjoint_row_field_joint_law` and `scaleField_weak_transfer`. -/
theorem disjoint_row_field_joint_limit {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω')
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure)
    (hind : ProbabilityTheory.iIndepFun B P.toMeasure)
    (V : Ω' → C(ℝ × ℝ, ℝ))
    (hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure)
    (an bn : ℕ → ℕ) (ha : Tendsto an atTop atTop) (hb : Tendsto bn atTop atTop)
    (d e : {c : ℝ // 0 < c})
    (hθ : Tendsto (fun n => (⟨(an n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 d))
    (hρ : Tendsto (fun n => (⟨(bn n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 e)) :
    Tendsto (fun n => P.map (fun ω =>
      let a := an n
      let b := bn n
      let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
      let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
      let hθ : 0 < θ := by positivity
      let hρ : 0 < ρ := by positivity
      let rows := fun (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
      let L := fun i => brownianAffinePath 0 θ hθ
        (prefixRows (a := a) (b := b + 1) rows i)
      let R := fun i => brownianAffinePath θ ρ hρ
        (adjacentRowSuffix (a := a) (b := b) rows i)
      (scaleField θ (preliminaryAirySheet L), scaleField ρ (preliminaryAirySheet R))))
      atTop (𝓝 ((Q.map (fun ω => scaleField d.val (V ω))).prod
        (Q.map (fun ω => scaleField e.val (V ω))))) := by
  -- Reindex the full preliminary convergence along the two cofinal sizes.
  have hA : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (an n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure :=
    ⟨fun n => hfull.forall_aemeasurable _, hfull.aemeasurable_limit, hfull.tendsto.comp ha⟩
  have hC : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (bn n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure :=
    ⟨fun n => hfull.forall_aemeasurable _, hfull.aemeasurable_limit, hfull.tendsto.comp hb⟩
  -- Transfer each limit through the moving positive field scaling.
  have hleft := scaleField_weak_transfer P.toMeasure Q.toMeasure _ V _ d hA hθ
  have hright := scaleField_weak_transfer P.toMeasure Q.toMeasure _ V _ e hC hρ
  have hprod := ProbabilityMeasure.continuous_prod.tendsto _ |>.comp
    (hleft.tendsto.prodMk_nhds hright.tendsto)
  -- Replace the product of finite marginal laws by the actual disjoint-row law.
  apply hprod.congr'
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  exact (disjoint_row_field_joint_law P.toMeasure B hB hind (an n) (bn n)).symm

/-- A convergent sequence of probability laws on a Polish space is tight, by
`isTightMeasureSet_of_isCompact_closure`. -/
private theorem tight_of_limit {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (P : ℕ → ProbabilityMeasure E)
    (Q : ProbabilityMeasure E) (h : Tendsto P atTop (𝓝 Q)) :
    IsTightMeasureSet (range (fun n => (P n).toMeasure)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hc : IsCompact (closure (range P)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert Q _) h.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  apply ht.subset
  rintro _ ⟨n, rfl⟩
  exact ⟨P n, ⟨n, rfl⟩, rfl⟩

/-- Joint laws with convergent marginals on Polish spaces have a common weakly
convergent subsequence with those marginals, by `IsTightMeasureSet.prodMk` and
`isCompact_closure_of_isTightMeasureSet`. -/
theorem joint_law_exists_subseq {A B : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [PolishSpace B]
    [MeasurableSpace B] [BorelSpace B] (P : ℕ → ProbabilityMeasure (A × B))
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (hμ : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ))
    (hν : Tendsto (fun n => (P n).map Prod.snd) atTop (𝓝 ν)) :
    ∃ Q : ProbabilityMeasure (A × B), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => P (φ n)) atTop (𝓝 Q) ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν := by
  -- Compactness of each convergent marginal range gives tightness.
  have htA := tight_of_limit _ μ hμ
  have htB := tight_of_limit _ ν hν
  have ht : IsTightMeasureSet (range (fun n => (P n).toMeasure)) := by
    apply IsTightMeasureSet.prodMk
    · simpa only [← Set.range_comp, Function.comp_def, Measure.fst,
        ProbabilityMeasure.toMeasure_map] using htA
    · simpa only [← Set.range_comp, Function.comp_def, Measure.snd,
        ProbabilityMeasure.toMeasure_map] using htB
  -- Prokhorov supplies one subsequence of the original joint laws.
  have hc : IsCompact (closure (range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  let : TopologicalSpace.PseudoMetrizableSpace (A × B) := inferInstance
  let : TopologicalSpace.SeparableSpace (A × B) := inferInstance
  let : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (A × B)) := inferInstance
  obtain ⟨Q, _, φ, hφ, hQ⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  -- Continuous projections and uniqueness identify both limiting marginals.
  have hf := (ProbabilityMeasure.continuous_map (continuous_fst :
    Continuous (Prod.fst : A × B → A))).continuousAt.tendsto.comp hQ
  have hs := (ProbabilityMeasure.continuous_map (continuous_snd :
    Continuous (Prod.snd : A × B → B))).continuousAt.tendsto.comp hQ
  refine ⟨Q, φ, hφ, hQ, ?_, ?_⟩
  · exact tendsto_nhds_unique hf (hμ.comp hφ.tendsto_atTop)
  · exact tendsto_nhds_unique hs (hν.comp hφ.tendsto_atTop)

/-- The parent preliminary field at the cofinal combined row size converges
by reindexing the full preliminary convergence in DOV Proposition 9.2. -/
theorem disjoint_row_parent_limit {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω')
    (B : ℤ → Ω → C(ℝ, ℝ)) (V : Ω' → C(ℝ × ℝ, ℝ))
    (hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure)
    (an bn : ℕ → ℕ) (ha : Tendsto an atTop atTop) :
    TendstoInDistribution
      (fun n ω => preliminaryAirySheet
        (fun i : Fin (an n + (bn n + 1) + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure := by
  -- The parent contains at least as many rows as the first block.
  have hc : Tendsto (fun n => an n + (bn n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) ha
  exact ⟨fun n => hfull.forall_aemeasurable _, hfull.aemeasurable_limit, hfull.tendsto.comp hc⟩

private theorem common_environment_joint_projections {Ω A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → A) (Y : ℕ → Ω → B)
    (hX : ∀ n, AEMeasurable (X n) P.toMeasure)
    (hY : ∀ n, AEMeasurable (Y n) P.toMeasure) (n : ℕ) :
    (P.map (fun ω => (X n ω, Y n ω))).map Prod.fst = P.map (X n) ∧
    (P.map (fun ω => (X n ω, Y n ω))).map Prod.snd = P.map (Y n) := by
  constructor <;> apply ProbabilityMeasure.toMeasure_injective
  · exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hX n).prodMk (hY n))
  · exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      ((hX n).prodMk (hY n))

/-- Any common-environment joint subsequential limit has the limits of its two
readout laws as marginals, by continuous mapping and uniqueness of limits
(DOV Proposition 9.2). -/
theorem common_environment_joint_limit_identification {Ω A B : Type*}
    [MeasurableSpace Ω] [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [PolishSpace B]
    [MeasurableSpace B] [BorelSpace B]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → A) (Y : ℕ → Ω → B)
    (hX : ∀ n, AEMeasurable (X n) P.toMeasure)
    (hY : ∀ n, AEMeasurable (Y n) P.toMeasure)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (hμ : Tendsto (fun n => P.map (X n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => P.map (Y n)) atTop (𝓝 ν))
    (T : ProbabilityMeasure (A × B)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hT : Tendsto (fun n => P.map (fun ω => (X (φ n) ω, Y (φ n) ω)))
      atTop (𝓝 T)) : T.map Prod.fst = μ ∧ T.map Prod.snd = ν := by
  have hproj := common_environment_joint_projections P X Y hX hY
  have hf := (ProbabilityMeasure.continuous_map (continuous_fst :
    Continuous (Prod.fst : A × B → A))).continuousAt.tendsto.comp hT
  have hs := (ProbabilityMeasure.continuous_map (continuous_snd :
    Continuous (Prod.snd : A × B → B))).continuousAt.tendsto.comp hT
  constructor
  · exact tendsto_nhds_unique hf
      ((hμ.comp hφ.tendsto_atTop).congr' (Filter.Eventually.of_forall fun n =>
        (hproj (φ n)).1.symm))
  · exact tendsto_nhds_unique hs
      ((hν.comp hφ.tendsto_atTop).congr' (Filter.Eventually.of_forall fun n =>
        (hproj (φ n)).2.symm))
/-- Common-environment readouts with convergent laws have a joint subsequence
with the prescribed projections, by `joint_law_exists_subseq`. -/
theorem common_environment_joint_subseq {Ω A B : Type*} [MeasurableSpace Ω]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    (P : ProbabilityMeasure Ω) (X : ℕ → Ω → A) (Y : ℕ → Ω → B)
    (hX : ∀ n, AEMeasurable (X n) P.toMeasure)
    (hY : ∀ n, AEMeasurable (Y n) P.toMeasure)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (hμ : Tendsto (fun n => P.map (X n)) atTop (𝓝 μ))
    (hν : Tendsto (fun n => P.map (Y n)) atTop (𝓝 ν)) :
    ∃ Q : ProbabilityMeasure (A × B), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => P.map (fun ω => (X (φ n) ω, Y (φ n) ω))) atTop (𝓝 Q) ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν := by
  -- The two projections of each common-environment law are its readout laws.
  let R n := P.map (fun ω => (X n ω, Y n ω))
  have hp n := common_environment_joint_projections P X Y hX hY n
  -- Extract using the two convergent projections.
  apply joint_law_exists_subseq R μ ν
  · simpa only [← (hp _).1] using hμ
  · simpa only [← (hp _).2] using hν

private theorem measurable_scale_field (c : ℝ) : Measurable (scaleField c) := by
  exact ((ContinuousMap.continuous_precomp (Z := ℝ)
    ⟨fun p : ℝ × ℝ => (p.1 * c ^ (-(2 : ℝ) / 3), p.2 * c ^ (-(2 : ℝ) / 3)),
      by fun_prop⟩).const_smul (c ^ ((1 : ℝ) / 3))).measurable

/-- DOV Proposition 9.2: the literal disjoint child fields and their parent,
read from the same Brownian rows, have a joint subsequential limit. Its child
projection is the product law from `disjoint_row_field_joint_limit`, and its
parent projection is the preliminary limit law. -/
theorem disjoint_row_parent_joint_subseq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω')
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure)
    (hind : ProbabilityTheory.iIndepFun B P.toMeasure)
    (V : Ω' → C(ℝ × ℝ, ℝ))
    (hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure)
    (an bn : ℕ → ℕ) (ha : Tendsto an atTop atTop) (hb : Tendsto bn atTop atTop)
    (d e : {c : ℝ // 0 < c})
    (hθ : Tendsto (fun n => (⟨(an n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 d))
    (hρ : Tendsto (fun n => (⟨(bn n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 e)) :
    let X := fun n ω =>
      let a := an n
      let b := bn n
      let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
      let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
      let hθ : 0 < θ := by positivity
      let hρ : 0 < ρ := by positivity
      let rows := fun (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
      let L := fun i => brownianAffinePath 0 θ hθ
        (prefixRows (a := a) (b := b + 1) rows i)
      let R := fun i => brownianAffinePath θ ρ hρ
        (adjacentRowSuffix (a := a) (b := b) rows i)
      (scaleField θ (preliminaryAirySheet L), scaleField ρ (preliminaryAirySheet R))
    let Y := fun n ω => preliminaryAirySheet
      (fun i : Fin (an n + (bn n + 1) + 1) => B (-(i.val : ℤ)) ω)
    ∃ T : ProbabilityMeasure ((C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => P.map (fun ω => (X (φ n) ω, Y (φ n) ω))) atTop (𝓝 T) ∧
        T.map Prod.fst = (Q.map (fun ω => scaleField d.val (V ω))).prod
          (Q.map (fun ω => scaleField e.val (V ω))) ∧ T.map Prod.snd = Q.map V := by
  dsimp only
  -- The literal row restrictions and affine maps are measurable readouts.
  let : TopologicalSpace.SeparableSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  let : PolishSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  apply common_environment_joint_subseq P (fun n ω =>
    let a := an n
    let b := bn n
    let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
    let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
    let hθ : 0 < θ := by positivity
    let hρ : 0 < ρ := by positivity
    let rows := fun (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
    let L := fun i => brownianAffinePath 0 θ hθ (prefixRows (a := a) (b := b + 1) rows i)
    let R := fun i => brownianAffinePath θ ρ hρ (adjacentRowSuffix (a := a) (b := b) rows i)
    (scaleField θ (preliminaryAirySheet L), scaleField ρ (preliminaryAirySheet R)))
    (fun n ω => preliminaryAirySheet
      (fun i : Fin (an n + (bn n + 1) + 1) => B (-(i.val : ℤ)) ω))
  · intro n
    apply AEMeasurable.prodMk
    all_goals
      apply (measurable_scale_field _).comp_aemeasurable
      apply continuous_preliminaryAirySheet.measurable.comp_aemeasurable
      apply AEMeasurable.of_eval
      intro i
      apply (continuous_brownianAffinePath _ _ _).measurable.comp_aemeasurable
      exact (hB _).aemeasurable_and_zero_provider.1
  · intro n
    exact (disjoint_row_parent_limit P Q B V hfull an bn ha).forall_aemeasurable n
  · exact disjoint_row_field_joint_limit P Q B hB hind V hfull an bn ha hb d e hθ hρ
  · exact (disjoint_row_parent_limit P Q B V hfull an bn ha).tendsto

/-- DOV Proposition 9.2: every joint subsequential limit of the literal disjoint
child fields and their parent has the marginals identified by
`disjoint_row_field_joint_limit` and `disjoint_row_parent_limit`. -/
theorem disjoint_row_parent_joint_limit_identification {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω')
    (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) P.toMeasure)
    (hind : ProbabilityTheory.iIndepFun B P.toMeasure)
    (V : Ω' → C(ℝ × ℝ, ℝ))
    (hfull : TendstoInDistribution
      (fun n ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))
      atTop V (fun _ => P.toMeasure) Q.toMeasure)
    (an bn : ℕ → ℕ) (ha : Tendsto an atTop atTop) (hb : Tendsto bn atTop atTop)
    (d e : {c : ℝ // 0 < c})
    (hθ : Tendsto (fun n => (⟨(an n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 d))
    (hρ : Tendsto (fun n => (⟨(bn n + 1 : ℝ) / (an n + bn n + 2),
      by positivity⟩ : {c : ℝ // 0 < c})) atTop (𝓝 e)) :
    let X := fun n ω =>
      let a := an n
      let b := bn n
      let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
      let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
      let hθ : 0 < θ := by positivity
      let hρ : 0 < ρ := by positivity
      let rows := fun (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
      let L := fun i => brownianAffinePath 0 θ hθ
        (prefixRows (a := a) (b := b + 1) rows i)
      let R := fun i => brownianAffinePath θ ρ hρ
        (adjacentRowSuffix (a := a) (b := b) rows i)
      (scaleField θ (preliminaryAirySheet L), scaleField ρ (preliminaryAirySheet R))
    let Y := fun n ω => preliminaryAirySheet
      (fun i : Fin (an n + (bn n + 1) + 1) => B (-(i.val : ℤ)) ω)
    ∀ (T : ProbabilityMeasure ((C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) × C(ℝ × ℝ, ℝ)))
      (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun n => P.map (fun ω => (X (φ n) ω, Y (φ n) ω))) atTop (𝓝 T) →
        T.map Prod.fst = (Q.map (fun ω => scaleField d.val (V ω))).prod
          (Q.map (fun ω => scaleField e.val (V ω))) ∧ T.map Prod.snd = Q.map V := by
  dsimp only
  intro T φ hφ hT
  -- The literal row restrictions and affine maps are measurable readouts.
  let : TopologicalSpace.SeparableSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  let : TopologicalSpace.IsCompletelyMetrizableSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  let : PolishSpace (C(ℝ × ℝ, ℝ) × C(ℝ × ℝ, ℝ)) := inferInstance
  apply common_environment_joint_limit_identification P (fun n ω =>
    let a := an n
    let b := bn n
    let θ : ℝ := (a + 1 : ℝ) / (a + b + 2)
    let ρ : ℝ := (b + 1 : ℝ) / (a + b + 2)
    let hθ : 0 < θ := by positivity
    let hρ : 0 < ρ := by positivity
    let rows := fun (i : Fin (a + (b + 1) + 1)) => B (-(i.val : ℤ)) ω
    let L := fun i => brownianAffinePath 0 θ hθ (prefixRows (a := a) (b := b + 1) rows i)
    let R := fun i => brownianAffinePath θ ρ hρ (adjacentRowSuffix (a := a) (b := b) rows i)
    (scaleField θ (preliminaryAirySheet L), scaleField ρ (preliminaryAirySheet R)))
    (fun n ω => preliminaryAirySheet
      (fun i : Fin (an n + (bn n + 1) + 1) => B (-(i.val : ℤ)) ω))
  · intro n
    apply AEMeasurable.prodMk
    all_goals
      apply (measurable_scale_field _).comp_aemeasurable
      apply continuous_preliminaryAirySheet.measurable.comp_aemeasurable
      apply AEMeasurable.of_eval
      intro i
      apply (continuous_brownianAffinePath _ _ _).measurable.comp_aemeasurable
      exact (hB _).aemeasurable_and_zero_provider.1
  · intro n
    exact (disjoint_row_parent_limit P Q B V hfull an bn ha).forall_aemeasurable n
  · exact disjoint_row_field_joint_limit P Q B hB hind V hfull an bn ha hb d e hθ hρ
  · exact (disjoint_row_parent_limit P Q B V hfull an bn ha).tendsto
  · exact hφ
  · exact hT

end PathLaws.DL
end
