/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFiniteDistributions
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumSlabIndependence
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Independence.Process.Basic

/-! # Brownian limit slab independence -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace PathLaws.DL

/-- Finite products of probability laws retain an eventual product identity under
weak convergence, by `ProbabilityMeasure.continuous_pi` and uniqueness of limits
(DOV §11). -/
theorem finite_product_law_of_tendsto {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, SecondCountableTopology (α i)] [∀ i, PseudoMetrizableSpace (α i)]
    [∀ i, BorelSpace (α i)]
    (Q : ℕ → ProbabilityMeasure (∀ i, α i)) (q : ∀ i, ℕ → ProbabilityMeasure (α i))
    (P : ProbabilityMeasure (∀ i, α i)) (p : ∀ i, ProbabilityMeasure (α i))
    (hQ : Tendsto Q atTop (𝓝 P))
    (hq : ∀ i, Tendsto (q i) atTop (𝓝 (p i)))
    (hprod : ∀ᶠ n in atTop, Q n = ProbabilityMeasure.pi (fun i => q i n)) :
    P = ProbabilityMeasure.pi p := by
  -- Continuity of finite products transfers the coordinate limits to their product.
  have hm : Tendsto (fun n i => q i n) atTop (𝓝 p) := tendsto_pi_nhds.mpr hq
  have hp : Tendsto (fun n => ProbabilityMeasure.pi (fun i => q i n)) atTop
      (𝓝 (ProbabilityMeasure.pi p)) := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hm
  -- The eventual identity gives the same weak limit to the joint laws.
  apply tendsto_nhds_unique hQ
  apply hp.congr'
  filter_upwards [hprod] with n hn
  exact hn.symm


local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- Flatten a finite dependent family of strict-time evaluation points, using
`Fintype.equivFin` as in `brownian_continuum_finite_distributions_subseq`. -/
noncomputable def slabEvaluationPoints {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (z : ∀ i, Fin (N i) → X) : Fin (Fintype.card (Σ i, Fin (N i))) → X :=
  fun k => z ((Fintype.equivFin (Σ i, Fin (N i))).symm k).1
    ((Fintype.equivFin (Σ i, Fin (N i))).symm k).2

/-- Rearrange the common-index finite continuum evaluations into their slab
blocks, by `brownianFiniteContinuumEvaluation` (DOV §11). -/
noncomputable def slabFiniteContinuumEvaluation {Ω ι : Type*} [Fintype ι]
    (W : ℤ → Ω → C(ℝ, ℝ)) (N : ι → ℕ) (z : ∀ i, Fin (N i) → X)
    (n : ℕ) (ω : Ω) : ∀ i, Fin (N i) → ℝ :=
  fun i j => brownianFiniteContinuumEvaluation W (slabEvaluationPoints N z) n ω
    (Fintype.equivFin (Σ i, Fin (N i)) ⟨i, j⟩)

/-- The finite coordinate rearrangement is continuous, by `continuous_apply`
(DOV §11). -/
theorem continuous_slabEvaluationRearrange {ι : Type*} [Fintype ι] (N : ι → ℕ) :
    Continuous (fun v : Fin (Fintype.card (Σ i, Fin (N i))) → ℝ =>
      fun i j => v (Fintype.equivFin (Σ i, Fin (N i)) ⟨i, j⟩)) := by
  -- Each output coordinate is a projection of the flattened vector.
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_apply _

/-- Rearranging the flattened evaluations of a global path recovers each chosen
slab evaluation, using `Fintype.equivFin` (DOV §11). -/
theorem slabEvaluationPoints_rearrange {ι : Type*} [Fintype ι] (N : ι → ℕ)
    (z : ∀ i, Fin (N i) → X) (g : C(X, ℝ)) :
    (fun i j => g (slabEvaluationPoints N z
      (Fintype.equivFin (Σ i, Fin (N i)) ⟨i, j⟩))) = fun i j => g (z i j) := by
  -- The inverse equivalence recovers the dependent pair of indices.
  funext i j
  change g (z ((Fintype.equivFin (Σ i, Fin (N i))).symm
    ((Fintype.equivFin (Σ i, Fin (N i))) ⟨i, j⟩)).1
    ((Fintype.equivFin (Σ i, Fin (N i))).symm
    ((Fintype.equivFin (Σ i, Fin (N i))) ⟨i, j⟩)).2) = _
  rw [Equiv.symm_apply_apply]


local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- One global path law and one subsequence give all finite dependent slab
block limits, by `brownian_continuum_finite_distributions_subseq` and
`continuous_slabEvaluationRearrange` (DOV §11). -/
theorem brownian_slab_finite_distributions_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure := by
  -- Retain the actual global law and its common original-index subsequence.
  obtain ⟨P, φ, hφ, hlim⟩ := brownian_continuum_finite_distributions_subseq μ W hW hind
  refine ⟨P, φ, hφ, ?_⟩
  intro ι _ N z
  -- Continuously rearrange the flattened finite vector into slab blocks.
  have h := (hlim _ (slabEvaluationPoints N z)).continuous_comp
    (continuous_slabEvaluationRearrange N)
  apply h.congr
  · intro n
    filter_upwards with ω
    rfl
  · filter_upwards with g
    exact slabEvaluationPoints_rearrange N z g


private theorem continuum_readout_scale_congr {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (n₁ n₂ x y t s : ℝ) (h : n₁ = n₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hts : t < s)
    (hr₁ : -⌊s * n₁⌋ ≤ -⌊t * n₁⌋) (hr₂ : -⌊s * n₂⌋ ≤ -⌊t * n₂⌋)
    (ho₁ : t + 2 * x * n₁ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₁ ^ (-(1 : ℝ) / 3))
    (ho₂ : t + 2 * x * n₂ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₂ ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout W n₁ x y t s hn₁ hts hr₁ ho₁ ω =
      brownianPublicContinuumReadout W n₂ x y t s hn₂ hts hr₂ ho₂ ω := by
  -- Equal scales give definitionally equal readouts, independently of guard proofs.
  subst n₂
  rfl

/-- At a mesh index beyond the rectangle threshold, a padded finite evaluation
is the literal continuum readout at that same index, by
`brownianSequenceIndex_eq` (DOV §11). -/
theorem brownianFiniteContinuumEvaluation_eq_readout {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) {m : ℕ} (z : Fin m → X) (n : ℕ) (j : Fin m)
    (hstart : brownianSequenceStart (R₀ (finiteEvaluationRectangle (z j)))
      (a₀ (finiteEvaluationRectangle (z j))) (b₀ (finiteEvaluationRectangle (z j)))
      (c₀ (finiteEvaluationRectangle (z j))) (d₀ (finiteEvaluationRectangle (z j)))
      (hR₀ (finiteEvaluationRectangle (z j))) (hab₀ (finiteEvaluationRectangle (z j)))
      (hbc₀ (finiteEvaluationRectangle (z j))) (hcd₀ (finiteEvaluationRectangle (z j))) ≤ n)
    (hn : (1 : ℝ) ≤ n)
    (hr : -⌊(z j).val 3 * (n : ℝ)⌋ ≤ -⌊(z j).val 2 * (n : ℝ)⌋)
    (ho : (z j).val 2 + 2 * (z j).val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (z j).val 3 + 2 * (z j).val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianFiniteContinuumEvaluation W z n ω j =
      brownianPublicContinuumReadout W n ((z j).val 0) ((z j).val 1) ((z j).val 2) ((z j).val 3)
        hn (z j).property hr ho ω := by
  let r := finiteEvaluationRectangle (z j)
  let k := n - brownianSequenceStart (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
    (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r)
  -- The local offset recovers the same original natural mesh index.
  have hi : brownianSequenceIndex (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) k = n := by
    rw [brownianSequenceIndex_eq]
    congr 1
    exact Nat.add_sub_of_le hstart
  -- Remove padding and compare readouts without rewriting their dependent guards.
  simp only [brownianFiniteContinuumEvaluation, ite_eq_left hstart]
  change brownianSequenceContinuumEvaluation (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
    (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r) W k
    ⟨(z j).val, mem_finiteEvaluationRectangle (z j)⟩ ω = _
  unfold brownianSequenceContinuumEvaluation
  exact continuum_readout_scale_congr W _ _ _ _ _ _ hi _ hn _ _ hr _ ho ω


/-- The common-index finite evaluation blocks have the product law eventually
on the completed Brownian source, by
`brownianContinuumSlab_eventually_completion_joint_law` (DOV §11). -/
theorem slabFiniteContinuumEvaluation_eventually_joint_law
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ r, IsTwoSidedBrownianReal (W r) μ) (hind : ProbabilityTheory.iIndepFun W μ)
    (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ)
    (hat : ∀ i j, a i ≤ (z i j).val 2) (hsb : ∀ i j, (z i j).val 3 ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i < a j ∨ b j < a i) :
    ∀ᶠ n : ℕ in atTop,
      μ.completion.map (fun ω : NullMeasurableSpace Ω μ => slabFiniteContinuumEvaluation W N z n ω)
        =
      Measure.infinitePi (fun i => μ.completion.map (fun ω : NullMeasurableSpace Ω μ =>
        slabFiniteContinuumEvaluation W N z n ω i)) := by
  classical
  let zz := slabEvaluationPoints N z
  let E := Fintype.equivFin (Σ i, Fin (N i))
  let p := fun i j => zz (E ⟨i, j⟩)
  let start := fun k =>
    let r := finiteEvaluationRectangle (zz k)
    brownianSequenceStart (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
      (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r)
  have hpz (i : ι) (j : Fin (N i)) : p i j = z i j := by
    change z (E.symm (E ⟨i, j⟩)).1 (E.symm (E ⟨i, j⟩)).2 = z i j
    rw [Equiv.symm_apply_apply]
  have ha : ∀ i j, a i ≤ (p i j).val 2 := by
    intro i j
    rw [hpz]
    exact hat i j
  have hb : ∀ i j, (p i j).val 3 ≤ b i := by
    intro i j
    rw [hpz]
    exact hsb i j
  -- Every chosen rectangle eventually reaches its own threshold at the common index.
  have hstart : ∀ᶠ n : ℕ in atTop, ∀ k, start k ≤ n :=
    eventually_all.mpr (fun k => eventually_ge_atTop (start k))
  have hprod := (brownianContinuumSlab_eventually_completion_joint_law μ W a b N
    (fun i j => (p i j).val 0) (fun i j => (p i j).val 1)
    (fun i j => (p i j).val 2) (fun i j => (p i j).val 3) hW hind hsep).filter_mono
      (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  filter_upwards [hstart, hprod, eventually_ge_atTop 1] with n hn hp hn1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- The rectangle guards hold at the same index once its offset is restored.
  have hg (i : ι) (j : Fin (N i)) :=
    sequence_point_guards (R₀ (finiteEvaluationRectangle (p i j)))
      (a₀ (finiteEvaluationRectangle (p i j))) (b₀ (finiteEvaluationRectangle (p i j)))
      (c₀ (finiteEvaluationRectangle (p i j))) (d₀ (finiteEvaluationRectangle (p i j)))
      (hR₀ (finiteEvaluationRectangle (p i j))) (hab₀ (finiteEvaluationRectangle (p i j)))
      (hbc₀ (finiteEvaluationRectangle (p i j))) (hcd₀ (finiteEvaluationRectangle (p i j)))
      (n - start (E ⟨i, j⟩)) ⟨(p i j).val, mem_finiteEvaluationRectangle (p i j)⟩
  have hi (i : ι) (j : Fin (N i)) :
      brownianSequenceIndex (R₀ (finiteEvaluationRectangle (p i j)))
        (a₀ (finiteEvaluationRectangle (p i j))) (b₀ (finiteEvaluationRectangle (p i j)))
        (c₀ (finiteEvaluationRectangle (p i j))) (d₀ (finiteEvaluationRectangle (p i j)))
        (hR₀ (finiteEvaluationRectangle (p i j))) (hab₀ (finiteEvaluationRectangle (p i j)))
        (hbc₀ (finiteEvaluationRectangle (p i j))) (hcd₀ (finiteEvaluationRectangle (p i j)))
        (n - start (E ⟨i, j⟩)) = n := by
    rw [brownianSequenceIndex_eq]
    congr 1
    exact Nat.add_sub_of_le (hn (E ⟨i, j⟩))
  have hr : ∀ i j, -⌊(p i j).val 3 * (n : ℝ)⌋ ≤ -⌊(p i j).val 2 * (n : ℝ)⌋ := by
    intro i j
    simpa only [hi i j] using (hg i j).2.2.2.1
  have ho : ∀ i j, (p i j).val 2 + 2 * (p i j).val 0 * (n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (p i j).val 3 + 2 * (p i j).val 1 * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    intro i j
    simpa only [hi i j] using (hg i j).2.2.2.2
  -- Apply the prelimit product identity and identify each literal readout.
  have hl := hp h1 (fun i j => (p i j).property) ha hb hr ho
  have he (ω : Ω) (i : ι) (j : Fin (N i)) :
      slabFiniteContinuumEvaluation W N z n ω i j =
        brownianPublicContinuumReadout W n ((p i j).val 0) ((p i j).val 1) ((p i j).val 2)
          ((p i j).val 3) h1 (p i j).property (hr i j) (ho i j) ω := by
    exact brownianFiniteContinuumEvaluation_eq_readout W zz n (E ⟨i, j⟩)
      (hn (E ⟨i, j⟩)) h1 (hr i j) (ho i j) ω
  have heall : (fun ω : NullMeasurableSpace Ω μ => slabFiniteContinuumEvaluation W N z n ω) =
      (fun ω i j => brownianPublicContinuumReadout W n ((p i j).val 0) ((p i j).val 1)
        ((p i j).val 2) ((p i j).val 3) h1 (p i j).property (hr i j) (ho i j) ω) := by
    funext ω i j
    exact he ω i j
  simp only [heall]
  exact hl


/-- For a supplied block limit, the eventual product laws pass to the same law
along the same strict subsequence, by `slabFiniteContinuumEvaluation_eventually_joint_law`
and `finite_product_law_of_tendsto` (DOV §11). -/
theorem brownian_limit_strict_slab_finite_law_of_block_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
        (fun _ => μ.completion) P.toMeasure) :
    ∀ (ι : Type) [Finite ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
      (∀ i j, i ≠ j → b i < a j ∨ b j < a i) →
      P.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
  intro ι _ N z a b hat hsb hsep
  let _ : Fintype ι := Fintype.ofFinite ι
  let F := fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω
  let G := fun g : C(X, ℝ) => fun i j => g (z i j)
  have ht := hlim ι N z
  let Q : ℕ → ProbabilityMeasure (∀ i, Fin (N i) → ℝ) :=
    fun n => ⟨μ.completion.map (F n), inferInstance⟩
  let L : ProbabilityMeasure (∀ i, Fin (N i) → ℝ) := ⟨P.toMeasure.map G, inferInstance⟩
  let q : ∀ i, ℕ → ProbabilityMeasure (Fin (N i) → ℝ) :=
    fun i n => (Q n).map (fun v => v i)
  let l : ∀ i, ProbabilityMeasure (Fin (N i) → ℝ) :=
    fun i => L.map (fun v => v i)
  have hQ : Tendsto Q atTop (𝓝 L) := ht.tendsto
  -- Coordinate projections give all marginal weak limits along that same subsequence.
  have hq (i : ι) : Tendsto (q i) atTop (𝓝 (l i)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ (continuous_apply i)
  -- Prelimit slab independence is eventual along the original subsequence.
  have he := (slabFiniteContinuumEvaluation_eventually_joint_law μ W hW hind N z a b
    hat hsb hsep).filter_mono hφ.tendsto_atTop
  have hprod : ∀ᶠ n in atTop, Q n = ProbabilityMeasure.pi (fun i => q i n) := by
    filter_upwards [he] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    change μ.completion.map (F n) = Measure.pi (fun i => ((Q n).map (fun v => v i)).toMeasure)
    rw [← Measure.infinitePi_eq_pi]
    change μ.completion.map (F n) = Measure.infinitePi
      (fun i => μ.completion.map (fun ω => F n ω i)) at hn
    rw [hn]
    congr 1
    funext i
    change μ.completion.map (fun ω => F n ω i) = (μ.completion.map (F n)).map (fun v => v i)
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (ht.forall_aemeasurable n)).symm
  have hfinal := finite_product_law_of_tendsto Q q L l hQ hq hprod
  have hm := congrArg ProbabilityMeasure.toMeasure hfinal
  change P.toMeasure.map G = Measure.pi (fun i => (L.map (fun v => v i)).toMeasure) at hm
  rw [← Measure.infinitePi_eq_pi] at hm
  convert hm using 1
  congr 1
  funext i
  change P.toMeasure.map (fun g j => g (z i j)) = (P.toMeasure.map G).map (fun v => v i)
  exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    ht.aemeasurable_limit).symm

/-- For strictly separated slabs, all finite dependent evaluation blocks under
one actual global subsequential law have the product of their marginal laws,
by `brownian_slab_finite_distributions_subseq`,
`slabFiniteContinuumEvaluation_eventually_joint_law`, and
`finite_product_law_of_tendsto` (DOV §11). -/
theorem brownian_limit_strict_slab_finite_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure) ∧
      ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ),
        (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
        (∀ i j, i ≠ j → b i < a j ∨ b j < a i) →
        P.toMeasure.map (fun g i j => g (z i j)) =
          Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
  -- Keep the common global limit and its finite block convergence.
  obtain ⟨P, φ, hφ, hlim⟩ := brownian_slab_finite_distributions_subseq μ W hW hind
  refine ⟨P, φ, hφ, hlim, ?_⟩
  intro ι _ N z a b hat hsb hsep
  exact brownian_limit_strict_slab_finite_law_of_block_limit μ W hW hind P φ hφ hlim
    ι N z a b hat hsb hsep

/-- Product identities for moving finite evaluations pass to their pointwise
limit on the same global law, by `tendstoInDistribution_of_ae_tendsto` and
`finite_product_law_of_tendsto` (DOV §11). -/
theorem slab_finite_law_of_pointwise_limit {ι : Type} [Finite ι]
    (P : ProbabilityMeasure C(X, ℝ)) (N : ι → ℕ)
    (z : ℕ → ∀ i, Fin (N i) → X) (w : ∀ i, Fin (N i) → X)
    (hz : ∀ i j, Tendsto (fun n => z n i j) atTop (𝓝 (w i j)))
    (hprod : ∀ n, P.toMeasure.map (fun g i j => g (z n i j)) =
      Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z n i j)))) :
    P.toMeasure.map (fun g i j => g (w i j)) =
      Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (w i j))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let F := fun n (g : C(X, ℝ)) => fun i j => g (z n i j)
  let G := fun g : C(X, ℝ) => fun i j => g (w i j)
  have hF (n : ℕ) : Continuous (F n) :=
    continuous_pi fun i => continuous_pi fun j => continuous_eval_const (z n i j)
  have hG : Continuous G :=
    continuous_pi fun i => continuous_pi fun j => continuous_eval_const (w i j)
  -- Sample continuity gives convergence on the fixed global probability space.
  have ht : TendstoInDistribution F atTop G (fun _ => P.toMeasure) P.toMeasure :=
    tendstoInDistribution_of_ae_tendsto (fun n => (hF n).measurable.aemeasurable)
      hG.measurable.aemeasurable (Filter.Eventually.of_forall fun g =>
        tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
          (g.continuous.tendsto (w i j)).comp (hz i j))
  let Q : ℕ → ProbabilityMeasure (∀ i, Fin (N i) → ℝ) :=
    fun n => ⟨P.toMeasure.map (F n), inferInstance⟩
  let L : ProbabilityMeasure (∀ i, Fin (N i) → ℝ) :=
    ⟨P.toMeasure.map G, inferInstance⟩
  let q := fun i n => (Q n).map (fun v => v i)
  let l := fun i => L.map (fun v => v i)
  -- Continuous coordinate projections converge, and each stage is a product.
  have hq (i : ι) : Tendsto (q i) atTop (𝓝 (l i)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht.tendsto
      (continuous_apply i)
  have hp : ∀ᶠ n in atTop, Q n = ProbabilityMeasure.pi (fun i => q i n) := by
    apply Filter.Eventually.of_forall
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change P.toMeasure.map (F n) = Measure.pi (fun i => ((Q n).map (fun v => v i)).toMeasure)
    rw [← Measure.infinitePi_eq_pi, hprod n]
    congr 1
    funext i
    exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (hF n).measurable.aemeasurable).symm
  have hm := congrArg ProbabilityMeasure.toMeasure
    (finite_product_law_of_tendsto Q q L l ht.tendsto hq hp)
  -- Identify the limiting projections with the original evaluation marginals.
  change P.toMeasure.map G = Measure.pi (fun i => (L.map (fun v => v i)).toMeasure) at hm
  rw [← Measure.infinitePi_eq_pi] at hm
  convert hm using 1
  congr 1
  funext i
  exact (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    hG.measurable.aemeasurable).symm

/-- Weak separation suffices for nondegenerate slabs on a fixed global law:
shrink times about each midpoint and use `slab_finite_law_of_pointwise_limit`
with the strict finite evaluation identity (DOV §11). -/
theorem slab_finite_law_of_strict_separation {ι : Type} [Finite ι]
    (P : ProbabilityMeasure C(X, ℝ))
    (hstrict : ∀ (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
      (∀ i j, i ≠ j → b i < a j ∨ b j < a i) →
      P.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))))
    (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i)
    (hat : ∀ i j, a i ≤ (z i j).val 2) (hsb : ∀ i j, (z i j).val 3 ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    P.toMeasure.map (fun g i j => g (z i j)) =
      Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
  let r := fun n : ℕ => 1 - (1 / ((n : ℝ) + 1)) / 2
  let m := fun i => (a i + b i) / 2
  let T := fun n i t => m i + r n * (t - m i)
  have hr (n : ℕ) : 0 < r n ∧ r n < 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hn
    dsimp [r]
    constructor <;> linarith only [hpos, hle]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
    simpa only [zero_div, sub_zero] using h
  -- The affine time change is increasing and moves both slab endpoints inward.
  have hmono (n : ℕ) (i : ι) {s t : ℝ} (h : s ≤ t) : T n i s ≤ T n i t := by
    dsimp [T]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (hr n).1.le) _
  have hin (n : ℕ) (i : ι) : a i < T n i (a i) ∧ T n i (b i) < b i := by
    have ha : 0 < m i - a i := by dsimp [m]; linarith only [hab i]
    have hb : 0 < b i - m i := by dsimp [m]; linarith only [hab i]
    have h₁ := mul_pos (sub_pos.mpr (hr n).2) ha
    have h₂ := mul_pos (sub_pos.mpr (hr n).2) hb
    dsimp [T]
    constructor <;> nlinarith only [h₁, h₂]
  let zz : ℕ → ∀ i, Fin (N i) → X := fun n i j =>
    ⟨![ (z i j).val 0, (z i j).val 1, T n i ((z i j).val 2), T n i ((z i j).val 3)], by
      change T n i ((z i j).val 2) < T n i ((z i j).val 3)
      dsimp [T]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (z i j).property _)
          (hr n).1) _⟩
  -- Strict separation holds at every stage, even when original endpoints touch.
  have hp (n : ℕ) : P.toMeasure.map (fun g i j => g (zz n i j)) =
      Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (zz n i j))) := by
    apply hstrict N (zz n) (fun i => T n i (a i)) (fun i => T n i (b i))
    · intro i j
      exact hmono n i (hat i j)
    · intro i j
      exact hmono n i (hsb i j)
    · intro i j hij
      rcases hsep i j hij with h | h
      · exact Or.inl (lt_trans (hin n i).2 (lt_of_le_of_lt h (hin n j).1))
      · exact Or.inr (lt_trans (hin n j).2 (lt_of_le_of_lt h (hin n i).1))
  -- The spatial coordinates stay fixed and the time coordinates return to their originals.
  apply slab_finite_law_of_pointwise_limit P N zz z _ hp
  intro i j
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro k
  fin_cases k
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · have h := (tendsto_const_nhds (x := m i) (f := atTop)).add (hr_lim.mul_const ((z i j).val 2 - m
    i))
    simpa [zz, T] using h
  · have h := (tendsto_const_nhds (x := m i) (f := atTop)).add (hr_lim.mul_const ((z i j).val 3 - m
    i))
    simpa [zz, T] using h

/-- Empty evaluation blocks are trivial factors; the weakly separated finite
law follows from `slab_finite_law_of_strict_separation` on the nonempty blocks
and `Measure.infinitePi_map_restrict'` (DOV §11). -/
theorem slab_finite_law_including_empty_blocks
    (P : ProbabilityMeasure C(X, ℝ))
    (hstrict : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X)
      (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
      (∀ i j, i ≠ j → b i < a j ∨ b j < a i) →
      P.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))))
    {ι : Type} [Finite ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ)
    (hat : ∀ i j, a i ≤ (z i j).val 2) (hsb : ∀ i j, (z i j).val 3 ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    P.toMeasure.map (fun g i j => g (z i j)) =
      Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let I : Set ι := {i | 0 < N i}
  have hab (i : I) : a i < b i :=
    lt_of_le_of_lt (hat i ⟨0, i.property⟩)
      (lt_of_lt_of_le (z i ⟨0, i.property⟩).property (hsb i ⟨0, i.property⟩))
  -- Only nonempty blocks contain strict-time evaluations, hence nondegenerate slabs.
  have hp := slab_finite_law_of_strict_separation P (hstrict I)
    (fun i : I => N i) (fun i : I => z i) (fun i : I => a i) (fun i : I => b i)
    hab (fun i => hat i) (fun i => hsb i)
    (fun i j hij => hsep i j (fun h => hij (Subtype.ext h)))
  let R : (∀ i, Fin (N i) → ℝ) → ∀ i : I, Fin (N i) → ℝ := I.domRestrict
  have hR : Continuous R := continuous_pi fun i => continuous_apply i.val
  have hRi : Function.Injective R := by
    intro v w h
    funext i j
    have hi : i ∈ I := lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    exact congrFun (congrFun h ⟨i, hi⟩) j
  -- Restricting vectors loses no information: every omitted block has a unique vector.
  apply (hR.measurableEmbedding hRi).map_injective
  rw [Measure.map_map hR.measurable
    (continuous_pi fun i => continuous_pi fun j => continuous_eval_const (z i j)).measurable]
  change P.toMeasure.map (fun g (i : I) j => g (z i j)) =
    (Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j)))).map I.domRestrict
  rw [Measure.infinitePi_map_restrict']
  exact hp

/-- All finite evaluation blocks in slabs with disjoint interiors, including
 touching and degenerate slabs, have their marginal product law under the
 actual global limit from `brownian_limit_strict_slab_finite_law` (DOV §11). -/
theorem brownian_limit_slab_finite_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure) ∧
      ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X) (a b : ι → ℝ),
        (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
        (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        P.toMeasure.map (fun g i j => g (z i j)) =
          Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))) := by
  -- Preserve both the actual global law and its common subsequence.
  obtain ⟨P, φ, hφ, hlim, hstrict⟩ := brownian_limit_strict_slab_finite_law μ W hW hind
  refine ⟨P, φ, hφ, hlim, ?_⟩
  intro ι _ N z a b hat hsb hsep
  -- Shrink the nonempty blocks, take limits, then restore the unique empty vectors.
  exact slab_finite_law_including_empty_blocks P hstrict N z a b hat hsb hsep

/-- Finite cylinder determination upgrades the slab finite laws to independence
of whole evaluation processes, by `ProbabilityTheory.iIndepFun.iIndepFun_process`
(DOV §11). -/
theorem slab_evaluation_process_independent (P : ProbabilityMeasure C(X, ℝ))
    (hfinite : ∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X)
      (a b : ι → ℝ),
      (∀ i j, a i ≤ (z i j).val 2) → (∀ i j, (z i j).val 3 ≤ b i) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
      P.toMeasure.map (fun g i j => g (z i j)) =
        Measure.infinitePi (fun i => P.toMeasure.map (fun g j => g (z i j))))
    {ι : Type} (Y : ι → Type) (c : ∀ i, Y i → X) (a b : ι → ℝ)
    (hat : ∀ i y, a i ≤ (c i y).val 2) (hsb : ∀ i y, (c i y).val 3 ≤ b i)
    (hsep : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) y => g (c i y)) P.toMeasure := by
  classical
  -- The process pi-system theorem reduces to finite cylinders in finitely many slabs.
  apply ProbabilityTheory.iIndepFun.iIndepFun_process
    (fun i y => (continuous_eval_const (c i y)).measurable)
  intro I J
  let N := fun i : I => Fintype.card (J i)
  let z := fun (i : I) (k : Fin (N i)) => c i ((Fintype.equivFin (J i)).symm k)
  have hp := hfinite I N z (fun i => a i) (fun i => b i)
    (fun i k => hat i _) (fun i k => hsb i _)
    (fun i j hij => hsep i j (fun h => hij (Subtype.ext h)))
  have hi : ProbabilityTheory.iIndepFun
      (fun (i : I) (g : C(X, ℝ)) k => g (z i k)) P.toMeasure :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun i => (continuous_pi fun k => continuous_eval_const (z i k)).measurable)).mpr hp
  -- Undo the finite enumerations without changing the sampled global path.
  have h := hi.comp (fun i (v : Fin (N i) → ℝ) (j : J i) =>
    v (Fintype.equivFin (J i) j)) (fun i => by fun_prop)
  simpa only [Function.comp_def, z, Equiv.symm_apply_apply] using h

/-- Evaluation-generated Borel sigma-algebras transfer process independence to
continuous pullbacks of the same global field, by
`ContinuousMap.measurableSpace_eq_iSup_comap_eval` (DOV §11).
This includes continuous slab restrictions and fixed time slice maps. -/
theorem slab_continuous_fields_independent {ι : Type} (P : ProbabilityMeasure C(X, ℝ))
    (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    (c : ∀ i, C(Y i, X))
    (hprocess : ProbabilityTheory.iIndepFun
      (fun i (g : C(X, ℝ)) y => g (c i y)) P.toMeasure) :
    ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) => g.comp (c i)) P.toMeasure := by
  -- Both sigma-algebras are generated by the identical point evaluations.
  apply ProbabilityTheory.iIndep_of_iIndep_of_le hprocess
  intro i
  simp only [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    MeasurableSpace.pi, Function.comp_def]
  exact le_rfl

/-- Continuous slab fields under the actual global limit are independent,
including touching slabs and all continuous fixed time slice parametrizations,
by `brownian_limit_slab_finite_law` and evaluation determination (DOV §11). -/
theorem brownian_limit_slab_fields_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : ProbabilityTheory.iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (ι : Type) [Fintype ι] (N : ι → ℕ) (z : ∀ i, Fin (N i) → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => slabFiniteContinuumEvaluation W N z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun i j => g (z i j))
          (fun _ => μ.completion) P.toMeasure) ∧
      ∀ (ι : Type) (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
        [∀ i, SecondCountableTopology (Y i)] [∀ i, LocallyCompactSpace (Y i)]
        (c : ∀ i, C(Y i, X)) (a b : ι → ℝ),
        (∀ i y, a i ≤ (c i y).val 2) → (∀ i y, (c i y).val 3 ≤ b i) →
        (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        ProbabilityTheory.iIndepFun (fun i (g : C(X, ℝ)) => g.comp (c i)) P.toMeasure := by
  -- Retain the actual global limit, common subsequence, and all finite laws.
  obtain ⟨P, φ, hφ, hlim, hfinite⟩ := brownian_limit_slab_finite_law μ W hW hind
  refine ⟨P, φ, hφ, hlim, ?_⟩
  intro ι Y _ _ _ c a b hat hsb hsep
  -- Finite cylinders determine processes; evaluation-generated Borel sets determine fields.
  exact slab_continuous_fields_independent P Y c
    (slab_evaluation_process_independent P hfinite Y (fun i => c i) a b hat hsb hsep)

end PathLaws.DL
