/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLimitSlabIndependence
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridLocalLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Brownian continuum limit compact moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PathLaws.DL

private theorem weak_limit_lintegral_bound {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (Q : ℕ → ProbabilityMeasure E)
    (P : ProbabilityMeasure E) (hQ : Tendsto Q atTop (𝓝 P))
    (f : E → ℝ) (hf : Continuous f) (h0 : 0 ≤ f) (C : ENNReal)
    (hbound : ∀ n, ∫⁻ x, ENNReal.ofReal (f x) ∂(Q n : Measure E) ≤ C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(P : Measure E) ≤ C := by
  -- Portmanteau transfers the nonnegative continuous integral to the liminf.
  have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf h0 (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ hG)
  -- The common bound controls that liminf.
  exact h.trans (liminf_le_of_frequently_le' (Frequently.of_forall hbound))

/-- The floor interpolants on a fixed physical rectangle have one common
thirtieth increment moment constant, by `brownianPhysicalMesh_uniform_moment`
and `brownianSequenceMesh_field` (DOV §11). -/
theorem brownianSequenceField_uniform_thirtieth_moment
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (k : ℕ) (x y : brownianPhysicalRectangle R a b c d),
        ∫⁻ f, ENNReal.ofReal (dist (f x) (f y) ^ (30 : ℝ)) ∂(μ.completion.map
          (fun ω : NullMeasurableSpace Ω μ =>
            brownianSequenceField R a b c d hR hab hbc hcd W k ω)) ≤
          ENNReal.ofReal (A * dist x y ^ ((30 : ℝ) / 6)) := by
  let K := brownianPhysicalRectangle R a b c d
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_brownianPhysicalRectangle R a b c d)
  let B := brownianSequenceRadius R a b c d hR hab hbc hcd
  have hB : 0 < B := (brownianSequenceRadius_spec R a b c d hR hab hbc hcd).1
  -- Choose the mesh bound before the Brownian sample, index and points.
  obtain ⟨A, hA, hmoment⟩ := brownianPhysicalMesh_uniform_moment (K := K) B hB 30 (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro Ω _ μ _ W hW hind k x y
  -- The guarded mesh field is the same physical interpolant.
  have heq : (fun ω : NullMeasurableSpace Ω μ =>
      (brownianSequenceMesh R a b c d hR hab hbc hcd k).field W hB ω) =
      (fun ω : NullMeasurableSpace Ω μ =>
        brownianSequenceField R a b c d hR hab hbc hcd W k ω) := by
    funext ω
    exact brownianSequenceMesh_field R a b c d hR hab hbc hcd W k ω
  rw [← heq]
  exact hmoment (brownianSequenceMesh R a b c d hR hab hbc hcd k) μ W hW hind x y


local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- Embed a strict-time physical rectangle into the global domain, by `rectangle_coordinates`. -/
def brownianRectanglePoint (R a b c d : ℝ) (hbc : b < c)
    (z : brownianPhysicalRectangle R a b c d) : X :=
  ⟨z.val, lt_of_le_of_lt (rectangle_coordinates R a b c d z).2.2.1.2
    (lt_of_lt_of_le hbc (rectangle_coordinates R a b c d z).2.2.2.1)⟩

private noncomputable def canonicalStart (z : X) : ℕ :=
  let r := finiteEvaluationRectangle z
  brownianSequenceStart (R₀ r) (a₀ r) (b₀ r) (c₀ r) (d₀ r)
    (hR₀ r) (hab₀ r) (hbc₀ r) (hcd₀ r)

private theorem readout_scale_eq {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (n₁ n₂ x y t s : ℝ) (h : n₁ = n₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hts : t < s)
    (hr₁ : -⌊s * n₁⌋ ≤ -⌊t * n₁⌋) (hr₂ : -⌊s * n₂⌋ ≤ -⌊t * n₂⌋)
    (ho₁ : t + 2 * x * n₁ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₁ ^ (-(1 : ℝ) / 3))
    (ho₂ : t + 2 * x * n₂ ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n₂ ^ (-(1 : ℝ) / 3)) (ω : Ω) :
    brownianPublicContinuumReadout W n₁ x y t s hn₁ hts hr₁ ho₁ ω =
      brownianPublicContinuumReadout W n₂ x y t s hn₂ hts hr₂ ho₂ ω := by
  -- Equal scales give the same readout independently of guard proofs.
  subst n₂
  rfl

private theorem direct_readout_eq {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {m : ℕ} (z : Fin m → brownianPhysicalRectangle R a b c d) (j : Fin m) (k n : ℕ)
    (heq : brownianSequenceIndex R a b c d hR hab hbc hcd k = (n : ℝ))
    (hstart : canonicalStart (brownianRectanglePoint R a b c d hbc (z j)) ≤ n) (ω : Ω) :
    brownianFiniteContinuumEvaluation W (fun j => brownianRectanglePoint R a b c d hbc (z j))
      n ω j = brownianSequenceContinuumEvaluation R a b c d hR hab hbc hcd W k (z j) ω := by
  -- Transfer the selected mesh guards to the identical natural index.
  have hg := sequence_point_guards R a b c d hR hab hbc hcd k (z j)
  have hn := (brownianSequence_guards R a b c d hR hab hbc hcd k).1
  have hn' : (1 : ℝ) ≤ n := heq ▸ hn
  have hr' : -⌊(z j).val 3 * (n : ℝ)⌋ ≤ -⌊(z j).val 2 * (n : ℝ)⌋ := heq ▸ hg.2.2.2.1
  have ho' : (z j).val 2 + 2*(z j).val 0*(n : ℝ) ^ (-(1 : ℝ) / 3) ≤
      (z j).val 3 + 2*(z j).val 1*(n : ℝ) ^ (-(1 : ℝ) / 3) := heq ▸ hg.2.2.2.2
  -- Remove canonical padding, then identify the guarded readouts.
  have hread := brownianFiniteContinuumEvaluation_eq_readout W
    (fun j => brownianRectanglePoint R a b c d hbc (z j)) n j hstart hn' hr' ho' ω
  exact hread.trans (readout_scale_eq W _ _ _ _ _ _ heq.symm hn' hn hg.2.2.1 hr' hg.2.2.2.1 ho'
    hg.2.2.2.2 ω)


private theorem direct_coordinate_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {m : ℕ} (z : Fin m → brownianPhysicalRectangle R a b c d) (j : Fin m)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ.completion {ω |
      ε < |brownianFiniteContinuumEvaluation W (fun j => brownianRectanglePoint R a b c d hbc (z j))
        n ω j -
        brownianSequenceField R a b c d hR hab hbc hcd W
          (n - brownianSequenceStart R a b c d hR hab hbc hcd) ω (z j)|}) atTop (𝓝 0) := by
  let start := brownianSequenceStart R a b c d hR hab hbc hcd
  let s := canonicalStart (brownianRectanglePoint R a b c d hbc (z j))
  -- The offset index tends to infinity and keeps the direct sample unchanged.
  have ht := (brownianSequence_continuum_tendsto R a b c d hR hab hbc hcd μ W hW hind
    (z j) ε hε).comp (tendsto_sub_atTop_nat start)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop start, eventually_ge_atTop s] with n hn hs
  have heq : brownianSequenceIndex R a b c d hR hab hbc hcd (n - start) = (n : ℝ) := by
    rw [brownianSequenceIndex_eq]
    exact_mod_cast Nat.add_sub_of_le hn
  apply congrArg μ.completion
  ext ω
  apply Iff.of_eq
  exact congrArg (fun v : ℝ => ε < |v -
    brownianSequenceField R a b c d hR hab hbc hcd W (n - start) ω (z j)|)
    (direct_readout_eq W R a b c d hR hab hbc hcd z j (n - start) n heq hs ω) |>.symm


private theorem direct_vector_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {m : ℕ} (z : Fin m → brownianPhysicalRectangle R a b c d) :
    TendstoInMeasure μ.completion
      (fun n ω => (fun j => brownianSequenceField R a b c d hR hab hbc hcd W
        (n - brownianSequenceStart R a b c d hR hab hbc hcd) ω (z j)) -
        brownianFiniteContinuumEvaluation W (fun j => brownianRectanglePoint R a b c d hbc (z j)) n
          ω)
      atTop 0 := by
  classical
  let F := fun n (ω : NullMeasurableSpace Ω μ) j =>
    brownianFiniteContinuumEvaluation W (fun j => brownianRectanglePoint R a b c d hbc (z j)) n ω j
  let G := fun n (ω : NullMeasurableSpace Ω μ) j =>
    brownianSequenceField R a b c d hR hab hbc hcd W
      (n - brownianSequenceStart R a b c d hR hab hbc hcd) ω (z j)
  change TendstoInMeasure μ.completion (fun n ω => G n ω - F n ω) atTop 0
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  -- A finite union bounds the event that any coordinate discrepancy is large.
  have hs : Tendsto (fun n : ℕ => ∑ j : Fin m, μ.completion
      {ω | ε / 2 < |F n ω j - G n ω j|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun j _ =>
        direct_coordinate_tendsto μ W hW hind R a b c d hR hab hbc hcd z j (ε / 2) (by linarith))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards with n
    calc
      μ.completion {ω | ε ≤ ‖(G n ω - F n ω) - 0‖} ≤
          μ.completion (⋃ j : Fin m, {ω | ε / 2 < |F n ω j - G n ω j|}) := by
        apply measure_mono
        intro ω hω
        by_contra hn
        have hall : ∀ j : Fin m, |G n ω j - F n ω j| ≤ ε / 2 := by
          intro j
          have hj : ¬ ε / 2 < |F n ω j - G n ω j| := by
            intro hj
            exact hn (Set.mem_iUnion.mpr ⟨j, hj⟩)
          simpa only [abs_sub_comm] using le_of_not_gt hj
        have hb : ‖G n ω - F n ω‖ ≤ ε / 2 := by
          apply (pi_norm_le_iff_of_nonneg (by linarith)).2
          intro j
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using hall j
        simp only [sub_zero, Set.mem_ofPred_eq] at hω
        linarith
      _ ≤ ∑ j : Fin m, μ.completion {ω | ε / 2 < |F n ω j - G n ω j|} := by
        have hu := measure_iUnion_le (μ := μ.completion) (fun j : Fin m =>
          {ω : NullMeasurableSpace Ω μ | ε / 2 < |F n ω j - G n ω j|})
        rw [tsum_fintype] at hu
        exact hu


local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

private theorem direct_vector_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ i, IsTwoSidedBrownianReal (W i) μ) (hind : iIndepFun W μ)
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {m : ℕ} (z : Fin m → brownianPhysicalRectangle R a b c d)
    (hlim : TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W
        (fun j => brownianRectanglePoint R a b c d hbc (z j)) (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (brownianRectanglePoint R a b c d hbc (z j)))
      (fun _ => μ.completion) P.toMeasure) :
    TendstoInDistribution
      (fun n (ω : NullMeasurableSpace Ω μ) => fun j => brownianSequenceField
        R a b c d hR hab hbc hcd W (φ n - brownianSequenceStart R a b c d hR hab hbc hcd) ω (z j))
      atTop (fun g : C(X, ℝ) => fun j => g (brownianRectanglePoint R a b c d hbc (z j)))
      (fun _ => μ.completion) P.toMeasure := by
  -- The coordinate union bound remains valid along the original subsequence.
  have hd := (direct_vector_tendstoInMeasure μ W hW hind R a b c d hR hab hbc hcd z).comp
    hφ.tendsto_atTop
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlim hd
  -- Each direct interpolant is measurable on the completed source.
  intro n
  apply Measurable.aemeasurable
  apply Measurable.of_eval
  intro j
  exact (continuous_eval_const (z j)).measurable.comp
    (measurable_brownianSequenceField R a b c d hR hab hbc hcd μ W hW _)


/-- The global law in `brownian_continuum_finite_distributions_subseq` inherits
one thirtieth increment moment constant on each strict-time physical rectangle,
by `brownianSequenceField_uniform_thirtieth_moment` and Portmanteau (DOV §11). -/
theorem brownian_continuum_limit_compact_increment_moment
    (R a b c d : ℝ) (hR : 0 ≤ R) (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ)),
      (∀ i, IsTwoSidedBrownianReal (W i) μ) → iIndepFun W μ →
      ∀ (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ →
      (∀ (m : ℕ) (z : Fin m → X), TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure) →
      ∀ p q : brownianPhysicalRectangle R a b c d,
        ∫⁻ g, ENNReal.ofReal (dist (g (brownianRectanglePoint R a b c d hbc p))
          (g (brownianRectanglePoint R a b c d hbc q)) ^ (30 : ℝ)) ∂P.toMeasure ≤
          ENNReal.ofReal (A * dist p q ^ ((30 : ℝ) / 6)) := by
  -- Select the single mesh constant before the law and the points.
  obtain ⟨A, hA, hmesh⟩ := brownianSequenceField_uniform_thirtieth_moment R a b c d hR hab hbc hcd
  refine ⟨A, hA, ?_⟩
  intro Ω _ μ _ W hW hind P φ hφ hfd p q
  let z : Fin 2 → brownianPhysicalRectangle R a b c d := ![p, q]
  let V := fun n (ω : NullMeasurableSpace Ω μ) j => brownianSequenceField
    R a b c d hR hab hbc hcd W (φ n - brownianSequenceStart R a b c d hR hab hbc hcd) ω (z j)
  let Z := fun (g : C(X, ℝ)) j => g (brownianRectanglePoint R a b c d hbc (z j))
  have ht : TendstoInDistribution V atTop Z (fun _ => μ.completion) P.toMeasure :=
    direct_vector_limit μ W hW hind R a b c d hR hab hbc hcd P φ hφ z (hfd 2 _)
  let f : (Fin 2 → ℝ) → ℝ := fun v => dist (v 0) (v 1) ^ (30 : ℝ)
  have hf : Continuous f := by
    have hpow : Continuous (fun v : Fin 2 → ℝ => dist (v 0) (v 1) ^ (30 : ℕ)) :=
      ((continuous_apply 0).dist (continuous_apply 1)).pow 30
    convert hpow using 1
    ext v
    norm_num [f, Real.rpow_natCast]
  have hf0 : 0 ≤ f := fun v => Real.rpow_nonneg dist_nonneg _
  let Q : ℕ → ProbabilityMeasure (Fin 2 → ℝ) := fun n => ⟨μ.completion.map (V n), inferInstance⟩
  let L : ProbabilityMeasure (Fin 2 → ℝ) := ⟨P.toMeasure.map Z, inferInstance⟩
  have hQ : Tendsto Q atTop (𝓝 L) := ht.tendsto
  -- Transfer the common mesh estimate through the two finite evaluation maps.
  have hb : ∀ n, ∫⁻ v, ENNReal.ofReal (f v) ∂(Q n : Measure (Fin 2 → ℝ)) ≤
      ENNReal.ofReal (A * dist p q ^ ((30 : ℝ) / 6)) := by
    intro n
    change (∫⁻ v, ENNReal.ofReal (f v) ∂μ.completion.map (V n)) ≤ _
    rw [lintegral_map' (hf.measurable.ennreal_ofReal.aemeasurable) (ht.forall_aemeasurable n)]
    have h := hmesh μ W hW hind (φ n - brownianSequenceStart R a b c d hR hab hbc hcd) p q
    change (∫⁻ g, ENNReal.ofReal (f (fun j => g (z j))) ∂μ.completion.map
      (fun ω : NullMeasurableSpace Ω μ => brownianSequenceField R a b c d hR hab hbc hcd W
        (φ n - brownianSequenceStart R a b c d hR hab hbc hcd) ω)) ≤ _ at h
    have hm : Measurable (fun ω : NullMeasurableSpace Ω μ =>
        brownianSequenceField R a b c d hR hab hbc hcd W
          (φ n - brownianSequenceStart R a b c d hR hab hbc hcd) ω) :=
      measurable_brownianSequenceField R a b c d hR hab hbc hcd μ W hW _
    have hmap := lintegral_map (μ := μ.completion) ((hf.measurable.ennreal_ofReal.comp
      (continuous_pi fun j => continuous_eval_const (z j)).measurable))
      hm
    exact hmap.symm.le.trans h
  -- Portmanteau gives the limit integral bound, with no change to its constant.
  have h := weak_limit_lintegral_bound Q L hQ f hf hf0 _ hb
  change (∫⁻ v, ENNReal.ofReal (f v) ∂P.toMeasure.map Z) ≤ _ at h
  rw [lintegral_map' hf.measurable.ennreal_ofReal.aemeasurable ht.aemeasurable_limit] at h
  simpa only [f, Z, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    using h

end PathLaws.DL
