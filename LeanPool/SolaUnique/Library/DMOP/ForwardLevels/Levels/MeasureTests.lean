/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Levels.RampTests

/-!
# Signed measures and the inner level ramps

Smooth tests detect measure positivity and equality. Inner and odd ramps
prepare the tests for the measure at a fixed height.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.DMOP

open scoped ZeroAtInfty NNReal CompactlySupported BoundedContinuousFunction

/-! ### Measures from smooth tests -/

/-- A bounded continuous function on the carrier is integrable against every finite signed
measure, and its signed integral against `P - N` is the difference of the integrals. -/
theorem DL1_integral_jordan {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N]
    {f : X → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (P.toSignedMeasure - N.toSignedMeasure).Integrable f ∧
      ∫ᵛ x, f x ∂<•(P.toSignedMeasure - N.toSignedMeasure) = ∫ x, f x ∂P - ∫ x, f x ∂N := by
  have hiP : (P.toSignedMeasure).Integrable f := by
    change Integrable f P.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hiN : (N.toSignedMeasure).Integrable f := by
    change Integrable f N.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const C).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  refine ⟨hiP.sub_vectorMeasure hiN, ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure hiP hiN, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

/-- A finite signed measure on the carrier `Ω` whose integral is nonnegative against every
nonnegative smooth test is nonnegative: on a compact subset `K` of a Hahn carrier of the negative
part, a continuous cutoff `g` (Urysohn) supported where the positive part is small is uniformly
approximated by squares `φ²` of smooth tests (`φ ≈ √g`, density of smooth tests). -/
theorem DL1_nonneg_of_tests {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (s : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•s)
    (E : Set ↥(Problem.dirichlet.carrier Ω)) (hE : MeasurableSet E) : 0 ≤ s E := by
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  set P := s.toJordanDecomposition.posPart with hP
  set N := s.toJordanDecomposition.negPart with hN
  have hs : s = P.toSignedMeasure - N.toSignedMeasure :=
    s.toSignedMeasure_toJordanDecomposition.symm
  obtain ⟨S, hSm, hPS, hNS⟩ := s.toJordanDecomposition.mutuallySingular
  -- the negative part vanishes
  have hN0 : N Set.univ = 0 := by
    by_contra hne
    have hNS' : N S = N Set.univ := by
      rw [← measure_add_measure_compl hSm, hNS, add_zero]
    have hpos : 0 < N S := by rw [hNS']; exact pos_iff_ne_zero.2 hne
    obtain ⟨K, hKS, hK, hNK⟩ := hSm.exists_lt_isCompact_of_ne_top (measure_ne_top N S) hpos
    set r := N.real K with hr
    have hr0 : 0 < r := by
      rw [hr, measureReal_def]
      exact ENNReal.toReal_pos hNK.ne' (measure_ne_top N K)
    have hPK : P K = 0 := measure_mono_null hKS hPS
    obtain ⟨O, hKO, hO, hPO⟩ := Set.exists_isOpen_lt_of_lt K (ENNReal.ofReal (r / 4))
      (by rw [hPK]; exact ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨g, hg1, hgc, hgO, hg01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
    have hgn : ∀ x, 0 ≤ g x := fun x => (hg01 x).1
    have hg1' : ∀ x, g x ≤ 1 := fun x => (hg01 x).2
    -- `√g` as an element of `C₀`
    have hgcs : HasCompactSupport g := hgc
    let r0 : C₀(↥(Problem.dirichlet.carrier Ω), ℝ) :=
      { toFun := fun x => √(g x)
        continuous_toFun := g.continuous.sqrt
        zero_at_infty' := by
          have := (Real.continuous_sqrt.tendsto 0).comp hgcs.is_zero_at_infty
          rw [Real.sqrt_zero] at this
          exact this }
    set M := P.real Set.univ + N.real Set.univ with hM
    have hM0 : 0 ≤ M := by positivity
    set δ := min 1 (r / (6 * (M + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδr : δ * (M + 1) ≤ r / 6 := by
      have := min_le_right 1 (r / (6 * (M + 1)))
      rw [← hδ] at this
      calc δ * (M + 1) ≤ r / (6 * (M + 1)) * (M + 1) := by gcongr
        _ = r / 6 := by field_simp
    obtain ⟨f, hfb, hfA⟩ := Metric.dense_iff.1 (dense_smooth_testSpace Problem.dirichlet Ω hΩ)
      r0 δ hδ0
    obtain ⟨φ, hφ, hφx⟩ := DL1_span_tests hΩ f hfA
    have hφd : ∀ x : ↥(Problem.dirichlet.carrier Ω), |φ x - √(g x)| ≤ δ := by
      intro x
      have hd : dist f r0 < δ := hfb
      rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] at hd
      have := (BoundedContinuousFunction.dist_coe_le_dist x).trans hd.le
      rw [Real.dist_eq] at this
      rw [← hφx]
      exact this
    -- the test `φ²`
    have hψ : 0 ≤ ∫ᵛ x, (φ (x : Fin n → ℝ) * φ x) ∂<•s :=
      h (fun x => φ x * φ x) (hφ.1.mul hφ.1) (hφ.2.1.mul_right)
        (tsupport_mul_subset_left.trans hφ.2.2) fun x => mul_self_nonneg _
    have hdiff : ∀ x : ↥(Problem.dirichlet.carrier Ω), |φ x * φ x - g x| ≤ 3 * δ := by
      intro x
      have h1 := hφd x
      have hsq : √(g x) * √(g x) = g x := Real.mul_self_sqrt (hgn x)
      have hs1 : √(g x) ≤ 1 := Real.sqrt_le_one.mpr (hg1' x)
      have hs0 : 0 ≤ √(g x) := Real.sqrt_nonneg _
      have e : φ x * φ x - g x = (φ x - √(g x)) * (φ x - √(g x)) + 2 * √(g x) *
          (φ x - √(g x)) := by linear_combination hsq
      rw [e]
      calc |(φ x - √(g x)) * (φ x - √(g x)) + 2 * √(g x) * (φ x - √(g x))|
          ≤ |φ x - √(g x)| * |φ x - √(g x)| + 2 * √(g x) * |φ x - √(g x)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg hs0]
        _ ≤ δ * δ + 2 * 1 * δ := by gcongr
        _ ≤ 3 * δ := by nlinarith
    have hφc : Continuous fun x : ↥(Problem.dirichlet.carrier Ω) => φ x * φ x :=
      (hφ.1.continuous.comp continuous_subtype_val).mul
        (hφ.1.continuous.comp continuous_subtype_val)
    have hgb : ∀ x, |g x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hgn x], hg1' x⟩
    have hψb : ∀ x : ↥(Problem.dirichlet.carrier Ω), |φ x * φ x| ≤ 1 + 3 * δ := fun x => by
      have := hdiff x
      have h2 := abs_sub_abs_le_abs_sub (φ x * φ x) (g x)
      linarith [hgb x]
    obtain ⟨-, hJ⟩ := DL1_integral_jordan P N hφc hψb
    rw [← hs] at hJ
    rw [hJ] at hψ
    have hiP : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x * φ x) P :=
      (integrable_const (1 + 3 * δ)).mono' hφc.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψb x)
    have hiN : Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x * φ x) N :=
      (integrable_const (1 + 3 * δ)).mono' hφc.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hψb x)
    -- upper bound against `P`: `φ² ≤ 1_O + 3δ`
    have hup : ∫ x, φ x * φ x ∂P ≤ P.real O + 3 * δ * P.real Set.univ := by
      have hbd : ∀ x : ↥(Problem.dirichlet.carrier Ω),
          φ x * φ x ≤ O.indicator (fun _ => (1 : ℝ)) x + 3 * δ := by
        intro x
        have h1 := (abs_le.1 (hdiff x)).2
        by_cases hx : x ∈ O
        · rw [Set.indicator_of_mem hx]
          linarith [hg1' x]
        · rw [Set.indicator_of_notMem hx]
          have : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hgO h'))
          linarith
      calc ∫ x, φ x * φ x ∂P ≤ ∫ x, (O.indicator (fun _ => (1 : ℝ)) x + 3 * δ) ∂P :=
            integral_mono hiP ((integrable_const (1 : ℝ)).indicator hO.measurableSet |>.add
              (integrable_const _)) hbd
        _ = P.real O + 3 * δ * P.real Set.univ := by
            rw [integral_add ((integrable_const (1 : ℝ)).indicator hO.measurableSet)
              (integrable_const _), integral_indicator_const _ hO.measurableSet,
              integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    -- lower bound against `N`: `φ² ≥ 1_K - 3δ`
    have hlow : N.real K - 3 * δ * N.real Set.univ ≤ ∫ x, φ x * φ x ∂N := by
      have hbd : ∀ x : ↥(Problem.dirichlet.carrier Ω),
          K.indicator (fun _ => (1 : ℝ)) x - 3 * δ ≤ φ x * φ x := by
        intro x
        have h1 := (abs_le.1 (hdiff x)).1
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          have : g x = 1 := hg1 hx
          linarith
        · rw [Set.indicator_of_notMem hx]
          linarith [hgn x]
      calc N.real K - 3 * δ * N.real Set.univ =
            ∫ x, (K.indicator (fun _ => (1 : ℝ)) x - 3 * δ) ∂N := by
            rw [integral_sub ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
              (integrable_const _), integral_indicator_const _ hK.measurableSet,
              integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
        _ ≤ ∫ x, φ x * φ x ∂N :=
            integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet |>.sub
              (integrable_const _)) hiN hbd
    have hPO' : P.real O ≤ r / 4 := by
      rw [measureReal_def]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPO.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hMe : 3 * δ * P.real Set.univ + 3 * δ * N.real Set.univ ≤ r / 2 := by
      have : 3 * δ * P.real Set.univ + 3 * δ * N.real Set.univ = 3 * (δ * M) := by
        rw [hM]; ring
      rw [this]
      nlinarith
    linarith
  -- conclusion
  have hNE : N E = 0 := measure_mono_null (Set.subset_univ E) hN0
  rw [hs, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE, measureReal_def N E, hNE, ENNReal.toReal_zero,
    sub_zero]
  exact measureReal_nonneg

/-- Two finite signed measures on the carrier `Ω` with the same integrals against the smooth tests
are equal by uniqueness in Riesz representation and density of smooth tests. -/
theorem DL1_ext_of_tests {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (s t : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (h : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•s = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•t) : s = t := by
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) :=
    show LocallyCompactSpace ↥(Ω : Set (Fin n → ℝ)) from Ω.isOpen.locallyCompactSpace
  have hint : ∀ f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ), s.Integrable f := fun f => by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact f.toBCF.integrable s.totalVariation
  let T : smoothTestSubmodule Problem.dirichlet Ω hΩ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ᵛ x, (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) x ∂<•s
      map_add' := fun f g => by
        simp only [Submodule.coe_add, add_apply]
        exact VectorMeasure.integral_fun_add (hint _) (hint _)
      map_smul' := fun c f => by
        simp only [Submodule.coe_smul, smul_apply, RingHom.id_apply]
        exact VectorMeasure.integral_fun_smul _ _ c _ }
  have : IsFiniteMeasure s.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hT : ∀ f, |T f| ≤ ((s.variation.real Set.univ).toNNReal : ℝ) *
      ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ := by
    intro f
    rw [Real.coe_toNNReal _ measureReal_nonneg, ← Real.norm_eq_abs]
    calc ‖T f‖ ≤ ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ *
          ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip‖ *
          s.variation.real Set.univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm
              (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)).toBCF x)
      _ ≤ ‖(f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))‖ * 1 * s.variation.real Set.univ := by
          gcongr
      _ = _ := by ring
  obtain ⟨s₀, -, -, huniq⟩ := Radon.existsUnique_of_dense_tests _
    (dense_smooth_testSpace Problem.dirichlet Ω hΩ) T _ hT
  have key : ∀ r : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•r = ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•s) → r = s₀ := by
    intro r hr
    refine huniq r fun f => ?_
    obtain ⟨φ, hφ, hφx⟩ := DL1_span_tests hΩ _ f.2
    have e : (fun x : ↥(Problem.dirichlet.carrier Ω) =>
        (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) x) =
        fun x : ↥(Problem.dirichlet.carrier Ω) => φ x :=
      funext hφx
    change ∫ᵛ x, (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) x ∂<•r =
      ∫ᵛ x, (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ)) x ∂<•s
    rw [e]
    exact hr φ hφ.1 hφ.2.1 hφ.2.2
  rw [key s (fun _ _ _ _ => rfl), key t (fun φ h1 h2 h3 => (h φ h1 h2 h3).symm)]

/-! ### The inner and odd ramps at a height `k` -/

/-- The inner ramp: `1` on `[-(k - ε), k - ε]`, `0` off `(-k, k)`, linear in between. -/
@[expose] noncomputable def DL1_inner (k ε t : ℝ) : ℝ :=
  1 - DL1_cut (k - ε) k t - DL1_cut (k - ε) k (-t)

/-- The odd ramp `(T_k - T_{k - ε}) / ε`. -/
@[expose] noncomputable def DL1_odd (k ε t : ℝ) : ℝ :=
  DL1_cut (k - ε) k t - DL1_cut (k - ε) k (-t)

theorem DL1_cut_neg_of_nonneg {k ε t : ℝ} (hε : 0 < ε) (hεk : ε < k) (ht : 0 ≤ t) :
    DL1_cut (k - ε) k (-t) = 0 :=
  DL1_cut_of_le (by linarith) (by linarith)

theorem DL1_inner_nonneg {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k) (t : ℝ) : 0 ≤ DL1_inner k ε t := by
  unfold DL1_inner
  rcases le_total 0 t with ht | ht
  · rw [DL1_cut_neg_of_nonneg hε hεk ht]
    linarith [DL1_cut_le_one (k - ε) k t]
  · rw [DL1_cut_of_le (a := k - ε) (by linarith) (by linarith : t ≤ k - ε)]
    linarith [DL1_cut_le_one (k - ε) k (-t)]

theorem DL1_inner_le_one {k ε : ℝ} (t : ℝ) : DL1_inner k ε t ≤ 1 := by
  unfold DL1_inner
  linarith [DL1_cut_nonneg (k - ε) k t, DL1_cut_nonneg (k - ε) k (-t)]

theorem DL1_abs_odd_le {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k) (t : ℝ) : |DL1_odd k ε t| ≤ 1 := by
  unfold DL1_odd
  rcases le_total 0 t with ht | ht
  · rw [DL1_cut_neg_of_nonneg hε hεk ht, sub_zero, abs_of_nonneg (DL1_cut_nonneg _ _ _)]
    exact DL1_cut_le_one _ _ _
  · rw [DL1_cut_of_le (a := k - ε) (by linarith) (by linarith : t ≤ k - ε), zero_sub, abs_neg,
      abs_of_nonneg (DL1_cut_nonneg _ _ _)]
    exact DL1_cut_le_one _ _ _

theorem DL1_inner_of_ge {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k) {t : ℝ} (ht : k ≤ |t|) :
    DL1_inner k ε t = 0 := by
  unfold DL1_inner
  rcases le_abs'.1 ht with h | h
  · rw [DL1_cut_of_le (a := k - ε) (by linarith) (by linarith : t ≤ k - ε),
      DL1_cut_of_ge (a := k - ε) (by linarith) (by linarith : k ≤ -t)]
    ring
  · rw [DL1_cut_of_ge (a := k - ε) (by linarith) h,
      DL1_cut_of_le (a := k - ε) (by linarith) (by linarith : -t ≤ k - ε)]
    ring

theorem DL1_inner_of_le {k ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : |t| ≤ k - ε) :
    DL1_inner k ε t = 1 := by
  unfold DL1_inner
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [DL1_cut_of_le (a := k - ε) (by linarith) h2,
    DL1_cut_of_le (a := k - ε) (by linarith) (by linarith : -t ≤ k - ε)]
  ring

theorem DL1_lipschitz_inner {k ε : ℝ} (hε : 0 < ε) :
    ∃ K : NNReal, LipschitzWith K (DL1_inner k ε) := by
  have hc := DL1_lipschitz_cut (a := k - ε) (b := k) (by linarith)
  have hn : LipschitzWith 1 (fun t : ℝ => -t) := LipschitzWith.id.neg
  exact ⟨_, ((LipschitzWith.const (1 : ℝ)).sub hc).sub (hc.comp hn)⟩

theorem DL1_lipschitz_odd {k ε : ℝ} (hε : 0 < ε) :
    ∃ K : NNReal, LipschitzWith K (DL1_odd k ε) := by
  have hc := DL1_lipschitz_cut (a := k - ε) (b := k) (by linarith)
  have hn : LipschitzWith 1 (fun t : ℝ => -t) := LipschitzWith.id.neg
  exact ⟨_, hc.sub (hc.comp hn)⟩

/-- The derivatives of the inner and odd ramps off their kinks. -/
theorem DL1_hasDerivAt_inner_odd {k ε t : ℝ} (hε : 0 < ε) (h1 : t ≠ k - ε) (h2 : t ≠ k)
    (h3 : -t ≠ k - ε) (h4 : -t ≠ k) :
    HasDerivAt (DL1_inner k ε) (-(if k - ε < t ∧ t < k then (k - (k - ε))⁻¹ else 0) +
      (if k - ε < -t ∧ -t < k then (k - (k - ε))⁻¹ else 0)) t ∧
    HasDerivAt (DL1_odd k ε) ((if k - ε < t ∧ t < k then (k - (k - ε))⁻¹ else 0) +
      (if k - ε < -t ∧ -t < k then (k - (k - ε))⁻¹ else 0)) t := by
  have hab : k - ε < k := by linarith
  have hA := DL1_hasDerivAt_cut hab h1 h2
  have hB := (DL1_hasDerivAt_cut hab h3 h4).comp t (hasDerivAt_neg t)
  constructor
  · have := ((hasDerivAt_const t (1 : ℝ)).sub hA).sub hB
    convert this using 1
    · rfl
    · ring
  · have := hA.sub hB
    convert this using 1
    · rfl
    · ring

/-- `|h_ε'| ≤ s_ε'` off the kinks: the derivative of the inner ramp is dominated by that of the
odd ramp. -/
theorem DL1_deriv_inner_le {k ε t : ℝ} (hε : 0 < ε) (h1 : t ≠ k - ε) (h2 : t ≠ k)
    (h3 : -t ≠ k - ε) (h4 : -t ≠ k) :
    |deriv (DL1_inner k ε) t| ≤ deriv (DL1_odd k ε) t := by
  obtain ⟨hA, hB⟩ := DL1_hasDerivAt_inner_odd hε h1 h2 h3 h4
  rw [hA.deriv, hB.deriv]
  have hc0 : (0 : ℝ) ≤ (k - (k - ε))⁻¹ := inv_nonneg.2 (by linarith)
  have e1 : (0 : ℝ) ≤ if k - ε < t ∧ t < k then (k - (k - ε))⁻¹ else 0 := by
    split_ifs
    exacts [hc0, le_rfl]
  have e2 : (0 : ℝ) ≤ if k - ε < -t ∧ -t < k then (k - (k - ε))⁻¹ else 0 := by
    split_ifs
    exacts [hc0, le_rfl]
  rw [abs_le]
  constructor <;> linarith

/-- The odd ramp of the truncation is the scaled difference of truncations. -/
theorem DL1_odd_trunc {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k) (hk : 0 < k) (hkε : 0 < k - ε)
    (t : ℝ) : DL1_odd k ε (trunc k hk t) = (trunc k hk t - trunc (k - ε) hkε t) / ε := by
  have hab : k - ε < k := by linarith
  unfold DL1_odd trunc
  rcases le_total k t with h | h
  · rw [min_eq_right h, max_eq_right (by linarith), min_eq_right (by linarith : k - ε ≤ t),
      max_eq_right (by linarith), DL1_cut_of_ge hab le_rfl,
      DL1_cut_of_le hab (by linarith : -k ≤ k - ε)]
    field_simp
    ring
  rw [min_eq_left h]
  rcases le_total (-k) t with h' | h'
  · rw [max_eq_right h']
    rcases le_total (k - ε) t with h'' | h''
    · rw [min_eq_right h'', max_eq_right (by linarith), DL1_cut_mid hab h'' h,
        DL1_cut_of_le hab (by linarith : -t ≤ k - ε)]
      field_simp
      ring
    rw [min_eq_left h'']
    rcases le_total (-(k - ε)) t with h3 | h3
    · rw [max_eq_right h3, DL1_cut_of_le hab h'', DL1_cut_of_le hab (by linarith : -t ≤ k - ε)]
      ring
    · rw [max_eq_left h3, DL1_cut_of_le hab h'', DL1_cut_mid hab (by linarith) (by linarith)]
      field_simp
      ring
  · rw [max_eq_left h', min_eq_left (by linarith : t ≤ k - ε), max_eq_left (by linarith),
      DL1_cut_of_le hab (by linarith : -k ≤ k - ε), DL1_cut_of_ge hab (by linarith : k ≤ -(-k))]
    field_simp
    ring

end PLaplace.DMOP
