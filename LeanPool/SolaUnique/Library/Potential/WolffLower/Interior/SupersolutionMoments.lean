/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.NegativeMoser
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.PositiveMoser

/-!
# Moments of supersolutions on balls

Restriction and shifts preserve the supersolution inequality. A finite
ball cover combines the weak Harnack estimates into the required moment bound.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

open scoped ContDiff Pointwise

/-- For `2 < p < n`, the exponent `1` lies below `n(p-1)/(n-1)`. -/
theorem WI2_one_lt_exponent {n : ℕ} {p : ℝ} (hp : 2 < p) (hpn : p < (n : ℝ)) :
    (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [lt_div_iff₀ hn1]
  nlinarith

/-- A coordinate of an integrable vector field is integrable. -/
theorem WI2_integrable_coord {n : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → (Fin n → ℝ)} (hG : Integrable G μ) (i : Fin n) :
    Integrable (fun x => G x i) μ :=
  hG.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hG.1)
    (ae_of_all _ fun x => norm_le_pi_norm (G x) i)

/-- A function in `L¹_loc(U)` (in the sense of `MemLpLoc`) is locally integrable on `U`. -/
theorem WI2_locallyIntegrableOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {U : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → F}
    (hf : MemLpLoc U 1 le_rfl f) : LocallyIntegrableOn f (U : Set (Fin n → ℝ)) volume := by
  intro y hy
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 U.isOpen y hy
  have hcl : closure (Metric.ball y (ε / 2)) ⊆ (U : Set (Fin n → ℝ)) :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεU)
  have hcpt : IsCompact (closure (Metric.ball y (ε / 2))) :=
    (isCompact_closedBall y (ε / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have h1 := hf ⟨Metric.ball y (ε / 2), Metric.isOpen_ball⟩ hcpt hcl
  rw [ENNReal.ofReal_one] at h1
  exact ⟨Metric.ball y (ε / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by linarith)),
    memLp_one_iff_integrable.1 h1⟩

/-- Two weak gradients in `L¹_loc(U)` of the same function agree a.e. on `U`. -/
theorem WI2_ae_eq_of_hasWeakGradient {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : HasWeakGradient U f G) (hG' : HasWeakGradient U f G')
    (hGl : MemLpLoc U 1 le_rfl G) (hG'l : MemLpLoc U 1 le_rfl G') :
    G =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] G' := by
  have hi : ∀ i : Fin n, ∀ᵐ y ∂volume, y ∈ (U : Set (Fin n → ℝ)) → G y i - G' y i = 0 := by
    intro i
    have hc : ∀ H : (Fin n → ℝ) → (Fin n → ℝ), MemLpLoc U 1 le_rfl H →
        LocallyIntegrableOn (fun y => H y i) (U : Set (Fin n → ℝ)) volume := by
      intro H hH y hy
      obtain ⟨s, hs, hint⟩ := WI2_locallyIntegrableOn hH y hy
      exact ⟨s, hs, WI2_integrable_coord hint i⟩
    refine U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hc G hGl).sub (hc G' hG'l))
      fun g hg hgc hgU => ?_
    obtain ⟨-, h1, h2⟩ := hG i g hg hgc hgU
    obtain ⟨-, h1', h2'⟩ := hG' i g hg hgc hgU
    have hz : ∀ y, y ∉ (U : Set (Fin n → ℝ)) → g y • (G y i - G' y i) = 0 := fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgU h)), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    have he : (fun y => g y • (G y i - G' y i)) = fun y => G y i * g y - G' y i * g y := by
      funext y
      rw [smul_eq_mul]
      ring
    rw [he, integral_sub h1 h1']
    linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
  filter_upwards [ae_all_iff.2 hi] with y hy hyU
  funext i
  exact sub_eq_zero.1 (hy i hyU)

/-- If `u` is finite a.e. on `U`, its essential infimum on a ball inside `U` is not `⊤`. -/
theorem WI2_essInf_ne_top {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)}
    {u : (Fin n → ℝ) → EReal}
    (hfin : ∀ᵐ y ∂(volume.restrict (U : Set (Fin n → ℝ))), u y ≠ ⊥ ∧ u y ≠ ⊤)
    {x : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (hsub : (euclidBall x s : Set (Fin n → ℝ)) ⊆ (U : Set (Fin n → ℝ))) :
    essInf u (volume.restrict (euclidBall x s : Set (Fin n → ℝ))) ≠ ⊤ := by
  intro htop
  have h1 : ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))),
      essInf u (volume.restrict (euclidBall x s : Set (Fin n → ℝ))) ≤ u y := ae_essInf_le
  have h2 : ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), u y ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub (hfin.mono fun y hy => hy.2)
  have h3 : ∀ᵐ y ∂(volume.restrict (euclidBall x s : Set (Fin n → ℝ))), False := by
    filter_upwards [h1, h2] with y hy1 hy2
    rw [htop, top_le_iff] at hy1
    exact hy2 hy1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h3
  have hx : x ∈ (euclidBall x s : Set (Fin n → ℝ)) := by
    change len (x - x) < s
    simp [len, dot, hs]
  exact (euclidBall x s).isOpen.measure_ne_zero volume ⟨x, hx⟩ h3

/-- Lebesgue measure of a ball of the frozen length scales like `s^n`. -/
theorem WI2_volume_euclidBall {n : ℕ} (y : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    volume (euclidBall y s : Set (Fin n → ℝ)) =
      ENNReal.ofReal (s ^ n) * volume (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) := by
  have hset : (euclidBall y s : Set (Fin n → ℝ)) =
      (fun w => -y + w) ⁻¹' (s • (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))) := by
    ext w
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    change len (w - y) < s ↔ len (s⁻¹ • (-y + w) - 0) < 1
    rw [sub_zero, PLaplace.len_smul, abs_inv, abs_of_pos hs, neg_add_eq_sub, inv_mul_lt_iff₀ hs,
      mul_one]
  rw [hset, measure_preimage_add, Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_pos (pow_pos hs n)]

/-- The integral of a function that is nonnegative a.e. on each of finitely many measurable sets
is at most the sum of its integrals over the sets. -/
theorem WI2_setIntegral_biUnion_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i)) (f : α → ℝ)
    (hf0 : ∀ i ∈ t, 0 ≤ᵐ[μ.restrict (S i)] f) (hfi : ∀ i ∈ t, IntegrableOn f (S i) μ) :
    ∫ x in ⋃ i ∈ t, S i, f x ∂μ ≤ ∑ i ∈ t, ∫ x in S i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.set_biUnion_insert]
    have hU : MeasurableSet (⋃ i ∈ t, S i) := Finset.measurableSet_biUnion t fun i _ => hS i
    have hUi : IntegrableOn f (⋃ i ∈ t, S i) μ :=
      integrableOn_finset_iUnion.2 fun i hi => hfi i (Finset.mem_insert_of_mem hi)
    rw [← Set.union_sdiff_self, setIntegral_union Set.disjoint_sdiff_right (hU.diff (hS a))
      (hfi a (Finset.mem_insert_self a t)) (hUi.mono_set Set.sdiff_subset)]
    refine add_le_add le_rfl ((setIntegral_mono_set hUi ?_ ?_).trans
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        fun i hi => hfi i (Finset.mem_insert_of_mem hi)))
    · rw [Filter.EventuallyLE, ae_restrict_iff' hU]
      have h : ∀ i ∈ t, ∀ᵐ x ∂μ, x ∈ S i → 0 ≤ f x := fun i hi =>
        (ae_restrict_iff' (hS i)).1 (hf0 i (Finset.mem_insert_of_mem hi))
      filter_upwards [(ae_ball_iff t.countable_toSet).2 h] with x hx hxU
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxU
      exact hx i hi hxi
    · exact Filter.Eventually.of_forall fun x hx => hx.1

/-- For `c > 1`, a fixed smooth cutoff on `ℝⁿ`: `0 ≤ η₀ ≤ 1`, `η₀ = 1` on the closed unit ball,
`η₀ = 0` outside the ball of radius `c`, with a bound `M` on the length of its gradient. -/
theorem WI2_exists_unit_cutoff (n : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ η₀ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η₀ ∧ (∀ z, 0 ≤ η₀ z ∧ η₀ z ≤ 1) ∧
      (∀ z, len z ≤ 1 → η₀ z = 1) ∧ (∀ z, η₀ z ≠ 0 → len z < c) ∧ HasCompactSupport η₀ ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z, len (fun i => fderiv ℝ η₀ z (Pi.single i 1)) ≤ M := by
  have hlc : Continuous (len : (Fin n → ℝ) → ℝ) := PLaplace.continuous_len
  obtain ⟨η₀, hs, hr, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_lt hlc continuous_const : IsOpen {z : Fin n → ℝ | len z < c})
    (isClosed_le hlc continuous_const : IsClosed {z : Fin n → ℝ | len z ≤ 1})
    (fun z (hz : len z ≤ 1) => (lt_of_le_of_lt hz hc : len z < c))
  have hne : ∀ z, η₀ z ≠ 0 → len z < c := fun z hz => by
    have h : z ∈ Function.support η₀ := hz
    rw [hsupp] at h
    exact h
  have hcs : HasCompactSupport η₀ := by
    refine (PLaplace.isCompact_euclidClosedBall 0 c).of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal (fun z hz => ?_)
      (isClosed_le (hlc.comp (continuous_id.sub continuous_const)) continuous_const)
    change len (z - 0) ≤ c
    rw [sub_zero]
    exact (hne z hz).le
  have hDc : Continuous (fun z => len (fun i => fderiv ℝ η₀ z (Pi.single i 1))) :=
    hlc.comp (continuous_pi fun i => (hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hDs : HasCompactSupport (fun z => len (fun i => fderiv ℝ η₀ z (Pi.single i 1))) := by
    refine HasCompactSupport.intro hcs fun z hz => ?_
    have h0 : (fun i => fderiv ℝ η₀ z (Pi.single i 1)) = 0 := by
      funext i
      exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ η₀ z (Pi.single i 1))
        (fun h => hz (tsupport_fderiv_apply_subset ℝ _ h))
    rw [h0]
    simp [len, dot]
  obtain ⟨M, hM⟩ := hDc.bounded_above_of_compact_support hDs
  refine ⟨η₀, hs, fun z => hr ⟨z, rfl⟩, fun z hz => (h1 z).1 hz, hne, hcs, max M 0,
    le_max_right _ _, fun z => ?_⟩
  have h := hM z
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _))

/-- The gradient of the rescaled cutoff `y ↦ η₀((y - x)/r)`. -/
theorem WI2_fderiv_scaled {n : ℕ} {η₀ : (Fin n → ℝ) → ℝ} (hs : ContDiff ℝ ∞ η₀)
    (x : Fin n → ℝ) (r : ℝ) (y : Fin n → ℝ) :
    (fun i => fderiv ℝ (fun y => η₀ (r⁻¹ • (y - x))) y (Pi.single i 1)) =
      r⁻¹ • (fun i => fderiv ℝ η₀ (r⁻¹ • (y - x)) (Pi.single i 1)) := by
  have hA : HasFDerivAt (fun y : Fin n → ℝ => r⁻¹ • (y - x))
      (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) y :=
    ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹
  have h : HasFDerivAt (fun y => η₀ (r⁻¹ • (y - x)))
      ((fderiv ℝ η₀ (r⁻¹ • (y - x))).comp (r⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ))) y :=
    ((hs.differentiable (by simp)) (r⁻¹ • (y - x))).hasFDerivAt.comp y hA
  funext i
  rw [h.fderiv]
  simp

/-- A function in `L^p_loc(U)`, `p ≥ 1`, is in `L¹_loc(U)`. -/
theorem WI2_memLpLoc_one {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {U : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} (hp : 1 ≤ p) {f : (Fin n → ℝ) → F}
    (h : MemLpLoc U p hp f) : MemLpLoc U 1 le_rfl f := by
  intro V hV hVU
  have hfin : volume (V : Set (Fin n → ℝ)) < ⊤ :=
    (measure_mono subset_closure).trans_lt hV.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (V : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  exact (h V hV hVU).mono_exponent (ENNReal.ofReal_le_ofReal hp)

/-- The essential infimum commutes with capping at a constant. -/
theorem WI2_essInf_min {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    (f : α → EReal) (k : EReal) :
    essInf (fun y => min (f y) k) μ = min (essInf f μ) k := by
  apply le_antisymm
  · refine le_min (essInf_mono_ae (ae_of_all _ fun y => min_le_left _ _)) ?_
    calc essInf (fun y => min (f y) k) μ ≤ essInf (fun _ => k) μ :=
          essInf_mono_ae (ae_of_all _ fun y => min_le_right _ _)
      _ = k := essInf_const k hμ
  · refine le_essInf_of_ae_le _ ?_
    filter_upwards [ae_essInf_le (μ := μ) (f := f)] with y hy
    exact min_le_min_right k hy

/-- Raising the growth constant keeps the structural conditions. -/
theorem WI2_structureOn_mono {n : ℕ} {U : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ Λ' : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hΛ : Λ ≤ Λ')
    (hb : Positive.StructureOn U p ν Λ b) : Positive.StructureOn U p ν Λ' b :=
  ⟨hb.1, hb.2.1, hb.2.2.mono fun _ hx ξ => ⟨(hx ξ).1, (hx ξ).2.trans
    (mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg (Real.sqrt_nonneg _) _))⟩⟩

/-- A weak gradient on `U` is a weak gradient on every open `V ⊆ U`. -/
theorem WI2_hasWeakGradient_restrict {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : V ≤ U) {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : HasWeakGradient U f G) : HasWeakGradient V f G := by
  have hVU' : (V : Set (Fin n → ℝ)) ⊆ U := SetLike.coe_subset_coe.2 hVU
  intro i φ hφ hφc hφV
  obtain ⟨h1, h2, h3⟩ := hG i φ hφ hφc (hφV.trans hVU')
  have hz1 : ∀ y, y ∉ (V : Set (Fin n → ℝ)) → f y * fderiv ℝ φ y (Pi.single i 1) = 0 :=
    fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (Pi.single i 1))
        (fun h => hy (hφV (tsupport_fderiv_apply_subset ℝ _ h))), mul_zero]
  have hz2 : ∀ y, y ∉ (V : Set (Fin n → ℝ)) → G y i * φ y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφV h)), mul_zero]
  refine ⟨IntegrableOn.mono_set h1 hVU', IntegrableOn.mono_set h2 hVU', ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hz1 y fun h => hy (hVU' h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hz2 y fun h => hy (hVU' h))]
  exact h3

/-- A weak supersolution on `U` is a weak supersolution on every open `V ⊆ U`. -/
theorem WI2_isSupersolution_restrict {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℝ)}
    (hVU : V ≤ U) {p : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : Positive.IsSupersolution U p b v H) : Positive.IsSupersolution V p b v H := by
  have hVU' : (V : Set (Fin n → ℝ)) ⊆ U := SetLike.coe_subset_coe.2 hVU
  obtain ⟨hp1, ⟨hvL, hHL, hvH⟩, htest⟩ := hv
  refine ⟨hp1, ⟨fun W hW hWV => hvL W hW (hWV.trans hVU'),
    fun W hW hWV => hHL W hW (hWV.trans hVU'), WI2_hasWeakGradient_restrict hVU hvH⟩,
    fun φ hφ hφc hφV hφ0 => ?_⟩
  obtain ⟨hi, hs⟩ := htest φ hφ hφc (hφV.trans hVU') hφ0
  have hz : ∀ y, y ∉ (V : Set (Fin n → ℝ)) →
      dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := fun y hy => by
    have h0 : (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := by
      funext i
      exact image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (Pi.single i 1))
        (fun h => hy (hφV (tsupport_fderiv_apply_subset ℝ _ h)))
    rw [h0]
    simp [dot]
  refine ⟨IntegrableOn.mono_set hi hVU', ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hz y fun h => hy (hVU' h))]
  exact hs

/-- Subtracting a constant keeps a weak gradient. -/
theorem WI2_hasWeakGradient_sub_const {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : HasWeakGradient V f G)
    (c : ℝ) : HasWeakGradient V (fun y => f y - c) G := by
  intro i φ hφ hφc hφV
  obtain ⟨h1, h2, h3⟩ := hG i φ hφ hφc hφV
  have hD : Integrable (fun y => fderiv ℝ φ y (Pi.single i 1))
      (volume.restrict (V : Set (Fin n → ℝ))) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)).integrableOn
  have hDc : Integrable (fun y => c * fderiv ℝ φ y (Pi.single i 1))
      (volume.restrict (V : Set (Fin n → ℝ))) := hD.const_mul c
  have hz : ∫ y in (V : Set (Fin n → ℝ)), fderiv ℝ φ y (Pi.single i 1) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ φ z (Pi.single i 1))
        (fun h => hy (hφV (tsupport_fderiv_apply_subset ℝ _ h))))]
    exact PLaplace.integral_fderiv_eq_zero hφ hφc _
  have he : (fun y => (f y - c) * fderiv ℝ φ y (Pi.single i 1)) =
      fun y => f y * fderiv ℝ φ y (Pi.single i 1) - c * fderiv ℝ φ y (Pi.single i 1) := by
    funext y
    ring
  refine ⟨?_, h2, ?_⟩
  · rw [he]
    exact h1.sub hDc
  · rw [he, integral_sub h1 hDc, integral_const_mul, hz, mul_zero, sub_zero]
    exact h3

/-- Subtracting a constant keeps local `L^p` integrability. -/
theorem WI2_memLpLoc_sub_const {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 ≤ p) {f : (Fin n → ℝ) → ℝ} (h : MemLpLoc V p hp f) (c : ℝ) :
    MemLpLoc V p hp (fun y => f y - c) := by
  intro W hW hWV
  have hfin : volume (W : Set (Fin n → ℝ)) < ⊤ :=
    (measure_mono subset_closure).trans_lt hW.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (W : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hfin.ne
  exact (h W hW hWV).sub (memLp_const c)

/-- Subtracting a constant keeps a weak supersolution, with the same gradient. -/
theorem WI2_isSupersolution_sub_const {n : ℕ} {V : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)} (hv : Positive.IsSupersolution V p b v H) (c : ℝ) :
    Positive.IsSupersolution V p b (fun y => v y - c) H := by
  obtain ⟨hp1, ⟨hvL, hHL, hvH⟩, htest⟩ := hv
  exact ⟨hp1, ⟨WI2_memLpLoc_sub_const hp1 hvL c, hHL, WI2_hasWeakGradient_sub_const hvH c⟩,
    htest⟩

/-- The essential infimum of a real function, taken in `EReal`, shifts with the function. -/
theorem WI2_essInf_sub_const {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ ≠ 0)
    {f : α → ℝ} {m : ℝ} (hm : essInf (fun y => (f y : EReal)) μ = (m : EReal)) (c : ℝ) :
    essInf (fun y => ((f y - c : ℝ) : EReal)) μ = ((m - c : ℝ) : EReal) := by
  apply le_antisymm
  · have h1 : ∀ᵐ y ∂μ, essInf (fun y => ((f y - c : ℝ) : EReal)) μ ≤ ((f y - c : ℝ) : EReal) :=
      ae_essInf_le
    have hetop : essInf (fun y => ((f y - c : ℝ) : EReal)) μ ≠ ⊤ := by
      intro h
      rw [h] at h1
      have h2 : ∀ᵐ _ ∂μ, False := h1.mono fun y hy => (EReal.coe_ne_top _) (top_le_iff.1 hy)
      exact hμ (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h2))
    by_cases hebot : essInf (fun y => ((f y - c : ℝ) : EReal)) μ = ⊥
    · rw [hebot]
      exact bot_le
    · obtain ⟨e, he⟩ : ∃ e : ℝ, essInf (fun y => ((f y - c : ℝ) : EReal)) μ = (e : EReal) :=
        ⟨_, (EReal.coe_toReal hetop hebot).symm⟩
      rw [he] at h1 ⊢
      have h2 : ((e + c : ℝ) : EReal) ≤ essInf (fun y => (f y : EReal)) μ := by
        refine le_essInf_of_ae_le _ (h1.mono fun y hy => ?_)
        have h3 := EReal.coe_le_coe_iff.1 hy
        exact EReal.coe_le_coe_iff.2 (by linarith)
      rw [hm] at h2
      have h3 := EReal.coe_le_coe_iff.1 h2
      exact EReal.coe_le_coe_iff.2 (by linarith)
  · refine le_essInf_of_ae_le _ ?_
    have h1 : ∀ᵐ y ∂μ, essInf (fun y => (f y : EReal)) μ ≤ (f y : EReal) := ae_essInf_le
    filter_upwards [h1] with y hy
    rw [hm] at hy
    have h3 := EReal.coe_le_coe_iff.1 hy
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Moments of a nonnegative supersolution on a larger ball.** For `2 < p < n`, `κ ≥ 1` and
`0 < q < n(p-1)/(n-p)` there is `K > 0` such that for every field with coercivity `ν > 0` and
growth `κν` on `Q`, every ball with `B(x, 2r) ⊆ Q`, every weak supersolution `v ≥ 0` in
`B(x, 2r)` and `δ > 0`, with `m` the essential infimum of `v + δ` on `B(x, r)`:
`∫_{B(x, 17r/12)} (v + δ)^q ≤ K r^n m^q`. The crossover and the negative Moser bound
on `B(x, 3r/2)` give `⨍_{B(x, 3r/2)} (v + δ)^{p₀} ≤ C₃ (C₄ m)^{p₀}`; the positive Moser bound
on the balls `B(x + r z, r/18)` of a fixed finite cover of the ball of radius `17/12`
raises the exponent to `q`. -/
theorem WI2_moment_le (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) {q : ℝ}
    (hq : 0 < q ∧ q < (n : ℝ) * (p - 1) / ((n : ℝ) - p)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      Positive.StructureOn Q p ν (κ * ν) b →
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → euclidBall x (2 * r) ≤ Q →
      ∀ (v : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        Positive.IsSupersolution (euclidBall x (2 * r)) p b v H →
        (∀ᵐ y ∂(volume.restrict (euclidBall x (2 * r) : Set (Fin n → ℝ))), 0 ≤ v y) →
        ∀ δ : ℝ, 0 < δ → ∀ m : ℝ, essInf (fun y => ((v y + δ : ℝ) : EReal))
            (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) = (m : EReal) →
        IntegrableOn (fun y => (v y + δ) ^ q) (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ))
          volume ∧
        ∫ y in (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)), (v y + δ) ^ q ≤
          K * r ^ n * m ^ q := by
  obtain ⟨p₀, C₃, hp₀0, hp₀1, hC₃, hZ3⟩ := Positive.crossover_mean_le n p κ hp hκ
  obtain ⟨C₄, hC₄, hZ4⟩ := Positive.rpow_neg_mean_le_essInf n p κ hp hκ hp₀0
  obtain ⟨C₅, hC₅, hZ5⟩ := Positive.rpow_mean_le_rpow_mean n p κ hp hκ ⟨hp₀0, hp₀1⟩ hq
  have hq0 : 0 < q := hq.1
  -- a fixed finite cover of the closed ball of radius `17/12` by balls of radius `1/18`
  obtain ⟨t, ht, hcover⟩ := (PLaplace.isCompact_euclidClosedBall (0 : Fin n → ℝ) (17 /
      12)).elim_nhds_subcover
    (fun z => {w : Fin n → ℝ | len (w - z) < 1 / 18}) fun z _ =>
      (isOpen_lt (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const).mem_nhds (show len (z - z) < 1 / 18 by simp [len, dot])
  -- the volume of the unit ball
  have hω_ne_top : volume (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) ≠ ⊤ :=
    ((measure_mono (fun w (hw : len (w - 0) < 1) => (show len (w - 0) ≤ 1 from hw.le))).trans_lt
      (PLaplace.isCompact_euclidClosedBall (0 : Fin n → ℝ) 1).measure_lt_top).ne
  have hω_ne_zero : volume (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) ≠ 0 :=
    (euclidBall (0 : Fin n → ℝ) 1).isOpen.measure_ne_zero volume
      ⟨0, show len ((0 : Fin n → ℝ) - 0) < 1 by simp [len, dot]⟩
  have hω : 0 < volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) :=
    ENNReal.toReal_pos hω_ne_zero hω_ne_top
  have hvolB : ∀ (y : Fin n → ℝ) (s : ℝ), 0 < s →
      volume.real (euclidBall y s : Set (Fin n → ℝ)) =
        s ^ n * volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) := by
    intro y s hs
    rw [Measure.real, WI2_volume_euclidBall y hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hBm : ∀ (y : Fin n → ℝ) (s : ℝ), MeasurableSet (euclidBall y s : Set (Fin n → ℝ)) :=
    fun y s => (euclidBall y s).isOpen.measurableSet
  have hball_le : ∀ (x y : Fin n → ℝ) (s s' : ℝ), len (y - x) + s ≤ s' →
      (euclidBall y s : Set (Fin n → ℝ)) ⊆ (euclidBall x s' : Set (Fin n → ℝ)) := by
    intro x y s s' h w (hw : len (w - y) < s)
    change len (w - x) < s'
    have e : w - x = (w - y) + (y - x) := by abel
    rw [e]
    linarith [PLaplace.len_add_le (w - y) (y - x)]
  set A := C₅ * ((18 : ℝ) ^ n * C₃) ^ (1 / p₀) * C₄ with hA
  have hA0 : 0 < A := by positivity
  refine ⟨t.card * (volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) *
    (1 / 18) ^ n * A ^ q) + 1, by positivity, ?_⟩
  intro Q b ν hν hb x r hr hBQ v H hv hv0 δ hδ m hm
  set ωB := volume.real (euclidBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) with hωdef
  have hBQ' : (euclidBall x (2 * r) : Set (Fin n → ℝ)) ⊆ Q := SetLike.coe_subset_coe.2 hBQ
  have hlen0 : len (x - x) = 0 := by simp [len, dot]
  -- the crossover and the negative Moser bound on `B(x, 3r/2)`
  obtain ⟨hI3p, hI3n, h3⟩ := hZ3 Q b ν hν hb x r hr hBQ v H hv hv0 δ hδ
  obtain ⟨m', hm'δ, hm'eq, h4⟩ := hZ4 Q b ν hν hb x r hr hBQ v H hv hv0 δ hδ
  have hmm' : m' = m := by
    have h := hm'eq.symm.trans hm
    exact_mod_cast h
  rw [hmm'] at h4 hm'δ
  have hm0 : 0 < m := lt_of_lt_of_le hδ hm'δ
  have hB32 : (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) ⊆
      (euclidBall x (2 * r) : Set (Fin n → ℝ)) :=
    hball_le x x _ _ (by rw [hlen0]; linarith)
  have hVpos : ∀ᵐ y ∂(volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))),
      0 < v y + δ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB32 hv0] with y hy
    linarith
  have hB32pos : 0 < volume.real (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) := by
    rw [hvolB x _ (by positivity)]
    positivity
  have hAn : 0 < ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) := by
    rw [setAverage_eq, smul_eq_mul]
    refine mul_pos (inv_pos.2 hB32pos) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (hVpos.mono fun y hy => (Real.rpow_pos_of_pos hy _).le) hI3n]
    by_contra hcon
    have h0 : volume (Function.support (fun y => (v y + δ) ^ (-p₀)) ∩
        (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))) = 0 := le_antisymm (not_lt.1 hcon) bot_le
    have h1 : ∀ᵐ _ ∂(volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))), False := by
      rw [ae_restrict_iff' (hBm x _)]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, (ae_restrict_iff' (hBm x _)).1 hVpos]
        with y hy hy3
      intro hyB
      exact hy ⟨(Real.rpow_pos_of_pos (hy3 hyB) _).ne', hyB⟩
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h1
    simp [Measure.real, h1] at hB32pos
  have hlow : (C₄ * m) ^ (-p₀) ≤
      ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hAn _) h4 (by linarith : -p₀ ≤ 0)
    rwa [← Real.rpow_mul hAn.le, neg_div, neg_mul_neg, one_div_mul_cancel hp₀0.ne',
      Real.rpow_one] at h
  have hCm : 0 < C₄ * m := by positivity
  have hAp : ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀ ≤
      C₃ * (C₄ * m) ^ p₀ := by
    refine ((le_div_iff₀ hAn).2 h3).trans ?_
    calc C₃ / ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ (-p₀)
        ≤ C₃ / (C₄ * m) ^ (-p₀) :=
          div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hCm _) hlow
      _ = C₃ * (C₄ * m) ^ p₀ := by rw [Real.rpow_neg hCm.le, div_inv_eq_mul]
  have hp₀V : 0 ≤ᵐ[volume.restrict (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ))]
      fun y => (v y + δ) ^ p₀ := hVpos.mono fun y hy => (Real.rpow_pos_of_pos hy _).le
  -- the small balls of the cover
  have hcen : ∀ z ∈ t, len (x + r • z - x) ≤ 17 / 12 * r := by
    intro z hz
    have hzlen : len (z - 0) ≤ 17 / 12 := ht z hz
    rw [sub_zero] at hzlen
    rw [add_sub_cancel_left, PLaplace.len_smul, abs_of_pos hr]
    nlinarith
  have hpieceB : ∀ z ∈ t, (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) ⊆
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) := fun z hz =>
    hball_le x _ _ _ (by linarith [hcen z hz])
  have hpiece : ∀ z ∈ t, IntegrableOn (fun y => (v y + δ) ^ q)
      (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) volume ∧
      ∫ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q ≤
        (r / 18) ^ n * ωB* (A * m) ^ q := by
    intro z hz
    have hρ : 0 < r / 18 := by positivity
    have h2ρ : (euclidBall (x + r • z) (2 * (r / 18)) : Set (Fin n → ℝ)) ⊆
        (euclidBall x (2 * r) : Set (Fin n → ℝ)) :=
      hball_le x _ _ _ (by linarith [hcen z hz])
    have h32ρ : (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)) ⊆
        (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) :=
      hball_le x _ _ _ (by linarith [hcen z hz])
    have hQρ : euclidBall (x + r • z) (2 * (r / 18)) ≤ Q :=
      SetLike.coe_subset_coe.1 (h2ρ.trans hBQ')
    have hvρ := WI2_isSupersolution_restrict (SetLike.coe_subset_coe.1 h2ρ) hv
    have hv0ρ := ae_restrict_of_ae_restrict_of_subset h2ρ hv0
    obtain ⟨hI5, h5⟩ := hZ5 Q b ν hν hb (x + r • z) (r / 18) hρ hQρ v H hvρ hv0ρ δ hδ
    have hsmall_le : ∫ y in (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)),
        (v y + δ) ^ p₀ ≤ ∫ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀ :=
      setIntegral_mono_set hI3p hp₀V h32ρ.eventuallyLE
    have hX : 0 < (3 / 2 * (r / 18)) ^ n * ωB:= by positivity
    have hloc : ⨍ y in (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)),
        (v y + δ) ^ p₀ ≤
        (18 : ℝ) ^ n * ⨍ y in (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)), (v y + δ) ^ p₀ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvolB _ _ (by positivity),
        hvolB _ _ (by positivity)]
      have e : (3 / 2 * r) ^ n = (18 : ℝ) ^ n * (3 / 2 * (r / 18)) ^ n := by
        rw [← mul_pow]
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left hsmall_le (inv_nonneg.2 hX.le)).trans_eq ?_
      field_simp
    have havg0 : 0 ≤ ⨍ y in (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)),
        (v y + δ) ^ p₀ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset h32ρ hp₀V))
    have hstep : (⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q) ^
        (1 / q) ≤ A * m := by
      refine h5.trans ?_
      have h1 : ⨍ y in (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)),
          (v y + δ) ^ p₀ ≤ (18 : ℝ) ^ n * C₃ * (C₄ * m) ^ p₀ := by
        refine hloc.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hAp (by positivity)
      calc C₅ * (⨍ y in (euclidBall (x + r • z) (3 / 2 * (r / 18)) : Set (Fin n → ℝ)),
            (v y + δ) ^ p₀) ^ (1 / p₀)
          ≤ C₅ * ((18 : ℝ) ^ n * C₃ * (C₄ * m) ^ p₀) ^ (1 / p₀) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow havg0 h1 (by positivity)) (by linarith)
        _ = A * m := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hCm.le,
              mul_one_div_cancel hp₀0.ne', Real.rpow_one, hA]
            ring
    have havgq0 : 0 ≤ ⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)),
        (v y + δ) ^ q := by
      rw [setAverage_eq, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg_of_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hpieceB z hz) hVpos] with y hy
      exact (Real.rpow_pos_of_pos hy _).le
    have havgq : ⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q ≤
        (A * m) ^ q := by
      calc ⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q
          = ((⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q) ^
              (1 / q)) ^ q := by
            rw [← Real.rpow_mul havgq0, one_div_mul_cancel hq0.ne', Real.rpow_one]
        _ ≤ (A * m) ^ q := Real.rpow_le_rpow (Real.rpow_nonneg havgq0 _) hstep hq0.le
    refine ⟨hI5, ?_⟩
    have hvol : volume.real (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) =
        (r / 18) ^ n * ωB:= hvolB _ _ hρ
    have hvol0 : volume.real (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) ≠ 0 := by
      rw [hvol]
      positivity
    calc ∫ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q
        = volume.real (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) *
            ⨍ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q := by
          rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol0, one_mul]
      _ ≤ volume.real (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) * (A * m) ^ q :=
          mul_le_mul_of_nonneg_left havgq measureReal_nonneg
      _ = (r / 18) ^ n * ωB* (A * m) ^ q := by rw [hvol]
  -- the cover of `B(x, 17r/12)` and the sum
  have hcov : (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)) ⊆
      ⋃ z ∈ t, (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)) := by
    intro w (hw : len (w - x) < 17 / 12 * r)
    have hz' : r⁻¹ • (w - x) ∈ {u : Fin n → ℝ | len (u - 0) ≤ 17 / 12} := by
      change len (r⁻¹ • (w - x) - 0) ≤ 17 / 12
      rw [sub_zero, PLaplace.len_smul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
      linarith
    obtain ⟨z, hz, hzw⟩ := Set.mem_iUnion₂.1 (hcover hz')
    refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
    change len (w - (x + r • z)) < r / 18
    have hzw' : len (r⁻¹ • (w - x) - z) < 1 / 18 := hzw
    have e : w - (x + r • z) = r • (r⁻¹ • (w - x) - z) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']
      abel
    rw [e, PLaplace.len_smul, abs_of_pos hr]
    calc r * len (r⁻¹ • (w - x) - z) < r * (1 / 18) := mul_lt_mul_of_pos_left hzw' hr
      _ = r / 18 := by ring
  have hUB : (⋃ z ∈ t, (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ))) ⊆
      (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := Set.mem_iUnion₂.1 hw
    exact hpieceB z hz hzw
  have hqV : ∀ s : Set (Fin n → ℝ), s ⊆ (euclidBall x (3 / 2 * r) : Set (Fin n → ℝ)) →
      0 ≤ᵐ[volume.restrict s] fun y => (v y + δ) ^ q := fun s hs =>
    (ae_restrict_of_ae_restrict_of_subset hs hVpos).mono fun y hy => (Real.rpow_pos_of_pos hy _).le
  have hUint : IntegrableOn (fun y => (v y + δ) ^ q)
      (⋃ z ∈ t, (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ))) volume :=
    integrableOn_finset_iUnion.2 fun z hz => (hpiece z hz).1
  refine ⟨hUint.mono_set hcov, ?_⟩
  have hrm : 0 < r ^ n * m ^ q := mul_pos (pow_pos hr n) (Real.rpow_pos_of_pos hm0 q)
  calc ∫ y in (euclidBall x (17 / 12 * r) : Set (Fin n → ℝ)), (v y + δ) ^ q
      ≤ ∫ y in ⋃ z ∈ t, (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q :=
        setIntegral_mono_set hUint (hqV _ hUB) hcov.eventuallyLE
    _ ≤ ∑ z ∈ t, ∫ y in (euclidBall (x + r • z) (r / 18) : Set (Fin n → ℝ)), (v y + δ) ^ q :=
        WI2_setIntegral_biUnion_le t _ (fun z => hBm _ _) _
          (fun z hz => hqV _ (hpieceB z hz)) fun z hz => (hpiece z hz).1
    _ ≤ ∑ _z ∈ t, (r / 18) ^ n * ωB* (A * m) ^ q := Finset.sum_le_sum fun z hz => (hpiece z hz).2
    _ = t.card * (ωB * (1 / 18) ^ n * A ^ q) * (r ^ n * m ^ q) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.mul_rpow hA0.le hm0.le]
        ring
    _ ≤ (t.card * (ωB * (1 / 18) ^ n * A ^ q) + 1) * r ^ n * m ^ q := by nlinarith

end PLaplace

end
