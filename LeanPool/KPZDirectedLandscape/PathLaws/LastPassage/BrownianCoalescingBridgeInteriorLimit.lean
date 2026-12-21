/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeInteriorDensity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianCoalescingBridgeNumerator
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.GaussianCoalescingBridgeNormalization

/-! Denominator estimates for coalescing ordered Brownian bridges. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace PathLaws.DL

/-- The normalized endpoint determinant has a positive limit, and its reciprocal
is eventually uniformly bounded. This follows from
`PathLaws.tendsto_gaussian_coalescing_bridge_normalization` and
`PathLaws.gaussian_coalescing_bridge_normalization_pos`. -/
theorem coalescing_bridge_normalization_reciprocal {n : ℕ} {T : ℝ≥0} (hT : 0 < T) :
    let B : ℝ := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    let D : ℝ → ℝ := fun ε =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
    0 < B ∧ Tendsto (fun ε => (D ε)⁻¹) (𝓝[>] 0) (𝓝 B⁻¹) ∧
      ∀ᶠ ε in 𝓝[>] 0, 0 < D ε ∧ (D ε)⁻¹ ≤ 2 / B := by
  intro B D
  have hB : 0 < B := gaussian_coalescing_bridge_normalization_pos hT
  have hD : Tendsto D (𝓝[>] 0) (𝓝 B) :=
    tendsto_gaussian_coalescing_bridge_normalization T hT
  -- A positive limit stays above half its value near zero spacing.
  have hbound : ∀ᶠ ε in 𝓝[>] 0, B / 2 < D ε :=
    hD.eventually (eventually_gt_nhds (by linarith))
  refine ⟨hB, hD.inv₀ (ne_of_gt hB), ?_⟩
  filter_upwards [hbound] with ε hε
  have hhalf : 0 < B / 2 := by positivity
  refine ⟨lt_trans hhalf hε, ?_⟩
  have h := (inv_le_inv₀ (lt_trans hhalf hε) hhalf).2 hε.le
  convert h using 1; ring


private theorem quotient_l1_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℝ → X → ℝ) (g : X → ℝ) (d : ℝ → ℝ) (b C : ℝ)
    (hg : Integrable g μ)
    (hf : ∀ᶠ e in 𝓝[>] 0, Integrable (f e) μ)
    (he : Tendsto (fun e => ∫ x, |f e x - g x| ∂μ) (𝓝[>] 0) (𝓝 0))
    (hd : Tendsto (fun e => (d e)⁻¹) (𝓝[>] 0) (𝓝 b⁻¹))
    (hC : ∀ᶠ e in 𝓝[>] 0, 0 < d e ∧ (d e)⁻¹ ≤ C) :
    Tendsto (fun e => ∫ x, |f e x / d e - g x / b| ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  -- Split the quotient error into numerator and scalar reciprocal errors.
  have hupper : Tendsto (fun e => C * (∫ x, |f e x - g x| ∂μ) +
      |(d e)⁻¹ - b⁻¹| * (∫ x, |g x| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (he.const_mul C).add ((hd.sub_const b⁻¹).abs.mul_const (∫ x, |g x| ∂μ))
    simpa only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] using h
  -- Integrate the pointwise triangle bound and squeeze by the two limits.
  apply squeeze_zero' _ _ hupper
  · exact Filter.Eventually.of_forall (fun e => integral_nonneg (fun x => abs_nonneg _))
  · filter_upwards [hf, hC] with e hfe hde
    have hleft : Integrable (fun x => |f e x / d e - g x / b|) μ :=
      ((hfe.div_const _).sub (hg.div_const _)).abs
    have hright : Integrable (fun x => C * |f e x - g x| +
        |(d e)⁻¹ - b⁻¹| * |g x|) μ :=
      (((hfe.sub hg).abs.const_mul C).add (hg.abs.const_mul _))
    calc
      _ ≤ ∫ x, (C * |f e x - g x| + |(d e)⁻¹ - b⁻¹| * |g x|) ∂μ := by
        apply integral_mono_ae hleft hright
        filter_upwards with x
        have heq : f e x / d e - g x / b =
            (d e)⁻¹ * (f e x - g x) + ((d e)⁻¹ - b⁻¹) * g x := by ring
        rw [heq]
        calc
          _ ≤ |(d e)⁻¹ * (f e x - g x)| + |((d e)⁻¹ - b⁻¹) * g x| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hde.1.le)]
            exact add_le_add (mul_le_mul_of_nonneg_right hde.2 (abs_nonneg _)) le_rfl
      _ = _ := by rw [integral_add (show Integrable (fun x => C * |f e x - g x|) μ from ((hfe.sub
        hg).abs).const_mul C) (hg.abs.const_mul _),
        integral_const_mul, integral_const_mul]

/-- Dividing the coalescing Gaussian bridge numerator by the endpoint
normalization preserves its L¹ limit, by
`PathLaws.gaussian_coalescing_bridge_numerator_l1` and
`PathLaws.DL.coalescing_bridge_normalization_reciprocal`. -/
theorem gaussian_coalescing_bridge_quotient_l1 {n : ℕ} {s r T : ℝ≥0}
    (hs : 0 < s) (hr : 0 < r) (hT : 0 < T) :
    let F : ℝ → (Fin n → ℝ) → ℝ := fun ε y =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) r (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
    let N : (Fin n → ℝ) → ℝ := fun y =>
      ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((∏ j : Fin n, gaussianPDFReal 0 r (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((r : ℝ) * ((j : ℝ) - (i : ℝ)))))
    let D : ℝ → ℝ := fun ε =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
    let B : ℝ := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    Integrable N ∧
      Tendsto (fun ε => ∫ y, |F ε y / D ε - N y / B|) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] 0, Integrable (F ε)) ∧
      ∀ᶠ ε in 𝓝[>] 0, Integrable (fun y => |F ε y / D ε - N y / B|) := by
  intro F N D B
  -- The accepted numerator theorem gives the limit and integrable errors.
  obtain ⟨hN, hlim, herr⟩ := gaussian_coalescing_bridge_numerator_l1 (n := n) hs hr
  change Integrable N at hN
  change Tendsto (fun ε => ∫ y, |F ε y - N y|) (𝓝[>] 0) (𝓝 0) at hlim
  change ∀ ε, 0 < ε → ε ≤ 1 → Integrable (fun y => |F ε y - N y|) at herr
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 from
        (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with ε
          hε hε1
    exact ⟨hε, hε1.le⟩
  have hF : ∀ᶠ ε in 𝓝[>] 0, Integrable (F ε) := by
    filter_upwards [hsmall] with ε hε
    have hc : Continuous (F ε) := by
      dsimp [F, gaussianPDFReal_def]
      fun_prop
    have hdiff : Integrable (fun y => F ε y - N y) := by
      apply (integrable_norm_iff ((hc.aestronglyMeasurable).sub hN.aestronglyMeasurable)).mp
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using herr ε hε.1 hε.2
    have h : Integrable (fun y => (F ε y - N y) + N y) := hdiff.add hN
    simpa only [sub_add_cancel] using h
  -- The positive denominator limit supplies a uniform reciprocal bound.
  obtain ⟨_hB, hinv, hbound⟩ := coalescing_bridge_normalization_reciprocal (n := n) hT
  change Tendsto (fun ε => (D ε)⁻¹) (𝓝[>] 0) (𝓝 B⁻¹) at hinv
  change ∀ᶠ ε in 𝓝[>] 0, 0 < D ε ∧ (D ε)⁻¹ ≤ 2 / B at hbound
  refine ⟨hN, quotient_l1_limit volume F N D B (2 / B) hN hF hlim hinv hbound, hF, ?_⟩
  filter_upwards [hF] with ε hε
  exact ((hε.div_const (D ε)).sub (hN.div_const B)).abs

/-- The limiting Gaussian determinant factor is nonnegative on the ordered
chamber, as in `PathLaws.tendsto_spaced_gaussian_det_div_vandermonde`. -/
theorem coalescing_gaussian_factor_nonneg {n : ℕ} {t : ℝ≥0} (ht : 0 < t)
    (y : Fin n → ℝ) (hy : StrictMono y) :
    0 ≤ (∏ j : Fin n, gaussianPDFReal 0 t (y j)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (y j - y i) / ((t : ℝ) * ((j : ℝ) - (i : ℝ)))) := by
  -- Gaussian values and all ordered gaps are nonnegative.
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg 0 t (y j))
  · apply Finset.prod_nonneg
    intro i hi
    apply Finset.prod_nonneg
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hgap : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast hij)
    have htR : 0 < (t : ℝ) := by exact_mod_cast ht
    exact div_nonneg (sub_nonneg.mpr (hy hij).le) (mul_nonneg htR.le hgap.le)

/-- The L¹ distance of two nonnegative densities bounds their mass difference
on every measurable event, by `MeasureTheory.withDensity_apply`. -/
theorem withDensity_event_abs_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfn : 0 ≤ᵐ[μ] f) (hgn : 0 ≤ᵐ[μ] g) (A : Set X) (hA : MeasurableSet A) :
    |((μ.withDensity fun x => ENNReal.ofReal (f x)) A).toReal -
      ((μ.withDensity fun x => ENNReal.ofReal (g x)) A).toReal| ≤
        ∫ x, |f x - g x| ∂μ := by
  -- Express the masses of a measurable event as real integrals of their densities.
  have hmass (q : X → ℝ) (hq : Integrable q μ) (hqn : 0 ≤ᵐ[μ] q) :
      ((μ.withDensity fun x => ENNReal.ofReal (q x)) A).toReal = ∫ x in A, q x ∂μ := by
    rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hq.integrableOn
      (ae_restrict_of_ae hqn), ENNReal.toReal_ofReal]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hqn)
  rw [hmass f hf hfn, hmass g hg hgn, ← integral_sub hf.integrableOn hg.integrableOn]
  -- The integral of the absolute error over the event is bounded by its ambient integral.
  calc
    _ ≤ ∫ x in A, |f x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, |f x - g x| ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => abs_nonneg _)
        (hf.sub hg).abs

/-- Dividing both determinant products by the same squared Vandermonde leaves
`orderedBrownianBridgeKernel_interior_density` unchanged for positive spacing. -/
theorem coalescing_bridge_interior_density_normalized {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T)
    {ε : ℝ} (hε : 0 < ε) :
    let a : Fin n → ℝ := fun i => ε * (i : ℝ)
    let V : ℝ := (Matrix.vandermonde a).det ^ 2
    let D : ℝ := (Matrix.of fun (i j : Fin n) => gaussianPDFReal (a i) T (a j)).det / V
    (orderedBrownianBridgeKernel T hT a ⟨a, strictMono_spaced_start hε⟩).map
      (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩) =
    (volume.restrict {z : Fin n → ℝ | StrictMono z}).withDensity (fun z => ENNReal.ofReal
      (((Matrix.of fun (i j : Fin n) => gaussianPDFReal (a i) s (z j)).det *
        (Matrix.of fun (i j : Fin n) => gaussianPDFReal (z i) (T - s) (a j)).det / V) / D)) := by
  intro a V D
  have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hV : V ≠ 0 := pow_ne_zero 2 (ne_of_gt (spaced_vandermonde_pos hε))
  -- The accepted pushforward law gives the original determinant quotient.
  rw [(orderedBrownianBridgeKernel_interior_density T s hT hs hsT a
    (strictMono_spaced_start hε) ⟨a, strictMono_spaced_start hε⟩).1]
  rw [restrict_withDensity hC]
  apply withDensity_congr_ae
  filter_upwards with z
  congr 1
  dsimp only [D]
  field_simp
  rfl

/-- The coalescing ordered Brownian bridge one-time law converges uniformly on
measurable events to the chamber density, by
`coalescing_bridge_interior_density_normalized` and
`gaussian_coalescing_bridge_quotient_l1`. -/
theorem coalescing_bridge_interior_limit {n : ℕ} (T s : ℝ≥0)
    (hT : (0 : ℝ) < T) (hs : (0 : ℝ) < s) (hsT : s < T) :
    let F : ℝ → (Fin n → ℝ) → ℝ := fun ε y =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) s (y j)).det *
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (y i) (T - s) (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
    let N : (Fin n → ℝ) → ℝ := fun y =>
      ((∏ j : Fin n, gaussianPDFReal 0 s (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / ((s : ℝ) * ((j : ℝ) - (i : ℝ))))) *
      ((∏ j : Fin n, gaussianPDFReal 0 (T - s) (y j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (y j - y i) / (((T - s : ℝ≥0) : ℝ) * ((j : ℝ) - (i : ℝ)))))
    let D : ℝ → ℝ := fun ε =>
      (Matrix.of fun (i j : Fin n) => gaussianPDFReal (ε * (i : ℝ)) T (ε * (j : ℝ))).det /
        (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2
    let B : ℝ := (gaussianPDFReal 0 T 0) ^ n *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 : ℝ) / ((T : ℝ) * ((j : ℝ) - (i : ℝ)))
    let L := (volume.restrict {z : Fin n → ℝ | StrictMono z}).withDensity
      (fun z => ENNReal.ofReal (N z / B))
    L Set.univ = 1 ∧
    Tendsto (fun ε => ∫ y, |F ε y / D ε - N y / B|) (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ ε in 𝓝[>] 0, Integrable (fun y => |F ε y / D ε - N y / B|)) ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (A : Set (Fin n → ℝ)), MeasurableSet A →
      |(((orderedBrownianBridgeKernel T hT (fun i => ε * (i : ℝ))
        ⟨fun i => ε * (i : ℝ), strictMono_spaced_start hε⟩).map
          (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)) A).toReal - (L A).toReal| ≤
        ∫ y, |F ε y / D ε - N y / B| := by
  intro F N D B L
  have hs' : 0 < s := by exact_mod_cast hs
  have hr' : 0 < T - s := tsub_pos_of_lt hsT
  have hT' : 0 < T := by exact_mod_cast hT
  have hr : (0 : ℝ) < (T - s : ℝ≥0) := by exact_mod_cast hr'
  have hC : MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
    change MeasurableSet {z : Fin n → ℝ | ∀ i j, i < j → z i < z j}
    simp_rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  let μ : Measure (Fin n → ℝ) := volume.restrict {z | StrictMono z}
  -- The Gaussian L¹ estimate controls all subsequent event errors.
  obtain ⟨hN, hlim, hF, herr⟩ := gaussian_coalescing_bridge_quotient_l1 (n := n) hs' hr' hT'
  change Integrable N at hN
  change Tendsto (fun ε => ∫ y, |F ε y / D ε - N y / B|) (𝓝[>] 0) (𝓝 0) at hlim
  change ∀ᶠ ε in 𝓝[>] 0, Integrable (F ε) at hF
  change ∀ᶠ ε in 𝓝[>] 0, Integrable (fun y => |F ε y / D ε - N y / B|) at herr
  have hB : 0 < B := gaussian_coalescing_bridge_normalization_pos hT'
  have hNI : Integrable (fun y => N y / B) μ := (hN.div_const B).integrableOn
  have hNpos : 0 ≤ᵐ[μ] fun y => N y / B := by
    filter_upwards [ae_restrict_mem (μ := volume) hC] with y hy
    apply div_nonneg _ hB.le
    exact mul_nonneg (coalescing_gaussian_factor_nonneg hs' y hy)
      (coalescing_gaussian_factor_nonneg hr' y hy)
  -- Both exact bridge factors are positive on the chamber.
  have hFpos (ε : ℝ) (hε : 0 < ε) : 0 ≤ᵐ[μ] fun y => F ε y / D ε := by
    filter_upwards [ae_restrict_mem (μ := volume) hC] with y hy
    have ha := strictMono_spaced_start (n := n) hε
    have hleft := brownian_chamber_det_pos s hs (fun i : Fin n => ε * (i : ℝ)) y ha hy
    have hright := brownian_chamber_det_pos (T - s) hr y (fun i : Fin n => ε * (i : ℝ)) hy ha
    have hden := brownian_chamber_det_pos T hT (fun i : Fin n => ε * (i : ℝ))
      (fun i : Fin n => ε * (i : ℝ)) ha ha
    have hv : 0 < (Matrix.vandermonde (fun i : Fin n => ε * (i : ℝ))).det ^ 2 :=
      pow_pos (spaced_vandermonde_pos hε) _
    exact div_nonneg (div_nonneg (mul_nonneg hleft.le hright.le) hv.le)
      (div_nonneg hden.le hv.le)
  have hevent : ∀ᶠ ε in 𝓝[>] 0, ∀ (hε : 0 < ε) (A : Set (Fin n → ℝ)), MeasurableSet A →
      |(((orderedBrownianBridgeKernel T hT (fun i => ε * (i : ℝ))
        ⟨fun i => ε * (i : ℝ), strictMono_spaced_start hε⟩).map
          (fun X => fun i => X i ⟨s, s.coe_nonneg, hsT.le⟩)) A).toReal - (L A).toReal| ≤
        ∫ y, |F ε y / D ε - N y / B| := by
    filter_upwards [hF, herr] with ε hFI hEI hε A hA
    have hi : Integrable (fun y => F ε y / D ε) μ := (hFI.div_const _).integrableOn
    have hbound := withDensity_event_abs_sub_le μ (fun y => F ε y / D ε)
      (fun y => N y / B) hi hNI (hFpos ε hε) hNpos A hA
    rw [coalescing_bridge_interior_density_normalized T s hT hs hsT hε]
    exact hbound.trans (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun y => abs_nonneg _) hEI)
  -- Exact unit mass and the uniform error identify the limiting mass.
  have hmassbound : ∀ᶠ ε in 𝓝[>] 0, |1 - (L Set.univ).toReal| ≤
      ∫ y, |F ε y / D ε - N y / B| := by
    filter_upwards [hevent, self_mem_nhdsWithin] with ε he hε
    have h := he hε Set.univ MeasurableSet.univ
    have hm := (orderedBrownianBridgeKernel_interior_density T s hT hs hsT
      (fun i : Fin n => ε * (i : ℝ)) (strictMono_spaced_start hε)
      ⟨fun i => ε * (i : ℝ), strictMono_spaced_start hε⟩)
    rw [hm.1, hm.2, ENNReal.toReal_one] at h
    exact h
  have hz : |1 - (L Set.univ).toReal| = 0 := le_antisymm (le_of_tendsto_of_tendsto
    tendsto_const_nhds hlim hmassbound) (abs_nonneg _)
  have hreal : (L Set.univ).toReal = 1 := by have := abs_eq_zero.mp hz; linarith
  have hL : L Set.univ = ENNReal.ofReal (∫ y, N y / B ∂μ) := by
    dsimp [L, μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hNI hNpos]
  have htop : L Set.univ ≠ ⊤ := by rw [hL]; exact ENNReal.ofReal_ne_top
  have hone : L Set.univ = 1 := by
    have h := ENNReal.ofReal_toReal htop
    rw [hreal, ENNReal.ofReal_one] at h
    exact h.symm
  exact ⟨hone, hlim, herr, hevent⟩
end PathLaws.DL
