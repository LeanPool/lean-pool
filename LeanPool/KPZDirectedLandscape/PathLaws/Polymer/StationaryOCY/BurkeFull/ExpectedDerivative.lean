/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.CutoffLimits

/-! # Expected derivative -/

@[expose] public section

/-!
# Expected differentiation after removing the terminal cutoff

The uncut spatial derivative is supplied by the independent spatial task.
The common moment majorant controls the expected product and its derivative,
as in pinned ZH-E6 (38)–(39).
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF.Removal

/-- The uncut expected product is differentiable under the common moment
majorant; Z, `lem:mollified-ibp`, pinned ZH-E6 (39). -/
theorem expected_derivative_of_deps
    (hspatial : ∀ {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)),
    (∀ x : ℝ,
      Integrable (velocityε M φ ε x k) (Qε M φ ε x k) ∧
      HasDerivAt (fun u => Fε M φ ε u k)
        (∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) x) ∧
    Continuous (fun x : ℝ =>
      ∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k))
    (hmoment : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ),
    ∃ D : PolyModel β n.val → ℝ,
      AEMeasurable D P ∧
      (∀ M, 1 ≤ D M) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun M => D M ^ p) P) ∧
      (∀ M L (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k)
          (Q_L M φ ε A χ hχ L u k) ∧
        |F_L M φ ε A χ hχ L u k| +
          (∫ γ, |velocityε M φ ε u k γ|
            ∂Q_L M φ ε A χ hχ L u k) ≤ D M) ∧
      (∀ M (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k) (Qε M φ ε u k) ∧
        |Fε M φ ε u k| +
          (∫ γ, |velocityε M φ ε u k γ| ∂Qε M φ ε u k) ≤ D M))
    {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) {m : ℕ}
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) :
    let T := fun M => f.val (Fvecε M φ ε y k)
    (∀ u, Integrable (fun M => T M * Fε M φ ε u 0) P) ∧
    ∀ x, Integrable (fun M => T M * deriv (fun u => Fε M φ ε u 0) x) P ∧
      HasDerivAt (fun u => ∫ M, T M * Fε M φ ε u 0 ∂P)
        (∫ M, T M * deriv (fun u => Fε M φ ε u 0) x ∂P) x := by
  classical
  let T := fun M : PolyModel β n.val => f.val (Fvecε M φ ε y k)
  have hF (u : ℝ) : Measurable (fun M : PolyModel β n.val => Fε M φ ε u 0) :=
    (measurable_Z_F 0).2.comp
      ((continuous_smoothedModel φ ε).measurable.prodMk measurable_const)
  have hT : Measurable T := f.property.1.continuous.measurable.comp
    (measurable_Fvecε φ ε y k)
  have hdiff (M : PolyModel β n.val) : Differentiable ℝ (fun u => Fε M φ ε u 0) :=
    fun u => ((hspatial M φ ε 0).1 u).2.differentiableAt
  have hDm (u : ℝ) := measurable_deriv
    (fun M u => Fε M φ ε u 0) hF hdiff u
  have hderivcont (M : PolyModel β n.val) :
      Continuous (fun u => deriv (fun v => Fε M φ ε v 0) u) :=
    (hspatial M φ ε 0).2.congr fun u => ((hspatial M φ ε 0).1 u).2.deriv.symm
  have hjoint : Measurable (fun z : ℝ × PolyModel β n.val =>
      T z.2 * deriv (fun v => Fε z.2 φ ε v 0) z.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun M => continuous_const.mul (hderivcont M)) (fun u => hT.mul (hDm u))
  obtain ⟨C, hC, hgrowth, _⟩ := test_growth f
  obtain ⟨χ, hχ⟩ := StationaryOneLevel.exists_cutoff_profile_provider
  -- The same D bounds every marked free energy and each local spatial insertion.
  have hmajor (a : ℝ) : ∃ G : PolyModel β n.val → ℝ,
      Integrable G P ∧
      (∀ M, ∀ u ∈ Icc (a - 1) (a + 1), |T M * Fε M φ ε u 0| ≤ G M) ∧
      (∀ M, ∀ u ∈ Icc (a - 1) (a + 1),
        |T M * deriv (fun v => Fε M φ ε v 0) u| ≤ G M) := by
    let A : ℝ≥0 := ⟨|a| + ∑ j, |y j| + 2, by positivity⟩
    have hy (j : Fin m) : y j ∈ Icc (-(A : ℝ)) A := by
      have hs := Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
      change -(|a| + ∑ i, |y i| + 2) ≤ y j ∧ y j ≤ |a| + ∑ i, |y i| + 2
      constructor <;> linarith only [hs, abs_nonneg a, neg_abs_le (y j), le_abs_self (y j)]
    have hu (u : ℝ) (hu : u ∈ Icc (a - 1) (a + 1)) : u ∈ Icc (-(A : ℝ)) A := by
      have hs : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg (y j)
      change -(|a| + ∑ j, |y j| + 2) ≤ u ∧ u ≤ |a| + ∑ j, |y j| + 2
      constructor <;> linarith only [hu.1, hu.2, hs, neg_abs_le a, le_abs_self a]
    obtain ⟨D, _, hD1, hDp, _, hfull⟩ := hmoment P hB φ ε A χ hχ
    have hD0 (M : PolyModel β n.val) : 0 ≤ D M := zero_le_one.trans (hD1 M)
    have hFb (M : PolyModel β n.val) (u : Icc (-(A : ℝ)) A) (i : Fin (n.val + 1)) :
        |Fε M φ ε u i| ≤ D M := by
      have hb := (hfull M u i).2
      have hn : 0 ≤ ∫ γ, |velocityε M φ ε u i γ| ∂Qε M φ ε u i :=
        integral_nonneg fun _ => abs_nonneg _
      linarith only [hb, hn]
    have hvec (M : PolyModel β n.val) : ‖Fvecε M φ ε y k‖ ≤ D M :=
      (pi_norm_le_iff_of_nonneg (hD0 M)).mpr fun j => hFb M ⟨y j, hy j⟩ (k j)
    have hTb (M : PolyModel β n.val) : |T M| ≤ 2 * C * D M := by
      have hb := (hgrowth (Fvecε M φ ε y k)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (hvec M)) hC)
      have hd := mul_le_mul_of_nonneg_left (hD1 M) hC
      dsimp only [T]
      linarith only [hb, hd]
    have hDb (M : PolyModel β n.val) (u : Icc (-(A : ℝ)) A) :
        |deriv (fun v => Fε M φ ε v 0) u| ≤ D M := by
      rw [((hspatial M φ ε 0).1 u).2.deriv]
      have hb := (hfull M u 0).2
      have hi : |∫ γ, velocityε M φ ε u 0 γ ∂Qε M φ ε u 0| ≤
          ∫ γ, |velocityε M φ ε u 0 γ| ∂Qε M φ ε u 0 := abs_integral_le_integral_abs
      linarith only [hb, hi, abs_nonneg (Fε M φ ε u 0)]
    have hD2 : Integrable (fun M => D M ^ (2 : ℕ)) P := by
      simpa only [Real.rpow_two] using hDp 2 (by norm_num)
    refine ⟨fun M => 2 * C * D M ^ (2 : ℕ), hD2.const_mul (2 * C), ?_, ?_⟩
    · intro M u hmu
      rw [abs_mul]
      exact (mul_le_mul (hTb M) (hFb M ⟨u, hu u hmu⟩ 0) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hC) (hD0 M))).trans_eq (by ring)
    · intro M u hmu
      rw [abs_mul]
      exact (mul_le_mul (hTb M) (hDb M ⟨u, hu u hmu⟩) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hC) (hD0 M))).trans_eq (by ring)
  -- The expected product is integrable before differentiating it.
  have hprod (u : ℝ) : Integrable (fun M => T M * Fε M φ ε u 0) P := by
    obtain ⟨G, hG, hbound, _⟩ := hmajor u
    exact hG.mono' (hT.aestronglyMeasurable.mul (hF u).aestronglyMeasurable)
      (Eventually.of_forall fun M => hbound M u ⟨by linarith, by linarith⟩)
  refine ⟨hprod, fun x => ?_⟩
  obtain ⟨G, hG, _, hbound⟩ := hmajor x
  have hx : x ∈ Icc (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hdi : Integrable (fun M => T M * deriv (fun v => Fε M φ ε v 0) x) P :=
    hG.mono' (hT.mul (hDm x)).aestronglyMeasurable
      (Eventually.of_forall fun M => hbound M x hx)
  -- The expected insertion is continuous by the same local majorant.
  have hc : ContinuousAt (fun u => ∫ M,
      T M * deriv (fun v => Fε M φ ε v 0) u ∂P) x := by
    apply continuousAt_of_dominated (Eventually.of_forall fun u =>
      (hT.mul (hDm u)).aestronglyMeasurable) ?_ hG
      (Eventually.of_forall fun M => (continuous_const.mul (hderivcont M)).continuousAt)
    filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with u hu
    exact Eventually.of_forall fun M => hbound M u hu
  -- Pathwise FTC and absolutely integrable signed Fubini give the expected increment.
  have hFTC (u : ℝ) (hu : u ∈ Icc (x - 1) (x + 1)) :
      (∫ M, T M * Fε M φ ε u 0 ∂P) = (∫ M, T M * Fε M φ ε x 0 ∂P) +
        ∫ t in x..u, ∫ M, T M * deriv (fun v => Fε M φ ε v 0) t ∂P := by
    have hsub := uIcc_subset_Icc hx hu
    have hi : Integrable (fun z : ℝ × PolyModel β n.val =>
        T z.2 * deriv (fun v => Fε z.2 φ ε v 0) z.1)
        ((volume.restrict (uIoc x u)).prod P) := by
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc x u)) :=
        Real.isFiniteMeasure_restrict_Ioc _ _
      have hmajori := (integrable_const (μ := volume.restrict (uIoc x u)) (1 : ℝ)).mul_prod hG
      apply hmajori.mono' hjoint.aestronglyMeasurable
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae
        (ae_restrict_mem measurableSet_uIoc)] with z hz
      simpa only [one_mul, Real.norm_eq_abs] using hbound z.2 z.1 (hsub (uIoc_subset_uIcc hz))
    have hp (M : PolyModel β n.val) :
        (∫ t in x..u, T M * deriv (fun v => Fε M φ ε v 0) t) =
          T M * Fε M φ ε u 0 - T M * Fε M φ ε x 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => ((hdiff M t).hasDerivAt).const_mul (T M))
        ((continuous_const.mul (hderivcont M)).intervalIntegrable x u)
    have he := (intervalIntegral_integral_swap hi).trans
      (integral_congr_ae (Eventually.of_forall hp))
    rw [integral_sub (hprod u) (hprod x)] at he
    linarith only [he]
  -- FTC for the continuous expected insertion identifies the derivative at x.
  have hmavg : AEStronglyMeasurable (fun t => ∫ M,
      T M * deriv (fun v => Fε M φ ε v 0) t ∂P) volume :=
    hjoint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have hp := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (a := x)) hmavg.stronglyMeasurableAtFilter hc
  have hd := hp.const_add (∫ M, T M * Fε M φ ε x 0 ∂P)
  refine ⟨hdi, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with u hu
  exact hFTC u hu

end PathLaws.StationaryOCY.BF.Removal

namespace PathLaws.StationaryOCY.BF

open Removal

/-- Removing the common absolute terminal cutoff gives the mollified
multilevel integration-by-parts identity; Z, `lem:mollified-ibp`,
pinned ZH-E6 (35)–(39). -/
theorem mollified_ibp_of_deps
    (hspatial : ∀ {β : PositiveReal} {n : ℕ+}
    (M : PolyModel β n.val) (φ : RealMollifier) (ε : Scale)
    (k : Fin (n.val + 1)),
    (∀ x : ℝ,
      Integrable (velocityε M φ ε x k) (Qε M φ ε x k) ∧
      HasDerivAt (fun u => Fε M φ ε u k)
        (∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k) x) ∧
    Continuous (fun x : ℝ =>
      ∫ γ, velocityε M φ ε x k γ ∂Qε M φ ε x k))
    (hmoment : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ),
    ∃ D : PolyModel β n.val → ℝ,
      AEMeasurable D P ∧
      (∀ M, 1 ≤ D M) ∧
      (∀ p : ℝ, 0 < p → Integrable (fun M => D M ^ p) P) ∧
      (∀ M L (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k)
          (Q_L M φ ε A χ hχ L u k) ∧
        |F_L M φ ε A χ hχ L u k| +
          (∫ γ, |velocityε M φ ε u k γ|
            ∂Q_L M φ ε A χ hχ L u k) ≤ D M) ∧
      (∀ M (u : Set.Icc (-(A : ℝ)) A) k,
        Integrable (velocityε M φ ε u k) (Qε M φ ε u k) ∧
        |Fε M φ ε u k| +
          (∫ γ, |velocityε M φ ε u k γ| ∂Qε M φ ε u k) ≤ D M))
    (hlocal : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale) (A : ℝ≥0)
    (χ : ℝ → ℝ) (hχ : StationaryOneLevel.is_cutoff_profile χ)
    (L : StationaryOneLevel.CutoffScale A)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → Set.Icc (-(A : ℝ)) A)
    (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m)
    (x : Set.Icc (-(A : ℝ)) A),
    let T := fun M => f.val (Fvec_L M φ ε A χ hχ L y k)
    (∀ M : PolyModel β n.val, Integrable (velocityε M φ ε x 0)
      (Q_L M φ ε A χ hχ L x 0)) ∧
    Integrable (fun M => T M *
      ∫ γ, velocityε M φ ε x 0 γ
        ∂Q_L M φ ε A χ hχ L x 0) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
        K_L M φ ε A χ hχ L (k j) x (y j)) P) ∧
    (∫ M, T M *
      (∫ γ, velocityε M φ ε x 0 γ
        ∂Q_L M φ ε A χ hχ L x 0) ∂P) =
      ∑ j, ∫ M,
        testPartial f j (Fvec_L M φ ε A χ hχ L y k) *
          K_L M φ ε A χ hχ L (k j) x (y j) ∂P) :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier) (ε : Scale)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m) (x : ℝ),
    let T := fun M => f.val (Fvecε M φ ε y k)
    (∀ u, Integrable (fun M => T M * Fε M φ ε u 0) P) ∧
    Integrable (fun M => T M *
      deriv (fun u => Fε M φ ε u 0) x) P ∧
    (∀ j, Integrable (fun M =>
      testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j)) P) ∧
    HasDerivAt
      (fun u => ∫ M, T M * Fε M φ ε u 0 ∂P)
      (∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j) ∂P) x ∧
    (∫ M, T M * deriv (fun u => Fε M φ ε u 0) x ∂P) =
      ∑ j, ∫ M, testPartial f j (Fvecε M φ ε y k) *
        Kε M φ ε (k j) x (y j) ∂P := by
  intro β n P _ hB hind φ ε m hm y k f x
  classical
  obtain ⟨χ, hχ⟩ := StationaryOneLevel.exists_cutoff_profile_provider
  let A : ℝ≥0 := ⟨|x| + ∑ j, |y j| + 2, by positivity⟩
  have hx : x ∈ Icc (-(A : ℝ)) A := by
    have hs : 0 ≤ ∑ j, |y j| := Finset.sum_nonneg fun j _ => abs_nonneg (y j)
    change -(|x| + ∑ j, |y j| + 2) ≤ x ∧ x ≤ |x| + ∑ j, |y j| + 2
    constructor <;> linarith only [hs, neg_abs_le x, le_abs_self x]
  have hy (j : Fin m) : y j ∈ Icc (-(A : ℝ)) A := by
    have hs := Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ j)
    change -(|x| + ∑ i, |y i| + 2) ≤ y j ∧ y j ≤ |x| + ∑ i, |y i| + 2
    constructor <;> linarith only [hs, abs_nonneg x, neg_abs_le (y j), le_abs_self (y j)]
  let yg := fun j => (⟨y j, hy j⟩ : Icc (-(A : ℝ)) A)
  let xg : Icc (-(A : ℝ)) A := ⟨x, hx⟩
  let L : ℕ → StationaryOneLevel.CutoffScale A := fun r =>
    ⟨(r : ℝ) + (A + 2), by have := Nat.cast_nonneg (α := ℝ) r; linarith⟩
  have hL : Tendsto L atTop (Filter.comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr ((tendsto_natCast_atTop_atTop :
      Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop).atTop_add
        (tendsto_const_nhds (x := (A : ℝ) + 2)))
  let v := fun r (M : PolyModel β n.val) =>
    f.val (Fvec_L M φ ε A χ hχ (L r) yg k) *
      ∫ γ, velocityε M φ ε x 0 γ ∂Q_L M φ ε A χ hχ (L r) xg 0
  let w := fun r (M : PolyModel β n.val) j =>
    testPartial f j (Fvec_L M φ ε A χ hχ (L r) yg k) *
      K_L M φ ε A χ hχ (L r) (k j) xg (yg j)
  have hcut (r : ℕ) := hlocal P hB hind φ ε A χ hχ (L r) hm yg k f xg
  -- Equation (35): all marked free energies and the velocity insertion converge.
  have hvec (M : PolyModel β n.val) :
      Tendsto (fun r => Fvec_L M φ ε A χ hχ (L r) yg k) atTop
        (𝓝 (Fvecε M φ ε y k)) :=
    tendsto_pi_nhds.mpr fun j => cutoff_free_energy_tendsto M φ ε A χ hχ L hL (yg j) (k j)
  have hv (M : PolyModel β n.val) : Tendsto (fun r => v r M) atTop
      (𝓝 (f.val (Fvecε M φ ε y k) * deriv (fun u => Fε M φ ε u 0) x)) := by
    have hi := (cutoff_integral_tendsto (smoothedModel M φ ε) A χ hχ L hL xg 0
      (velocityε M φ ε x 0) ((hspatial M φ ε 0).1 x).1).2
    have hder : (∫ γ, velocityε M φ ε x 0 γ ∂Q (smoothedModel M φ ε) xg.val 0) =
        deriv (fun u => Fε M φ ε u 0) x := ((hspatial M φ ε 0).1 x).2.deriv.symm
    rw [hder] at hi
    exact (f.property.1.continuous.tendsto _ |>.comp (hvec M)).mul hi
  -- The common moment majorant dominates the left side independently of the cutoff.
  obtain ⟨D, _, hD1, hDp, hcutbound, _⟩ := hmoment P hB φ ε A χ hχ
  obtain ⟨C, hC, hgrowth, hpartial⟩ := test_growth f
  have hD0 (M : PolyModel β n.val) : 0 ≤ D M := zero_le_one.trans (hD1 M)
  have hFb (r : ℕ) (M : PolyModel β n.val) (j : Fin m) :
      |F_L M φ ε A χ hχ (L r) (yg j) (k j)| ≤ D M := by
    have hb := (hcutbound M (L r) (yg j) (k j)).2
    have hn : 0 ≤ ∫ γ, |velocityε M φ ε (yg j) (k j) γ|
        ∂Q_L M φ ε A χ hχ (L r) (yg j) (k j) := integral_nonneg fun _ => abs_nonneg _
    linarith only [hb, hn]
  have hTb (r : ℕ) (M : PolyModel β n.val) :
      |f.val (Fvec_L M φ ε A χ hχ (L r) yg k)| ≤ 2 * C * D M := by
    have hnorm : ‖Fvec_L M φ ε A χ hχ (L r) yg k‖ ≤ D M :=
      (pi_norm_le_iff_of_nonneg (hD0 M)).mpr (hFb r M)
    have hb := (hgrowth (Fvec_L M φ ε A χ hχ (L r) yg k)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hnorm) hC)
    have hd := mul_le_mul_of_nonneg_left (hD1 M) hC
    linarith only [hb, hd]
  have hVb (r : ℕ) (M : PolyModel β n.val) :
      |∫ γ, velocityε M φ ε x 0 γ ∂Q_L M φ ε A χ hχ (L r) xg 0| ≤ D M := by
    have hb := (hcutbound M (L r) xg 0).2
    have hi : |∫ γ, velocityε M φ ε x 0 γ ∂Q_L M φ ε A χ hχ (L r) xg 0| ≤
        ∫ γ, |velocityε M φ ε x 0 γ| ∂Q_L M φ ε A χ hχ (L r) xg 0 :=
      abs_integral_le_integral_abs
    linarith only [hb, hi, abs_nonneg (F_L M φ ε A χ hχ (L r) xg 0)]
  have hD2 : Integrable (fun M => D M ^ (2 : ℕ)) P := by
    simpa only [Real.rpow_two] using hDp 2 (by norm_num)
  have hleft := dominated_limit P v
    (fun M => f.val (Fvecε M φ ε y k) * deriv (fun u => Fε M φ ε u 0) x)
    (fun M => 2 * C * D M ^ (2 : ℕ))
    (fun r => (hcut r).2.1.aestronglyMeasurable) (hD2.const_mul (2 * C))
    (fun r M => by
      dsimp only [v]
      rw [abs_mul]
      exact (mul_le_mul (hTb r M) (hVb r M) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hC) (hD0 M))).trans_eq (by ring)) hv
  -- Equations (36)–(37): bounded replica pairings converge, as do the partials.
  have hw (j : Fin m) : Integrable
      (fun M => testPartial f j (Fvecε M φ ε y k) * Kε M φ ε (k j) x (y j)) P ∧
      Tendsto (fun r => ∫ M, w r M j ∂P) atTop
        (𝓝 (∫ M, testPartial f j (Fvecε M φ ε y k) * Kε M φ ε (k j) x (y j) ∂P)) := by
    apply dominated_limit P (fun r M => w r M j) _
      (fun _ => C * (2 * n.val + 1))
      (fun r => ((hcut r).2.2.1 j).aestronglyMeasurable) (integrable_const _)
    · intro r M
      have hK := cutoff_kernel_bound (smoothedModel M φ ε) (primitiveε φ ε)
        A χ hχ (L r) (k j) xg (yg j)
      change |K_L M φ ε A χ hχ (L r) (k j) xg (yg j)| ≤
        2 * (n.val - (k j).val : ℕ) + 1 at hK
      have hn : ((n.val - (k j).val : ℕ) : ℝ) ≤ n.val := Nat.cast_le.mpr (Nat.sub_le _ _)
      have hKb : |K_L M φ ε A χ hχ (L r) (k j) xg (yg j)| ≤ 2 * n.val + 1 := by
        linarith only [hK, hn]
      dsimp only [w]
      rw [abs_mul]
      exact mul_le_mul (hpartial j _) hKb (abs_nonneg _) hC
    · intro M
      exact (((f.property.1.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := Pi.single j 1))).tendsto _ |>.comp (hvec M)).mul
          (cutoff_kernel_tendsto (smoothedModel M φ ε) (primitiveε φ ε)
            A χ hχ L hL (k j) xg (yg j))
  -- Equation (38): pass the localized identity to expectations.
  have hright := tendsto_finsetSum Finset.univ (fun j _ => (hw j).2)
  have he := tendsto_nhds_unique
    (hleft.2.congr (fun r => (hcut r).2.2.2)) hright
  -- Equation (39) identifies the uncut expected derivative.
  have hExpected := expected_derivative_of_deps hspatial hmoment P hB φ ε y k f
  have hd := (hExpected.2 x).2
  rw [he] at hd
  exact ⟨hExpected.1, hleft.1, fun j => (hw j).1, hd, he⟩

end PathLaws.StationaryOCY.BF
