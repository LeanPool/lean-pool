/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Coincidences

/-! # Free energy identity -/

@[expose] public section

/-!
# The multilevel free-energy identity

Z, `thm:multilevel-identity`. Parallel-mode core consuming the exact
cutoff-removal and covariance-kernel-limit contracts. Moment domination,
uniform derivative convergence, and the positive-level coincidence
extension are proved in this task's modules.
-/

open MeasureTheory ProbabilityTheory GaussianAnalysis Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.BF

/-- Removing smoothing gives the multilevel free-energy identity, including
positive-level coincidences and the level-zero half-weight;
Z, `thm:multilevel-identity`. -/
theorem multilevel_free_energy_identity_of_deps
    (h_mollified_ibp : ∀ {β : PositiveReal} {n : ℕ+}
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
        Kε M φ ε (k j) x (y j) ∂P)
    (h_pairing_kernel_limits : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (φ : RealMollifier) (k : Fin (n.val + 1))
    (p : ℝ) (_hp : 0 < p),
    (∀ (y : ℝ) (J : Set ℝ), IsCompact J → y ∉ J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x y)
        (fun x => κ M.val k x y) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => offError M φ ε k y J ^ p) P ∧
        (∫⁻ M, offError M φ ε k y J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, offError M φ ε k y J ^ p ∂P)
        smoothingLimit (𝓝 0)) ∧
    (∀ J : Set ℝ, IsCompact J →
      (∀ M : PolyModel β n.val, TendstoUniformlyOn
        (fun ε x => Kε M φ ε k x x)
        (fun x => κ M.val k x x) smoothingLimit J) ∧
      (∀ ε, AEMeasurable (fun M => diagonalError M φ ε k J ^ p) P ∧
        (∫⁻ M, diagonalError M φ ε k J ^ p ∂P) < ∞) ∧
      Filter.Tendsto
        (fun ε => ∫⁻ M, diagonalError M φ ε k J ^ p ∂P)
        smoothingLimit (𝓝 0))) :
    ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (PolyModel β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val.val i) P)
    (_hind : iIndepFun (fun i M => M.val.val i) P)
    (φ : RealMollifier)
    {m : ℕ} (_hm : 0 < m)
    (y : Fin m → ℝ) (k : Fin m → Fin (n.val + 1))
    (f : BoundedGradientTest m),
    (∀ x, Integrable
      (fun M => f.val (Fvec M y k) * F M.val x 0) P) ∧
    Continuous (fun x => ∫ M,
      f.val (Fvec M y k) * F M.val x 0 ∂P) ∧
    (∀ x, (∀ j, k j = 0 → x ≠ y j) →
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      HasDerivAt
        (fun u => ∫ M, f.val (Fvec M y k) * F M.val u 0 ∂P)
        (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P) x) ∧
    (∀ x,
      (∀ ε : Scale, Integrable (fun M =>
        f.val (Fvecε M φ ε y k) *
          deriv (fun u => Fε M φ ε u 0) x) P) ∧
      (∀ j, Integrable (fun M =>
        testPartial f j (Fvec M y k) * κ M.val (k j) x (y j)) P) ∧
      Filter.Tendsto
        (fun ε => ∫ M,
          f.val (Fvecε M φ ε y k) *
            deriv (fun u => Fε M φ ε u 0) x ∂P)
        smoothingLimit
        (𝓝 (∑ j, ∫ M,
          testPartial f j (Fvec M y k) * κ M.val (k j) x (y j) ∂P))) := by
  intro β n P _ hB hind φ m hm y k f
  classical
  have : NeBot smoothingLimit := Identity.smoothing_neBot
  have : smoothingLimit.IsCountablyGenerated := by unfold smoothingLimit; infer_instance
  let B : ℝ := 2 * (n.val : ℝ) + 1
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨_, C, hC, hb⟩ := Identity.partial_regular f
  let Aε (ε : Scale) (u : ℝ) := ∫ M, f.val (Fvecε M φ ε y k) * Fε M φ ε u 0 ∂P
  let A (u : ℝ) := ∫ M, f.val (Fvec M y k) * F M.val u 0 ∂P
  let Dε (j : Fin m) (ε : Scale) (u : ℝ) := ∫ M,
    testPartial f j (Fvecε M φ ε y k) * Kε M φ ε (k j) u (y j) ∂P
  let D (j : Fin m) (u : ℝ) := ∫ M,
    testPartial f j (Fvec M y k) * κ M.val (k j) u (y j) ∂P
  -- The uncut mollified IBP identity is the derivative at every start.
  have hibp (ε : Scale) (u : ℝ) := h_mollified_ibp P hB hind φ ε hm y k f u
  have hK (j : Fin m) (ε : Scale) (u : ℝ) (M : PolyModel β n.val) :
      |Kε M φ ε (k j) u (y j)| ≤ B := Identity.mollified_kernel_bound M φ ε (k j) u (y j)
  -- At a fixed start use the diagonal limit exactly for coincident marks.
  have hpoint (j : Fin m) (u : ℝ) (M : PolyModel β n.val) :
      Tendsto (fun ε => Kε M φ ε (k j) u (y j)) smoothingLimit
        (𝓝 (κ M.val (k j) u (y j))) := by
    by_cases hj : y j = u
    · have ht := ((h_pairing_kernel_limits P φ (k j) 1 zero_lt_one).2 {u}
        isCompact_singleton).1 M
      simpa only [hj] using ht.tendsto_at (mem_singleton u)
    · exact (((h_pairing_kernel_limits P φ (k j) 1 zero_lt_one).1 (y j) {u}
        isCompact_singleton (by simpa only [mem_singleton_iff] using hj)).1 M).tendsto_at
          (mem_singleton u)
  have hκ (j : Fin m) (u : ℝ) (M : PolyModel β n.val) :
      |κ M.val (k j) u (y j)| ≤ B :=
    le_of_tendsto (hpoint j u M).abs (Eventually.of_forall fun ε => hK j ε u M)
  -- Bounded kernels and bounded test derivatives pass through expectation.
  have hentry (j : Fin m) (u : ℝ) := Identity.weighted_kernel_limit P φ y k f j
    (fun ε M => Kε M φ ε (k j) u (y j)) (fun M => κ M.val (k j) u (y j))
    (fun ε => (hibp ε u).2.2.1 j) B (fun ε M => hK j ε u M) (hpoint j u)
  have hprod (u : ℝ) := Identity.product_tendsto P hB φ y k f u
  have hderiv (ε : Scale) (u : ℝ) : HasDerivAt (Aε ε) (∑ j, Dε j ε u) u :=
    (hibp ε u).2.2.2.1
  -- The deterministic derivative bound gives continuity of the limiting product.
  let N : ℝ≥0 := ⟨∑ _j : Fin m, C * B,
    Finset.sum_nonneg fun _ _ => mul_nonneg hC hB0⟩
  have hLip (ε : Scale) : LipschitzWith N (Aε ε) := by
    have hbound (u : ℝ) : ‖deriv (Aε ε) u‖ ≤ (N : ℝ) := by
      rw [(hderiv ε u).deriv]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      have hh := norm_integral_le_of_norm_le_const (μ := P) (C := C * B)
        (f := fun M : PolyModel β n.val => testPartial f j (Fvecε M φ ε y k) * Kε M φ ε (k j) u (y
          j))
        (Eventually.of_forall fun M => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb j _) (hK j ε u M) (abs_nonneg _) hC)
      simpa only [probReal_univ, mul_one] using hh
    apply lipschitzWith_of_nnNorm_deriv_le (fun u => (hderiv ε u).differentiableAt)
    intro u
    exact_mod_cast hbound u
  have hA : Continuous A := by
    have hLip0 : LipschitzWith N A := by
      intro u v
      exact le_of_tendsto ((hprod u).2.2.edist (hprod v).2.2)
        (Eventually.of_forall fun ε => hLip ε u v)
    exact hLip0.continuous
  -- Add and subtract the mixed product on compacts avoiding each mark.
  have huniform (j : Fin m) (I : Set ℝ) (hI : IsCompact I) (hIy : y j ∉ I) :
      TendstoUniformlyOn (Dε j) (D j) smoothingLimit I := by
    let E (ε : Scale) (M : PolyModel β n.val) := (offError M φ ε (k j) (y j) I).toReal
    have hraw := (h_pairing_kernel_limits P φ (k j) 1 zero_lt_one).1 (y j) I hI hIy
    have herrBound (ε : Scale) (M : PolyModel β n.val) :
        offError M φ ε (k j) (y j) I ≤ ENNReal.ofReal (2 * B) := by
      apply iSup_le
      intro u
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
        ((add_le_add (hK j ε u.val M) (hκ j u.val M)).trans_eq (by ring)))
    have hfin (ε : Scale) (M : PolyModel β n.val) : offError M φ ε (k j) (y j) I < ∞ :=
      lt_of_le_of_lt (herrBound ε M) ENNReal.ofReal_lt_top
    have hme (ε : Scale) : AEMeasurable (fun M => offError M φ ε (k j) (y j) I) P := by
      simpa only [ENNReal.rpow_one] using (hraw.2.1 ε).1
    have hli (ε : Scale) : (∫⁻ M, offError M φ ε (k j) (y j) I ∂P) ≠ ∞ := by
      have hh := (hraw.2.1 ε).2
      simpa only [ENNReal.rpow_one] using hh.ne
    have he (ε : Scale) : Integrable (E ε) P := integrable_toReal_of_lintegral_ne_top (hme ε) (hli
      ε)
    have heq (ε : Scale) : (∫ M, E ε M ∂P) =
        (∫⁻ M, offError M φ ε (k j) (y j) I ∂P).toReal :=
      integral_toReal (hme ε) (Eventually.of_forall (hfin ε))
    have hte : Tendsto (fun ε => ∫ M, E ε M ∂P) smoothingLimit (𝓝 0) := by
      have ht : Tendsto (fun ε => ∫⁻ M, offError M φ ε (k j) (y j) I ∂P)
          smoothingLimit (𝓝 0) := by
        simpa only [ENNReal.rpow_one] using hraw.2.2
      simpa only [heq, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have herr (ε : Scale) (u : ℝ) (hu : u ∈ I) (M : PolyModel β n.val) :
        |Kε M φ ε (k j) u (y j) - κ M.val (k j) u (y j)| ≤ E ε M := by
      have hs : ENNReal.ofReal |Kε M φ ε (k j) u (y j) - κ M.val (k j) u (y j)| ≤
          offError M φ ε (k j) (y j) I := le_iSup_of_le ⟨u, hu⟩ le_rfl
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono (hfin ε M).ne hs
    exact Identity.uniform_weighted_limit P
      (fun ε M => testPartial f j (Fvecε M φ ε y k)) (fun M => testPartial f j (Fvec M y k))
      (fun ε u M => Kε M φ ε (k j) u (y j)) (fun u M => κ M.val (k j) u (y j))
      E I B C hC (fun ε u => (hibp ε u).2.2.1 j) (fun u => (hentry j u).1)
      (Identity.partial_error P φ y k f j).1 he (hK j) (fun M => hb j _) herr
      (Identity.partial_error P φ y k f j).2 hte
  -- Uniform convergence of derivatives identifies the derivative away from all marks.
  have haway (x : ℝ) (hx : ∀ j, x ≠ y j) : HasDerivAt A (∑ j, D j x) x := by
    have hU : (range y)ᶜ ∈ 𝓝 x := (finite_range y).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨j, hj⟩; exact hx j hj.symm)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    let I := Icc (x - δ / 2) (x + δ / 2)
    have hI : I ∈ 𝓝 x := Icc_mem_nhds (by linarith only [hδ]) (by linarith only [hδ])
    have hIy (j : Fin m) : y j ∉ I := by
      intro hj
      have hd : |y j - x| ≤ δ / 2 := abs_le.mpr
        ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
      have hmem : y j ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hd.trans_lt (half_lt_self hδ)
      exact hball hmem ⟨j, rfl⟩
    have hsum (s : Finset (Fin m)) : TendstoUniformlyOn
        (fun ε u => ∑ j ∈ s, Dε j ε u) (fun u => ∑ j ∈ s, D j u) smoothingLimit I := by
      induction s using Finset.induction_on with
      | empty =>
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro η hη
        exact Eventually.of_forall fun _ u _ => by simpa only [Finset.sum_empty, dist_self] using hη
      | @insert j s hj ih =>
        simpa only [Finset.sum_insert, hj, not_false_eq_true, Pi.add_apply] using!
          (huniform j I isCompact_Icc (hIy j)).add ih
    apply hasDerivAt_of_tendstoUniformlyOnFilter
      ((hsum Finset.univ).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hI))
      (Eventually.of_forall fun q => hderiv q.1 q.2)
    exact Eventually.of_forall fun u => (hprod u).2.2
  -- Spatial density domination and atomlessness extend positive-level coincidences.
  have hDcont (x : ℝ) (hx : ∀ j, k j = 0 → x ≠ y j) :
      ContinuousAt (fun u => ∑ j, D j u) x := by
    apply tendsto_finsetSum
    intro j _
    apply continuousAt_of_dominated (bound := fun _ => C * B)
    · exact Eventually.of_forall fun u => (hentry j u).1.aestronglyMeasurable
    · exact Eventually.of_forall fun u => Eventually.of_forall fun M => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb j _) (hκ j u M) (abs_nonneg _) hC
    · exact integrable_const _
    · exact Eventually.of_forall fun M => continuousAt_const.mul
        (Identity.coefficient_continuousAt M (k j) (y j) x (hx j))
  have hdomain (x : ℝ) (hx : ∀ j, k j = 0 → x ≠ y j) : HasDerivAt A (∑ j, D j x) x := by
    let S := range y \ {x}
    have hfS : S.Finite := (finite_range y).sdiff
    have hS : Sᶜ ∈ 𝓝 x := hfS.isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨_, h⟩; exact h rfl)
    have hnear : ∀ᶠ u in 𝓝[≠] x, HasDerivAt A (∑ j, D j u) u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hS, self_mem_nhdsWithin] with u hu hux
      apply haway u
      intro j hj
      exact hu ⟨⟨j, hj.symm⟩, hux⟩
    have hAz : Tendsto (fun u => A u - A x) (𝓝[≠] x) (𝓝 0) := by
      simpa only [sub_self] using ((hA.tendsto x).sub_const (A x)).mono_left nhdsWithin_le_nhds
    have hiz : Tendsto (fun u : ℝ => u - x) (𝓝[≠] x) (𝓝 0) := by
      simpa only [id_eq, sub_self] using!
        ((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 x) (𝓝 x)).sub_const x).mono_left
          nhdsWithin_le_nhds
    have hDz : Tendsto (fun u => (∑ j, D j u) / 1) (𝓝[≠] x) (𝓝 (∑ j, D j x)) := by
      simpa only [div_one] using (hDcont x hx).tendsto.mono_left nhdsWithin_le_nhds
    have hslope := HasDerivAt.lhopital_zero_nhdsNE (hnear.mono fun u hu => hu.sub_const (A x))
      (Eventually.of_forall fun u => (hasDerivAt_id u).sub_const x)
      (Eventually.of_forall fun _ => one_ne_zero) hAz hiz hDz
    apply hasDerivAt_iff_tendsto_slope.mpr
    simpa only [slope_fun_def_field, id_eq] using! hslope
  refine ⟨fun x => (hprod x).2.1, hA, fun x hx => ⟨fun j => (hentry j x).1, hdomain x hx⟩,
    fun x => ⟨fun ε => (hibp ε x).2.1, fun j => (hentry j x).1, ?_⟩⟩
  -- Finally return to the mollified identity at each coincidence.
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => (hentry j x).2)
  exact hsum.congr' (Eventually.of_forall fun ε => (hibp ε x).2.2.2.2.symm)

end PathLaws.StationaryOCY.BF
