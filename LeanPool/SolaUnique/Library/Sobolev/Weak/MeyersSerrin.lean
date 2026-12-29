/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import LeanPool.SolaUnique.Library.Common.Sobolev.MollifierSequence
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Meyers–Serrin on arbitrary open sets

Every `u ∈ W^{1,r}(Ω)`, `1 ≤ r < ∞`, on an arbitrary open `Ω ⊆ ℝⁿ` is a norm limit of elements
whose values are represented by functions smooth on `Ω` (`exists_smoothOn_approx`).

The proof works directly on the coordinate graph `W^{1,r}(Ω) ⊆ Lʳ(Ω) × Lʳ(Ω; ℝⁿ)`:

* `eLpNorm_mollifyAtLevel_le`: Young's bound `‖ρ_k ⋆ v‖_r ≤ ‖v‖_r` for the normalized mollifier
`ρ_k`
  (Hölder in the form `ENNReal.lintegral_mul_norm_pow_le`, then Tonelli);
* `eventually_eLpNorm_mollifyAtLevel_sub_le`: `ρ_k ⋆ v → v` in `Lʳ(ℝⁿ)` (density of `C_c^∞` plus
uniform
  continuity, with the Young bound for the remainder);
* `fderiv_mollifyAtLevel`: `∂ᵢ(ρ_k ⋆ v) = ρ_k ⋆ Hᵢ` when `Hᵢ` is a weak derivative of `v` on `ℝⁿ`;
* `W2_local_weak`: for `ψ ∈ C_c^∞(Ω)`, `ψ u` has weak gradient `ψ Du + u ∇ψ` on `ℝⁿ`;
* `W2_approx`: a compact exhaustion `K m` of `Ω`, cutoffs `χ m`, the telescoping partition of
  unity `ψ j = χ j - χ (j - 1)`, and mollification of each `ψ j u` at a scale small enough that
  the pieces are locally finite in `Ω` and the errors sum to at most `δ` (Fatou for the limit);
* `hasWeakGradient_of_contDiffOn`: a function smooth on `Ω` has its classical gradient as weak
  gradient (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`);
* `W2_main`: assembly of the approximating sequence and convergence in the product norm.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace

section W2Helpers

open Set Metric ContinuousLinearMap
open scoped ENNReal Convolution

variable {n : ℕ}

/-- `U · f` is integrable when `U ∈ Lᵖ(Ω)`, `p ≥ 1`, and `f` is continuous with compact support
inside `Ω`. -/
theorem W2_integrable_mul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : (Fin n → ℝ) → ℝ} (hU : MemLp U p (volume.restrict (Ω : Set (Fin n → ℝ))))
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfΩ : tsupport f ⊆ Ω) : Integrable (fun x => U x * f x) volume := by
  have hK : IsCompact (tsupport f) := hfc.isCompact
  have h1 : IntegrableOn U (tsupport f) volume := by
    have := (hU.locallyIntegrable hp).integrableOn_isCompact hK
    rwa [IntegrableOn, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr hfΩ] at this
  have h2 := h1.mul_continuousOn hf.continuousOn hK
  exact h2.integrable_of_forall_notMem_eq_zero fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]

/-- Localization: for `ψ ∈ C^∞_c(Ω)`, the product `ψ U` has the weak gradient
`ψ G + U ∇ψ` on the whole space. -/
theorem W2_local_weak {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : (Fin n → ℝ) → ℝ} {G : Fin n → (Fin n → ℝ) → ℝ}
    (hU : MemLp U p (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hG : ∀ i, MemLp (G i) p (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hw : HasWeakGradient Ω U (fun x i => G i x))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) (i : Fin n) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ψ x * U x * fderiv ℝ φ x (Pi.single i 1) =
      -∫ x, (ψ x * G i x + U x * fderiv ℝ ψ x (Pi.single i 1)) * φ x := by
  have hχ : ContDiff ℝ ∞ (fun x => ψ x * φ x) := hψ.mul hφ
  have hχc : HasCompactSupport (fun x => ψ x * φ x) := hψc.mul_right
  have hχΩ : tsupport (fun x => ψ x * φ x) ⊆ Ω := tsupport_mul_subset_left.trans hψΩ
  obtain ⟨-, -, h3⟩ := hw i _ hχ hχc hχΩ
  set e : Fin n → ℝ := Pi.single i 1 with he
  have hder : ∀ x, fderiv ℝ (fun x => ψ x * φ x) x e =
      ψ x * fderiv ℝ φ x e + φ x * fderiv ℝ ψ x e := by
    intro x
    change fderiv ℝ (ψ * φ) x e = _
    rw [fderiv_mul (hψ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp [smul_eq_mul]
  simp only [hder] at h3
  have hdφ : Continuous fun x => fderiv ℝ φ x e :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ : Continuous fun x => fderiv ℝ ψ x e :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψΩ h)
  have hdψ0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) → fderiv ℝ ψ x e = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ ψ x e)
      fun h => hx (hψΩ (tsupport_directionalDerivative_subset ψ e h))
  have I1 : Integrable (fun x => U x * (ψ x * fderiv ℝ φ x e)) volume :=
    W2_integrable_mul hp hU (hψ.continuous.mul hdφ) hψc.mul_right
      (tsupport_mul_subset_left.trans hψΩ)
  have I2 : Integrable (fun x => U x * (φ x * fderiv ℝ ψ x e)) volume :=
    W2_integrable_mul hp hU (hφ.continuous.mul hdψ) hφc.mul_right
      (tsupport_mul_subset_right.trans ((tsupport_directionalDerivative_subset ψ e).trans hψΩ))
  have I3 : Integrable (fun x => G i x * (ψ x * φ x)) volume :=
    W2_integrable_mul hp (hG i) (hψ.continuous.mul hφ.continuous) hχc hχΩ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hψ0 x hx, hdψ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hψ0 x hx])] at h3
  have eL : ∫ x, ψ x * U x * fderiv ℝ φ x e = ∫ x, U x * (ψ x * fderiv ℝ φ x e) := by
    congr 1; ext x; ring
  have eR : ∫ x, (ψ x * G i x + U x * fderiv ℝ ψ x e) * φ x =
      (∫ x, G i x * (ψ x * φ x)) + ∫ x, U x * (φ x * fderiv ℝ ψ x e) := by
    rw [integral_congr_ae (Eventually.of_forall fun x =>
      (by ring : (ψ x * G i x + U x * fderiv ℝ ψ x e) * φ x =
        G i x * (ψ x * φ x) + U x * (φ x * fderiv ℝ ψ x e))), integral_add I3 I2]
  have eS : ∫ x, U x * (ψ x * fderiv ℝ φ x e + φ x * fderiv ℝ ψ x e) =
      (∫ x, U x * (ψ x * fderiv ℝ φ x e)) + ∫ x, U x * (φ x * fderiv ℝ ψ x e) := by
    rw [integral_congr_ae (Eventually.of_forall fun x =>
      (by ring : U x * (ψ x * fderiv ℝ φ x e + φ x * fderiv ℝ ψ x e) =
        U x * (ψ x * fderiv ℝ φ x e) + U x * (φ x * fderiv ℝ ψ x e))), integral_add I1 I2]
  rw [eL, eR]
  rw [eS] at h3
  linear_combination h3

/-- `ψ U ∈ Lᵖ(ℝⁿ)` when `U ∈ Lᵖ(Ω)` and `ψ` is continuous with compact support in `Ω`. -/
theorem W2_memLp_mul {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ≥0∞}
    {U : (Fin n → ℝ) → ℝ} (hUm : StronglyMeasurable U)
    (hU : MemLp U p (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) : MemLp (fun x => ψ x * U x) p volume := by
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψc
  have hm : StronglyMeasurable (fun x => ψ x * U x) := hψ.stronglyMeasurable.mul hUm
  have hsupp : Function.support (fun x => ψ x * U x) ⊆ Ω := fun x hx =>
    hψΩ (subset_tsupport _ (Function.support_mul_subset_left _ _ hx))
  have h1 : MemLp (fun x => ψ x * U x) p (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hU.const_mul C).of_le hm.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul]
      gcongr
      exact (hC x).trans (Real.le_norm_self C))
  rw [← Set.indicator_eq_self.mpr hsupp]
  exact (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 h1

/-- A compact exhaustion of `Ω`. -/
theorem W2_exists_exhaustion (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    ∃ K : ℕ → Set (Fin n → ℝ), (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ Ω) ∧
      (∀ m, K m ⊆ interior (K (m + 1))) ∧ ∀ x ∈ (Ω : Set (Fin n → ℝ)), ∃ m, x ∈ K m := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice Ω
  refine ⟨fun m => Subtype.val '' C m, fun m => (C.isCompact m).image continuous_subtypeVal,
    fun m => ?_, fun m => ?_, fun x hx => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.property
  · have hopen : IsOpen (Subtype.val '' interior (C (m + 1)) : Set (Fin n → ℝ)) :=
      Ω.isOpen.isOpenMap_subtypeVal _ isOpen_interior
    rintro _ ⟨y, hy, rfl⟩
    exact interior_maximal (image_mono interior_subset) hopen
      ⟨y, C.subset_interior_succ m hy, rfl⟩
  · obtain ⟨m, hm⟩ := C.exists_mem ⟨x, hx⟩
    exact ⟨m, ⟨x, hx⟩, hm, rfl⟩

/-- A summable bound for the errors of finite smooth pieces passes to their eventual pointwise
limits in the restricted `Lᵖ` norm. -/
private theorem W2_error_of_sum {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {r δ : ℝ} (hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r) (η : ℕ → ℝ)
    {a b : ℕ → (Fin n → ℝ) → ℝ} {u v : (Fin n → ℝ) → ℝ}
    (hAm : ∀ j, AEStronglyMeasurable (a j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hBm : ∀ j, AEStronglyMeasurable (b j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hv : AEStronglyMeasurable v (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hbound : ∀ j, eLpNorm (a j - b j) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (η j))
    (hsum : ∀ N, ∑ j ∈ Finset.range N, ENNReal.ofReal (η j) ≤ ENNReal.ofReal δ)
    (hAgree : ∀ y ∈ (Ω : Set (Fin n → ℝ)), ∀ᶠ N in atTop,
      (∑ j ∈ Finset.range N, a j y) = u y ∧ (∑ j ∈ Finset.range N, b j y) = v y) :
    eLpNorm (fun x => u x - v x) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal δ := by
  let D : ℕ → (Fin n → ℝ) → ℝ := fun N => ∑ j ∈ Finset.range N, (a j - b j)
  have hDm : ∀ N, AEStronglyMeasurable (D N) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun N => Finset.aestronglyMeasurable_sum _ fun j _ => (hAm j).sub (hBm j)
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal r) hDm
    (fun x => u x - v x) (hu.sub hv)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun y hy => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hAgree y hy] with N hN
      simp only [D, Finset.sum_apply, Pi.sub_apply]
      rw [Finset.sum_sub_distrib, hN.1, hN.2])
  refine hlim.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun N => ?_))
  calc eLpNorm (D N) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))
      ≤ eLpNorm (D N) (ENNReal.ofReal r) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ∑ j ∈ Finset.range N, eLpNorm (a j - b j) (ENNReal.ofReal r) volume := eLpNorm_sum_le hp1
    _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (η j) := Finset.sum_le_sum fun j _ => hbound j
    _ ≤ ENNReal.ofReal δ := hsum N

/-- The gluing step: a function smooth on `Ω` that is `δ`-close to `U` and whose classical
partial derivatives are `δ`-close to the components of the weak gradient, in `Lʳ(Ω)`. -/
theorem W2_approx {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {U : (Fin n → ℝ) → ℝ} {G : Fin n → (Fin n → ℝ) → ℝ}
    (hUm : StronglyMeasurable U) (hGm : ∀ i, StronglyMeasurable (G i))
    (hU : MemLp U (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hG : ∀ i, MemLp (G i) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hw : HasWeakGradient Ω U (fun x i => G i x)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ)) ∧
      eLpNorm (fun x => f x - U x) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ ENNReal.ofReal δ ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ f x (Pi.single i 1) - G i x) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal δ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  -- exhaustion
  obtain ⟨K, hKc, hKΩ, hKi, hKcov⟩ := W2_exists_exhaustion Ω
  have hKmono : Monotone K := monotone_nat_of_le_succ fun m => (hKi m).trans interior_subset
  -- cutoffs `χ m = 1` on `K m`, supported in `interior (K (m + 1))`
  have hχ : ∀ m, ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧
      Function.support χ = interior (K (m + 1)) ∧ ∀ x ∈ K m, χ x = 1 := by
    intro m
    obtain ⟨χ, h1, -, h3, h4⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior (hKc m).isClosed (hKi m)
    exact ⟨χ, h1, h3, fun x hx => (h4 x).mp hx⟩
  choose χ hχs hχsupp hχ1 using hχ
  have hd : ∀ m, ∃ d : ℝ, 0 < d ∧ thickening d (K m) ⊆ interior (K (m + 1)) := fun m =>
    (hKc m).exists_thickening_subset_open isOpen_interior (hKi m)
  choose d hd0 hdK using hd
  -- the telescoping cutoffs `c 0 = 0`, `c (m + 1) = χ m`
  let c : ℕ → (Fin n → ℝ) → ℝ := fun m => match m with
    | 0 => 0
    | m + 1 => χ m
  have hc0 : c 0 = 0 := rfl
  have hcs : ∀ m, c (m + 1) = χ m := fun m => rfl
  clear_value c
  have hcC : ∀ m, ContDiff ℝ ∞ (c m) := by
    intro m
    cases m with
    | zero => rw [hc0]; exact contDiff_const
    | succ m => rw [hcs]; exact hχs m
  have hcK : ∀ m x, x ∉ K m → c m x = 0 := by
    intro m x hx
    cases m with
    | zero => rw [hc0]; rfl
    | succ m =>
      rw [hcs]
      exact Function.notMem_support.mp fun h => hx (interior_subset ((hχsupp m).subset h))
  have hc1 : ∀ m N x, x ∈ K m → m + 1 ≤ N → c N x = 1 := by
    intro m N x hx hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hcs]
    exact hχ1 N' x (hKmono (by omega) hx)
  -- the partition of unity `ψ j = c (j + 1) - c j`
  set ψ : ℕ → (Fin n → ℝ) → ℝ := fun j x => c (j + 1) x - c j x with hψ_def
  have hψC : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => (hcC (j + 1)).sub (hcC j)
  have hψ0 : ∀ j x, x ∉ K (j + 1) → ψ j x = 0 := by
    intro j x hx
    simp only [hψ_def, hcK (j + 1) x hx, hcK j x fun h => hx (hKmono (Nat.le_succ j) h), sub_zero]
  have hψc : ∀ j, HasCompactSupport (ψ j) := fun j => HasCompactSupport.intro (hKc (j + 1)) (hψ0 j)
  have hψts : ∀ j, tsupport (ψ j) ⊆ K (j + 1) := fun j =>
    closure_minimal (fun x hx => by_contra fun h => hx (hψ0 j x h)) (hKc (j + 1)).isClosed
  have hψΩ : ∀ j, tsupport (ψ j) ⊆ Ω := fun j => (hψts j).trans (hKΩ (j + 1))
  have hψvan : ∀ j m x, x ∈ K m → m + 1 ≤ j → ψ j x = 0 := by
    intro j m x hx hj
    simp only [hψ_def, hc1 m (j + 1) x hx (by omega), hc1 m j x hx hj, sub_self]
  have hψsum : ∀ N, (fun x => ∑ j ∈ Finset.range N, ψ j x) = c N := by
    intro N; ext x
    simp only [hψ_def]
    rw [Finset.sum_range_sub (fun j => c j x) N, hc0, Pi.zero_apply, sub_zero]
  have hdψc : ∀ j i, Continuous fun x => fderiv ℝ (ψ j) x (Pi.single i 1) := fun j i =>
    ((hψC j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψsupp : ∀ j i, HasCompactSupport fun x => fderiv ℝ (ψ j) x (Pi.single i 1) :=
    fun j i => (hψc j).mono' ((subset_tsupport _).trans (tsupport_directionalDerivative_subset _ _))
  -- the pieces `v j = ψ j U` and their weak gradients `H j i`
  set v : ℕ → (Fin n → ℝ) → ℝ := fun j x => ψ j x * U x with hv_def
  set H : ℕ → Fin n → (Fin n → ℝ) → ℝ := fun j i x =>
    ψ j x * G i x + U x * fderiv ℝ (ψ j) x (Pi.single i 1) with hH_def
  have hvm : ∀ j, StronglyMeasurable (v j) := fun j =>
    (hψC j).continuous.stronglyMeasurable.mul hUm
  have hHm : ∀ j i, StronglyMeasurable (H j i) := fun j i =>
    ((hψC j).continuous.stronglyMeasurable.mul (hGm i)).add
      (hUm.mul (hdψc j i).stronglyMeasurable)
  have hvp : ∀ j, MemLp (v j) (ENNReal.ofReal r) volume := fun j =>
    W2_memLp_mul hUm hU (hψC j).continuous (hψc j) (hψΩ j)
  have hHp : ∀ j i, MemLp (H j i) (ENNReal.ofReal r) volume := by
    intro j i
    refine (W2_memLp_mul (hGm i) (hG i) (hψC j).continuous (hψc j) (hψΩ j)).add ?_
    exact MemLp.ae_eq (Eventually.of_forall fun x => mul_comm _ _)
      (W2_memLp_mul hUm hU (hdψc j i) (hdψsupp j i)
        ((tsupport_directionalDerivative_subset _ _).trans (hψΩ j)))
  have hvl : ∀ j, LocallyIntegrable (v j) volume := fun j => (hvp j).locallyIntegrable hp1
  have hwk : ∀ j i, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, v j x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, H j i x * φ x := fun j i φ hφ hφc =>
    W2_local_weak hp1 hU hG hw (hψC j) (hψc j) (hψΩ j) i φ hφ hφc
  -- choice of the mollification scales
  set η : ℕ → ℝ := fun j => δ / 2 * (1 / 2) ^ j with hη_def
  have hη0 : ∀ j, 0 < η j := fun j => by positivity
  have hsumη : ∀ N, ∑ j ∈ Finset.range N, ENNReal.ofReal (η j) ≤ ENNReal.ofReal δ := by
    intro N
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (hη0 j).le]
    apply ENNReal.ofReal_le_ofReal
    rw [hη_def, ← Finset.mul_sum]
    calc δ / 2 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ δ / 2 * 2 := by
          gcongr; exact sum_geometric_two_le N
      _ = δ := by ring
  have hk : ∀ j, ∃ k : ℕ, 1 / ((k : ℝ) + 1) < d (j - 2) ∧
      eLpNorm (mollifyAtLevel k (v j) - v j) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (η j) ∧
      ∀ i, eLpNorm (mollifyAtLevel k (H j i) - H j i) (ENNReal.ofReal r) volume ≤
        ENNReal.ofReal (η j) := by
    intro j
    have e1 : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < d (j - 2) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hd0 _))
    have e2 := eventually_eLpNorm_mollifyAtLevel_sub_le hr (hvm j) (hvp j) (hη0 j)
    have e3 : ∀ᶠ k in atTop, ∀ i, eLpNorm (mollifyAtLevel k (H j i) - H j i) (ENNReal.ofReal r)
        volume ≤ ENNReal.ofReal (η j) :=
      eventually_all.mpr fun i => eventually_eLpNorm_mollifyAtLevel_sub_le hr (hHm j i) (hHp j
          i) (hη0 j)
    exact (e1.and (e2.and e3)).exists
  choose kk hkd hkv hkH using hk
  -- the mollified pieces
  set g : ℕ → (Fin n → ℝ) → ℝ := fun j => mollifyAtLevel (kk j) (v j) with hg_def
  have hgC : ∀ j, ContDiff ℝ ∞ (g j) := fun j => contDiff_mollifyAtLevel _ (hvl j)
  have hgd : ∀ j i x, fderiv ℝ (g j) x (Pi.single i 1) = mollifyAtLevel (kk j) (H j i) x :=
    fun j i x => fderiv_mollifyAtLevel _ (hvl j) i (hwk j i) x
  have hgz : ∀ m j, m + 2 ≤ j → ∀ y ∈ K m, g j y = 0 := by
    intro m j hj y hy
    have hz : ∀ t, mollifierAtLevel n (kk j) (y - t) • v j t = 0 := by
      intro t
      by_cases ht : mollifierAtLevel n (kk j) (y - t) = 0
      · rw [ht, zero_smul]
      · have hmem : y - t ∈ ball (0 : Fin n → ℝ) (1 / ((kk j : ℝ) + 1)) := by
          rw [← support_mollifierAtLevel]; exact ht
        rw [mem_ball, dist_zero_right] at hmem
        have hy' : y ∈ K (j - 2) := hKmono (by omega) hy
        have ht' : t ∈ thickening (d (j - 2)) (K (j - 2)) := by
          refine mem_thickening_iff.mpr ⟨y, hy', ?_⟩
          rw [dist_comm, dist_eq_norm]
          exact hmem.trans (hkd j)
        have ht'' : t ∈ K (j - 2 + 1) := interior_subset (hdK _ ht')
        rw [hv_def]
        simp only [hψvan j (j - 2 + 1) t ht'' (by omega), zero_mul, smul_zero]
    change (mollifierAtLevel n (kk j) ⋆[lsmul ℝ ℝ, volume] v j) y = 0
    rw [convolution_lsmul_swap, integral_congr_ae (Eventually.of_forall hz), integral_zero]
  -- the glued function
  set f : (Fin n → ℝ) → ℝ := fun x => ∑' j, g j x with hf_def
  have hfF : ∀ m N, m + 2 ≤ N → ∀ y ∈ K m, f y = ∑ j ∈ Finset.range N, g j y := by
    intro m N hN y hy
    exact tsum_eq_sum fun j hj => hgz m j (by simp at hj; omega) y hy
  have hfnhds : ∀ m N, m + 3 ≤ N → ∀ y ∈ K m, f =ᶠ[𝓝 y] fun x => ∑ j ∈ Finset.range N, g j x := by
    intro m N hN y hy
    filter_upwards [isOpen_interior.mem_nhds (hKi m hy)] with z hz
    exact hfF (m + 1) N (by omega) z (interior_subset hz)
  have hFC : ∀ N, ContDiff ℝ ∞ fun x => ∑ j ∈ Finset.range N, g j x := fun N =>
    ContDiff.sum fun j _ => hgC j
  have hfC : ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ)) := by
    intro y hy
    obtain ⟨m, hm⟩ := hKcov y hy
    exact ((hFC (m + 3)).contDiffAt.congr_of_eventuallyEq
      (hfnhds m (m + 3) le_rfl y hm)).contDiffWithinAt
  have hfd : ∀ m N, m + 3 ≤ N → ∀ y ∈ K m, ∀ i, fderiv ℝ f y (Pi.single i 1) =
      ∑ j ∈ Finset.range N, mollifyAtLevel (kk j) (H j i) y := by
    intro m N hN y hy i
    rw [(hfnhds m N hN y hy).fderiv_eq,
      fderiv_fun_sum fun j _ => (hgC j).differentiable (by simp) y, _root_.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hgd j i y
  have hUsum : ∀ m N, m + 1 ≤ N → ∀ y ∈ K m, ∑ j ∈ Finset.range N, v j y = U y := by
    intro m N hN y hy
    have h := congrFun (hψsum N) y
    rw [hv_def]
    simp only
    rw [← Finset.sum_mul, h, hc1 m N y hy hN, one_mul]
  have hGsum : ∀ m N, m + 2 ≤ N → ∀ y ∈ K m, ∀ i, ∑ j ∈ Finset.range N, H j i y = G i y := by
    intro m N hN y hy i
    have h := congrFun (hψsum N) y
    have hd0' : ∑ j ∈ Finset.range N, fderiv ℝ (ψ j) y (Pi.single i 1) = 0 := by
      rw [← _root_.sum_apply,
        ← fderiv_fun_sum fun j _ => (hψC j).differentiable (by simp) y, hψsum N]
      have hev : c N =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds (hKi m hy)] with z hz
        exact hc1 (m + 1) N z (interior_subset hz) (by omega)
      rw [hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    rw [hH_def]
    simp only
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h, hd0',
      hc1 m N y hy (by omega), one_mul, mul_zero, add_zero]
  refine ⟨f, hfC, ?_, fun i => ?_⟩
  · refine W2_error_of_sum hp1 η (a := g) (b := v) (u := f) (v := U)
      (fun j => (hgC j).continuous.aestronglyMeasurable) (fun j => (hvm j).aestronglyMeasurable)
      (hfC.continuousOn.aestronglyMeasurable hΩm) hUm.aestronglyMeasurable hkv hsumη ?_
    intro y hy
    obtain ⟨m, hm⟩ := hKcov y hy
    filter_upwards [eventually_ge_atTop (m + 3)] with N hN
    exact ⟨(hfF m N (by omega) y hm).symm, hUsum m N (by omega) y hm⟩
  · have hfdc : ContinuousOn (fun x => fderiv ℝ f x (Pi.single i 1)) Ω :=
      (hfC.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply continuousOn_const
    have hsm (j : ℕ) := contDiff_mollifyAtLevel (kk j) ((hHp j i).locallyIntegrable hp1)
    refine W2_error_of_sum hp1 η (a := fun j => mollifyAtLevel (kk j) (H j i))
      (b := fun j => H j i) (u := fun x => fderiv ℝ f x (Pi.single i 1)) (v := G i)
      (fun j => (hsm j).continuous.aestronglyMeasurable) (fun j => (hHm j i).aestronglyMeasurable)
      (hfdc.aestronglyMeasurable hΩm) (hGm i).aestronglyMeasurable
      (fun j => hkH j i) hsumη ?_
    intro y hy
    obtain ⟨m, hm⟩ := hKcov y hy
    filter_upwards [eventually_ge_atTop (m + 3)] with N hN
    exact ⟨(hfd m N hN y hm i).symm, hGsum m N (by omega) y hm i⟩

/-- Meyers–Serrin, in the form of the target `exists_smoothOn_approx`. -/
theorem W2_main (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ) [Fact (1 ≤ r)]
    (u : SobolevSpace Ω r) :
    ∃ (w : ℕ → SobolevSpace Ω r) (f : ℕ → (Fin n → ℝ) → ℝ),
      (∀ j, ContDiffOn ℝ ∞ (f j) (Ω : Set (Fin n → ℝ)) ∧
        (w j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f j) ∧
      Tendsto w atTop (𝓝 u) := by
  have hr : 1 ≤ r := Fact.out
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  set U : (Fin n → ℝ) → ℝ := ⇑u.value with hU_def
  set G : Fin n → (Fin n → ℝ) → ℝ := fun i x => u.grad x i with hG_def
  have hUm : StronglyMeasurable U := Lp.stronglyMeasurable _
  have hGm : ∀ i, StronglyMeasurable (G i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable u.grad)
  have hU : MemLp U (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) := Lp.memLp _
  have hG : ∀ i, MemLp (G i) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (Lp.memLp u.grad)
  have hw : HasWeakGradient Ω U (fun x i => G i x) := u.property
  have happ : ∀ j : ℕ, ∃ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ)) ∧
      eLpNorm (fun x => f x - U x) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))
        ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      ∀ i, eLpNorm (fun x => fderiv ℝ f x (Pi.single i 1) - G i x) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
    fun j => W2_approx hr hUm hGm hU hG hw (by positivity)
  choose f hfC hfv hfg using happ
  -- the gradient fields as Euclidean vectors
  set Gf : ℕ → (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun j x => WithLp.toLp 2 (fun i => fderiv ℝ (f j) x (Pi.single i 1)) with hGf_def
  have hfm : ∀ j, MemLp (f j) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro j
    have h1 : MemLp (fun x => f j x - U x) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).2
        ((hfv j).trans_lt ENNReal.ofReal_lt_top)
    exact MemLp.ae_eq (Eventually.of_forall fun x => by simp) (h1.add hU)
  have hGmeas : ∀ j, AEStronglyMeasurable (fun x => Gf j x - u.grad x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro j
    refine AEStronglyMeasurable.sub ?_ (Lp.aestronglyMeasurable _)
    refine (ContinuousOn.aestronglyMeasurable ?_ Ω.isOpen.measurableSet)
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    exact ((hfC j).continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply
      continuousOn_const
  have hGerr : ∀ j, eLpNorm (fun x => Gf j x - u.grad x) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (n * (1 / ((j : ℝ) + 1))) := by
    intro j
    refine (eLpNorm_euclidean_le_sum hp1 (hGmeas j)).trans ?_
    calc ∑ i, eLpNorm (fun x => (Gf j x - u.grad x) i) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))
        = ∑ i, eLpNorm (fun x => fderiv ℝ (f j) x (Pi.single i 1) - G i x) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ => hfg j i
      _ = ENNReal.ofReal (n * (1 / ((j : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have hGfm : ∀ j, MemLp (Gf j) (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    intro j
    have h1 : MemLp (fun x => Gf j x - u.grad x) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp1)).2
        ((hGerr j).trans_lt ENNReal.ofReal_lt_top)
    exact MemLp.ae_eq (Eventually.of_forall fun x => by simp) (h1.add (Lp.memLp u.grad))
  -- the approximating Sobolev elements
  have hW : ∀ j, HasWeakGradient Ω ⇑((hfm j).toLp (f j))
      (fun x i => ((hGfm j).toLp (Gf j)) x i) := by
    intro j
    refine hasWeakGradient_congr_components (hfm j).coeFn_toLp.symm (fun i => ?_)
      (hasWeakGradient_of_contDiffOn (hfC j))
    filter_upwards [(hGfm j).coeFn_toLp] with x hx
    rw [hx]
  let w : ℕ → SobolevSpace Ω r := fun j =>
    ⟨WithLp.toLp (ENNReal.ofReal r) ((hfm j).toLp (f j), (hGfm j).toLp (Gf j)), hW j⟩
  have hwv : ∀ j, (w j).value = (hfm j).toLp (f j) := fun j => rfl
  have hwg : ∀ j, (w j).grad = (hGfm j).toLp (Gf j) := fun j => rfl
  refine ⟨w, f, fun j => ⟨hfC j, by rw [hwv]; exact (hfm j).coeFn_toLp⟩, ?_⟩
  -- convergence of the two components
  have hval : Tendsto (fun j => (w j).value) atTop (𝓝 u.value) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hwv, Lp.norm_def]
    have h : ⇑((hfm j).toLp (f j) - u.value) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => f j x - U x := by
      filter_upwards [Lp.coeFn_sub ((hfm j).toLp (f j)) u.value, (hfm j).coeFn_toLp]
        with x hx hx'
      rw [hx, Pi.sub_apply, hx']
    rw [eLpNorm_congr_ae h]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hfv j)
  have hgrad : Tendsto (fun j => (w j).grad) atTop (𝓝 u.grad) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun j : ℕ => (n : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (n : ℝ)
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim
    rw [hwg, Lp.norm_def]
    have h : ⇑((hGfm j).toLp (Gf j) - u.grad) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => Gf j x - u.grad x := by
      filter_upwards [Lp.coeFn_sub ((hGfm j).toLp (Gf j)) u.grad, (hGfm j).coeFn_toLp]
        with x hx hx'
      rw [hx, Pi.sub_apply, hx']
    rw [eLpNorm_congr_ae h]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hGerr j)
  rw [tendsto_subtype_rng]
  have hpair := (WithLp.prod_continuous_toLp (ENNReal.ofReal r) _ _).tendsto
    (u.value, u.grad) |>.comp (hval.prodMk_nhds hgrad)
  exact hpair

end W2Helpers

/-- Meyers–Serrin: every element of `W^{1,r}(Ω)` is a norm limit of elements whose values are
represented by functions smooth on `Ω`. -/
theorem exists_smoothOn_approx {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (r : ℝ)
    [Fact (1 ≤ r)] (u : SobolevSpace Ω r) :
    ∃ (w : ℕ → SobolevSpace Ω r) (f : ℕ → (Fin n → ℝ) → ℝ),
      (∀ j, ContDiffOn ℝ ∞ (f j) (Ω : Set (Fin n → ℝ)) ∧
        (w j).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f j) ∧
      Tendsto w atTop (𝓝 u) := by
  exact W2_main Ω r u

end PLaplace

end
