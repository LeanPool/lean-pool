/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global

/-!
# Cap supersolutions for the comparison problem

Weak gradients, the capacitary split and height cutoffs give supersolutions
from the caps of the positive solution.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal ENNReal

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### Structure and weak gradients -/

/-- The growth constant of a structural field can be enlarged. -/
theorem KB2_structureOn_mono {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ Λ' : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Q p ν Λ b)
    (hΛ : Λ ≤ Λ') : Positive.StructureOn Q p ν Λ' b := by
  refine ⟨hb.1, hb.2.1, ?_⟩
  filter_upwards [hb.2.2] with x hx ξ
  refine ⟨(hx ξ).1, (hx ξ).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- The classical gradient of a smooth function with compact support is continuous with compact
support. -/
theorem KB2_grad_smooth {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) ∧
      HasCompactSupport (fun x i => fderiv ℝ φ x (Pi.single i 1) :
        (Fin n → ℝ) → Fin n → ℝ) :=
  ⟨continuous_pi fun _ => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => (fun i => L (Pi.single i 1) : Fin n → ℝ))
      (by ext i; simp)⟩

/-- A smooth function with compact support is in `W^{1,r}(Ω)` with its classical gradient. -/
theorem KB2_memSobolev_smooth {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemSobolev Ω r hr φ (fun x i => fderiv ℝ φ x (Pi.single i 1)) :=
  ⟨hφ.continuous.memLp_of_hasCompactSupport hc,
    (KB2_grad_smooth hφ hc).1.memLp_of_hasCompactSupport (KB2_grad_smooth hφ hc).2,
    PLaplace.hasWeakGradient_of_contDiff hφ⟩

/-- An `L^r_loc(Ω)` function, `r ≥ 1`, is locally integrable on `Ω`. -/
theorem KB2_locallyIntegrableOn {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLpLoc Ω r hr f) :
    LocallyIntegrableOn f (Ω : Set (Fin n → ℝ)) volume := by
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro K hKΩ hK
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
  have h1 := hf ⟨V, hVo⟩ hVc hVΩ
  have hfin : volume V < ⊤ := (measure_mono subset_closure).trans_lt hVc.measure_lt_top
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hfin.ne
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  exact IntegrableOn.mono_set (h1.integrable hr1) hKV

/-- The components of an `L^r_loc(Ω)` vector field are locally integrable on `Ω`. -/
theorem KB2_locallyIntegrableOn_comp {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Ω r hr G) (i : Fin n) :
    LocallyIntegrableOn (fun x => G x i) (Ω : Set (Fin n → ℝ)) volume :=
  KB2_locallyIntegrableOn hr fun V hVc hVΩ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp_memLp' (hG V hVc hVΩ)

/-- An `L^r(Ω)` function is in `L^r_loc(Ω)`. -/
theorem KB2_memLpLoc_of_memLp {F : Type*} [NormedAddCommGroup F]
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r) {f : (Fin n → ℝ) → F}
    (hf : MemLp f (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    MemLpLoc Ω r hr f := fun _ _ hVΩ =>
  hf.mono_measure (Measure.restrict_mono (subset_closure.trans hVΩ) le_rfl)

/-! ### Graph elements -/

/-- The value and gradient of a graph element form a global `W^{1,r}` jet. -/
theorem KB2_memSobolev_of {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    (w : SobolevSpace Ω r) :
    MemSobolev Ω r Fact.out (⇑w.value) (fun x i => w.grad x i) :=
  ⟨Lp.memLp _, (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp w.grad, w.2⟩

/-- A global `W^{1,r}` jet is the value and gradient of a graph element. -/
theorem KB2_exists_class {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {f : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)} (h : MemSobolev Ω r Fact.out f g) :
    ∃ z : SobolevSpace Ω r, z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f ∧
      (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hv := h.1
  have hgE : MemLp (fun x => e.symm (g x)) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' h.2.1
  have hmem : HasWeakGradient Ω (⇑(hv.toLp f)) (fun x i => (hgE.toLp _) x i) := by
    refine PLaplace.hasWeakGradient_congr_ae h.2.2 hv.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Ω r := ⟨WithLp.toLp _ (hv.toLp f, hgE.toLp _), hmem⟩
  refine ⟨z, hv.coeFn_toLp, ?_⟩
  filter_upwards [hgE.coeFn_toLp] with x hx
  change WithLp.ofLp ((hgE.toLp _) x) = _
  rw [hx]
  rfl

/-- On `Ω` of finite volume, `h(v) φ` lies in `W^{1,r}_0(Ω)` for every graph element `v`, every
bounded Lipschitz `h` and every smooth `φ` with compact support in `Ω`. -/
theorem KB2_mem_zero_comp_mul {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) {r : ℝ} [Fact (1 ≤ r)] (v : SobolevSpace Ω r)
    {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {B : ℝ} (hB : ∀ t, |h t| ≤ B)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ z ∈ zeroTraceSubspace Ω r,
      z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => h (v.value x) * φ x := by
  have hr1 : 1 ≤ r := Fact.out
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ
  have hmeas : AEStronglyMeasurable (h ∘ ⇑v.value) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hh.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hbd : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ‖(h ∘ ⇑v.value) x‖ ≤ B :=
    Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB _
  have h1 := lipschitz_comp_jet hr1 (KB2_memSobolev_of v) hh (MemLp.of_bound hmeas B hbd)
  have hprod := bounded_mul_jet hr1 h1 (KB2_memSobolev_smooth hr1 hφ hc)
    (MemLp.of_bound hmeas B hbd) (hφ.continuous.memLp_of_hasCompactSupport hc)
  obtain ⟨z, hzv, -⟩ := KB2_exists_class hprod.1
  refine ⟨z, ?_, hzv⟩
  refine mem_zeroTraceSubspace_of_isCompact z hc hs ?_
  filter_upwards [hzv] with x hx hxK
  rw [hx]
  simp [image_eq_zero_of_notMem_tsupport hxK]

/-! ### The capacitary split of a positive datum -/

/-- If `μ = μd + μp - 0` with `μp` carried by a set `E` on which `μd` has no variation, then
`μp = μ ⌊ E` and `μd = μ ⌊ Eᶜ`. -/
theorem KB2_split {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (μd : SignedMeasure X) (μp μm : FiniteMeasure X)
    (h : μ.toSignedMeasure = μd + (μp : Measure X).toSignedMeasure -
      (μm : Measure X).toSignedMeasure) (hm : μm = 0) {E : Set X} (hE : MeasurableSet E)
    (hd : μd.totalVariation E = 0) (hp : (μp : Measure X) Eᶜ = 0) :
    (μp : Measure X) = μ.restrict E ∧ μd = (μ.restrict Eᶜ).toSignedMeasure := by
  subst hm
  have h0 : ∀ A, ((0 : FiniteMeasure X) : Measure X).toSignedMeasure A = 0 := fun A => by
    by_cases hA : MeasurableSet A
    · rw [Measure.toSignedMeasure_apply_measurable hA]
      simp
    · exact VectorMeasure.not_measurable _ hA
  have hμd : μd = μ.toSignedMeasure - (μp : Measure X).toSignedMeasure := by
    ext A hA
    have := congrArg (fun s : SignedMeasure X => s A) h
    simp only [sub_apply, add_apply, h0, sub_zero] at this
    rw [sub_apply, this]
    ring
  have hdE : ∀ A, A ⊆ E → μd A = 0 := fun A hAE =>
    SignedMeasure.null_of_totalVariation_zero μd (measure_mono_null hAE hd)
  have hpE : (μp : Measure X) = μ.restrict E := by
    ext A hA
    have h1 : (μp : Measure X) A = (μp : Measure X) (A ∩ E) := by
      rw [← measure_inter_add_sdiff A hE]
      have : (μp : Measure X) (A \ E) = 0 := measure_mono_null (fun x hx => hx.2) hp
      rw [this, add_zero]
    rw [h1, Measure.restrict_apply hA]
    have key := congrArg (fun s : SignedMeasure X => s (A ∩ E)) hμd
    rw [hdE _ Set.inter_subset_right, sub_apply,
      Measure.toSignedMeasure_apply_measurable (hA.inter hE),
      Measure.toSignedMeasure_apply_measurable (hA.inter hE)] at key
    have : μ.real (A ∩ E) = (μp : Measure X).real (A ∩ E) := by linarith
    rw [measureReal_def, measureReal_def] at this
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this).symm
  refine ⟨hpE, ?_⟩
  ext A hA
  rw [hμd, sub_apply, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, Measure.toSignedMeasure_apply_measurable hA,
    hpE, measureReal_restrict_apply hA, measureReal_restrict_apply hA, ← Set.sdiff_eq,
    ← measureReal_inter_add_sdiff (s := A) hE]
  ring

/-! ### The decreasing height cutoff -/

/-- The cutoff `t ↦ min 1 (max 0 ((k - t)/δ))`: `1` below `k - δ`, `0` above `k`. -/
noncomputable def KB2_cut (k δ t : ℝ) : ℝ := min 1 (max 0 ((k - t) / δ))

theorem KB2_cut_lipschitz {k δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (KB2_cut k δ) := by
  have haff : LipschitzWith (Real.toNNReal (1 / δ)) (fun t : ℝ => (k - t) / δ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show (k - s) / δ - (k - t) / δ = -(s - t) / δ by ring, abs_div, abs_neg,
      abs_of_pos hδ]
    exact le_of_eq (by ring)
  exact (haff.const_max 0).const_min 1

theorem KB2_cut_antitone {k δ : ℝ} (hδ : 0 < δ) : Antitone (KB2_cut k δ) := by
  intro s t hst
  unfold KB2_cut
  exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right (by linarith) hδ.le))

theorem KB2_cut_of_le {k δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ k - δ) : KB2_cut k δ t = 1 := by
  unfold KB2_cut
  have : 1 ≤ (k - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left (le_max_of_le_right this)]

theorem KB2_cut_of_ge {k δ t : ℝ} (hδ : 0 < δ) (ht : k ≤ t) : KB2_cut k δ t = 0 := by
  unfold KB2_cut
  have : (k - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem KB2_cut_nonneg (k δ t : ℝ) : 0 ≤ KB2_cut k δ t :=
  le_min zero_le_one (le_max_left _ _)

theorem KB2_abs_cut_le (k δ t : ℝ) : |KB2_cut k δ t| ≤ 1 := by
  rw [abs_of_nonneg (KB2_cut_nonneg k δ t)]
  exact min_le_left _ _

/-- The cutoff does not see the truncation at height `k` when `δ ≤ 2k`. -/
theorem KB2_cut_trunc {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hδk : δ ≤ 2 * k) (t : ℝ) :
    KB2_cut k δ (trunc k hk t) = KB2_cut k δ t := by
  unfold trunc
  rcases le_or_gt k t with h1 | h1
  · rw [min_eq_right h1, max_eq_right (by linarith), KB2_cut_of_ge hδ le_rfl,
      KB2_cut_of_ge hδ h1]
  rcases le_or_gt t (-k) with h2 | h2
  · rw [min_eq_left h1.le, max_eq_left h2, KB2_cut_of_le hδ (by linarith),
      KB2_cut_of_le hδ (by linarith)]
  · rw [min_eq_left h1.le, max_eq_right h2.le]

/-- As `δ = k/(j+2) → 0`, the cutoff tends to the indicator of `{t < k}`. -/
theorem KB2_tendsto_cut {k : ℝ} (hk : 0 < k) (t : ℝ) :
    Tendsto (fun j : ℕ => KB2_cut k (k / ((j : ℝ) + 2)) t) atTop
      (𝓝 (if t < k then 1 else 0)) := by
  have hδ : ∀ j : ℕ, 0 < k / ((j : ℝ) + 2) := fun j => by positivity
  split_ifs with ht
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (k / (k - t))
    filter_upwards [eventually_ge_atTop N] with j hj
    refine (KB2_cut_of_le (hδ j) ?_).symm
    have hkt : 0 < k - t := by linarith
    have hj : k / (k - t) < (j : ℝ) + 2 := by
      have : (N : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    rw [div_lt_iff₀ hkt] at hj
    have : k / ((j : ℝ) + 2) ≤ k - t := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · exact tendsto_const_nhds.congr fun j => (KB2_cut_of_ge (hδ j) (not_lt.1 ht)).symm

theorem KB2_toReal_min_coe (a k : ℝ) : (min (a : EReal) (k : EReal)).toReal = min a k := by
  rcases le_total a k with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.2 h), EReal.toReal_coe]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.2 h), EReal.toReal_coe]

/-! ### Lengths -/

theorem KB2_eq_zero_of_len_le {z : Fin n → ℝ} (h : len z ≤ 0) : z = 0 := by
  unfold len at h
  have h0 : dot z z ≤ 0 := Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
  unfold dot at h0
  have hsum : ∑ i, z i * z i = 0 := le_antisymm h0 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (z i))).1 hsum i
    (Finset.mem_univ i)
  simpa using mul_self_eq_zero.1 this

/-- A structural field vanishes at the zero gradient, a.e. on `Q`. -/
theorem KB2_field_zero {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Q p ν Λ b) :
    ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), b x 0 = 0 := by
  filter_upwards [hb.2.2] with x hx
  have h := (hx 0).2
  rw [PLaplace.len_zero, Real.zero_rpow (by linarith [hb.1]), mul_zero] at h
  exact KB2_eq_zero_of_len_le h

/-! ### Caps of the positive solution are supersolutions -/

/-- If `T_k u` is a zero-trace graph element with gradient `1_{|u|<k} G`, `u ≥ 0`, the flux
`b(·, G) · Dφ` is integrable and `∫ h_δ(u) b(·, G) · Dφ ≥ 0` for the decreasing cutoffs
`h_δ = KB2_cut k δ`, `δ = k/(j+2)`, then the cap `min(u, k)` is a weak supersolution: let
`δ → 0` by dominated convergence. -/
theorem KB2_super_cap {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : Positive.StructureOn Ω p ν Λ b)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : AEMeasurable u (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hnn : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ u x) {k : ℝ} (hk : 0 < k)
    (v : SobolevSpace Ω p)
    (hvv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (hvg : (fun x => WithLp.ofLp (v.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G)
    (hint : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Integrable (fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hsign : ∀ (j : ℕ) (φ : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (Ω : Set (Fin n → ℝ)), KB2_cut k (k / ((j : ℝ) + 2)) (u x) *
        dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) :
    Positive.IsSupersolution Ω p b (fun x => min (u x) k) ({x | |u x| < k}.indicator G) := by
  have hp1 : 1 ≤ p := Fact.out
  have hval : (⇑v.value) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => min (u x) k := by
    filter_upwards [hvv, hnn] with x h1 h2
    rw [h1]
    unfold trunc
    exact max_eq_right (le_min (by linarith) (by linarith))
  have hgrad : (fun x i => v.grad x i) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      {x | |u x| < k}.indicator G := by
    filter_upwards [hvg] with x hx
    rw [← hx]
  have hS := KB2_memSobolev_of v
  refine ⟨hp1, ⟨KB2_memLpLoc_of_memLp hp1 (hS.1.ae_eq hval),
    KB2_memLpLoc_of_memLp hp1 (hS.2.1.ae_eq hgrad), PLaplace.hasWeakGradient_congr_ae hS.2.2
        hval hgrad⟩,
    fun φ hφ hc hs h0 => ?_⟩
  set f : (Fin n → ℝ) → ℝ :=
    fun x => dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) with hf
  have hfi : Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) := hint φ hφ hc hs
  set g : (Fin n → ℝ) → ℝ := fun x => (if u x < k then 1 else 0) * f x with hg
  have hfg : (fun x => dot (b x ({x | |u x| < k}.indicator G x))
      (fun i => fderiv ℝ φ x (Pi.single i 1))) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] g := by
    filter_upwards [KB2_field_zero hb, hnn] with x h1 h2
    by_cases hx : |u x| < k
    · have : u x < k := (le_abs_self _).trans_lt hx
      rw [Set.indicator_of_mem (show x ∈ {x | |u x| < k} from hx)]
      simp [g, f, this]
    · have : ¬ u x < k := fun h => hx (by rwa [abs_of_nonneg h2])
      rw [Set.indicator_of_notMem (show x ∉ {x | |u x| < k} from hx), h1]
      simp [g, this, dot]
  have hF : ∀ j : ℕ, AEStronglyMeasurable (fun x => KB2_cut k (k / ((j : ℝ) + 2)) (u x) * f x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := fun j =>
    ((KB2_cut_lipschitz (k := k) (by positivity : (0 : ℝ) < k / ((j : ℝ) +
        2))).continuous.measurable.comp_aemeasurable
      hu).aestronglyMeasurable.mul hfi.aestronglyMeasurable
  have hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j : ℕ => KB2_cut k (k / ((j : ℝ) + 2)) (u x) * f x) atTop (𝓝 (g x)) :=
    Eventually.of_forall fun x => (KB2_tendsto_cut hk (u x)).mul_const (f x)
  have hbound : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖KB2_cut k (k / ((j : ℝ) + 2)) (u x) * f x‖ ≤ ‖f x‖ := fun j =>
    Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact KB2_abs_cut_le _ _ _)
  have hgm : AEStronglyMeasurable g (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop hF hlim
  have hgi : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hfi.mono hgm (Eventually.of_forall fun x => by
      simp only [g]
      split_ifs <;> simp)
  have hconv := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hF hfi.norm hbound hlim
  refine ⟨hgi.congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  exact ge_of_tendsto' hconv fun j => hsign j φ hφ hc hs h0

end PLaplace.Testing
