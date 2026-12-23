/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.SolaUnique.Library.Common.Sobolev.CoordinateBoxes

/-!
# ACL on one box

On an open coordinate box `B = ∏ᵢ (aᵢ, bᵢ)`, a local `W^{1,r}` jet `(u, G)` is the same as local
`Lʳ` bounds on `u` and `G` together with one a.e. representative of `u` that is absolutely
continuous on a.e. line in every coordinate direction, with partial derivatives `G`
(Ziemer, *Weakly Differentiable Functions*, Theorem 2.1.4): `locJet_box_iff_acl`.

* Lines. `measurePreserving_update_on_box`: moving the `i`-th coordinate of a point of `B` along the
  normalized side `W4_side` preserves the restricted Lebesgue measure; hence an a.e. property of
  `B` holds at a.e. parameter of a.e. line (`ae_on_box_lines`), with Tonelli and Fubini along lines
  (`W4_lintegral_line`, `W4_integral_line`).
* Converse (`W4_converse`): Fubini along lines and one-dimensional integration by parts for
  absolutely continuous functions
  (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`).
* Forward (`W4_forward`). Pass to Borel representatives; mollify the truncations to the inner boxes
  `W4_inner a b N` (shrunk by `2⁻ᴺ`) with bumps of radius `2⁻ᵏ`. Mollifications converge in `L¹`
  (`W4_moll_tendsto`, from a.e. convergence and `‖ρ ⋆ f‖₁ ≤ ‖f‖₁`), and the weak gradient
  identity tested against a translated bump identifies the derivative of the mollification with
  the mollified gradient (`W4_moll_deriv_eq`). Scales with summable errors make the errors summable
  on a.e. line (`W4_err_ne_top`); on such a line the approximants converge on every compact
  segment to an indefinite integral of the partial derivative (`W4_line_limit`, `W4_rep`), and the
  representative is their pointwise limit.
-/

public section

open MeasureTheory

namespace PLaplace

section W4Helpers

open Set Filter Topology
open scoped Convolution ContDiff Interval

section Fubini

variable {n : ℕ}

/-- The normalized Lebesgue measure on the `i`-th side of the box. -/
noncomputable abbrev W4_side (a b : Fin n → ℝ) (i : Fin n) : Measure ℝ := boxSideMeasure a b i

/-- Tonelli along lines in direction `i`. -/
theorem W4_lintegral_line {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (i : Fin n)
    {F : (Fin n → ℝ) → ENNReal} (hF : Measurable F) :
    ∫⁻ y in (openBox a b : Set (Fin n → ℝ)), F y =
      ∫⁻ x in (openBox a b : Set (Fin n → ℝ)), ∫⁻ t, F (Function.update x i t) ∂W4_side a b i := by
  rw [← (measurePreserving_update_on_box a b hab i).lintegral_comp hF]
  exact lintegral_prod (fun p : (Fin n → ℝ) × ℝ => F (Function.update p.1 i p.2))
    (hF.comp measurable_update').aemeasurable

/-- A finite integral over the box gives finite integrals on a.e. line. -/
theorem W4_ae_lintegral_line_lt_top {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (i : Fin n)
    {F : (Fin n → ℝ) → ENNReal} (hF : Measurable F)
    (hfin : ∫⁻ y in (openBox a b : Set (Fin n → ℝ)), F y ≠ ⊤) :
    ∀ᵐ x ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
      ∫⁻ t in Ioo (a i) (b i), F (Function.update x i t) < ⊤ := by
  rw [W4_lintegral_line hab i hF] at hfin
  have hmeas : Measurable fun x => ∫⁻ t, F (Function.update x i t) ∂W4_side a b i :=
    (hF.comp measurable_update').lintegral_prod_right'
  filter_upwards [ae_lt_top hmeas hfin] with x hx
  have hc0 : (volume (Ioo (a i) (b i)))⁻¹ ≠ 0 := by simp [Real.volume_Ioo]
  have hc : volume (Ioo (a i) (b i)) ≠ ⊤ := by simp [Real.volume_Ioo]
  rw [W4_side, boxSideMeasure, lintegral_smul_measure] at hx
  rcases ENNReal.mul_lt_top_iff.1 hx with h' | h' | h'
  · exact h'.2
  · exact absurd h' hc0
  · rw [h']; exact ENNReal.zero_lt_top

/-- Fubini along lines in direction `i`. -/
theorem W4_integral_line {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (i : Fin n)
    {F : (Fin n → ℝ) → ℝ}
    (hF : Integrable F (volume.restrict (openBox a b : Set (Fin n → ℝ)))) :
    ∫ y in (openBox a b : Set (Fin n → ℝ)), F y =
      ∫ x in (openBox a b : Set (Fin n → ℝ)), ∫ t, F (Function.update x i t) ∂W4_side a b i := by
  have hΦ := measurePreserving_update_on_box a b hab i
  have hint : Integrable (fun p : (Fin n → ℝ) × ℝ => F (Function.update p.1 i p.2))
      ((volume.restrict (openBox a b : Set (Fin n → ℝ))).prod (W4_side a b i)) :=
    hΦ.integrable_comp_of_integrable hF
  calc ∫ y in (openBox a b : Set (Fin n → ℝ)), F y
      = ∫ y, F y ∂(Measure.map (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)
          ((volume.restrict (openBox a b : Set (Fin n → ℝ))).prod (W4_side a b i))) := by
        rw [hΦ.map_eq]
    _ = ∫ p, F (Function.update p.1 i p.2)
          ∂((volume.restrict (openBox a b : Set (Fin n → ℝ))).prod (W4_side a b i)) :=
        integral_map hΦ.measurable.aemeasurable
          (by rw [hΦ.map_eq]; exact hF.aestronglyMeasurable)
    _ = _ := integral_prod _ hint

end Fubini

section Boxes

variable {n : ℕ}

/-- The inner box at level `m`: the box shrunk by `(1/2)^m` on every side. -/
noncomputable def W4_inner (a b : Fin n → ℝ) (m : ℕ) : TopologicalSpace.Opens (Fin n → ℝ) :=
  openBox (fun i => a i + (1 / 2 : ℝ) ^ m) (fun i => b i - (1 / 2 : ℝ) ^ m)

theorem W4_mem_inner {a b : Fin n → ℝ} {m : ℕ} {x : Fin n → ℝ} :
    x ∈ (W4_inner a b m : Set (Fin n → ℝ)) ↔
      ∀ i, a i + (1 / 2 : ℝ) ^ m < x i ∧ x i < b i - (1 / 2 : ℝ) ^ m := by
  simp [W4_inner, coe_openBox, Set.mem_pi]

theorem W4_inner_mono {a b : Fin n → ℝ} {m m' : ℕ} (h : m ≤ m') :
    (W4_inner a b m : Set (Fin n → ℝ)) ⊆ W4_inner a b m' := by
  intro x hx
  rw [W4_mem_inner] at hx ⊢
  have hp : (1 / 2 : ℝ) ^ m' ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  intro i
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem W4_inner_closure (a b : Fin n → ℝ) (m : ℕ) :
    IsCompact (closure (W4_inner a b m : Set (Fin n → ℝ))) ∧
      closure (W4_inner a b m : Set (Fin n → ℝ)) ⊆ openBox a b := by
  have hsub : closure (W4_inner a b m : Set (Fin n → ℝ)) ⊆
      Set.univ.pi fun i => Icc (a i + (1 / 2 : ℝ) ^ m) (b i - (1 / 2 : ℝ) ^ m) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_set_pi fun i _ => isClosed_Icc)
    rw [W4_mem_inner] at hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩
  refine ⟨(isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset isClosed_closure hsub, ?_⟩
  intro x hx
  have hx' := hsub hx
  rw [coe_openBox]
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, Set.mem_Ioo] at hx' ⊢
  have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
  intro i
  constructor <;> linarith [(hx' i).1, (hx' i).2]

theorem W4_exists_inner {a b : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ (openBox a b : Set (Fin n → ℝ))) : ∃ m, x ∈ (W4_inner a b m : Set (Fin n → ℝ)) := by
  rw [coe_openBox] at hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo] at hx
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h : ∀ i, ∀ᶠ m in atTop, (1 / 2 : ℝ) ^ m < x i - a i ∧ (1 / 2 : ℝ) ^ m < b i - x i :=
    fun i => (ht.eventually (gt_mem_nhds (sub_pos.2 (hx i).1))).and
      (ht.eventually (gt_mem_nhds (sub_pos.2 (hx i).2)))
  obtain ⟨m, hm⟩ := (eventually_all.2 h).exists
  exact ⟨m, W4_mem_inner.2 fun i => ⟨by linarith [(hm i).1], by linarith [(hm i).2]⟩⟩

theorem W4_compact_subset_inner {a b : Fin n → ℝ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKB : K ⊆ openBox a b) : ∃ m, K ⊆ W4_inner a b m :=
  hK.elim_directed_cover (fun m => (W4_inner a b m : Set (Fin n → ℝ)))
    (fun m => (W4_inner a b m).isOpen)
    (fun _ hx => Set.mem_iUnion.2 (W4_exists_inner (hKB hx)))
    (Monotone.directed_le fun _ _ h => W4_inner_mono h)

theorem W4_sub_mem_inner {a b : Fin n → ℝ} {m N : ℕ} (hmN : m ≤ N) {x t : Fin n → ℝ}
    (hx : x ∈ (W4_inner a b m : Set (Fin n → ℝ))) (ht : ‖t‖ < (1 / 2 : ℝ) ^ (N + 1)) :
    x - t ∈ (W4_inner a b (m + 1) : Set (Fin n → ℝ)) := by
  rw [W4_mem_inner] at hx ⊢
  intro i
  have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2) ^ (m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hti : |t i| < (1 / 2 : ℝ) ^ (m + 1) :=
    lt_of_le_of_lt (by simpa using norm_le_pi_norm t i) (ht.trans_le hpow)
  have hpm : (1 / 2 : ℝ) ^ m = 2 * (1 / 2) ^ (m + 1) := by rw [pow_succ]; ring
  obtain ⟨h1, h2⟩ := abs_lt.1 hti
  simp only [Pi.sub_apply]
  constructor <;> linarith [(hx i).1, (hx i).2]

theorem W4_integrableOn_inner {F : Type*} [NormedAddCommGroup F] {a b : Fin n → ℝ} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → F} (hf : MemLpLoc (openBox a b) r hr f) (m : ℕ) :
    IntegrableOn f (W4_inner a b m) volume := by
  obtain ⟨hc, hs⟩ := W4_inner_closure a b m
  have hmem := hf _ hc hs
  have : IsFiniteMeasure (volume.restrict (W4_inner a b m : Set (Fin n → ℝ))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  exact hmem.integrable (ENNReal.one_le_ofReal.2 hr)

theorem W4_locInt {F : Type*} [NormedAddCommGroup F] {a b : Fin n → ℝ} {r : ℝ}
    {hr : 1 ≤ r} {f : (Fin n → ℝ) → F} (hf : MemLpLoc (openBox a b) r hr f) :
    LocallyIntegrableOn f (openBox a b) volume := by
  intro x hx
  obtain ⟨m, hm⟩ := W4_exists_inner hx
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((W4_inner a b m).isOpen.mem_nhds hm),
    W4_integrableOn_inner hf m⟩

theorem W4_memLpLoc_eval {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} {hr : 1 ≤ r}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : MemLpLoc Ω r hr G) (i : Fin n) :
    MemLpLoc Ω r hr (fun x => G x i) :=
  fun V hV hVΩ => memLp_pi_iff.1 (hG V hV hVΩ) i

end Boxes

section Converse

variable {n : ℕ}

/-- One-dimensional integration by parts against a test function supported in `(c, d)`. -/
theorem W4_ibp_line {α β c d : ℝ} (hαc : α < c) (hcd : c ≤ d) (hdβ : d < β)
    {w ψ ψ' g : ℝ → ℝ} (hw : AbsolutelyContinuousOnInterval w c d)
    (hwd : ∀ᵐ t ∂volume.restrict (Ioo α β), HasDerivAt w (g t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψc : Continuous ψ')
    (hout : ∀ t, t ∉ Ioo c d → ψ t = 0 ∧ ψ' t = 0) :
    ∫ t in Ioo α β, w t * ψ' t = -∫ t in Ioo α β, g t * ψ t := by
  have hderiv : deriv ψ = ψ' := funext fun t => (hψ t).deriv
  have hψC : ContDiff ℝ 1 ψ :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hψ t).differentiableAt, hderiv ▸ hψc⟩
  have hψAC : AbsolutelyContinuousOnInterval ψ c d := hψC.contDiffOn.absolutelyContinuousOnInterval
  have hsub : Ioc c d ⊆ Ioo α β := fun t ht => ⟨hαc.trans ht.1, ht.2.trans_lt hdβ⟩
  have h1 : ∫ t in Ioo α β, w t * ψ' t = ∫ t in c..d, w t * ψ' t := by
    rw [intervalIntegral.integral_of_le hcd]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht => ?_
    rw [(hout t fun h => ht.2 (Ioo_subset_Ioc_self h)).2, mul_zero]
  have h2 : ∫ t in Ioo α β, g t * ψ t = ∫ t in c..d, g t * ψ t := by
    rw [intervalIntegral.integral_of_le hcd]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub fun t ht => ?_
    rw [(hout t fun h => ht.2 (Ioo_subset_Ioc_self h)).1, mul_zero]
  have hibp := hw.integral_mul_deriv_eq_deriv_mul hψAC
  rw [hderiv] at hibp
  have hc0 : ψ c = 0 := (hout c fun h => lt_irrefl c h.1).1
  have hd0 : ψ d = 0 := (hout d fun h => lt_irrefl d h.2).1
  rw [h1, h2, hibp, hc0, hd0, mul_zero, mul_zero, sub_zero, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hwd' := (ae_restrict_iff' measurableSet_Ioo).1 hwd
  filter_upwards [hwd'] with t ht htI
  rw [uIoc_of_le hcd] at htI
  rw [(ht (hsub htI)).deriv]

/-- The converse half: an ACL representative with `Lʳ_loc` data gives a weak gradient. -/
theorem W4_converse {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemLpLoc (openBox a b) r hr u) (hG : MemLpLoc (openBox a b) r hr G)
    {v : (Fin n → ℝ) → ℝ} (hvu : v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u)
    (hv : IsACLRepOnBox a b v G) : HasWeakGradient (openBox a b) u G := by
  intro i φ hφ hc hs
  have hGi := W4_locInt (W4_memLpLoc_eval hG i)
  have hui := W4_locInt hu
  have hdφ_cont : Continuous fun x => fderiv ℝ φ x (Pi.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_c : HasCompactSupport fun x => fderiv ℝ φ x (Pi.single i 1) :=
    hc.fderiv_apply ℝ _
  have hdφ_s : tsupport (fun x => fderiv ℝ φ x (Pi.single i 1)) ⊆ openBox a b :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have hI1 : Integrable (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (openBox a b : Set (Fin n → ℝ))) :=
    W1_integrableOn_mul hui hdφ_cont hdφ_c hdφ_s
  have hI2 : Integrable (fun x => G x i * φ x)
      (volume.restrict (openBox a b : Set (Fin n → ℝ))) :=
    W1_integrableOn_mul hGi hφ.continuous hc hs
  refine ⟨hI1, hI2, ?_⟩
  have hcongr : (fun x => u x * fderiv ℝ φ x (Pi.single i 1)) =ᵐ[volume.restrict
      (openBox a b : Set (Fin n → ℝ))] fun x => v x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hvu] with x hx
    rw [hx]
  have hI1' := hI1.congr hcongr
  rw [integral_congr_ae hcongr, W4_integral_line hab i hI1', W4_integral_line hab i hI2,
    ← integral_neg]
  obtain ⟨m₀, hm₀⟩ := W4_compact_subset_inner hc.isCompact hs
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, (1 / 2 : ℝ) ^ m₁ < (b i - a i) / 2 :=
    exists_pow_lt_of_lt_one (by linarith [hab i]) (by norm_num)
  have hKm : tsupport φ ⊆ W4_inner a b (max m₀ m₁) := hm₀.trans (W4_inner_mono (le_max_left _ _))
  have hη : (1 / 2 : ℝ) ^ (max m₀ m₁) < (b i - a i) / 2 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hm₁
  have hηpos : (0 : ℝ) < (1 / 2) ^ (max m₀ m₁) := by positivity
  refine integral_congr_ae ((hv i).mono fun x hx => ?_)
  obtain ⟨hAC, hder⟩ := hx
  simp only [W4_side, boxSideMeasure, integral_smul_measure]
  rw [← smul_neg]
  congr 1
  refine W4_ibp_line (c := a i + (1 / 2) ^ (max m₀ m₁)) (d := b i - (1 / 2) ^ (max m₀ m₁))
    (w := fun t => v (Function.update x i t)) (ψ := fun t => φ (Function.update x i t))
    (ψ' := fun t => fderiv ℝ φ (Function.update x i t) (Pi.single i 1))
    (g := fun t => G (Function.update x i t) i)
    (by linarith) (by linarith) (by linarith)
    (hAC _ _ (by linarith) (by linarith) (by linarith)) hder (fun t => ?_) ?_ (fun t ht => ?_)
  · exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)
  · exact hdφ_cont.comp (contDiff_update (𝕜 := ℝ) 1 x i).continuous
  · have hnot : Function.update x i t ∉ tsupport φ := by
      intro hmem
      have := (W4_mem_inner.1 (hKm hmem)) i
      simp only [Function.update_self] at this
      exact ht this
    have hnot' : Function.update x i t ∉ tsupport (fun y => fderiv ℝ φ y (Pi.single i 1)) :=
      fun h => hnot (tsupport_fderiv_apply_subset ℝ (Pi.single i 1) h)
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y (Pi.single i 1)) hnot'⟩

end Converse

section Mollifier

variable {n : ℕ}

/-- The bump of level `k`, with radii `(1/2)^(k+1) < (1/2)^k`. -/
noncomputable def W4_bump (n k : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := (1 / 2 : ℝ) ^ (k + 1)
  rOut := (1 / 2 : ℝ) ^ k
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (1 / 2) ^ k := by positivity
    rw [pow_succ]
    linarith

/-- The mollifier of level `k`. -/
noncomputable def W4_rho (n k : ℕ) : (Fin n → ℝ) → ℝ := (W4_bump n k).normed volume

/-- The mollification of level `k`. -/
noncomputable def W4_moll (k : ℕ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  W4_rho n k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem W4_moll_apply (k : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    W4_moll k f x = ∫ t, W4_rho n k t * f (x - t) := by
  rw [W4_moll, convolution_lsmul]
  rfl

theorem W4_moll_apply' (k : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    W4_moll k f x = ∫ t, W4_rho n k (x - t) * f t := by
  rw [W4_moll, convolution_lsmul_swap]
  rfl

theorem W4_rho_eq_zero {k : ℕ} {t : Fin n → ℝ} (ht : ¬ ‖t‖ < (1 / 2 : ℝ) ^ k) :
    W4_rho n k t = 0 := by
  refine Function.notMem_support.1 fun h => ht ?_
  rw [W4_rho, ContDiffBump.support_normed_eq] at h
  simpa [W4_bump] using h

theorem W4_tsupport_rho (k : ℕ) :
    tsupport (W4_rho n k) = Metric.closedBall 0 ((1 / 2 : ℝ) ^ k) :=
  ContDiffBump.tsupport_normed_eq _

theorem W4_moll_congr {k : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (h : ∀ t, ‖t‖ < (1 / 2 : ℝ) ^ k → f (x - t) = g (x - t)) :
    W4_moll k f x = W4_moll k g x := by
  rw [W4_moll_apply, W4_moll_apply]
  congr 1
  funext t
  by_cases ht : ‖t‖ < (1 / 2 : ℝ) ^ k
  · rw [h t ht]
  · rw [W4_rho_eq_zero ht, zero_mul, zero_mul]

theorem W4_moll_continuous {k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    Continuous (W4_moll k f) :=
  (W4_bump n k).hasCompactSupport_normed.continuous_convolution_left _
    (W4_bump n k).continuous_normed hf.locallyIntegrable

/-- Mollifications converge in `L¹` (a Scheffé-type argument from a.e. convergence and the
contraction `‖ρ ⋆ f‖₁ ≤ ‖f‖₁`). -/
theorem W4_moll_tendsto {f : (Fin n → ℝ) → ℝ} (hf : Integrable f) :
    Tendsto (fun k => ∫⁻ x, ‖W4_moll k f x - f x‖ₑ) atTop (𝓝 0) := by
  have hρi : ∀ k, Integrable (W4_rho n k) := fun k => (W4_bump n k).integrable_normed
  have hm : ∀ k, Integrable (W4_moll k f) := fun k => (hρi k).integrable_convolution _ hf
  have hr : Tendsto (fun k => (W4_bump n k).rOut) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr' : ∀ᶠ k in atTop, (W4_bump n k).rOut ≤ 2 * (W4_bump n k).rIn :=
    Eventually.of_forall fun k => by
      change (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2) ^ (k + 1)
      rw [pow_succ]
      linarith
  have hae : ∀ᵐ x, Tendsto (fun k => W4_moll k f x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hr' hf.locallyIntegrable
  have hpt : ∀ k x, ‖W4_moll k f x‖ ≤ W4_moll k (fun y => ‖f y‖) x := by
    intro k x
    rw [W4_moll_apply, W4_moll_apply]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [norm_mul, Real.norm_of_nonneg
      (show (0 : ℝ) ≤ W4_rho n k t from (W4_bump n k).nonneg_normed t)]
  have hnorm : ∀ k, ∫ x, ‖W4_moll k f x‖ ≤ ∫ x, ‖f x‖ := by
    intro k
    calc ∫ x, ‖W4_moll k f x‖ ≤ ∫ x, W4_moll k (fun y => ‖f y‖) x :=
          integral_mono (hm k).norm ((hρi k).integrable_convolution _ hf.norm) (hpt k)
      _ = ∫ x, ‖f x‖ := by
          rw [W4_moll, integral_convolution _ (hρi k) hf.norm]
          simp [W4_rho, ContDiffBump.integral_normed]
  set F : ℕ → (Fin n → ℝ) → ℝ := fun k x => ‖W4_moll k f x - f x‖ - ‖W4_moll k f x‖ + ‖f x‖
    with hFdef
  have hFi : ∀ k, Integrable (F k) := fun k => (((hm k).sub hf).norm.sub (hm k).norm).add hf.norm
  have hF : Tendsto (fun k => ∫ x, F k x) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => 2 * ‖f x‖) (F := F)
      (f := fun _ => 0) (fun k => (hFi k).aestronglyMeasurable) (hf.norm.const_mul 2)
      (fun k => Eventually.of_forall fun x => by
        have h1 := norm_sub_norm_le (W4_moll k f x) (f x)
        have h2 := norm_sub_le (W4_moll k f x) (f x)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> simp only [hFdef] <;> linarith [norm_nonneg (f x)])
      (by
        filter_upwards [hae] with x hx
        have h3 : Tendsto (fun k => F k x) atTop (𝓝 (‖f x - f x‖ - ‖f x‖ + ‖f x‖)) :=
          ((hx.sub_const (f x)).norm.sub hx.norm).add_const _
        simpa using h3)
    simpa using h
  have hle : ∀ k, ∫ x, ‖W4_moll k f x - f x‖ ≤ ∫ x, F k x := by
    intro k
    have h4 : ∫ x, F k x =
        (∫ x, ‖W4_moll k f x - f x‖) - (∫ x, ‖W4_moll k f x‖) + ∫ x, ‖f x‖ := by
      simp only [hFdef]
      rw [integral_add (f := fun x => ‖W4_moll k f x - f x‖ - ‖W4_moll k f x‖)
          (g := fun x => ‖f x‖) (((hm k).sub hf).norm.sub (hm k).norm) hf.norm,
        integral_sub (f := fun x => ‖W4_moll k f x - f x‖) (g := fun x => ‖W4_moll k f x‖)
          ((hm k).sub hf).norm (hm k).norm]
    rw [h4]
    have h5 := hnorm k
    linarith
  have hreal : Tendsto (fun k => ∫ x, ‖W4_moll k f x - f x‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => integral_nonneg fun x => norm_nonneg _) hle hF
  have h5 : (fun k => ∫⁻ x, ‖W4_moll k f x - f x‖ₑ) =
      fun k => ENNReal.ofReal (∫ x, ‖W4_moll k f x - f x‖) :=
    funext fun k => (ofReal_integral_norm_eq_lintegral_eNorm ((hm k).sub hf)).symm
  rw [h5]
  simpa using ENNReal.tendsto_ofReal hreal

/-- The derivative of a mollification along a coordinate line. -/
theorem W4_moll_hasDerivAt_line {k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Integrable f)
    (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun s => W4_moll k f (Function.update x i s))
      (∫ t, fderiv ℝ (W4_rho n k) (Function.update x i s - t) (Pi.single i 1) * f t) s := by
  have hρc : HasCompactSupport (W4_rho n k) := (W4_bump n k).hasCompactSupport_normed
  have hρd : ContDiff ℝ 1 (W4_rho n k) := (W4_bump n k).contDiff_normed
  have hflip : W4_moll k f =
      f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] W4_rho n k :=
    (convolution_flip _).symm
  have hD := hρc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
    hf.locallyIntegrable hρd (Function.update x i s)
  rw [← hflip] at hD
  have h2 : HasDerivAt (fun s => W4_moll k f (Function.update x i s)) _ s :=
    hD.comp_hasDerivAt s (hasDerivAt_update x i s)
  convert h2 using 1
  rw [convolution_precompR_apply _ hf.locallyIntegrable (hρc.fderiv ℝ)
    (hρd.continuous_fderiv one_ne_zero)]
  simp [convolution_def, mul_comm]

theorem W4_integral_mul_indicator {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) (hT : MeasurableSet T)
    {F g : (Fin n → ℝ) → ℝ} (h : ∀ t, t ∉ S → F t = 0) :
    ∫ t, F t * S.indicator g t = ∫ t in T, g t * F t := by
  classical
  rw [← integral_indicator hT]
  congr 1
  funext t
  by_cases hs : t ∈ S
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hST hs), mul_comm]
  · rw [Set.indicator_of_notMem hs, Set.indicator_apply, h t hs]
    simp

/-- The weak gradient identity, tested against a translated mollifier, identifies the derivative
of the mollification with the mollified gradient. -/
theorem W4_moll_deriv_eq {a b : Fin n → ℝ} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hw : HasWeakGradient (openBox a b) u G) (i : Fin n)
    {m N k : ℕ} (hmN : m ≤ N) (hNk : N + 2 ≤ k) {y : Fin n → ℝ}
    (hy : y ∈ (W4_inner a b m : Set (Fin n → ℝ))) :
    ∫ t, fderiv ℝ (W4_rho n k) (y - t) (Pi.single i 1) *
        (W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator u t =
      W4_moll k ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator fun z => G z i) y := by
  set B' : Set (Fin n → ℝ) := (W4_inner a b (N + 1) : Set (Fin n → ℝ)) with hB'
  set B : Set (Fin n → ℝ) := (openBox a b : Set (Fin n → ℝ)) with hB
  have hB'B : B' ⊆ B := subset_closure.trans (W4_inner_closure a b (N + 1)).2
  have hBm : MeasurableSet B := (openBox a b).isOpen.measurableSet
  have hrk : (1 / 2 : ℝ) ^ k < (1 / 2) ^ (N + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hkey : ∀ z, ‖y - z‖ ≤ (1 / 2 : ℝ) ^ k → z ∈ B' := by
    intro z hz
    have h1 := W4_sub_mem_inner hmN hy (hz.trans_lt hrk)
    rw [sub_sub_cancel] at h1
    exact W4_inner_mono (by omega) h1
  have hnot : ∀ z, z ∉ B' → y - z ∉ tsupport (W4_rho n k) := by
    intro z hz hmem
    rw [W4_tsupport_rho, Metric.mem_closedBall, dist_zero_right] at hmem
    exact hz (hkey z hmem)
  set φ : (Fin n → ℝ) → ℝ := fun z => W4_rho n k (y - z) with hφdef
  have hρd : ContDiff ℝ ∞ (W4_rho n k) := (W4_bump n k).contDiff_normed
  have hφd : ContDiff ℝ ∞ φ := hρd.comp (contDiff_const.sub contDiff_id)
  have hφsupp : tsupport φ ⊆ Metric.closedBall y ((1 / 2 : ℝ) ^ k) := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hcon
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hcon
    exact hz (W4_rho_eq_zero fun h => hcon (le_of_lt h))
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall y _).of_isClosed_subset (isClosed_tsupport φ) hφsupp
  have hφs : tsupport φ ⊆ openBox a b := fun z hz =>
    hB'B (hkey z (by
      have := hφsupp hz
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this))
  obtain ⟨-, -, hid⟩ := hw i φ hφd hφc hφs
  have hfd : ∀ z, fderiv ℝ φ z (Pi.single i 1) =
      -fderiv ℝ (W4_rho n k) (y - z) (Pi.single i 1) := by
    intro z
    have h1 : HasFDerivAt φ ((fderiv ℝ (W4_rho n k) (y - z)).comp
        (-ContinuousLinearMap.id ℝ (Fin n → ℝ))) z :=
      ((hρd.differentiable (by simp) (y - z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_sub y))
    rw [h1.fderiv]
    simp
  simp only [hfd, mul_neg, integral_neg, neg_inj] at hid
  rw [W4_moll_apply']
  have hL : ∫ t, fderiv ℝ (W4_rho n k) (y - t) (Pi.single i 1) * B'.indicator u t =
      ∫ t in B, u t * fderiv ℝ (W4_rho n k) (y - t) (Pi.single i 1) := by
    refine W4_integral_mul_indicator hB'B hBm fun t ht => ?_
    have h1 := hnot t ht
    have h2 : y - t ∉ tsupport (fderiv ℝ (W4_rho n k)) :=
      fun h => h1 (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport h2]
    rfl
  have hR : ∫ t, W4_rho n k (y - t) * B'.indicator (fun z => G z i) t =
      ∫ t in B, G t i * W4_rho n k (y - t) :=
    W4_integral_mul_indicator hB'B hBm fun t ht => image_eq_zero_of_notMem_tsupport (hnot t ht)
  rw [hL, hR]
  exact hid

end Mollifier

section Forward

variable {n : ℕ}

/-- The approximating sequence: the level-`N` truncation mollified at scale `kk N`. -/
noncomputable def W4_seq (a b : Fin n → ℝ) (kk : ℕ → ℕ) (f : (Fin n → ℝ) → ℝ) (N : ℕ) :
    (Fin n → ℝ) → ℝ :=
  W4_moll (kk N) ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator f)

/-- The summed approximation errors on the inner box of level `m`. -/
noncomputable def W4_err (a b : Fin n → ℝ) (kk : ℕ → ℕ) (f : (Fin n → ℝ) → ℝ) (m : ℕ)
    (y : Fin n → ℝ) : ENNReal :=
  ∑' N, (W4_inner a b m : Set (Fin n → ℝ)).indicator
    (fun z => ‖W4_seq a b kk f (N + m) z - f z‖ₑ) y

theorem W4_inner_meas (a b : Fin n → ℝ) (m : ℕ) :
    MeasurableSet (W4_inner a b m : Set (Fin n → ℝ)) :=
  (W4_inner a b m).isOpen.measurableSet

theorem W4_seq_eq_local {a b : Fin n → ℝ} {kk : ℕ → ℕ} (hk : ∀ N, N + 2 ≤ kk N)
    {f : (Fin n → ℝ) → ℝ} {m N : ℕ} (hmN : m ≤ N) {y : Fin n → ℝ}
    (hy : y ∈ (W4_inner a b m : Set (Fin n → ℝ))) :
    W4_seq a b kk f N y =
      W4_moll (kk N) ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator f) y := by
  unfold W4_seq
  refine W4_moll_congr fun t ht => ?_
  have hpow : (1 / 2 : ℝ) ^ kk N ≤ (1 / 2) ^ (N + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := hk N; omega)
  have h1 := W4_sub_mem_inner hmN hy (ht.trans_le hpow)
  have h2 : y - t ∈ (W4_inner a b (N + 1) : Set (Fin n → ℝ)) := W4_inner_mono (by omega) h1
  rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]

theorem W4_err_apply {a b : Fin n → ℝ} {kk : ℕ → ℕ} {f : (Fin n → ℝ) → ℝ} {m : ℕ}
    {y : Fin n → ℝ} (hy : y ∈ (W4_inner a b m : Set (Fin n → ℝ))) :
    W4_err a b kk f m y = ∑' N, ‖W4_seq a b kk f (N + m) y - f y‖ₑ :=
  tsum_congr fun _ => Set.indicator_of_mem hy _

theorem W4_err_term_measurable {a b : Fin n → ℝ} {kk : ℕ → ℕ} {f : (Fin n → ℝ) → ℝ}
    (hfm : Measurable f)
    (hfi : ∀ N, Integrable ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator f)) (m N : ℕ) :
    Measurable fun y => (W4_inner a b m : Set (Fin n → ℝ)).indicator
      (fun z => ‖W4_seq a b kk f (N + m) z - f z‖ₑ) y :=
  (((W4_moll_continuous (hfi (N + m))).measurable.sub hfm).eNorm).indicator (W4_inner_meas a b m)

theorem W4_err_measurable {a b : Fin n → ℝ} {kk : ℕ → ℕ} {f : (Fin n → ℝ) → ℝ}
    (hfm : Measurable f)
    (hfi : ∀ N, Integrable ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator f)) (m : ℕ) :
    Measurable (W4_err a b kk f m) :=
  Measurable.tsum fun N => W4_err_term_measurable hfm hfi m N

theorem W4_err_ne_top {a b : Fin n → ℝ} {kk : ℕ → ℕ} (hk : ∀ N, N + 2 ≤ kk N)
    {f : (Fin n → ℝ) → ℝ} (hfm : Measurable f)
    (hfi : ∀ N, Integrable ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator f))
    (hE : ∀ N m, m ≤ N →
      ∫⁻ x, ‖W4_moll (kk N) ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator f) x -
        (W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator f x‖ₑ ≤ 2⁻¹ ^ N) (m : ℕ) :
    ∫⁻ y, W4_err a b kk f m y ≠ ⊤ := by
  unfold W4_err
  rw [lintegral_tsum fun N => (W4_err_term_measurable hfm hfi m N).aemeasurable]
  have hle : ∀ N, ∫⁻ y, (W4_inner a b m : Set (Fin n → ℝ)).indicator
      (fun z => ‖W4_seq a b kk f (N + m) z - f z‖ₑ) y ≤ 2⁻¹ ^ (N + m) := by
    intro N
    rw [lintegral_indicator (W4_inner_meas a b m)]
    calc ∫⁻ y in (W4_inner a b m : Set (Fin n → ℝ)), ‖W4_seq a b kk f (N + m) y - f y‖ₑ
        = ∫⁻ y in (W4_inner a b m : Set (Fin n → ℝ)),
            ‖W4_moll (kk (N + m)) ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator f) y -
              (W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator f y‖ₑ := by
          refine setLIntegral_congr_fun (W4_inner_meas a b m) fun y hy => ?_
          rw [W4_seq_eq_local hk (by omega) hy,
            Set.indicator_of_mem (W4_inner_mono (Nat.le_succ m) hy)]
      _ ≤ _ := setLIntegral_le_lintegral _ _
      _ ≤ _ := hE (N + m) m (by omega)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun N =>
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (Nat.le_add_right N m))
  rw [ENNReal.tsum_geometric]
  simp

theorem W4_tendsto_of_tsum {U : ℕ → ℝ} {L : ℝ} {m : ℕ} (h : ∑' N, ‖U (N + m) - L‖ₑ ≠ ⊤) :
    Tendsto U atTop (𝓝 L) := by
  refine (tendsto_add_atTop_iff_nat m).1 (tendsto_iff_edist_tendsto_0.2 ?_)
  simpa [eDist_eq_eNorm_sub] using ENNReal.tendsto_atTop_zero_of_tsum_ne_top h

/-- On a segment: derivatives converging in `L¹` and one convergent value give convergence
everywhere, to an indefinite integral of the limit. -/
theorem W4_line_limit {c d s0 A : ℝ} (hs0 : s0 ∈ Icc c d) {w gN : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : ∀ N, ∀ t ∈ Icc c d, HasDerivAt (w N) (gN N t) t)
    (hgc : ∀ N, Continuous (gN N)) (hg : IntegrableOn g (Icc c d))
    (hL1 : Tendsto (fun N => ∫⁻ t in Icc c d, ‖gN N t - g t‖ₑ) atTop (𝓝 0))
    (hw0 : Tendsto (fun N => w N s0) atTop (𝓝 A)) :
    ∀ t ∈ Icc c d, Tendsto (fun N => w N t) atTop (𝓝 (A + ∫ τ in s0..t, g τ)) := by
  intro t ht
  have hsub : uIcc s0 t ⊆ Icc c d := Set.uIcc_subset_Icc hs0 ht
  have hgi : IntervalIntegrable g volume s0 t := (hg.mono_set hsub).intervalIntegrable
  have hFTC : ∀ N, w N t = w N s0 + ∫ τ in s0..t, gN N τ := by
    intro N
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hd N τ (hsub hτ))
      ((hgc N).intervalIntegrable s0 t)]
    ring
  have hint : Tendsto (fun N => ∫ τ in s0..t, gN N τ) atTop (𝓝 (∫ τ in s0..t, g τ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun N => zero_le) fun N => ?_
    rw [eDist_eq_eNorm_sub, ← intervalIntegral.integral_sub ((hgc N).intervalIntegrable s0 t) hgi]
    calc ‖∫ τ in s0..t, (gN N τ - g τ)‖ₑ = ‖∫ τ in Ι s0 t, (gN N τ - g τ)‖ₑ := by
          simp only [← ofReal_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
      _ ≤ ∫⁻ τ in Ι s0 t, ‖gN N τ - g τ‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ τ in Icc c d, ‖gN N τ - g τ‖ₑ := lintegral_mono_set (uIoc_subset_uIcc.trans hsub)
  rw [show (fun N => w N t) = fun N => w N s0 + ∫ τ in s0..t, gN N τ from funext hFTC]
  exact hw0.add hint

/-- On a good line through a point of the box, the approximants converge on every compact
segment to an indefinite integral of the partial derivative. -/
theorem W4_rep {a b : Fin n → ℝ} {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : HasWeakGradient (openBox a b) u G) {kk : ℕ → ℕ} (hk : ∀ N, N + 2 ≤ kk N)
    (hum : Measurable u) (i : Fin n) (hGim : Measurable fun z => G z i)
    (hfu : ∀ N, Integrable ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator u))
    (hfG : ∀ N, Integrable ((W4_inner a b (N + 1) : Set (Fin n → ℝ)).indicator fun z => G z i))
    {x : Fin n → ℝ} (hxB : x ∈ (openBox a b : Set (Fin n → ℝ)))
    (hx_u : ∀ m, ∫⁻ t in Ioo (a i) (b i), W4_err a b kk u m (Function.update x i t) < ⊤)
    (hx_G : ∀ m, ∫⁻ t in Ioo (a i) (b i),
      W4_err a b kk (fun z => G z i) m (Function.update x i t) < ⊤)
    {c d : ℝ} (hac : a i < c) (hcd : c < d) (hdb : d < b i) :
    ∃ A s0, s0 ∈ Icc c d ∧ IntegrableOn (fun τ => G (Function.update x i τ) i) (Icc c d) ∧
      ∀ t ∈ Icc c d, Tendsto (fun N => W4_seq a b kk u N (Function.update x i t)) atTop
        (𝓝 (A + ∫ τ in s0..t, G (Function.update x i τ) i)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < c - a i ∧ (1 / 2 : ℝ) ^ m < b i - d ∧
      ∀ j, (1 / 2 : ℝ) ^ m < x j - a j ∧ (1 / 2 : ℝ) ^ m < b j - x j := by
    rw [coe_openBox] at hxB
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo] at hxB
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    exact ((ht.eventually (gt_mem_nhds (sub_pos.2 hac))).and
      ((ht.eventually (gt_mem_nhds (sub_pos.2 hdb))).and
        (eventually_all.2 fun j => (ht.eventually (gt_mem_nhds (sub_pos.2 (hxB j).1))).and
          (ht.eventually (gt_mem_nhds (sub_pos.2 (hxB j).2)))))).exists
  have hline : ∀ t ∈ Icc c d, Function.update x i t ∈ (W4_inner a b m : Set (Fin n → ℝ)) := by
    intro t ht
    rw [W4_mem_inner]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      constructor <;> linarith [ht.1, ht.2, hm.1, hm.2.1]
    · rw [Function.update_of_ne hj]
      constructor <;> linarith [(hm.2.2 j).1, (hm.2.2 j).2]
  -- a base point where the approximants converge
  have hmeas_line_u : Measurable fun t => W4_err a b kk u m (Function.update x i t) :=
    (W4_err_measurable hum hfu m).comp (measurable_update x)
  have hae_u : ∀ᵐ t ∂volume.restrict (Ioo c d), W4_err a b kk u m (Function.update x i t) < ⊤ :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hac.le hdb.le)
      (ae_lt_top hmeas_line_u (hx_u m).ne)
  have hne : (ae (volume.restrict (Ioo c d))).NeBot :=
    ae_restrict_neBot.2 (by simp [Real.volume_Ioo, hcd])
  obtain ⟨s0, hs0lt, hs0mem⟩ := (hae_u.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hs0 : s0 ∈ Icc c d := Ioo_subset_Icc_self hs0mem
  have hw0 : Tendsto (fun N => W4_seq a b kk u (N + m) (Function.update x i s0)) atTop
      (𝓝 (u (Function.update x i s0))) :=
    (tendsto_add_atTop_iff_nat m).2
      (W4_tendsto_of_tsum (U := fun N => W4_seq a b kk u N (Function.update x i s0))
        (L := u (Function.update x i s0)) (m := m)
        (by rw [← W4_err_apply (hline s0 hs0)]; exact hs0lt.ne))
  -- `L¹` convergence of the derivatives on the segment
  have hmeasD : ∀ N, Measurable fun t => (W4_inner a b m : Set (Fin n → ℝ)).indicator
      (fun z => ‖W4_seq a b kk (fun z => G z i) (N + m) z - G z i‖ₑ) (Function.update x i t) :=
    fun N => (W4_err_term_measurable hGim hfG m N).comp (measurable_update x)
  have hsum : ∑' N, ∫⁻ t in Ioo (a i) (b i), (W4_inner a b m : Set (Fin n → ℝ)).indicator
      (fun z => ‖W4_seq a b kk (fun z => G z i) (N + m) z - G z i‖ₑ)
        (Function.update x i t) ≠ ⊤ := by
    rw [← lintegral_tsum fun N => (hmeasD N).aemeasurable]
    exact (hx_G m).ne
  have hL1 : Tendsto (fun N => ∫⁻ t in Icc c d, ‖W4_seq a b kk (fun z => G z i) (N + m)
      (Function.update x i t) - G (Function.update x i t) i‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum) (fun N => zero_le) fun N => ?_
    calc ∫⁻ t in Icc c d, ‖W4_seq a b kk (fun z => G z i) (N + m)
          (Function.update x i t) - G (Function.update x i t) i‖ₑ
        = ∫⁻ t in Icc c d, (W4_inner a b m : Set (Fin n → ℝ)).indicator
            (fun z => ‖W4_seq a b kk (fun z => G z i) (N + m) z - G z i‖ₑ)
              (Function.update x i t) :=
          setLIntegral_congr_fun measurableSet_Icc fun t ht =>
            (Set.indicator_of_mem (hline t ht)
              (fun z => ‖W4_seq a b kk (fun z => G z i) (N + m) z - G z i‖ₑ)).symm
      _ ≤ _ := lintegral_mono_set (Icc_subset_Ioo hac hdb)
  have hcontD : ∀ N, Continuous fun t =>
      W4_seq a b kk (fun z => G z i) (N + m) (Function.update x i t) :=
    fun N => (W4_moll_continuous (hfG (N + m))).comp (contDiff_update (𝕜 := ℝ) 1 x i).continuous
  -- integrability of the partial derivative on the segment
  have hg : IntegrableOn (fun τ => G (Function.update x i τ) i) (Icc c d) := by
    obtain ⟨N0, hN0⟩ := (hL1.eventually (gt_mem_nhds zero_lt_one)).exists
    have h1 : IntegrableOn (fun t => W4_seq a b kk (fun z => G z i) (N0 + m)
        (Function.update x i t)) (Icc c d) := (hcontD N0).integrableOn_Icc
    have h2 : IntegrableOn (fun t => W4_seq a b kk (fun z => G z i) (N0 + m)
        (Function.update x i t) - G (Function.update x i t) i) (Icc c d) :=
      ⟨h1.aestronglyMeasurable.sub (hGim.comp (measurable_update x)).aestronglyMeasurable,
        show HasFiniteIntegral _ _ from hN0.trans ENNReal.one_lt_top⟩
    exact (h1.sub h2).congr_fun (fun t _ => by simp) measurableSet_Icc
  -- the approximants are differentiable along the line, with the mollified partial
  have hd : ∀ N, ∀ t ∈ Icc c d,
      HasDerivAt (fun s => W4_seq a b kk u (N + m) (Function.update x i s))
        (W4_seq a b kk (fun z => G z i) (N + m) (Function.update x i t)) t := by
    intro N t ht
    have h1 := W4_moll_hasDerivAt_line (k := kk (N + m)) (hfu (N + m)) x i t
    rw [W4_moll_deriv_eq hw i (Nat.le_add_left m N) (hk (N + m)) (hline t ht)] at h1
    exact h1
  refine ⟨u (Function.update x i s0), s0, hs0, hg, fun t ht => ?_⟩
  exact (tendsto_add_atTop_iff_nat m).1
    (W4_line_limit (w := fun N s => W4_seq a b kk u (N + m) (Function.update x i s))
      (gN := fun N s => W4_seq a b kk (fun z => G z i) (N + m) (Function.update x i s))
      hs0 hd hcontD hg hL1 hw0 t ht)

/-- The forward half for Borel `u` and `G`: mollify on an exhaustion with summable errors and
take the pointwise limit on good lines. -/
theorem W4_forward_meas {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} (hum : Measurable u)
    (hGm : Measurable G) (hu : MemLpLoc (openBox a b) r hr u)
    (hG : MemLpLoc (openBox a b) r hr G) (hw : HasWeakGradient (openBox a b) u G) :
    ∃ v : (Fin n → ℝ) → ℝ,
      v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u ∧ IsACLRepOnBox a b v G := by
  have hBm : MeasurableSet (openBox a b : Set (Fin n → ℝ)) := (openBox a b).isOpen.measurableSet
  have hGjm : ∀ j, Measurable fun z => G z j := fun j => (measurable_pi_apply j).comp hGm
  have hfu : ∀ m, Integrable ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator u) := fun m =>
    (W4_integrableOn_inner hu (m + 1)).integrable_indicator (W4_inner_meas a b (m + 1))
  have hfG : ∀ j m, Integrable
      ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator fun z => G z j) := fun j m =>
    (W4_integrableOn_inner (W4_memLpLoc_eval hG j) (m + 1)).integrable_indicator
      (W4_inner_meas a b (m + 1))
  have hsel : ∀ N : ℕ, ∃ k, N + 2 ≤ k ∧ ∀ m ∈ Finset.range (N + 1),
      ∫⁻ x, ‖W4_moll k ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator u) x -
          (W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator u x‖ₑ < 2⁻¹ ^ N ∧
        ∀ j, ∫⁻ x, ‖W4_moll k ((W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator
            fun z => G z j) x -
          (W4_inner a b (m + 1) : Set (Fin n → ℝ)).indicator (fun z => G z j) x‖ₑ < 2⁻¹ ^ N := by
    intro N
    have hpos : (0 : ENNReal) < 2⁻¹ ^ N := ENNReal.pow_pos (by norm_num) N
    refine ((eventually_ge_atTop (N + 2)).and ?_).exists
    rw [Filter.eventually_all_finset]
    intro m _
    exact ((W4_moll_tendsto (hfu m)).eventually (gt_mem_nhds hpos)).and
      (eventually_all.2 fun j => (W4_moll_tendsto (hfG j m)).eventually (gt_mem_nhds hpos))
  choose kk hkk using hsel
  have hk : ∀ N, N + 2 ≤ kk N := fun N => (hkk N).1
  have hErr_u : ∀ m, ∫⁻ y, W4_err a b kk u m y ≠ ⊤ :=
    W4_err_ne_top hk hum hfu fun N m hm =>
      ((hkk N).2 m (Finset.mem_range.2 (by omega))).1.le
  have hErr_G : ∀ j m, ∫⁻ y, W4_err a b kk (fun z => G z j) m y ≠ ⊤ := fun j =>
    W4_err_ne_top hk (hGjm j) (hfG j) fun N m hm =>
      (((hkk N).2 m (Finset.mem_range.2 (by omega))).2 j).le
  have hmeas_u : ∀ m, Measurable (W4_err a b kk u m) := W4_err_measurable hum hfu
  have hmeas_G : ∀ j m, Measurable (W4_err a b kk (fun z => G z j) m) := fun j =>
    W4_err_measurable (hGjm j) (hfG j)
  refine ⟨fun y => limUnder atTop fun N => W4_seq a b kk u N y, ?_, ?_⟩
  · have h0 : ∀ᵐ y ∂volume.restrict (openBox a b : Set (Fin n → ℝ)),
        ∀ m, W4_err a b kk u m y < ⊤ :=
      ae_all_iff.2 fun m => ae_restrict_of_ae (ae_lt_top (hmeas_u m) (hErr_u m))
    filter_upwards [h0, ae_restrict_mem hBm] with y hy hyB
    obtain ⟨m, hm⟩ := W4_exists_inner hyB
    have hconv : Tendsto (fun N => W4_seq a b kk u N y) atTop (𝓝 (u y)) :=
      W4_tendsto_of_tsum (m := m) (by rw [← W4_err_apply hm]; exact (hy m).ne)
    exact hconv.limUnder_eq
  · intro i
    have hP : ∀ᵐ x ∂volume.restrict (openBox a b : Set (Fin n → ℝ)), ∀ m,
        ∫⁻ t in Ioo (a i) (b i), W4_err a b kk u m (Function.update x i t) < ⊤ ∧
        ∫⁻ t in Ioo (a i) (b i),
          W4_err a b kk (fun z => G z i) m (Function.update x i t) < ⊤ :=
      ae_all_iff.2 fun m =>
        (W4_ae_lintegral_line_lt_top hab i (hmeas_u m)
          (ne_top_of_le_ne_top (hErr_u m) (setLIntegral_le_lintegral _ _))).and
        (W4_ae_lintegral_line_lt_top hab i (hmeas_G i m)
          (ne_top_of_le_ne_top (hErr_G i m) (setLIntegral_le_lintegral _ _)))
    filter_upwards [hP, ae_restrict_mem hBm] with x hx hxB
    have hrep : ∀ c d, a i < c → c < d → d < b i → ∃ A s0, s0 ∈ Icc c d ∧
        IntegrableOn (fun τ => G (Function.update x i τ) i) (Icc c d) ∧
        ∀ t ∈ Icc c d, (limUnder atTop fun N => W4_seq a b kk u N (Function.update x i t)) =
          A + ∫ τ in s0..t, G (Function.update x i τ) i := by
      intro c d hac hcd hdb
      obtain ⟨A, s0, hs0, hg, hlim⟩ := W4_rep hw hk hum i (hGjm i) hfu (hfG i) hxB
        (fun m => (hx m).1) (fun m => (hx m).2) hac hcd hdb
      exact ⟨A, s0, hs0, hg, fun t ht => (hlim t ht).limUnder_eq⟩
    constructor
    · intro c d hac hcd hdb
      rcases hcd.eq_or_lt with rfl | hlt
      · exact AbsolutelyContinuousOnInterval.refl _ _
      obtain ⟨A, s0, hs0, hg, heq⟩ := hrep c d hac hlt hdb
      have hgi : IntervalIntegrable (fun τ => G (Function.update x i τ) i) volume c d :=
        (show IntegrableOn (fun τ => G (Function.update x i τ) i) (uIcc c d) by
          rwa [uIcc_of_le hlt.le]).intervalIntegrable
      have hF := ((contDiffOn_const (c := A) (n := 1)
          (s := uIcc c d)).absolutelyContinuousOnInterval).add
        (hgi.absolutelyContinuousOnInterval_intervalIntegral (c := s0) (by rwa [uIcc_of_le hlt.le]))
      refine hF.congr fun t ht => ?_
      rw [uIcc_of_le hlt.le] at ht
      simp only [Pi.add_apply]
      exact (heq t ht).symm
    · have hba := sub_pos.2 (hab i)
      have hall : ∀ m : ℕ, ∀ᵐ t, t ∈ Ioo (a i + (b i - a i) * (1 / 2) ^ (m + 2))
          (b i - (b i - a i) * (1 / 2) ^ (m + 2)) →
          HasDerivAt (fun s => limUnder atTop fun N => W4_seq a b kk u N (Function.update x i s))
            (G (Function.update x i t) i) t := by
        intro m
        have hq : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hqpos : (0 : ℝ) < (1 / 2) ^ (m + 2) := by positivity
        have he1 : 0 < (b i - a i) * (1 / 2) ^ (m + 2) := mul_pos hba hqpos
        have he2 : (b i - a i) * (1 / 2) ^ (m + 2) ≤ (b i - a i) * (1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hq hba.le
        have hcd' : a i + (b i - a i) * (1 / 2) ^ (m + 2) <
            b i - (b i - a i) * (1 / 2) ^ (m + 2) := by nlinarith
        obtain ⟨A, s0, hs0, hg, heq⟩ := hrep _ _ (by linarith) hcd' (by linarith)
        have hgi : IntervalIntegrable (fun τ => G (Function.update x i τ) i) volume
            (a i + (b i - a i) * (1 / 2) ^ (m + 2)) (b i - (b i - a i) * (1 / 2) ^ (m + 2)) :=
          (show IntegrableOn (fun τ => G (Function.update x i τ) i) (uIcc _ _) by
            rwa [uIcc_of_le hcd'.le]).intervalIntegrable
        filter_upwards [hgi.ae_hasDerivAt_integral] with t ht htI
        have h1 := ht (by rw [uIcc_of_le hcd'.le]; exact Ioo_subset_Icc_self htI) s0
          (by rwa [uIcc_of_le hcd'.le])
        refine (h1.const_add A).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds htI.1 htI.2] with t' ht'
        exact heq t' (Ioo_subset_Icc_self ht')
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [ae_all_iff.2 hall] with t ht htI
      have hδ : 0 < min (t - a i) (b i - t) := lt_min (sub_pos.2 htI.1) (sub_pos.2 htI.2)
      have hlim : Tendsto (fun m : ℕ => (b i - a i) * (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).comp (tendsto_add_atTop_nat 2)).const_mul (b i - a i)
        simpa [Function.comp_def] using this
      obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
      exact ht m ⟨by linarith [min_le_left (t - a i) (b i - t)],
        by linarith [min_le_right (t - a i) (b i - t)]⟩

theorem W4_memLpLoc_congr {F : Type*} [NormedAddCommGroup F] {a b : Fin n → ℝ} {r : ℝ}
    {hr : 1 ≤ r} {f f' : (Fin n → ℝ) → F} (hf : MemLpLoc (openBox a b) r hr f)
    (he : f =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] f') :
    MemLpLoc (openBox a b) r hr f' :=
  fun V hV hVB => (hf V hV hVB).ae_eq (ae_restrict_of_ae_restrict_of_subset
    (subset_closure.trans hVB) he)

/-- The forward half: a local `W^{1,r}` jet on the box has an ACL representative. -/
theorem W4_forward {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) {r : ℝ} {hr : 1 ≤ r}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemLpLoc (openBox a b) r hr u) (hG : MemLpLoc (openBox a b) r hr G)
    (hw : HasWeakGradient (openBox a b) u G) :
    ∃ v : (Fin n → ℝ) → ℝ,
      v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u ∧ IsACLRepOnBox a b v G := by
  have hua := (W4_locInt hu).aestronglyMeasurable
  have hGa := (W4_locInt hG).aestronglyMeasurable
  have heu : u =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] hua.mk u := hua.ae_eq_mk
  have heG : G =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] hGa.mk G := hGa.ae_eq_mk
  have hw' : HasWeakGradient (openBox a b) (hua.mk u) (hGa.mk G) := by
    intro i φ hφ hc hs
    obtain ⟨h1, h2, h3⟩ := hw i φ hφ hc hs
    have e1 : (fun x => u x * fderiv ℝ φ x (Pi.single i 1)) =ᵐ[volume.restrict
        (openBox a b : Set (Fin n → ℝ))] fun x => hua.mk u x * fderiv ℝ φ x (Pi.single i 1) := by
      filter_upwards [heu] with x hx
      rw [hx]
    have e2 : (fun x => G x i * φ x) =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))]
        fun x => hGa.mk G x i * φ x := by
      filter_upwards [heG] with x hx
      rw [hx]
    exact ⟨h1.congr e1, h2.congr e2, by
      rw [← integral_congr_ae e1, ← integral_congr_ae e2]
      exact h3⟩
  obtain ⟨v, hv, hacl⟩ := W4_forward_meas hab hua.stronglyMeasurable_mk.measurable
    hGa.stronglyMeasurable_mk.measurable (W4_memLpLoc_congr hu heu)
    (W4_memLpLoc_congr hG heG) hw'
  refine ⟨v, hv.trans heu.symm, fun i => ?_⟩
  filter_upwards [hacl i, ae_on_box_lines hab i heG] with x hx hxG
  refine ⟨hx.1, ?_⟩
  filter_upwards [hx.2, hxG] with t ht htG
  rw [htG]
  exact ht

end Forward

end W4Helpers

/-- ACL on one box. -/
theorem locJet_box_iff_acl {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 1 ≤ r) (a b : Fin n → ℝ)
    (hab : ∀ i, a i < b i) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) :
    MemSobolevLoc (openBox a b) r hr u G ↔
      MemLpLoc (openBox a b) r hr u ∧ MemLpLoc (openBox a b) r hr G ∧
        ∃ v : (Fin n → ℝ) → ℝ,
          v =ᵐ[volume.restrict (openBox a b : Set (Fin n → ℝ))] u ∧ IsACLRepOnBox a b v G := by
  have _ := hn
  constructor
  · rintro ⟨hu, hG, hw⟩
    exact ⟨hu, hG, W4_forward hab hu hG hw⟩
  · rintro ⟨hu, hG, v, hvu, hv⟩
    exact ⟨hu, hG, W4_converse hab hu hG hvu hv⟩

end PLaplace

end
