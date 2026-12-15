/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Normalized endpoint rays of a complete oriented arc orbit

Source: source TeX §2.2, lines 209–213; PROOF_ROUTE Section 2 items 2–4.
DAG node: G11D_RegularArcNormalizedOrbit. This is the normalization and centering
bridge from regularArcOrbit to the frozen target plane. It is independent of the
polynomial source construction and of all section/route choices.
-/

@[expose] public section

noncomputable section
namespace Hilbert16
open Set Filter
open Hilbert16Target (Plane)
open scoped Topology ContDiff

/-- Center a complete regular arc trajectory and identify its two actual normalized rays.

Source: the source edge connections in §2.2, lines 209–213, with the asymptotic-ray
interpretation of G05D_SeparatrixGap. Proof: Use the pointwise finite-order C2 germs of
c to obtain one open C2 neighborhood of [0,1] by taking their union. This is valid for
finite order and does not claim a common C∞ neighborhood of the original total curve.
Transport c and V through the Plane/pair continuous linear equivalence and apply
regularArcOrbit with that neighborhood and the given C1 speed neighborhood O. Transfer
back. This supplies γ=c∘θ, where θ is strictly increasing, has range (0,1), solves
θ'=a(θ), and tends to 0 and 1 at the corresponding infinities. Its derivative never
vanishes because a>0, and c'≠0 makes the resulting field velocity nonzero.

Choose the unique t0 with θ(t0)=r0 and replace θ(t) by θ(t+t0). Translation preserves
the derivative, injectivity, range and both infinite-time limits. This centers the
orbit at c(r0). Closed-interval injectivity and 0<θ<1 exclude finite endpoint hits.

For the outgoing normalized limit, differentiability at 0 gives the vector slope
(c(r)-c(0))/r → c'(0) as r→0 from above. The latter vector is nonzero, so continuity
of z↦‖z‖⁻¹ • z there gives the normalized slope limit. Positive scalar homogeneity
shows this is exactly the normalized displacement, with no residual factor r.
For the incoming limit use (c(r)-c(1))/(1-r) → -c'(1) as r→1 from below; 1-r>0
and norm_neg give the displayed negative normalized tangent. Compose these two limits
with the shifted θ. The remaining trajectory, range and endpoint clauses are precisely
those already obtained from regularArcOrbit. The two endpoint derivatives of a need
not be nonzero, so higher-order zeros of the speed are allowed. -/
theorem regularArcNormalizedOrbit (c : ℝ → Plane) (a : ℝ → ℝ) (V : Plane → Plane)
    (O : Set ℝ) (hO : IsOpen O) (hOc : Icc (0 : ℝ) 1 ⊆ O)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c r)
    (hinj : InjOn c (Icc 0 1)) (hreg : ∀ r ∈ Icc (0 : ℝ) 1, deriv c r ≠ 0)
    (ha : ContDiffOn ℝ 1 a O) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < a r)
    (htan : ∀ r ∈ Icc (0 : ℝ) 1, V (c r) = a r • deriv c r)
    (r₀ : ℝ) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ γ : ℝ → Plane,
      γ 0 = c r₀ ∧ Function.Injective γ ∧ range γ = c '' Ioo 0 1 ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧ (∀ t, V (γ t) ≠ 0) ∧
      Tendsto γ atBot (𝓝 (c 0)) ∧ Tendsto γ atTop (𝓝 (c 1)) ∧
      Tendsto (fun t ↦ ‖γ t - c 0‖⁻¹ • (γ t - c 0))
        atBot (𝓝 (‖deriv c 0‖⁻¹ • deriv c 0)) ∧
      Tendsto (fun t ↦ ‖γ t - c 1‖⁻¹ • (γ t - c 1))
        atTop (𝓝 (‖deriv c 1‖⁻¹ • (-deriv c 1))) ∧
      (∀ t, γ t ≠ c 0 ∧ γ t ≠ c 1) := by
  classical
  let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let U : Set ℝ := {r | ContDiffAt ℝ 2 c r}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    exact (show ContDiffAt ℝ 2 c r from hr).eventually (by simp)
  have hcU : Icc (0 : ℝ) 1 ⊆ U := by
    intro r hr
    exact (hc r hr).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hc2 : ContDiffOn ℝ 2 c U := fun r hr ↦
    (show ContDiffAt ℝ 2 c r from hr).contDiffWithinAt
  have hcd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt c (deriv c r) r :=
    ((hc r hr).differentiableAt (by simp)).hasDerivAt
  have hCd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv (C ∘ c) r = C (deriv c r) :=
    (C.hasFDerivAt.comp_hasDerivAt r (hcd r hr)).deriv
  have hpreg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv (C ∘ c) r ≠ 0 := by
    rw [hCd r hr]
    exact fun h ↦ hreg r hr (C.injective (h.trans (map_zero C).symm))
  have hpinj : InjOn (C ∘ c) (Icc (0 : ℝ) 1) :=
    fun r hr t ht h ↦ hinj hr ht (C.injective h)
  have hptan (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (fun z ↦ C (V (C.symm z))) ((C ∘ c) r) = a r • deriv (C ∘ c) r := by
    simp only [Function.comp_apply, C.symm_apply_apply, hCd r hr, htan r hr, map_smul]
  obtain ⟨_, _, _, θ, hθc, hθmono, hθrange, hθd, _, _, _, _, _, _, _⟩ :=
    regularArcOrbit (C ∘ c) a (fun z ↦ C (V (C.symm z))) U O hU hO hcU hOc
      (C.contDiff.comp_contDiffOn hc2) ha hpinj hpreg ha0 ha1 hpos hptan
  have hθmem (t : ℝ) : θ t ∈ Ioo (0 : ℝ) 1 := by
    rw [← hθrange]
    exact mem_range_self t
  obtain ⟨t₀, ht₀⟩ := hθrange ▸ hr₀
  let η : ℝ → ℝ := fun t ↦ θ (t + t₀)
  have hηmem (t : ℝ) : η t ∈ Ioo (0 : ℝ) 1 := hθmem _
  have hηmono : StrictMono η := fun t u htu ↦ hθmono (by linarith)
  have hηrange : range η = Ioo (0 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact hηmem t
    · intro hr
      obtain ⟨t, ht⟩ := hθrange ▸ hr
      exact ⟨t - t₀, by simpa [η] using ht⟩
  have hηd (t : ℝ) : HasDerivAt η (a (η t)) t := by
    simpa only [Function.comp_def, mul_one, η, id_eq] using
      (hθd (t + t₀)).comp t ((hasDerivAt_id t).add_const t₀)
  have hη0 : Tendsto η atBot (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact Eventually.of_forall fun t ↦ hl.trans (hηmem t).1
    · intro u hu
      obtain ⟨r, hr0, hru⟩ := exists_between (lt_min hu zero_lt_one)
      obtain ⟨t, ht⟩ := hηrange ▸
        (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, hru.trans_le (min_le_right _ _)⟩)
      filter_upwards [eventually_le_atBot t] with v hv
      exact (hηmono.monotone hv).trans_lt (ht ▸ hru.trans_le (min_le_left _ _))
  have hη1 : Tendsto η atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨r, hlr, hr1⟩ := exists_between (max_lt hl zero_lt_one)
      obtain ⟨t, ht⟩ := hηrange ▸
        (show r ∈ Ioo (0 : ℝ) 1 from ⟨(le_max_right _ _).trans_lt hlr, hr1⟩)
      filter_upwards [eventually_ge_atTop t] with v hv
      exact (ht ▸ (le_max_left _ _).trans_lt hlr).trans_le (hηmono.monotone hv)
    · intro u hu
      exact Eventually.of_forall fun t ↦ (hηmem t).2.trans hu
  let γ : ℝ → Plane := c ∘ η
  have hγinj : Function.Injective γ := by
    intro t u h
    exact hηmono.injective (hinj (Ioo_subset_Icc_self (hηmem t))
      (Ioo_subset_Icc_self (hηmem u)) h)
  have hγrange : range γ = c '' Ioo 0 1 := by
    rw [show γ = c ∘ η from rfl, range_comp, hηrange]
  have hγd (t : ℝ) : HasDerivAt γ (V (γ t)) t := by
    rw [show γ t = c (η t) from rfl, htan _ (Ioo_subset_Icc_self (hηmem t))]
    exact (hcd _ (Ioo_subset_Icc_self (hηmem t))).scomp t (hηd t)
  have hγreg (t : ℝ) : V (γ t) ≠ 0 := by
    rw [show γ t = c (η t) from rfl, htan _ (Ioo_subset_Icc_self (hηmem t))]
    exact smul_ne_zero (ne_of_gt (hpos _ (hηmem t)))
      (hreg _ (Ioo_subset_Icc_self (hηmem t)))
  have hnormalize (v : Plane) (r : ℝ) (hr : 0 < r) :
      ‖r • v‖⁻¹ • (r • v) = ‖v‖⁻¹ • v := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev, smul_smul]
    simp [hr.ne']
  have hout : Tendsto (fun t ↦ ‖γ t - c 0‖⁻¹ • (γ t - c 0))
      atBot (𝓝 (‖deriv c 0‖⁻¹ • deriv c 0)) := by
    have hη : Tendsto η atBot (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hη0, Eventually.of_forall fun t ↦
        (ne_of_gt (hηmem t).1)⟩
    have hs := (hcd 0 (by norm_num)).tendsto_slope.comp hη
    have hn := (hs.norm.inv₀ (norm_ne_zero_iff.mpr (hreg 0 (by norm_num)))).smul hs
    apply hn.congr'
    exact Eventually.of_forall fun t ↦ by
      simpa only [Function.comp_apply, slope_def_module, sub_zero, γ] using
        hnormalize (γ t - c 0) (η t)⁻¹ (inv_pos.mpr (hηmem t).1)
  have hin : Tendsto (fun t ↦ ‖γ t - c 1‖⁻¹ • (γ t - c 1))
      atTop (𝓝 (‖deriv c 1‖⁻¹ • (-deriv c 1))) := by
    have hη : Tendsto η atTop (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hη1, Eventually.of_forall fun t ↦
        (ne_of_lt (hηmem t).2)⟩
    have hs := ((hcd 1 (by norm_num)).tendsto_slope.comp hη).neg
    have hn := (hs.norm.inv₀ (norm_ne_zero_iff.mpr (neg_ne_zero.mpr
      (hreg 1 (by norm_num))))).smul hs
    simp only [norm_neg] at hn
    apply hn.congr'
    exact Eventually.of_forall fun t ↦ by
      have he : -(slope c 1 (η t)) = (1 - η t)⁻¹ • (γ t - c 1) := by
        rw [slope_def_module, ← neg_smul, ← inv_neg, neg_sub]
        rfl
      change ‖slope c 1 (η t)‖⁻¹ • (-slope c 1 (η t)) = _
      rw [← norm_neg (slope c 1 (η t)), he]
      exact hnormalize _ _ (inv_pos.mpr (sub_pos.mpr (hηmem t).2))
  refine ⟨γ, ?_, hγinj, hγrange, hγd, hγreg,
    ((hcd 0 (by norm_num)).continuousAt.tendsto.comp hη0),
    ((hcd 1 (by norm_num)).continuousAt.tendsto.comp hη1), hout, hin, ?_⟩
  · change c (θ (0 + t₀)) = c r₀
    simp [ht₀]
  · intro t
    constructor
    · intro h
      have he := hinj (Ioo_subset_Icc_self (hηmem t)) (by norm_num) h
      exact (ne_of_gt (hηmem t).1) he
    · intro h
      have he := hinj (Ioo_subset_Icc_self (hηmem t)) (by norm_num) h
      exact (ne_of_lt (hηmem t).2) he

end Hilbert16
