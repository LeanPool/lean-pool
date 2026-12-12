/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Compactness.Compact
import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# Hewitt star condensation over the doubled-sequence circle

We first build the compact, T₁, non-Hausdorff, locally path connected base space
`TopologyByExample.CircleDoubledSequence`: the unit circle `Circle` with the convergent sequence
`q n = Circle.exp (1 / (n + 4))` doubled into non-Hausdorff twins `pt (q n)` and `twin n`.

We then form `TopologyByExample.HewittStarDoubledCircle`, a Hewitt condensation over
`CircleDoubledSequence` in which every point `x ≠ base (pt (-1))` is connected to the single fixed
anchor `base (pt (-1))` by three distinct copies of the Bernstein–Niemytzki corkscrew
`TopologyByExample.BernsteinNiemytzkiCorkscrew.Space`.

* Being a condensation over the compact T₁, non-Hausdorff, locally path connected base
  `CircleDoubledSequence`, the space is T₁, non-Hausdorff, locally path connected, and countably
  metacompact.
* Every continuous real-valued function takes the same value at each point `x` and at the anchor
  `base (pt (-1))`, so the space is strongly connected.
* Because each non-anchor point has three corkscrew bridges to the anchor, any two distinct points
  have disjoint injective corkscrew arcs meeting only at the anchor, making the space arc
  connected.
* Inside the open neighbourhood `W₀` grown from the right open semicircle `Re(z) > 0` (which
  excludes the anchor `pt (-1)`), every point `base (pt p_s)` with `p_s` off the doubled sequence
  separates `W₀` into pieces above and below `Im(p_s)` plus open corkscrew tails rooted at
  `base (pt p_s)`. Consequently, no injective path in `W₀` can join `base (pt (q n))` to
  `base (twin n)`, so the space is not locally arc connected at `base (pt 1)`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample

/-! ### The doubled-sequence circle -/

/-- The unit circle with a convergent sequence `Circle.exp (1 / (n + 4))` doubled into
non-Hausdorff twin pairs. -/
inductive CircleDoubledSequence : Type where
  /-- A point on the circle. -/
  | pt (z : Circle)
  /-- The twin copy of `Circle.exp (1 / (n + 4))`. -/
  | twin (n : ℕ)

namespace CircleDoubledSequence

/-- The `n`-th angle `1 / (n + 4)` converging to `0`. -/
def seqAngle (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 4)

/-- The `n`-th doubled point `Circle.exp (1 / (n + 4))` on the unit circle. -/
def seqPt (n : ℕ) : Circle :=
  Circle.exp (seqAngle n)

/-- Projection back onto the unit circle. -/
def proj : CircleDoubledSequence → Circle
  | .pt z => z
  | .twin n => seqPt n

private theorem seqAngle_pos (n : ℕ) : 0 < seqAngle n := by
  dsimp only [seqAngle]
  positivity

private theorem seqAngle_le_quarter (n : ℕ) : seqAngle n ≤ 1 / 4 := by
  dsimp only [seqAngle]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith

private theorem seqAngle_mem_Icc (n : ℕ) : seqAngle n ∈ Icc (0 : ℝ) 1 :=
  ⟨(seqAngle_pos n).le, (seqAngle_le_quarter n).trans (by norm_num)⟩

private theorem seqPt_injective : Function.Injective seqPt := by
  intro m n h
  have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have heq := Circle.exp_injOn_Icc hlt (seqAngle_mem_Icc m) (seqAngle_mem_Icc n) h
  dsimp only [seqAngle] at heq
  have hm : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hcast : (m : ℝ) + 4 = (n : ℝ) + 4 := by
    have := congrArg Inv.inv heq
    simpa [one_div] using this
  exact_mod_cast (show (m : ℝ) = (n : ℝ) by linarith)

private theorem seqPt_ne_one (n : ℕ) : seqPt n ≠ 1 := by
  intro h
  have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
  have heq := Circle.exp_injOn_Icc hlt (seqAngle_mem_Icc n) h0 (h.trans h1.symm)
  exact (seqAngle_pos n).ne' heq

private theorem coe_exp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem coe_exp_im (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem circle_dist_eq (z w : Circle) : dist z w = ‖(z : ℂ) - (w : ℂ)‖ :=
  dist_eq_norm (z : ℂ) (w : ℂ)

private theorem seqPt_re_pos (n : ℕ) : 0 < (seqPt n : ℂ).re := by
  rw [seqPt, coe_exp_re]
  apply Real.cos_pos_of_mem_Ioo
  have hpi : (1 : ℝ) / 4 < Real.pi / 2 := by linarith [Real.two_le_pi]
  exact ⟨by linarith [seqAngle_pos n], (seqAngle_le_quarter n).trans_lt hpi⟩

private theorem seqPt_tendsto_one : Tendsto seqPt atTop (𝓝 (1 : Circle)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hang : Tendsto seqAngle atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    have hfun : seqAngle = fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹ := funext fun n ↦ one_div _
    rw [hfun]
    exact hinv
  have hcont : Continuous Circle.exp := Circle.exp.continuous
  have h0 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
  rw [← h0]
  exact (hcont.tendsto 0).comp hang

/-- Topology on `CircleDoubledSequence`: points outside the doubled sequence inherit circle
neighbourhoods, while `pt (seqPt n)` and `twin n` each take punctured circle neighbourhoods
excluding their twin. -/
instance instTopologicalSpace : TopologicalSpace CircleDoubledSequence where
  IsOpen U :=
    (∀ z : Circle, pt z ∈ U →
      ∃ ε > 0, ∀ y : CircleDoubledSequence,
        dist (proj y) z < ε → (∀ n, z = seqPt n → y ≠ twin n) → y ∈ U) ∧
    (∀ n : ℕ, twin n ∈ U →
      ∃ ε > 0, ∀ y : CircleDoubledSequence,
        dist (proj y) (seqPt n) < ε → y ≠ pt (seqPt n) → y ∈ U)
  isOpen_univ :=
    ⟨fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ mem_univ _⟩,
     fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ mem_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨ε₁, hε₁, hs₁⟩ := h₁.1 z hz.1
      obtain ⟨ε₂, hε₂, hs₂⟩ := h₂.1 z hz.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy hne ↦
        ⟨hs₁ y (lt_of_lt_of_le hy (min_le_left _ _)) hne,
         hs₂ y (lt_of_lt_of_le hy (min_le_right _ _)) hne⟩⟩
    · obtain ⟨ε₁, hε₁, hs₁⟩ := h₁.2 n hn.1
      obtain ⟨ε₂, hε₂, hs₂⟩ := h₂.2 n hn.2
      exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy hne ↦
        ⟨hs₁ y (lt_of_lt_of_le hy (min_le_left _ _)) hne,
         hs₂ y (lt_of_lt_of_le hy (min_le_right _ _)) hne⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun z ⟨U, hUS, hzU⟩ ↦ ?_, fun n ⟨U, hUS, hnU⟩ ↦ ?_⟩
    · obtain ⟨ε, hε, hs⟩ := (hS U hUS).1 z hzU
      exact ⟨ε, hε, fun y hy hne ↦ ⟨U, hUS, hs y hy hne⟩⟩
    · obtain ⟨ε, hε, hs⟩ := (hS U hUS).2 n hnU
      exact ⟨ε, hε, fun y hy hne ↦ ⟨U, hUS, hs y hy hne⟩⟩

theorem isOpen_iff {U : Set CircleDoubledSequence} :
    IsOpen U ↔
      (∀ z : Circle, pt z ∈ U →
        ∃ ε > 0, ∀ y : CircleDoubledSequence,
          dist (proj y) z < ε → (∀ n, z = seqPt n → y ≠ twin n) → y ∈ U) ∧
      (∀ n : ℕ, twin n ∈ U →
        ∃ ε > 0, ∀ y : CircleDoubledSequence,
          dist (proj y) (seqPt n) < ε → y ≠ pt (seqPt n) → y ∈ U) :=
  Iff.rfl

instance : Nonempty CircleDoubledSequence := ⟨pt 1⟩

instance : Nontrivial CircleDoubledSequence := ⟨⟨pt 1, twin 0, fun h ↦ by cases h⟩⟩

/-- The projection to the unit circle is continuous. -/
theorem continuous_proj : Continuous proj := by
  rw [continuous_def]
  intro V hV
  refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z hz
    exact ⟨ε, hε, fun y hy _ ↦ hball hy⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (seqPt n) hn
    exact ⟨ε, hε, fun y hy _ ↦ hball hy⟩

/-- The canonical inclusion `Circle → CircleDoubledSequence` is continuous. -/
theorem continuous_pt : Continuous pt := by
  rw [continuous_def]
  intro U hU
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨ε, hε, hs⟩ := hU.1 z hz
  refine ⟨ε, hε, fun w hw ↦ hs (pt w) hw fun n _ hEq ↦ by cases hEq⟩

/-- `CircleDoubledSequence` is T₁. -/
instance t1Space : T1Space CircleDoubledSequence := by
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff]
  cases x with
  | pt z₀ =>
    refine ⟨fun z hz ↦ ?_, fun n _ ↦ ?_⟩
    · have hne : z ≠ z₀ := fun h ↦ hz (congrArg pt h)
      refine ⟨dist z z₀, dist_pos.mpr hne, fun y hy _ hEq ↦ ?_⟩
      subst hEq
      simp [proj, dist_comm] at hy
    · by_cases hEq : seqPt n = z₀
      · refine ⟨1, zero_lt_one, fun y _ hne hpt ↦ hne (hpt.trans (congrArg pt hEq.symm))⟩
      · refine ⟨dist (seqPt n) z₀, dist_pos.mpr hEq, fun y hy _ hpt ↦ ?_⟩
        subst hpt
        simp [proj, dist_comm] at hy
  | twin n₀ =>
    refine ⟨fun z _ ↦ ?_, fun n hn ↦ ?_⟩
    · by_cases hEq : z = seqPt n₀
      · exact ⟨1, zero_lt_one, fun y _ hne ↦ hne n₀ hEq⟩
      · refine ⟨dist z (seqPt n₀), dist_pos.mpr hEq, fun y hy _ htw ↦ ?_⟩
        subst htw
        simp [proj, dist_comm] at hy
    · have hne : n ≠ n₀ := fun h ↦ hn (congrArg twin h)
      have hqne : seqPt n ≠ seqPt n₀ := seqPt_injective.ne hne
      refine ⟨dist (seqPt n) (seqPt n₀), dist_pos.mpr hqne, fun y hy _ htw ↦ ?_⟩
      subst htw
      simp [proj, dist_comm] at hy

/-- `CircleDoubledSequence` is not Hausdorff: `pt (seqPt 0)` and `twin 0` have no disjoint open
neighbourhoods. -/
theorem not_t2Space : ¬T2Space CircleDoubledSequence := by
  intro h
  have hne : pt (seqPt 0) ≠ twin 0 := fun hEq ↦ by cases hEq
  obtain ⟨U, V, hU, hV, hptU, htwV, hdisj⟩ := t2_separation hne
  obtain ⟨ε₁, hε₁, hs₁⟩ := hU.1 (seqPt 0) hptU
  obtain ⟨ε₂, hε₂, hs₂⟩ := hV.2 0 htwV
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hcont : ContinuousAt Circle.exp (seqAngle 0) := Circle.exp.continuous.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  let z : Circle := Circle.exp (seqAngle 0 + t)
  have hz_dist : dist z (seqPt 0) < ε := by
    apply hball
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
    exact ht_lt_δ
  have hz_ne : z ≠ seqPt 0 := by
    intro hEq
    have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hmem : seqAngle 0 + t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [seqAngle_pos 0], by linarith [seqAngle_le_quarter 0]⟩
    have hteq := Circle.exp_injOn_Icc hlt hmem (seqAngle_mem_Icc 0) hEq
    linarith
  have hzU : pt z ∈ U :=
    hs₁ (pt z) (lt_of_lt_of_le hz_dist (min_le_left _ _)) fun _ _ hEq ↦ by cases hEq
  have hzV : pt z ∈ V :=
    hs₂ (pt z) (lt_of_lt_of_le hz_dist (min_le_right _ _)) fun hEq ↦ hz_ne (pt.inj hEq)
  exact hdisj.le_bot ⟨hzU, hzV⟩

/-- `CircleDoubledSequence` is compact. -/
instance compactSpace : CompactSpace CircleDoubledSequence := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_univ (pt 1)))
  obtain ⟨ε, hε, hs₀⟩ := (hUo i₀).1 1 hi₀
  have hev : ∀ᶠ n in atTop, dist (seqPt n) 1 < ε :=
    Metric.tendsto_nhds.mp seqPt_tendsto_one ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htwin_ge : ∀ n ≥ N, twin n ∈ U i₀ := fun n hn ↦
    hs₀ (twin n) (hN n hn) fun m hm ↦ (seqPt_ne_one m hm.symm).elim
  have hpt_comp : IsCompact (range pt) := by
    rw [← image_univ]
    exact isCompact_univ.image continuous_pt
  obtain ⟨s₁, hs₁⟩ := hpt_comp.elim_finite_subcover U hUo (fun _ _ ↦ hcov (mem_univ _))
  have hfin_comp : IsCompact (twin '' {n : ℕ | n < N}) :=
    ((Set.finite_lt_nat N).image twin).isCompact
  obtain ⟨s₂, hs₂⟩ := hfin_comp.elim_finite_subcover U hUo (fun _ _ ↦ hcov (mem_univ _))
  classical
  refine ⟨insert i₀ (s₁ ∪ s₂), fun x _ ↦ ?_⟩
  cases x with
  | pt z =>
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs₁ ⟨z, rfl⟩)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_left _ hi), hzi⟩
  | twin n =>
    by_cases hn : n < N
    · obtain ⟨i, hi, hni⟩ := mem_iUnion₂.mp (hs₂ ⟨n, hn, rfl⟩)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem (Finset.mem_union_right _ hi), hni⟩
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, htwin_ge n (not_lt.mp hn)⟩

/-! ### Geodesic parametrization of small balls on `Circle` and local path connectedness -/

/-- Local angular coordinate of `z` around `z₀` on the unit circle. -/
private def localAng (z₀ z : Circle) : ℝ :=
  Real.arcsin ((z₀⁻¹ * z : Circle) : ℂ).im

private theorem norm_sub_one_sq (w : Circle) :
    ‖(w : ℂ) - 1‖ ^ 2 = 2 - 2 * (w : ℂ).re := by
  have hunit : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hsq : ‖(w : ℂ) - 1‖ ^ 2 = Complex.normSq ((w : ℂ) - 1) :=
    (Complex.normSq_eq_norm_sq ((w : ℂ) - 1)).symm
  rw [hsq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

private theorem dist_mul_exp_self (z₀ : Circle) (θ : ℝ) :
    dist (z₀ * Circle.exp θ) z₀ ^ 2 = 2 - 2 * Real.cos θ := by
  have hdist : dist (z₀ * Circle.exp θ) z₀ = ‖(Circle.exp θ : ℂ) - 1‖ := by
    rw [circle_dist_eq, Circle.coe_mul]
    have hfac : (z₀ : ℂ) * (Circle.exp θ : ℂ) - (z₀ : ℂ) =
        (z₀ : ℂ) * ((Circle.exp θ : ℂ) - 1) := by ring
    rw [hfac, norm_mul, Circle.norm_coe, one_mul]
  rw [hdist, norm_sub_one_sq, coe_exp_re]

private theorem dist_eq_norm_inv_mul_sub_one (z₀ z : Circle) :
    dist z z₀ = ‖((z₀⁻¹ * z : Circle) : ℂ) - 1‖ := by
  rw [circle_dist_eq, Circle.coe_mul, Circle.coe_inv_eq_conj]
  have hfac : (z : ℂ) - (z₀ : ℂ) =
      (z₀ : ℂ) * (starRingEnd ℂ (z₀ : ℂ) * (z : ℂ) - 1) := by
    have hzz : (z₀ : ℂ) * starRingEnd ℂ (z₀ : ℂ) = 1 := by
      rw [mul_comm, Complex.conj_mul', Circle.norm_coe]
      norm_num
    linear_combination (z : ℂ) * hzz.symm
  rw [hfac, norm_mul, Circle.norm_coe, one_mul]

private theorem mul_exp_localAng {z₀ z : Circle} (hz : dist z z₀ < 1) :
    z₀ * Circle.exp (localAng z₀ z) = z := by
  let w : Circle := z₀⁻¹ * z
  have hdw : ‖(w : ℂ) - 1‖ < 1 := (dist_eq_norm_inv_mul_sub_one z₀ z) ▸ hz
  have hre_pos : 0 < (w : ℂ).re := by
    have hsq := norm_sub_one_sq w
    have hlt : ‖(w : ℂ) - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg ((w : ℂ) - 1)]
    linarith
  have hunit : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have him_le : |(w : ℂ).im| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hcos : Real.cos (localAng z₀ z) = (w : ℂ).re := by
    change Real.cos (Real.arcsin (w : ℂ).im) = (w : ℂ).re
    rw [Real.cos_arcsin]
    have hsub : 1 - (w : ℂ).im ^ 2 = (w : ℂ).re ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq hre_pos.le]
  have hsin : Real.sin (localAng z₀ z) = (w : ℂ).im := by
    change Real.sin (Real.arcsin (w : ℂ).im) = (w : ℂ).im
    exact Real.sin_arcsin (abs_le.mp him_le).1 (abs_le.mp him_le).2
  have hexp : Circle.exp (localAng z₀ z) = w := by
    apply Subtype.ext
    apply Complex.ext
    · rw [coe_exp_re]; exact hcos
    · rw [coe_exp_im]; exact hsin
  rw [hexp]
  simp [w]

private theorem abs_localAng_lt_pi_div_two {z₀ z : Circle} (hz : dist z z₀ < 1) :
    |localAng z₀ z| < Real.pi / 2 := by
  let w : Circle := z₀⁻¹ * z
  have hdw : ‖(w : ℂ) - 1‖ < 1 := (dist_eq_norm_inv_mul_sub_one z₀ z) ▸ hz
  have hre_pos : 0 < (w : ℂ).re := by
    have hsq := norm_sub_one_sq w
    have hlt : ‖(w : ℂ) - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg ((w : ℂ) - 1)]
    linarith
  have hunit : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have him_lt : |(w : ℂ).im| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  change |Real.arcsin (w : ℂ).im| < Real.pi / 2
  rw [abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp him_lt).1,
    Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp him_lt).2⟩

private theorem mul_exp_injOn {z₀ : Circle} {α β : ℝ}
    (hα : |α| < Real.pi / 2) (hβ : |β| < Real.pi / 2)
    (heq : z₀ * Circle.exp α = z₀ * Circle.exp β) : α = β := by
  have hexp : Circle.exp α = Circle.exp β := mul_left_cancel heq
  have hsin : Real.sin α = Real.sin β := by
    rw [← coe_exp_im α, ← coe_exp_im β]
    exact congrArg (fun z : Circle ↦ (z : ℂ).im) hexp
  exact Real.strictMonoOn_sin.injOn ⟨(abs_lt.mp hα).1.le, (abs_lt.mp hα).2.le⟩
    ⟨(abs_lt.mp hβ).1.le, (abs_lt.mp hβ).2.le⟩ hsin

private theorem dist_mul_exp_lt_of_abs_le {z₀ : Circle} {r α β : ℝ} (hr0 : 0 < r)
    (hβ_pi : |β| ≤ Real.pi) (hle : |α| ≤ |β|)
    (hβ : dist (z₀ * Circle.exp β) z₀ < r) : dist (z₀ * Circle.exp α) z₀ < r := by
  have hcos : Real.cos β ≤ Real.cos α := by
    rw [← Real.cos_abs α, ← Real.cos_abs β]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) hβ_pi hle
  have hsqα := dist_mul_exp_self z₀ α
  have hsqβ := dist_mul_exp_self z₀ β
  have hsq_lt : dist (z₀ * Circle.exp α) z₀ ^ 2 < r ^ 2 := by
    have : dist (z₀ * Circle.exp β) z₀ ^ 2 < r ^ 2 := by
      nlinarith [dist_nonneg (x := z₀ * Circle.exp β) (y := z₀)]
    linarith
  nlinarith [dist_nonneg (x := z₀ * Circle.exp α) (y := z₀)]

private theorem dist_interp_lt {z₀ z₁ z₂ : Circle} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h₁ : dist z₁ z₀ < r) (h₂ : dist z₂ z₀ < r) (t : unitInterval) :
    dist (z₀ * Circle.exp ((1 - (t : ℝ)) * localAng z₀ z₁ + (t : ℝ) * localAng z₀ z₂)) z₀ < r := by
  set α₁ := localAng z₀ z₁
  set α₂ := localAng z₀ z₂
  set θ := (1 - (t : ℝ)) * α₁ + (t : ℝ) * α₂
  have h₁' : dist z₁ z₀ < 1 := lt_of_lt_of_le h₁ hr1
  have h₂' : dist z₂ z₀ < 1 := lt_of_lt_of_le h₂ hr1
  have hα₁ := abs_localAng_lt_pi_div_two h₁'
  have hα₂ := abs_localAng_lt_pi_div_two h₂'
  have hθ_le : |θ| ≤ max |α₁| |α₂| := by
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have h2 : 0 ≤ (t : ℝ) := t.property.1
    calc |θ| ≤ |(1 - (t : ℝ)) * α₁| + |(t : ℝ) * α₂| := abs_add_le _ _
      _ = (1 - (t : ℝ)) * |α₁| + (t : ℝ) * |α₂| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (1 - (t : ℝ)) * max |α₁| |α₂| + (t : ℝ) * max |α₁| |α₂| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max |α₁| |α₂| := by ring
  rcases le_total |α₁| |α₂| with hle | hle
  · rw [max_eq_right hle] at hθ_le
    exact dist_mul_exp_lt_of_abs_le hr0 (by linarith [Real.pi_pos]) hθ_le
      (by rwa [mul_exp_localAng h₂'])
  · rw [max_eq_left hle] at hθ_le
    exact dist_mul_exp_lt_of_abs_le hr0 (by linarith [Real.pi_pos]) hθ_le
      (by rwa [mul_exp_localAng h₁'])

/-- A continuous path in `CircleDoubledSequence` from `twin n` to `pt z` along the short circle
arc inside a ball of radius `< 1` around `z₀`, assuming `z ≠ seqPt n`. -/
private def twinToPtPath (z₀ : Circle) (n : ℕ) (z : Circle)
    (hn : dist (seqPt n) z₀ < 1) (hz : dist z z₀ < 1) (hne : z ≠ seqPt n) :
    Path (twin n) (pt z) where
  toFun t :=
    if t = 0 then twin n
    else pt (z₀ * Circle.exp ((1 - (t : ℝ)) * localAng z₀ (seqPt n) + (t : ℝ) * localAng z₀ z))
  continuous_toFun := by
    let α₁ := localAng z₀ (seqPt n)
    let α₂ := localAng z₀ z
    have hα₁ := abs_localAng_lt_pi_div_two hn
    have hα₂ := abs_localAng_lt_pi_div_two hz
    have hα_ne : α₁ ≠ α₂ := fun hEq ↦ hne (by
      rw [← mul_exp_localAng hz, ← mul_exp_localAng hn]
      exact congrArg (fun a ↦ z₀ * Circle.exp a) hEq.symm)
    let γ : unitInterval → Circle :=
      fun t ↦ z₀ * Circle.exp ((1 - (t : ℝ)) * α₁ + (t : ℝ) * α₂)
    have hγ_cont : Continuous γ :=
      continuous_const.mul (Circle.exp.continuous.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))
    have hγ0 : γ 0 = seqPt n := by
      dsimp only [γ]
      simpa using mul_exp_localAng hn
    have hγ_ne : ∀ t : unitInterval, t ≠ 0 → γ t ≠ seqPt n := by
      intro t ht hEq
      have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.property.1 (by
        intro h0; exact ht (Subtype.ext h0.symm))
      have hθ : |(1 - (t : ℝ)) * α₁ + (t : ℝ) * α₂| < Real.pi / 2 := by
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
        have h2 : 0 ≤ (t : ℝ) := t.property.1
        calc |(1 - (t : ℝ)) * α₁ + (t : ℝ) * α₂|
            ≤ |(1 - (t : ℝ)) * α₁| + |(t : ℝ) * α₂| := abs_add_le _ _
          _ = (1 - (t : ℝ)) * |α₁| + (t : ℝ) * |α₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
          _ ≤ (1 - (t : ℝ)) * max |α₁| |α₂| + (t : ℝ) * max |α₁| |α₂| := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = max |α₁| |α₂| := by ring
          _ < Real.pi / 2 := max_lt hα₁ hα₂
      have hαeq := mul_exp_injOn hθ hα₁ (hEq.trans (mul_exp_localAng hn).symm)
      have hmul : (t : ℝ) * (α₂ - α₁) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exact ht_pos.ne' h0
      · exact hα_ne (sub_eq_zero.mp h0).symm
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, tendsto_nhds]
      intro U hU hmem
      have htwU : twin n ∈ U := by simpa using hmem
      obtain ⟨ε, hε, hs⟩ := hU.2 n htwU
      have hpre : γ ⁻¹' Metric.ball (seqPt n) ε ∈ 𝓝 (0 : unitInterval) :=
        hγ_cont.continuousAt.preimage_mem_nhds (by
          rw [hγ0]; exact Metric.ball_mem_nhds _ hε)
      filter_upwards [hpre] with s hs_ball
      by_cases hs0 : s = 0
      · simpa [hs0] using htwU
      · change (if s = 0 then twin n else pt (γ s)) ∈ U
        simp only [hs0, ↓reduceIte]
        exact hs (pt (γ s)) hs_ball fun hEq ↦ hγ_ne s hs0 (pt.inj hEq)
    · have hopen : IsOpen ({(0 : unitInterval)}ᶜ : Set unitInterval) := isOpen_compl_singleton
      have hcont_pt : ContinuousAt (fun s : unitInterval ↦ pt (γ s)) t :=
        (continuous_pt.comp hγ_cont).continuousAt
      refine hcont_pt.congr ?_
      filter_upwards [hopen.mem_nhds ht] with s hs
      have hs0 : s ≠ 0 := hs
      change pt (γ s) = if s = 0 then twin n else pt (γ s)
      simp only [hs0, ↓reduceIte]
  source' := by simp
  target' := by
    have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
    simp only [h10, ↓reduceIte]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, sub_self, zero_mul, one_mul, zero_add, mul_exp_localAng hz]

private theorem twinToPtPath_apply_zero (z₀ : Circle) (n : ℕ) (z : Circle)
    (hn : dist (seqPt n) z₀ < 1) (hz : dist z z₀ < 1) (hne : z ≠ seqPt n) :
    twinToPtPath z₀ n z hn hz hne 0 = twin n :=
  (twinToPtPath z₀ n z hn hz hne).source

private theorem twinToPtPath_apply_ne (z₀ : Circle) (n : ℕ) (z : Circle)
    (hn : dist (seqPt n) z₀ < 1) (hz : dist z z₀ < 1) (hne : z ≠ seqPt n)
    {t : unitInterval} (ht : t ≠ 0) :
    twinToPtPath z₀ n z hn hz hne t =
      pt (z₀ * Circle.exp ((1 - (t : ℝ)) * localAng z₀ (seqPt n) +
        (t : ℝ) * localAng z₀ z)) := by
  change (if t = 0 then twin n else _) = _
  simp only [ht, ↓reduceIte]

/-- Every open neighbourhood of `twin n₀` contains an open path-connected neighbourhood. -/
private theorem exists_pathConnected_nhds_twin {n₀ : ℕ} {O : Set CircleDoubledSequence}
    (hO : IsOpen O) (hxO : twin n₀ ∈ O) :
    ∃ V ∈ 𝓝 (twin n₀), IsPathConnected V ∧ V ⊆ O := by
  obtain ⟨ε, hε, hs⟩ := hO.2 n₀ hxO
  let r : ℝ := min ε 1
  have hr0 : 0 < r := lt_min hε zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrε : r ≤ ε := min_le_left _ _
  let V : Set CircleDoubledSequence :=
    {y | dist (proj y) (seqPt n₀) < r} \ {pt (seqPt n₀)}
  have hV_open : IsOpen V :=
    (Metric.isOpen_ball.preimage continuous_proj).sdiff isClosed_singleton
  have hxV : twin n₀ ∈ V := ⟨by simpa [proj] using hr0, fun h ↦ by cases h⟩
  have hVO : V ⊆ O := fun y ⟨hyd, hyne⟩ ↦ hs y (lt_of_lt_of_le hyd hrε) hyne
  have hjoin_pt : ∀ z : Circle, pt z ∈ V → JoinedIn V (twin n₀) (pt z) := by
    intro z hz
    have hzne : z ≠ seqPt n₀ := fun h ↦ hz.2 (congrArg pt h)
    have hz_lt1 : dist z (seqPt n₀) < 1 := lt_of_lt_of_le hz.1 hr1
    let p := twinToPtPath (seqPt n₀) n₀ z (by simp) hz_lt1 hzne
    have h0 : localAng (seqPt n₀) (seqPt n₀) = 0 := by simp [localAng]
    have hαz : localAng (seqPt n₀) z ≠ 0 := fun hEq ↦ hzne (by
      have hm := mul_exp_localAng hz_lt1
      rw [hEq, Circle.exp_zero, mul_one] at hm
      exact hm.symm)
    refine ⟨p, fun t ↦ ?_⟩
    by_cases ht0 : t = 0
    · rw [ht0, twinToPtPath_apply_zero]
      exact hxV
    · rw [twinToPtPath_apply_ne _ _ _ _ _ _ ht0]
      have hself : dist (seqPt n₀) (seqPt n₀) < r := by simpa using hr0
      refine ⟨dist_interp_lt hr0 hr1 hself hz.1 t, fun hEq ↦ ?_⟩
      have hzeq : seqPt n₀ * Circle.exp ((t : ℝ) * localAng (seqPt n₀) z) =
          seqPt n₀ * Circle.exp 0 := by
        have h1' := pt.inj hEq
        rw [h0, mul_zero, zero_add] at h1'
        simpa using h1'
      have ht_pos : (0 : ℝ) < (t : ℝ) :=
        lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
      have hθ_lt : |(t : ℝ) * localAng (seqPt n₀) z| < Real.pi / 2 := by
        rw [abs_mul, abs_of_pos ht_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt
          (abs_localAng_lt_pi_div_two hz_lt1)
      have hprod0 := mul_exp_injOn hθ_lt (by rw [abs_zero]; exact Real.pi_div_two_pos) hzeq
      rcases mul_eq_zero.mp hprod0 with ht0' | hα0
      · exact ht_pos.ne' ht0'
      · exact hαz hα0
  have hV_pc : IsPathConnected V := by
    refine ⟨twin n₀, hxV, fun y hy ↦ ?_⟩
    cases y with
    | pt z => exact hjoin_pt z hy
    | twin m =>
      by_cases hm : m = n₀
      · subst hm; exact JoinedIn.refl hxV
      · set α := localAng (seqPt n₀) (seqPt m)
        have hm_lt_r : dist (seqPt m) (seqPt n₀) < r := hy.1
        have hm_lt1 : dist (seqPt m) (seqPt n₀) < 1 := lt_of_lt_of_le hm_lt_r hr1
        have hα_lt : |α| < Real.pi / 2 := abs_localAng_lt_pi_div_two hm_lt1
        have hα_ne : α ≠ 0 := fun hEq ↦ seqPt_injective.ne hm (by
          have hmul := mul_exp_localAng hm_lt1
          change seqPt n₀ * Circle.exp α = seqPt m at hmul
          rw [hEq, Circle.exp_zero, mul_one] at hmul
          exact hmul.symm)
        have hα2_lt : |α / 2| < Real.pi / 2 := by
          rw [abs_div, abs_two]
          linarith [abs_nonneg α]
        let w : Circle := seqPt n₀ * Circle.exp (α / 2)
        have hw_dist : dist w (seqPt n₀) < r := by
          have hβ_dist : dist (seqPt n₀ * Circle.exp α) (seqPt n₀) < r := by
            change dist (seqPt n₀ * Circle.exp (localAng (seqPt n₀) (seqPt m))) (seqPt n₀) < r
            rw [mul_exp_localAng hm_lt1]
            exact hm_lt_r
          exact dist_mul_exp_lt_of_abs_le hr0 (by linarith [Real.pi_pos])
            (by rw [abs_div, abs_two]; linarith [abs_nonneg α]) hβ_dist
        have hw_ne_n₀ : w ≠ seqPt n₀ := fun hEq ↦ hα_ne (by
          have h := mul_exp_injOn hα2_lt (by rw [abs_zero]; exact Real.pi_div_two_pos)
            (by rw [Circle.exp_zero, mul_one]; exact hEq)
          linarith)
        have hw_ne_m : w ≠ seqPt m := fun hEq ↦ hα_ne (by
          have h := mul_exp_injOn hα2_lt hα_lt
            (by rw [mul_exp_localAng hm_lt1]; exact hEq)
          linarith)
        have hw_ang : localAng (seqPt n₀) w = α / 2 := by
          have hw_lt1 : dist w (seqPt n₀) < 1 := lt_of_lt_of_le hw_dist hr1
          exact mul_exp_injOn (abs_localAng_lt_pi_div_two hw_lt1) hα2_lt
            (mul_exp_localAng hw_lt1)
        have hwV : pt w ∈ V := ⟨hw_dist, fun h ↦ hw_ne_n₀ (pt.inj h)⟩
        have h1 : JoinedIn V (twin n₀) (pt w) := hjoin_pt w hwV
        let q := twinToPtPath (seqPt n₀) m w hm_lt1 (lt_of_lt_of_le hw_dist hr1) hw_ne_m
        have h2 : JoinedIn V (twin m) (pt w) := by
          refine ⟨q, fun t ↦ ?_⟩
          by_cases ht0 : t = 0
          · rw [ht0, twinToPtPath_apply_zero]
            exact hy
          · rw [twinToPtPath_apply_ne _ _ _ _ _ _ ht0]
            refine ⟨dist_interp_lt hr0 hr1 hm_lt_r hw_dist t, fun hEq ↦ ?_⟩
            have hzeq : seqPt n₀ * Circle.exp ((1 - (t : ℝ)) * α + (t : ℝ) * (α / 2)) =
                seqPt n₀ * Circle.exp 0 := by
              have h1' := pt.inj hEq
              rw [hw_ang] at h1'
              simpa using h1'
            have hcoeff_pos : 0 < 1 - (t : ℝ) / 2 := by linarith [t.property.2]
            have hcoeff_le : 1 - (t : ℝ) / 2 ≤ 1 := by linarith [t.property.1]
            have hlin : (1 - (t : ℝ)) * α + (t : ℝ) * (α / 2) = (1 - (t : ℝ) / 2) * α := by ring
            have hθ_lt : |(1 - (t : ℝ)) * α + (t : ℝ) * (α / 2)| < Real.pi / 2 := by
              rw [hlin, abs_mul, abs_of_pos hcoeff_pos]
              exact (mul_le_of_le_one_left (abs_nonneg _) hcoeff_le).trans_lt hα_lt
            have h0 := mul_exp_injOn hθ_lt (by rw [abs_zero]; exact Real.pi_div_two_pos) hzeq
            rw [hlin] at h0
            rcases mul_eq_zero.mp h0 with hc | ha
            · exact hcoeff_pos.ne' hc
            · exact hα_ne ha
        exact h1.trans h2.symm
  exact ⟨V, hV_open.mem_nhds hxV, hV_pc, hVO⟩

/-- `CircleDoubledSequence` is locally path connected. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace CircleDoubledSequence := by
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  cases x with
  | pt z₀ =>
    obtain ⟨ε, hε, hs⟩ := hO.1 z₀ hxO
    let r : ℝ := min ε 1
    have hr0 : 0 < r := lt_min hε zero_lt_one
    have hr1 : r ≤ 1 := min_le_right _ _
    have hrε : r ≤ ε := min_le_left _ _
    by_cases hseq : ∃ n, z₀ = seqPt n
    · obtain ⟨n₀, rfl⟩ := hseq
      let V : Set CircleDoubledSequence :=
        {y | dist (proj y) (seqPt n₀) < r} \ {twin n₀}
      have hV_open : IsOpen V :=
        (Metric.isOpen_ball.preimage continuous_proj).sdiff isClosed_singleton
      have hxV : pt (seqPt n₀) ∈ V := ⟨by simpa [proj] using hr0, fun h ↦ by cases h⟩
      have hVO : V ⊆ O := fun y ⟨hyd, hyne⟩ ↦
        hs y (lt_of_lt_of_le hyd hrε) fun m hm ↦ by
          have : n₀ = m := seqPt_injective hm
          subst this
          exact hyne
      have hV_pc : IsPathConnected V := by
        refine ⟨pt (seqPt n₀), hxV, fun y hy ↦ ?_⟩
        cases y with
        | pt z =>
          let γ : Path (pt (seqPt n₀)) (pt z) :=
            { toFun := fun t ↦ pt (seqPt n₀ * Circle.exp ((t : ℝ) * localAng (seqPt n₀) z))
              continuous_toFun := continuous_pt.comp (continuous_const.mul
                (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)))
              source' := by simp
              target' := by
                have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
                have hz1 : dist z (seqPt n₀) < 1 := lt_of_lt_of_le hy.1 hr1
                rw [h1, one_mul, mul_exp_localAng hz1] }
          refine ⟨γ, fun t ↦ ⟨?_, fun h ↦ by cases h⟩⟩
          have h0 : localAng (seqPt n₀) (seqPt n₀) = 0 := by simp [localAng]
          have hself : dist (seqPt n₀) (seqPt n₀) < r := by simpa using hr0
          have hd := dist_interp_lt hr0 hr1 hself hy.1 t
          simpa [γ, proj, h0] using hd
        | twin m =>
          have hm_ne : m ≠ n₀ := fun h ↦ hy.2 (congrArg twin h)
          have hqne : seqPt n₀ ≠ seqPt m := seqPt_injective.ne hm_ne.symm
          let p := twinToPtPath (seqPt n₀) m (seqPt n₀)
            (lt_of_lt_of_le hy.1 hr1) (by simp) hqne
          refine ⟨p.symm, fun t ↦ ?_⟩
          set s := unitInterval.symm t
          change p s ∈ V
          by_cases hs0 : s = 0
          · rw [hs0, twinToPtPath_apply_zero]
            exact hy
          · rw [twinToPtPath_apply_ne _ _ _ _ _ _ hs0]
            refine ⟨?_, fun h ↦ by cases h⟩
            have hself : dist (seqPt n₀) (seqPt n₀) < r := by simpa using hr0
            exact dist_interp_lt hr0 hr1 hy.1 hself s
      exact ⟨V, hV_open.mem_nhds hxV, hV_pc, hVO.trans hOU⟩
    · push Not at hseq
      let V : Set CircleDoubledSequence := {y | dist (proj y) z₀ < r}
      have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_proj
      have hxV : pt z₀ ∈ V := by simpa [V, proj] using hr0
      have hVO : V ⊆ O := fun y hyd ↦
        hs y (lt_of_lt_of_le hyd hrε) fun m hm ↦ (hseq m hm).elim
      have hV_pc : IsPathConnected V := by
        refine ⟨pt z₀, hxV, fun y hy ↦ ?_⟩
        cases y with
        | pt z =>
          let γ : Path (pt z₀) (pt z) :=
            { toFun := fun t ↦ pt (z₀ * Circle.exp ((t : ℝ) * localAng z₀ z))
              continuous_toFun := continuous_pt.comp (continuous_const.mul
                (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)))
              source' := by simp
              target' := by
                have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
                have hz1 : dist z z₀ < 1 := lt_of_lt_of_le hy hr1
                rw [h1, one_mul, mul_exp_localAng hz1] }
          refine ⟨γ, fun t ↦ ?_⟩
          have h0 : localAng z₀ z₀ = 0 := by simp [localAng]
          have hself : dist z₀ z₀ < r := by simpa using hr0
          have hd := dist_interp_lt hr0 hr1 hself hy t
          simpa [V, γ, proj, h0] using hd
        | twin m =>
          let p := twinToPtPath z₀ m z₀
            (lt_of_lt_of_le hy hr1) (by simp) (hseq m)
          refine ⟨p.symm, fun t ↦ ?_⟩
          set s := unitInterval.symm t
          change p s ∈ V
          by_cases hs0 : s = 0
          · rw [hs0, twinToPtPath_apply_zero]
            exact hy
          · rw [twinToPtPath_apply_ne _ _ _ _ _ _ hs0]
            have hself : dist z₀ z₀ < r := by simpa using hr0
            exact dist_interp_lt hr0 hr1 hy hself s
      exact ⟨V, hV_open.mem_nhds hxV, hV_pc, hVO.trans hOU⟩
  | twin n₀ =>
    obtain ⟨V, hVnhds, hVpc, hVO⟩ := exists_pathConnected_nhds_twin hO hxO
    exact ⟨V, hVnhds, hVpc, hVO.trans hOU⟩

end CircleDoubledSequence

/-! ### Star Hewitt condensation over `CircleDoubledSequence` -/

namespace HewittStarDoubledCircle

open HewittBaseCondensation DoubleJones CircleDoubledSequence

/-- The anchor point `pt (-1)` in the base space `CircleDoubledSequence`, lying outside the right
open semicircle `Re(z) > 0`. -/
def anchorBase : CircleDoubledSequence :=
  .pt (-1)

/-- The non-anchor raw points of the condensation over `CircleDoubledSequence`. -/
abbrev NonAnchor :=
  {x : RawPoint CircleDoubledSequence // x ≠ .base anchorBase}

private theorem cardinal_nonAnchor : #NonAnchor = #(CircleDoubledSequence ⊕ ℝ) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (cardinal_rawPoint CircleDoubledSequence).le
  · exact Cardinal.mk_le_of_injective
      (f := fun i : CircleDoubledSequence ⊕ ℝ ↦
        (⟨.cork i 0 (Niemytzki.axisPt 0), fun h ↦ by cases h⟩ : NonAnchor))
      fun _ _ h ↦ by
        have := congrArg Subtype.val h
        cases this
        rfl

/-- A fixed bijection attaching three distinct Bernstein–Niemytzki corkscrew copies to every
non-anchor raw point. -/
def starEnum : (CircleDoubledSequence ⊕ ℝ) ≃ Fin 3 × NonAnchor :=
  Classical.choice (Cardinal.eq.mp (by
    have hc : 𝔠 ≤ #(CircleDoubledSequence ⊕ ℝ) :=
      Cardinal.mk_real.symm.le.trans (Cardinal.mk_le_of_injective Sum.inr_injective)
    have hinf : ℵ₀ ≤ #(CircleDoubledSequence ⊕ ℝ) :=
      Cardinal.aleph0_le_continuum.trans hc
    rw [Cardinal.mk_prod, cardinal_nonAnchor]
    simp only [Cardinal.lift_uzero]
    have h3le : #(Fin 3) ≤ #(CircleDoubledSequence ⊕ ℝ) :=
      Cardinal.mk_le_aleph0.trans hinf
    exact (Cardinal.mul_eq_right hinf h3le (Cardinal.mk_ne_zero (Fin 3))).symm))

/-- The star attachment map: every corkscrew copy `i` has upper end `.pos` attached to
`(starEnum i).2.val` and lower end `.neg` attached to `.base anchorBase`. -/
def starAttach (i : CircleDoubledSequence ⊕ ℝ) :
    RawPoint CircleDoubledSequence × RawPoint CircleDoubledSequence :=
  ((starEnum i).2.val, .base anchorBase)

end HewittStarDoubledCircle

/-- The Hewitt star condensation over the doubled-sequence circle: a T₁, non-Hausdorff, strongly
connected, arc-connected, locally path connected, non-locally-arc-connected, countably metacompact
space. -/
abbrev HewittStarDoubledCircle : Type :=
  HewittBaseCondensation.Condensed CircleDoubledSequence HewittStarDoubledCircle.starAttach

namespace HewittStarDoubledCircle

open HewittBaseCondensation DoubleJones CircleDoubledSequence

/-- The distinguished anchor point `base starAttach anchorBase`. -/
def anchorPt : HewittStarDoubledCircle :=
  base starAttach anchorBase

/-- `HewittStarDoubledCircle` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittStarDoubledCircle :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- `HewittStarDoubledCircle` is T₁. -/
theorem t1Space : T1Space HewittStarDoubledCircle := inferInstance

/-- `HewittStarDoubledCircle` is not Hausdorff, since it contains `CircleDoubledSequence` as a
subspace. -/
theorem not_t2Space : ¬T2Space HewittStarDoubledCircle := by
  intro h
  exact CircleDoubledSequence.not_t2Space
    (isClosedEmbedding_base (attach := starAttach)).isEmbedding.t2Space

/-- `HewittStarDoubledCircle` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace HewittStarDoubledCircle :=
  inferInstance

/-- `HewittStarDoubledCircle` is countably metacompact, since `CircleDoubledSequence` is compact
(hence countably metacompact). -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittStarDoubledCircle :=
  countablyMetacompactSpace_condensed

/-- `HewittStarDoubledCircle` is strongly connected: every non-anchor point is linked to
`anchorPt` by a Bernstein–Niemytzki corkscrew copy, on which every continuous real function agrees
at both ideal ends. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittStarDoubledCircle := by
  refine ⟨fun f x y ↦ ?_⟩
  have hanchor (z : HewittStarDoubledCircle) : f z = f anchorPt := by
    by_cases hz : z = anchorPt
    · exact congrArg f hz
    · have hne : z.toRaw ≠ .base anchorBase := fun h ↦ hz (Condensed.ext h)
      let i := starEnum.symm (0, ⟨z.toRaw, hne⟩)
      have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
        (f.comp ⟨copy starAttach i, continuous_copy i⟩)
      change f (copy starAttach i .neg) = f (copy starAttach i .pos) at h
      have hneg : copy starAttach i .neg = anchorPt := rfl
      have hpos : copy starAttach i .pos = z := by
        apply Condensed.ext
        change (starAttach i).1 = z.toRaw
        simp [i, starAttach]
      rw [hneg, hpos] at h
      exact h.symm
  exact (hanchor x).trans (hanchor y).symm

/-! ### Arc connectedness via disjoint star corkscrew bridges -/

/-- A copy index `i` is clean for a point `z` if `z` is not an ordinary interior point of copy
`i`. -/
private def CleanFor (i : CircleDoubledSequence ⊕ ℝ) (z : HewittStarDoubledCircle) : Prop :=
  ∀ (k : ℤ) (w : Niemytzki), z.toRaw ≠ .cork i k w

/-- Because each non-anchor point has three distinct corkscrew copies, there is always a copy whose
interior misses any two given points `a` and `b`. -/
private theorem exists_clean_copy (z : NonAnchor) (a b : HewittStarDoubledCircle) :
    ∃ i : CircleDoubledSequence ⊕ ℝ, (starEnum i).2 = z ∧ CleanFor i a ∧ CleanFor i b := by
  classical
  let idxOf (x : HewittStarDoubledCircle) : Option (CircleDoubledSequence ⊕ ℝ) :=
    match x.toRaw with
    | .base _ => none
    | .cork j _ _ => some j
  let f : Fin 3 → CircleDoubledSequence ⊕ ℝ := fun c ↦ starEnum.symm (c, z)
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    congrArg Prod.fst (starEnum.symm.injective h)
  have hbad : ∃ c : Fin 3, some (f c) ≠ idxOf a ∧ some (f c) ≠ idxOf b := by
    by_contra hall
    push Not at hall
    let g : Fin 3 → Option (CircleDoubledSequence ⊕ ℝ) := fun c ↦ some (f c)
    have hg_inj : Function.Injective g := fun c₁ c₂ h ↦ hf_inj (Option.some.inj h)
    have hsub : ∀ c : Fin 3,
        g c ∈ ({idxOf a, idxOf b} : Finset (Option (CircleDoubledSequence ⊕ ℝ))) := by
      intro c
      by_cases h1 : g c = idxOf a
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hall c h1)))
    have hcard : Fintype.card (Fin 3) ≤
        ({idxOf a, idxOf b} : Finset (Option (CircleDoubledSequence ⊕ ℝ))).card := by
      calc Fintype.card (Fin 3) = (Finset.univ.image g).card :=
            (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ ({idxOf a, idxOf b} : Finset (Option (CircleDoubledSequence ⊕ ℝ))).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun c _ ↦ hsub c)
    have hle2 : ({idxOf a, idxOf b} : Finset (Option (CircleDoubledSequence ⊕ ℝ))).card ≤ 2 :=
      Finset.card_le_two
    simp at hcard
    omega
  obtain ⟨c, hca, hcb⟩ := hbad
  refine ⟨f c, by simp [f], ?_, ?_⟩
  · intro k w hEq
    exact hca (by simp [idxOf, hEq])
  · intro k w hEq
    exact hcb (by simp [idxOf, hEq])

private theorem copy_injective_of_clean {i : CircleDoubledSequence ⊕ ℝ}
    (hclean : CleanFor i ⟨(starAttach i).1⟩) :
    Function.Injective (copy starAttach i) := by
  intro t₁ t₂ hEq
  cases t₁ with
  | neg =>
    cases t₂ with
    | neg => rfl
    | pos => exact ((starEnum i).2.property (congrArg Condensed.toRaw hEq).symm).elim
    | point k w =>
      have := congrArg Condensed.toRaw hEq
      cases this
  | pos =>
    cases t₂ with
    | neg => exact ((starEnum i).2.property (congrArg Condensed.toRaw hEq)).elim
    | pos => rfl
    | point k w => exact (hclean k w (congrArg Condensed.toRaw hEq)).elim
  | point k₁ w₁ =>
    cases t₂ with
    | neg =>
      have := congrArg Condensed.toRaw hEq
      cases this
    | pos => exact (hclean k₁ w₁ (congrArg Condensed.toRaw hEq).symm).elim
    | point k₂ w₂ =>
      have := congrArg Condensed.toRaw hEq
      cases this
      rfl

/-- `HewittStarDoubledCircle` is arc connected: every non-anchor point joins to `anchorPt` by an
injective corkscrew arc, and any two distinct non-anchor points choose clean copies meeting only at
`anchorPt`. -/
theorem arcConnectedSpace : ArcConnectedSpace HewittStarDoubledCircle := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hneg_pos : (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos :=
    fun h ↦ by cases h
  obtain ⟨pUp, hpUp⟩ :=
    BernsteinNiemytzkiCorkscrew.arcConnectedSpace.exists_injective_path .neg .pos hneg_pos
  obtain ⟨pDown, hpDown⟩ :=
    BernsteinNiemytzkiCorkscrew.arcConnectedSpace.exists_injective_path .pos .neg hneg_pos.symm
  by_cases hx : x = anchorPt
  · subst hx
    have hyne : y.toRaw ≠ .base anchorBase := fun h ↦ hxy (Condensed.ext h.symm)
    obtain ⟨i, hi, hclean_y, _⟩ := exists_clean_copy ⟨y.toRaw, hyne⟩ y y
    have hpos : copy starAttach i .pos = y :=
      Condensed.ext (show (starAttach i).1 = y.toRaw by rw [starAttach, hi])
    have hinj : Function.Injective (copy starAttach i) :=
      copy_injective_of_clean (by simpa [starAttach, hi] using hclean_y)
    let q : Path anchorPt y := (pUp.map (continuous_copy i)).cast rfl hpos.symm
    exact ⟨q, hinj.comp hpUp⟩
  · by_cases hy : y = anchorPt
    · subst hy
      have hxne : x.toRaw ≠ .base anchorBase := fun h ↦ hx (Condensed.ext h)
      obtain ⟨i, hi, hclean_x, _⟩ := exists_clean_copy ⟨x.toRaw, hxne⟩ x x
      have hpos : copy starAttach i .pos = x :=
        Condensed.ext (show (starAttach i).1 = x.toRaw by rw [starAttach, hi])
      have hinj : Function.Injective (copy starAttach i) :=
        copy_injective_of_clean (by simpa [starAttach, hi] using hclean_x)
      let q : Path x anchorPt := (pDown.map (continuous_copy i)).cast hpos.symm rfl
      exact ⟨q, hinj.comp hpDown⟩
    · have hxne : x.toRaw ≠ .base anchorBase := fun h ↦ hx (Condensed.ext h)
      have hyne : y.toRaw ≠ .base anchorBase := fun h ↦ hy (Condensed.ext h)
      obtain ⟨i₁, hi₁, hclean₁x, hclean₁y⟩ := exists_clean_copy ⟨x.toRaw, hxne⟩ x y
      obtain ⟨i₂, hi₂, hclean₂x, hclean₂y⟩ := exists_clean_copy ⟨y.toRaw, hyne⟩ x y
      have hi_ne : i₁ ≠ i₂ := fun hEq ↦ hxy (Condensed.ext (by
        have h := congrArg (fun j ↦ (starEnum j).2.val) hEq
        simpa [hi₁, hi₂] using h))
      have hpos₁ : copy starAttach i₁ .pos = x :=
        Condensed.ext (show (starAttach i₁).1 = x.toRaw by rw [starAttach, hi₁])
      have hpos₂ : copy starAttach i₂ .pos = y :=
        Condensed.ext (show (starAttach i₂).1 = y.toRaw by rw [starAttach, hi₂])
      have hinj₁ : Function.Injective (copy starAttach i₁) :=
        copy_injective_of_clean (by simpa [starAttach, hi₁] using hclean₁x)
      have hinj₂ : Function.Injective (copy starAttach i₂) :=
        copy_injective_of_clean (by simpa [starAttach, hi₂] using hclean₂y)
      let q₁ : Path x anchorPt := (pDown.map (continuous_copy i₁)).cast hpos₁.symm rfl
      let q₂ : Path anchorPt y := (pUp.map (continuous_copy i₂)).cast rfl hpos₂.symm
      have hq₁ : Function.Injective q₁ := hinj₁.comp hpDown
      have hq₂ : Function.Injective q₂ := hinj₂.comp hpUp
      have hmeet : ∀ s t : unitInterval, q₁ s = q₂ t → s = 1 ∧ t = 0 := by
        intro s t hEq
        change copy starAttach i₁ (pDown s) = copy starAttach i₂ (pUp t) at hEq
        have hboth_neg : pDown s = .neg ∧ pUp t = .neg := by
          cases h1 : pDown s with
          | neg =>
            cases h2 : pUp t with
            | neg => exact ⟨rfl, rfl⟩
            | pos =>
              rw [h1, h2, hpos₂] at hEq
              exact (hy hEq.symm).elim
            | point k w =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
          | pos =>
            cases h2 : pUp t with
            | neg =>
              rw [h1, h2, hpos₁] at hEq
              exact (hx hEq).elim
            | pos =>
              rw [h1, h2, hpos₁, hpos₂] at hEq
              exact (hxy hEq).elim
            | point k w =>
              rw [h1, h2, hpos₁] at hEq
              exact (hclean₂x k w (congrArg Condensed.toRaw hEq)).elim
          | point k₁ w₁ =>
            cases h2 : pUp t with
            | neg =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
            | pos =>
              rw [h1, h2, hpos₂] at hEq
              exact (hclean₁y k₁ w₁ (congrArg Condensed.toRaw hEq).symm).elim
            | point k₂ w₂ =>
              rw [h1, h2] at hEq
              have := congrArg Condensed.toRaw hEq
              cases this
              exact (hi_ne rfl).elim
        exact ⟨hpDown (hboth_neg.1.trans pDown.target.symm),
          hpUp (hboth_neg.2.trans pUp.source.symm)⟩
      exact ⟨q₁.trans q₂, injective_path_trans q₁ q₂ hq₁ hq₂ hmeet⟩

/-! ### Failure of local arc connectedness at `base (pt 1)` -/

/-- A fixed pair of disjoint open neighbourhoods of `.neg` and `.pos` in
`BernsteinNiemytzkiCorkscrew.Space`. -/
private def starEndTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_starEndTail (b : Bool) : IsOpen (starEndTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_starEndTail : Disjoint (starEndTail false) (starEndTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_starEndTail_iff (b c : Bool) : tip c ∈ starEndTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ starEndTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ starEndTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_starEndTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

/-- Expansion of a base set `V ⊆ CircleDoubledSequence` by disjoint end tails. -/
private def starTailGrow (V : Set CircleDoubledSequence) : Set HewittStarDoubledCircle :=
  grow starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail)

private theorem isOpen_starTailGrow {V : Set CircleDoubledSequence} (hV : IsOpen V) :
    IsOpen (starTailGrow V) :=
  isOpen_grow (fun _ _ h ↦ h) (fun _ b c ↦ tip_mem_starEndTail_iff b c) hV
    (fun _ ↦ isOpen_empty) (fun _ b ↦ isOpen_starEndTail b)

private theorem mem_starTailGrow_iff {V : Set CircleDoubledSequence}
    {x : HewittStarDoubledCircle} :
    x ∈ starTailGrow V ↔ ∃ b ∈ V, x ∈ starTailGrow {b} := by
  constructor
  · intro hx
    change Reached starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ ht ih =>
      obtain ⟨b, hb, hrb⟩ := ih
      exact ⟨b, hb, Reached.child i k y c hrb ht⟩
  · rintro ⟨b, hb, hrb⟩
    exact grow_mono (singleton_subset_iff.mpr hb) (fun _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hrb

private theorem eq_of_mem_starTailGrow_singleton {b₁ b₂ : CircleDoubledSequence}
    {x : HewittStarDoubledCircle}
    (h₁ : x ∈ starTailGrow {b₁}) (h₂ : x ∈ starTailGrow {b₂}) : b₁ = b₂ := by
  change Reached starAttach {b₁} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at h₁
  induction h₁ with
  | baseSeed b hb =>
    have hb₁ : b = b₁ := hb
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        (base starAttach b) from h₂) with
    | baseSeed _ hb₂ => exact hb₁.symm.trans hb₂
  | corkSeed _ _ _ h => exact False.elim h
  | child i k y c₁ _ ht₁ ih =>
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        ⟨.cork i k y⟩ from h₂) with
    | corkSeed _ _ _ h => exact False.elim h
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₁ ht₂)
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₂ ht₁)
        · rfl
      subst hc
      exact ih hp₂

/-- For any base point `b₀ ≠ anchorBase`, removing the root `base starAttach b₀` from
`starTailGrow {b₀}` leaves an open set of corkscrew tails in `HewittStarDoubledCircle`. -/
private theorem isOpen_starTailGrow_singleton_sdiff {b₀ : CircleDoubledSequence}
    (hb₀ : b₀ ≠ anchorBase) :
    IsOpen (starTailGrow {b₀} \ {base starAttach b₀}) := by
  classical
  let S : Set HewittStarDoubledCircle := starTailGrow {b₀} \ {base starAttach b₀}
  refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hpre : base starAttach ⁻¹' S = ∅ := by
      ext b
      simp only [S, preimage_sdiff, starTailGrow, preimage_base_grow, Set.mem_sdiff,
        mem_singleton_iff, mem_preimage, base_injective.eq_iff, and_not_self, mem_empty_iff_false]
    rw [hpre]
    exact isOpen_empty
  · have hanchor_not : anchor starAttach i false ∉ starTailGrow {b₀} := by
      intro hmem
      have : anchorBase ∈ base starAttach ⁻¹' starTailGrow {b₀} := hmem
      dsimp only [starTailGrow] at this
      rw [preimage_base_grow] at this
      exact hb₀ this.symm
    have hpre_grow : copy starAttach i ⁻¹' starTailGrow {b₀} =
        if anchor starAttach i true ∈ starTailGrow {b₀} then starEndTail true else ∅ := by
      dsimp only [starTailGrow]
      rw [preimage_copy_grow (S := fun _ ↦ ∅) (fun _ _ h ↦ h)
        (fun _ b c ↦ tip_mem_starEndTail_iff b c)]
      ext t
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨b, hb, ht⟩
        cases b
        · exact (hanchor_not hb).elim
        · simpa [hb] using ht
      · intro ht
        by_cases hpos : anchor starAttach i true ∈
            grow starAttach {b₀} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        · simp only [hpos, ↓reduceIte] at ht
          exact ⟨true, hpos, ht⟩
        · simp only [hpos, ↓reduceIte] at ht
          exact ht.elim
    have hpre_pt : copy starAttach i ⁻¹' {base starAttach b₀} =
        if anchor starAttach i true = base starAttach b₀ then
          ({DoubleJones.Space.pos} : Set BernsteinNiemytzkiCorkscrew.Space)
        else ∅ := by
      ext t
      cases t with
      | neg =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq
            exact (hb₀ (base_injective hEq).symm).elim
          · intro h; cases h
        · constructor
          · intro hEq
            exact (hb₀ (base_injective hEq).symm).elim
          · exact False.elim
      | pos =>
        change anchor starAttach i true = base starAttach b₀ ↔ _
        split_ifs with hEq
        · simp [hEq]
        · simp [hEq]
      | point k y =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq
            have := congrArg Condensed.toRaw hEq
            cases this
          · intro h; cases h
        · constructor
          · intro hEq
            have := congrArg Condensed.toRaw hEq
            cases this
          · exact False.elim
    rw [preimage_sdiff, hpre_grow, hpre_pt]
    split_ifs
    · exact (isOpen_starEndTail true).sdiff isClosed_singleton
    · exact (isOpen_starEndTail true).sdiff isClosed_empty
    · exact isOpen_empty.sdiff isClosed_singleton
    · exact isOpen_empty.sdiff isClosed_empty

/-- The right open semicircle `Re(z) > 0` in `CircleDoubledSequence`. -/
private def rightSemi : Set CircleDoubledSequence :=
  {b | 0 < (proj b : ℂ).re}

private theorem isOpen_rightSemi : IsOpen rightSemi :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).preimage
    continuous_proj

private theorem eq_of_re_pos_of_im_eq {z w : Circle} (hz : 0 < (z : ℂ).re) (hw : 0 < (w : ℂ).re)
    (him : (z : ℂ).im = (w : ℂ).im) : z = w := by
  have hsq₁ : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hsq₂ : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have hfac : ((z : ℂ).re - (w : ℂ).re) * ((z : ℂ).re + (w : ℂ).re) = 0 := by
    rw [him] at hsq₁
    linarith
  have hre : (z : ℂ).re = (w : ℂ).re :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))
  exact Subtype.ext (Complex.ext hre him)

/-- Any continuous path inside `starTailGrow rightSemi` whose projected imaginary coordinate
crosses a value `s ∈ (-1, 1)` outside `{Im (seqPt n) | n : ℕ}` must pass through the unique base
cut-point `base starAttach (pt (Circle.exp (Real.arcsin s)))`. -/
private theorem exists_cut_point_of_cross {γ : unitInterval → HewittStarDoubledCircle}
    (hγ_cont : Continuous γ) (hγ_W₀ : ∀ t, γ t ∈ starTailGrow rightSemi)
    {r : unitInterval → CircleDoubledSequence}
    (hr_U₀ : ∀ t, r t ∈ rightSemi)
    (hr_reach : ∀ t, γ t ∈ starTailGrow {r t})
    (hr_eq : ∀ t b, γ t ∈ starTailGrow {b} → r t = b)
    {s : ℝ} (hs_lo : -1 < s) (hs_hi : s < 1) (hs_not : ∀ n : ℕ, s ≠ (seqPt n : ℂ).im)
    {a b : unitInterval} (hab : a ≤ b)
    (hcross : ((proj (r a) : ℂ).im < s ∧ s < (proj (r b) : ℂ).im) ∨
      (s < (proj (r a) : ℂ).im ∧ (proj (r b) : ℂ).im < s)) :
    ∃ t ∈ Ioo a b, γ t = base starAttach (pt (Circle.exp (Real.arcsin s))) := by
  let p_s : Circle := Circle.exp (Real.arcsin s)
  have hp_im : (p_s : ℂ).im = s := by
    rw [coe_exp_im]
    exact Real.sin_arcsin hs_lo.le hs_hi.le
  have hp_re : 0 < (p_s : ℂ).re := by
    rw [coe_exp_re, Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hp_notSeq : ∀ n, p_s ≠ seqPt n := fun n hEq ↦
    hs_not n (hp_im.symm.trans (congrArg (fun z : Circle ↦ (z : ℂ).im) hEq))
  have hp_ne_anchor : pt p_s ≠ anchorBase := fun hEq ↦ by
    have hre : (p_s : ℂ).re = (-1 : ℝ) := by
      have := congrArg (fun x : CircleDoubledSequence ↦ (proj x : ℂ).re) hEq
      simpa [proj, anchorBase] using this
    linarith
  let L : Set CircleDoubledSequence := {x ∈ rightSemi | (proj x : ℂ).im < s}
  let R : Set CircleDoubledSequence := {x ∈ rightSemi | s < (proj x : ℂ).im}
  have hL_open : IsOpen L :=
    isOpen_rightSemi.inter ((isOpen_lt (Complex.continuous_im.comp continuous_subtype_val)
      continuous_const).preimage continuous_proj)
  have hR_open : IsOpen R :=
    isOpen_rightSemi.inter ((isOpen_lt continuous_const
      (Complex.continuous_im.comp continuous_subtype_val)).preimage continuous_proj)
  let O_L : Set HewittStarDoubledCircle := starTailGrow L
  let O_R : Set HewittStarDoubledCircle := starTailGrow R
  let O_C : Set HewittStarDoubledCircle :=
    starTailGrow {pt p_s} \ {base starAttach (pt p_s)}
  have hOL_open : IsOpen O_L := isOpen_starTailGrow hL_open
  have hOR_open : IsOpen O_R := isOpen_starTailGrow hR_open
  have hOC_open : IsOpen O_C := isOpen_starTailGrow_singleton_sdiff hp_ne_anchor
  have _ := hγ_W₀
  by_contra hno
  push Not at hno
  have hne_all : ∀ t ∈ Icc a b, γ t ≠ base starAttach (pt p_s) := by
    intro t ht hEq
    have hta : t ≠ a := by
      intro h; subst h
      have hrt : r t = pt p_s := hr_eq t _ (hEq ▸ Reached.baseSeed _ rfl)
      have hgt : (proj (r t) : ℂ).im = s := by simp [hrt, proj, hp_im]
      rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have htb : t ≠ b := by
      intro h; subst h
      have hrt : r t = pt p_s := hr_eq t _ (hEq ▸ Reached.baseSeed _ rfl)
      have hgt : (proj (r t) : ℂ).im = s := by simp [hrt, proj, hp_im]
      rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hno t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩ hEq
  have hpart : ∀ t ∈ Icc a b, γ t ∈ O_L ∨ γ t ∈ O_R ∪ O_C := by
    intro t ht
    rcases lt_trichotomy (proj (r t) : ℂ).im s with hlt | heq | hgt
    · exact Or.inl (mem_starTailGrow_iff.mpr ⟨r t, ⟨hr_U₀ t, hlt⟩, hr_reach t⟩)
    · right; right
      have hproj_eq : proj (r t) = p_s :=
        eq_of_re_pos_of_im_eq (hr_U₀ t) hp_re (heq.trans hp_im.symm)
      have hrt_eq : r t = pt p_s := by
        cases hr : r t with
        | pt z => rw [hr] at hproj_eq; exact congrArg pt hproj_eq
        | twin m => rw [hr] at hproj_eq; exact (hp_notSeq m hproj_eq.symm).elim
      exact ⟨hrt_eq ▸ hr_reach t, hne_all t ht⟩
    · exact Or.inr (Or.inl (mem_starTailGrow_iff.mpr ⟨r t, ⟨hr_U₀ t, hgt⟩, hr_reach t⟩))
  have hdisj : Disjoint (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C)) := by
    rw [Set.disjoint_left]
    intro t htL htRC
    obtain ⟨b₁, hb₁, hr₁⟩ := mem_starTailGrow_iff.mp htL
    rcases htRC with htR | htC
    · obtain ⟨b₂, hb₂, hr₂⟩ := mem_starTailGrow_iff.mp htR
      have heq := eq_of_mem_starTailGrow_singleton hr₁ hr₂
      subst heq
      linarith [hb₁.2, hb₂.2]
    · have heq := eq_of_mem_starTailGrow_singleton hr₁ htC.1
      subst heq
      have : (proj (pt p_s) : ℂ).im = s := hp_im
      linarith [hb₁.2]
  have ha_in : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_in : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hne1 : (Icc a b ∩ γ ⁻¹' O_L).Nonempty := by
    rcases hcross with ⟨hga, _⟩ | ⟨_, hgb⟩
    · exact ⟨a, ha_in, mem_starTailGrow_iff.mpr ⟨r a, ⟨hr_U₀ a, hga⟩, hr_reach a⟩⟩
    · exact ⟨b, hb_in, mem_starTailGrow_iff.mpr ⟨r b, ⟨hr_U₀ b, hgb⟩, hr_reach b⟩⟩
  have hne2 : (Icc a b ∩ γ ⁻¹' (O_R ∪ O_C)).Nonempty := by
    rcases hcross with ⟨_, hgb⟩ | ⟨hga, _⟩
    · exact ⟨b, hb_in, Or.inl (mem_starTailGrow_iff.mpr ⟨r b, ⟨hr_U₀ b, hgb⟩, hr_reach b⟩)⟩
    · exact ⟨a, ha_in, Or.inl (mem_starTailGrow_iff.mpr ⟨r a, ⟨hr_U₀ a, hga⟩, hr_reach a⟩)⟩
  obtain ⟨t, -, ht1, ht2⟩ := isPreconnected_Icc (a := a) (b := b)
    (γ ⁻¹' O_L) (γ ⁻¹' (O_R ∪ O_C))
    (hOL_open.preimage hγ_cont) ((hOR_open.union hOC_open).preimage hγ_cont)
    (fun t ht ↦ hpart t ht) hne1 hne2
  exact hdisj.le_bot ⟨ht1, ht2⟩

private theorem exists_real_btwn_not_seqIm {u v : ℝ} (huv : u < v) :
    ∃ s ∈ Ioo u v, ∀ n : ℕ, s ≠ (seqPt n : ℂ).im := by
  have hunc : ¬(Ioo u v).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    push Not
    rw [Cardinal.mk_Ioo_real huv]
    exact Cardinal.aleph0_lt_continuum
  have hcnt : (range fun n : ℕ ↦ (seqPt n : ℂ).im).Countable := countable_range _
  have hne : (Ioo u v \ range fun n : ℕ ↦ (seqPt n : ℂ).im).Nonempty := by
    by_contra hempty
    have hsub : Ioo u v ⊆ range fun n : ℕ ↦ (seqPt n : ℂ).im := by
      intro s hs
      by_contra hsnot
      exact hempty ⟨s, hs, hsnot⟩
    exact hunc (hcnt.mono hsub)
  obtain ⟨s, hsI, hsNot⟩ := hne
  exact ⟨s, hsI, fun n hEq ↦ hsNot ⟨n, hEq.symm⟩⟩

/-- `HewittStarDoubledCircle` is not locally arc connected at `base (pt 1)`. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace HewittStarDoubledCircle := by
  intro hLAC
  have h1U₀ : pt 1 ∈ rightSemi := by simp [rightSemi, proj]
  let W₀ : Set HewittStarDoubledCircle := starTailGrow rightSemi
  have hW₀_open : IsOpen W₀ := isOpen_starTailGrow isOpen_rightSemi
  have h1W₀ : base starAttach (pt 1) ∈ W₀ := Reached.baseSeed (pt 1) h1U₀
  obtain ⟨V, hV_open, h1V, hVW₀, hV_arc⟩ :=
    hLAC.exists_open (base starAttach (pt 1)) W₀ hW₀_open h1W₀
  have hbaseV_open : IsOpen (base starAttach ⁻¹' V) := hV_open.preimage continuous_base
  obtain ⟨ε, hε, hball⟩ := hbaseV_open.1 1 h1V
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp seqPt_tendsto_one ε hε)
  have hptN_V : base starAttach (pt (seqPt N)) ∈ V :=
    hball (pt (seqPt N)) (hN N le_rfl) fun m hm ↦ (seqPt_ne_one m hm.symm).elim
  have htwN_V : base starAttach (twin N) ∈ V :=
    hball (twin N) (hN N le_rfl) fun m hm ↦ (seqPt_ne_one m hm.symm).elim
  have hneN : (⟨base starAttach (pt (seqPt N)), hptN_V⟩ : V) ≠
      ⟨base starAttach (twin N), htwN_V⟩ := fun hEq ↦ by
    have := base_injective (congrArg Subtype.val hEq)
    cases this
  obtain ⟨γV, hγV_inj⟩ := hV_arc.exists_injective_path _ _ hneN
  let γ : unitInterval → HewittStarDoubledCircle := fun t ↦ (γV t).val
  have hγ_cont : Continuous γ := continuous_subtype_val.comp γV.continuous
  have hγ_inj : Function.Injective γ := fun s t h ↦ hγV_inj (Subtype.ext h)
  have hγ_W₀ : ∀ t : unitInterval, γ t ∈ W₀ := fun t ↦ hVW₀ (γV t).property
  have hγ0 : γ 0 = base starAttach (pt (seqPt N)) := congrArg Subtype.val γV.source
  have hγ1 : γ 1 = base starAttach (twin N) := congrArg Subtype.val γV.target
  let r : unitInterval → CircleDoubledSequence :=
    fun t ↦ (mem_starTailGrow_iff.mp (hγ_W₀ t)).choose
  have hr_U₀ : ∀ t, r t ∈ rightSemi := fun t ↦ (mem_starTailGrow_iff.mp (hγ_W₀ t)).choose_spec.1
  have hr_reach : ∀ t, γ t ∈ starTailGrow {r t} :=
    fun t ↦ (mem_starTailGrow_iff.mp (hγ_W₀ t)).choose_spec.2
  have hr_eq : ∀ t b, γ t ∈ starTailGrow {b} → r t = b :=
    fun t b hb ↦ eq_of_mem_starTailGrow_singleton (hr_reach t) hb
  have hr0 : r 0 = pt (seqPt N) := hr_eq 0 _ (hγ0 ▸ Reached.baseSeed _ rfl)
  have hr1 : r 1 = twin N := hr_eq 1 _ (hγ1 ▸ Reached.baseSeed _ rfl)
  let g : unitInterval → ℝ := fun t ↦ (proj (r t) : ℂ).im
  have hg0 : g 0 = (seqPt N : ℂ).im := by simp [g, hr0, proj]
  have hg1 : g 1 = (seqPt N : ℂ).im := by simp [g, hr1, proj]
  have hr_preimage_open : ∀ {S : Set CircleDoubledSequence}, IsOpen S → IsOpen (r ⁻¹' S) := by
    intro S hS
    have hEq : r ⁻¹' S = γ ⁻¹' starTailGrow S := by
      ext t
      constructor
      · intro ht
        exact mem_starTailGrow_iff.mpr ⟨r t, ht, hr_reach t⟩
      · intro ht
        obtain ⟨b, hb, hrb⟩ := mem_starTailGrow_iff.mp ht
        have : r t = b := hr_eq t b hrb
        change r t ∈ S
        rw [this]
        exact hb
    rw [hEq]
    exact (isOpen_starTailGrow hS).preimage hγ_cont
  have hnot_const : ∃ tstar : unitInterval, g tstar ≠ (seqPt N : ℂ).im := by
    by_contra hall
    push Not at hall
    have hr_pair : ∀ t : unitInterval, r t = pt (seqPt N) ∨ r t = twin N := by
      intro t
      have hproj_eq : proj (r t) = seqPt N :=
        eq_of_re_pos_of_im_eq (hr_U₀ t) (seqPt_re_pos N) (hall t)
      cases hr : r t with
      | pt z => rw [hr] at hproj_eq; exact Or.inl (congrArg pt hproj_eq)
      | twin m => rw [hr] at hproj_eq; exact Or.inr (congrArg twin (seqPt_injective hproj_eq))
    let A : Set unitInterval := r ⁻¹' ({twin N}ᶜ)
    let B : Set unitInterval := r ⁻¹' ({pt (seqPt N)}ᶜ)
    have hcov : (univ : Set unitInterval) ⊆ A ∪ B := by
      intro t _
      rcases hr_pair t with h | h
      · exact Or.inl (by simp [A, h])
      · exact Or.inr (by simp [B, h])
    obtain ⟨t, -, htA, htB⟩ := isPreconnected_univ A B
      (hr_preimage_open isOpen_compl_singleton) (hr_preimage_open isOpen_compl_singleton) hcov
      ⟨0, mem_univ _, by simp [A, hr0]⟩ ⟨1, mem_univ _, by simp [B, hr1]⟩
    rcases hr_pair t with h | h
    · exact htB h
    · exact htA h
  obtain ⟨tstar, htstar⟩ := hnot_const
  have hg_bounds : ∀ t, -1 < g t ∧ g t < 1 := by
    intro t
    have hre : 0 < (proj (r t) : ℂ).re := hr_U₀ t
    have hsq : (proj (r t) : ℂ).re ^ 2 + (proj (r t) : ℂ).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (proj (r t) : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
      nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  rcases lt_or_gt_of_ne htstar with hlt | hgt
  · obtain ⟨s, ⟨hs1, hs2⟩, hs_not⟩ := exists_real_btwn_not_seqIm hlt
    have hs_lo : -1 < s := (hg_bounds tstar).1.trans hs1
    have hs_hi : s < 1 := hs2.trans (hg0 ▸ (hg_bounds 0).2)
    obtain ⟨t₁, ht₁, hγ₁⟩ := exists_cut_point_of_cross hγ_cont hγ_W₀ hr_U₀ hr_reach hr_eq
      hs_lo hs_hi hs_not tstar.property.1 (Or.inr ⟨hg0 ▸ hs2, hs1⟩)
    obtain ⟨t₂, ht₂, hγ₂⟩ := exists_cut_point_of_cross hγ_cont hγ_W₀ hr_U₀ hr_reach hr_eq
      hs_lo hs_hi hs_not tstar.property.2 (Or.inl ⟨hs1, hg1 ▸ hs2⟩)
    exact (ht₁.2.trans ht₂.1).ne (hγ_inj (hγ₁.trans hγ₂.symm))
  · obtain ⟨s, ⟨hs1, hs2⟩, hs_not⟩ := exists_real_btwn_not_seqIm hgt
    have hs_lo : -1 < s := (hg0 ▸ (hg_bounds 0).1).trans hs1
    have hs_hi : s < 1 := hs2.trans (hg_bounds tstar).2
    obtain ⟨t₁, ht₁, hγ₁⟩ := exists_cut_point_of_cross hγ_cont hγ_W₀ hr_U₀ hr_reach hr_eq
      hs_lo hs_hi hs_not tstar.property.1 (Or.inl ⟨hg0 ▸ hs1, hs2⟩)
    obtain ⟨t₂, ht₂, hγ₂⟩ := exists_cut_point_of_cross hγ_cont hγ_W₀ hr_U₀ hr_reach hr_eq
      hs_lo hs_hi hs_not tstar.property.2 (Or.inr ⟨hs2, hg1 ▸ hs1⟩)
    exact (ht₁.2.trans ht₂.1).ne (hγ_inj (hγ₁.trans hγ₂.symm))

end HewittStarDoubledCircle

end TopologyByExample
