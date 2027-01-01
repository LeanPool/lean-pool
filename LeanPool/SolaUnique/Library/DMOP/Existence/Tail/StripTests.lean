/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.Concentration
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Energy tests on strips

Use piecewise linear profiles and the complement of the capacity cutoff
to estimate the energy in a strip of solution values.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.DMOP

open scoped ContDiff

/-- Gradients of Lipschitz compositions: if `z.value = h(w)` a.e., then `Dz = h'(w) Dw` a.e. (the
Lipschitz chain rule and
uniqueness of weak gradients). -/
theorem DE1_grad_comp {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {h : ℝ → ℝ} {Lh : NNReal} (hL : LipschitzWith Lh h) {C : ℝ} (hC : ∀ t, |h t| ≤ C)
    (w z : SobolevSpace Ω p)
    (hz : z.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => h (w.value x))) :
    (fun x => WithLp.ofLp (z.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => deriv h (w.value x) • WithLp.ofLp (w.grad x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hfb : MemLp (h ∘ ⇑w.value) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) C
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hC _)
  have hm := lipschitz_comp_jet hp1 (memSobolev_of_sobolevSpace w) hL (hfb.mono_exponent le_top)
  obtain ⟨Z, hZv, hZg⟩ := exists_sobolev_of_memSobolev_fact hm
  exact (sobolev_ofLp_grad_ae_eq (hz.trans hZv.symm)).trans hZg

/-- `1 - Ψ`, `Ψ` smooth with compact support, has the weak gradient `-DΨ` on any open set. -/
theorem DE1_hasWeakGradient_one_sub {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) :
    HasWeakGradient Ω (fun x => 1 - Ψ x) (fun x i => -fderiv ℝ Ψ x (Pi.single i 1)) := by
  intro i η hη hηc hηs
  obtain ⟨h1, h2, h3⟩ := hasWeakGradient_smooth_compactSupport (Ω := Ω) hΨ hΨc i η hη hηc hηs
  have hdη : Continuous fun x => fderiv ℝ η x (Pi.single i 1) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdηc : HasCompactSupport fun x => fderiv ℝ η x (Pi.single i 1) :=
    hηc.fderiv_apply ℝ _
  have i0 : Integrable (fun x => fderiv ℝ η x (Pi.single i 1)) :=
    hdη.integrable_of_hasCompactSupport hdηc
  have hint0 : ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ η x (Pi.single i 1) = 0 := by
    have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ η x (Pi.single i 1) =
        ∫ x, fderiv ℝ η x (Pi.single i 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : x ∉ tsupport (fderiv ℝ η) := fun h => hx (hηs (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport this]
    rw [e1]
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : Fin n → ℝ => (1 : ℝ)) (g := η) (v := Pi.single i 1)
      (by simp) (by simpa using i0) (by simpa using
          hη.continuous.integrable_of_hasCompactSupport hηc)
      (fun x _ => differentiableAt_const _) (fun x _ => hη.differentiable (by simp) x)
    simpa using h
  refine ⟨(i0.integrableOn.sub h1).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      ring), h2.neg.congr (Eventually.of_forall fun x => by
      simp only [Pi.neg_apply]
      ring), ?_⟩
  have e1 : ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * fderiv ℝ η x (Pi.single i 1) =
      (∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ η x (Pi.single i 1)) -
        ∫ x in (Ω : Set (Fin n → ℝ)), Ψ x * fderiv ℝ η x (Pi.single i 1) := by
    rw [← integral_sub i0.integrableOn h1]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x in (Ω : Set (Fin n → ℝ)), -fderiv ℝ Ψ x (Pi.single i 1) * η x =
      -∫ x in (Ω : Set (Fin n → ℝ)), fderiv ℝ Ψ x (Pi.single i 1) * η x := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  simp only
  rw [e1, e2, hint0, h3]
  ring

/-- `1 - Ψ` as a bounded `W^{1,p}(Ω)` jet. -/
theorem DE1_one_sub_mem {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    MemSobolev Ω p Fact.out (fun x => 1 - Ψ x) (fun x i => -fderiv ℝ Ψ x (Pi.single i 1)) ∧
      MemLp (fun x => 1 - Ψ x) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨hm, hb, -⟩ := DE1_smooth_mem (p := p) hΨ hΨc hΨs
  refine ⟨⟨((memLp_const 1).sub hm.1).ae_eq (Eventually.of_forall fun x => rfl),
    hm.2.1.neg.ae_eq (Eventually.of_forall fun x => by
      funext i
      simp), DE1_hasWeakGradient_one_sub hΨ hΨc⟩,
    ((memLp_const 1).sub hb).ae_eq (Eventually.of_forall fun x => rfl)⟩

/-- The absolute value is `1`-Lipschitz. -/
theorem DE1_lip_abs : LipschitzWith 1 (fun t : ℝ => |t|) :=
  LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub s t

/-- The truncation is `1`-Lipschitz. -/
theorem DE1_lip_trunc (k : ℝ) (hk : 0 < k) : LipschitzWith 1 (trunc k hk) := by
  have h : LipschitzWith 1 (fun t : ℝ => max (-k) (min t k)) :=
    (LipschitzWith.id.min_const k).const_max (-k)
  exact h

/-- The cutoff `h_L(t) = max(0, min(1, L + 1 - |t|))`: `1`-Lipschitz, values in `[0, 1]`, `1` on
`[-L, L]`, `0` off `(-(L+1), L+1)`, `h_L' = 0` on `|t| < L` and on `|t| > L + 1`. -/
theorem DE1_hcut (L : ℝ) :
    LipschitzWith 1 (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) ∧
    (∀ t, 0 ≤ max 0 (min 1 (L + 1 - |t|)) ∧ max 0 (min 1 (L + 1 - |t|)) ≤ 1) ∧
    (∀ t, |t| ≤ L → max 0 (min 1 (L + 1 - |t|)) = 1) ∧
    (∀ t, L + 1 ≤ |t| → max 0 (min 1 (L + 1 - |t|)) = 0) ∧
    (∀ t, |deriv (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) t| ≤ 1) ∧
    (∀ t, (|t| < L ∨ L + 1 < |t|) → deriv (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) t = 0) := by
  have hlip : LipschitzWith 1 (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) :=
    (((DE1_lip_const_sub (L + 1)).comp DE1_lip_abs).const_min 1).const_max 0 |>.weaken
      (by simp)
  refine ⟨hlip, fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [max_eq_left (min_le_of_right_le (by linarith))]
  · have h := norm_deriv_le_of_lipschitz (x₀ := t) hlip
    rwa [Real.norm_eq_abs, NNReal.coe_one] at h
  · rcases ht with ht | ht
    · have e : (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds ht)] with s hs
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      rw [e.deriv_eq]
      simp
    · have e : (fun t : ℝ => max 0 (min 1 (L + 1 - |t|))) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(continuous_abs.tendsto t).eventually (lt_mem_nhds ht)] with s hs
        rw [max_eq_left (min_le_of_right_le (by linarith))]
      rw [e.deriv_eq]
      simp

/-- The wide strip profile `ζ(t) = max(min(t + 1 - L, 3), 0) + min(max(t + L - 1, -3), 0)`
(`= T_{L+2} - T_{L-1}`) for `L ≥ 1`: `2`-Lipschitz, `ζ(0) = 0`, `|ζ| ≤ 3`, constant off
`[-(L+2), L+2]`, `0 ≤ ζ' ≤ 2`, `ζ' = 1` on `L ≤ |t| ≤ L + 1`, `ζ' = 0` on `|t| < L - 1`. -/
theorem DE1_wcut {L : ℝ} (hL : 1 ≤ L) :
    LipschitzWith 2 (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0) ∧
    (max (min ((0 : ℝ) + (1 - L)) 3) 0 + min (max ((0 : ℝ) + (L - 1)) (-3)) 0 = 0) ∧
    (∀ t, |max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0| ≤ 3) ∧
    (∀ t, L + 2 ≤ t → max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0 =
      max (min ((L + 2) + (1 - L)) 3) 0 + min (max ((L + 2) + (L - 1)) (-3)) 0) ∧
    (∀ t, t ≤ -(L + 2) → max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0 =
      max (min (-(L + 2) + (1 - L)) 3) 0 + min (max (-(L + 2) + (L - 1)) (-3)) 0) ∧
    (∀ t, 0 ≤ deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 +
      min (max (t + (L - 1)) (-3)) 0) t ∧
      deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0) t ≤ 2) ∧
    (∀ t, L ≤ |t| → |t| ≤ L + 1 → deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 +
      min (max (t + (L - 1)) (-3)) 0) t = 1) ∧
    (∀ t, |t| < L - 1 → deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 +
      min (max (t + (L - 1)) (-3)) 0) t = 0) := by
  have h1 : LipschitzWith 1 (fun t : ℝ => max (min (t + (1 - L)) 3) 0) :=
    ((DE1_lip_add_const (1 - L)).min_const 3).max_const 0
  have h2 : LipschitzWith 1 (fun t : ℝ => min (max (t + (L - 1)) (-3)) 0) :=
    ((DE1_lip_add_const (L - 1)).max_const (-3)).min_const 0
  have hlip : LipschitzWith 2 (fun t : ℝ => max (min (t + (1 - L)) 3) 0 +
      min (max (t + (L - 1)) (-3)) 0) := by
    have := h1.add h2
    norm_num at this
    exact this
  have hmono : Monotone (fun t : ℝ => max (min (t + (1 - L)) 3) 0 +
      min (max (t + (L - 1)) (-3)) 0) := fun s t hst =>
    add_le_add (max_le_max (min_le_min (by linarith) le_rfl) le_rfl)
      (min_le_min (max_le_max (by linarith) le_rfl) le_rfl)
  have hv3 : ∀ s : ℝ, L + 2 ≤ s →
      max (min (s + (1 - L)) 3) 0 + min (max (s + (L - 1)) (-3)) 0 = 3 := fun s hs => by
    have a1 : (3 : ℝ) ≤ s + (1 - L) := by linarith
    have a2 : (0 : ℝ) ≤ s + (L - 1) := by linarith
    have a3 : (-3 : ℝ) ≤ s + (L - 1) := by linarith
    rw [min_eq_right a1, max_eq_left (by norm_num : (0 : ℝ) ≤ 3), max_eq_left a3,
      min_eq_right a2, add_zero]
  have hvm3 : ∀ s : ℝ, s ≤ -(L + 2) →
      max (min (s + (1 - L)) 3) 0 + min (max (s + (L - 1)) (-3)) 0 = -3 := fun s hs => by
    have a1 : s + (1 - L) ≤ 0 := by linarith
    have a2 : s + (L - 1) ≤ -3 := by linarith
    rw [max_eq_right (min_le_of_left_le a1), max_eq_right a2,
      min_eq_left (by norm_num : (-3 : ℝ) ≤ 0), zero_add]
  refine ⟨hlip, ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ⟨hmono.deriv_nonneg, ?_⟩,
    fun t ht1 ht2 => ?_, fun t ht => ?_⟩
  · have a1 : (0 : ℝ) + (1 - L) ≤ 0 := by linarith
    have a2 : (0 : ℝ) ≤ (0 : ℝ) + (L - 1) := by linarith
    rw [max_eq_right (min_le_of_left_le a1), min_eq_right (le_max_of_le_left a2), add_zero]
  · have b1 : 0 ≤ max (min (t + (1 - L)) 3) 0 := le_max_right _ _
    have b2 : max (min (t + (1 - L)) 3) 0 ≤ 3 := max_le (min_le_right _ _) (by norm_num)
    have b3 : -3 ≤ min (max (t + (L - 1)) (-3)) 0 := le_min (le_max_right _ _) (by norm_num)
    have b4 : min (max (t + (L - 1)) (-3)) 0 ≤ 0 := min_le_right _ _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hv3 t ht, hv3 (L + 2) le_rfl]
  · rw [hvm3 t ht, hvm3 (-(L + 2)) le_rfl]
  · have h := norm_deriv_le_of_lipschitz (x₀ := t) hlip
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (by exact_mod_cast h)
  · rcases le_abs'.1 ht1 with ht | ht
    · -- `t ≤ -L`: locally `t + L - 1`
      have htt : -L - 1 ≤ t := by
        have := neg_abs_le t
        linarith
      have e : (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0)
          =ᶠ[𝓝 t] fun s => s + (L - 1) := by
        filter_upwards [Ioo_mem_nhds (show -L - 2 < t by linarith) (show t < -L + 1 by linarith)]
          with s hs
        rw [max_eq_right (min_le_of_left_le (by linarith [hs.2])),
          max_eq_left (by linarith [hs.1]), min_eq_left (by linarith [hs.2])]
        ring
      rw [e.deriv_eq, deriv_add_const, deriv_id'']
    · have htt : t ≤ L + 1 := (le_abs_self t).trans ht2
      have e : (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0)
          =ᶠ[𝓝 t] fun s => s + (1 - L) := by
        filter_upwards [Ioo_mem_nhds (show L - 1 < t by linarith) (show t < L + 2 by linarith)]
          with s hs
        rw [min_eq_left (by linarith [hs.2]), max_eq_left (by linarith [hs.1]),
          min_eq_right (le_max_of_le_left (by linarith [hs.1]))]
        ring
      rw [e.deriv_eq, deriv_add_const, deriv_id'']
  · have e : (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0)
        =ᶠ[𝓝 t] fun _ => 0 := by
      have ht1 := (abs_lt.1 ht).1
      have ht2 := (abs_lt.1 ht).2
      filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
      have k1 : s + (1 - L) ≤ 0 := by linarith [hs.2]
      have k2 : 0 ≤ s + (L - 1) := by linarith [hs.1]
      rw [max_eq_right (min_le_of_left_le k1), min_eq_right (le_max_of_le_left k2)]
      norm_num
    rw [e.deriv_eq]
    simp

/-- The cutoff `m~_L(t) = max(0, min(1, |t| - L + 2))`: continuous, values in `[0, 1]`, `1` for
`|t| ≥ L - 1`, and `m~_N(t) → 0` as `N → ∞`. -/
theorem DE1_mtcut :
    (∀ L : ℝ, Continuous (fun t : ℝ => max 0 (min 1 (|t| - L + 2)))) ∧
    (∀ (L t : ℝ), 0 ≤ max 0 (min 1 (|t| - L + 2)) ∧ max 0 (min 1 (|t| - L + 2)) ≤ 1) ∧
    (∀ (L t : ℝ), L - 1 ≤ |t| → max 0 (min 1 (|t| - L + 2)) = 1) ∧
    (∀ t : ℝ, Tendsto (fun N : ℕ => max 0 (min 1 (|t| - (N : ℝ) + 2))) atTop (𝓝 0)) := by
  refine ⟨fun L => continuous_const.max (continuous_const.min
      ((continuous_abs.sub continuous_const).add continuous_const)),
    fun L t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
    fun L t ht => ?_, fun t => ?_⟩
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|t| + 2⌉₊] with N hN
    have h1 : |t| + 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [max_eq_left (min_le_of_right_le (by linarith))]

/-- The product identity of one approximant `w ∈ W^{1,p}_0(Ω)` tested with `h(w) (1 - Ψ)`, `h`
bounded Lipschitz with `h(0) = 0`, `Ψ` smooth with compact support (`DE1_approx_product`). -/
theorem DE1_onesub_identity {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), F x * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {h : ℝ → ℝ} {Lh : NNReal} (hL : LipschitzWith Lh h) (h0 : h 0 = 0) {Ch : ℝ}
    (hCh : ∀ t, |h t| ≤ Ch)
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ))) :
    Integrable (fun x => deriv h (w.value x) * (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    Integrable (fun x => h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => -fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∫ x in (Ω : Set (Fin n → ℝ)), deriv h (w.value x) * (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), h (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => -fderiv ℝ Ψ x (Pi.single i 1)) =
    (∫ x in (Ω : Set (Fin n → ℝ)), F x * (h (w.value x) * (1 - Ψ x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
        (h (w.value x) • (fun i => -fderiv ℝ Ψ x (Pi.single i 1)) +
          (1 - Ψ x) • (deriv h (w.value x) • WithLp.ofLp (w.grad x))) := by
  obtain ⟨hm, hb⟩ := DE1_one_sub_mem (p := p) hΩ hΨ hΨc hΨs
  obtain ⟨z, hz0, hzv⟩ := DE1_comp_mul_mem_zero hΩ hp hL h0 hCh hm hb w hw0
  exact DE1_approx_product hΩ hp ha w (DE1_memLp_flux hp ha hk₀ hgrow w) hw hL hCh hm hb
    ⟨z, hz0, hzv⟩

/-- `dot ξ (fun i => -η i) = -dot ξ η`. -/
theorem DE1_dot_neg_fun {n : ℕ} (ξ η : Fin n → ℝ) : dot ξ (fun i => -η i) = -dot ξ η := by
  rw [show (fun i => -η i) = -η from rfl, DE1_dot_neg_right]

/-- The strip test away from the carriers (`h = ζ`, the wide strip profile, `φ = 1 - Ψ`): with
`Y = a(x, Dw)·Dw - g·Dw + E_g ≥ 0`, `∫ (1 - Ψ) ζ'(w) Y ≤ ∫ ζ(w) (a(x, Dw) - g)·DΨ +
∫ fj ζ(w) (1 - Ψ) + 3 ∫ (ρP + ρM) (1 - Ψ) + 2 ∫ m~(w) E_g`. -/
theorem DE1_strip_le {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {Λ : ℝ} {k₀ : (Fin n → ℝ) → ℝ}
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      ∀ z : Fin n → ℝ, len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1)))
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {Eg : (Fin n → ℝ) → ℝ} (hEg : Integrable Eg (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hEg0 : ∀ x, 0 ≤ Eg x)
    {fj : (Fin n → ℝ) → ℝ} (hfj : Integrable fj (volume.restrict (Ω : Set (Fin n → ℝ))))
    {ρP ρM : (Fin n → ℝ) → NNReal}
    (hρP : Integrable (fun x => (ρP x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hρM : Integrable (fun x => (ρM x : ℝ)) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (w : SobolevSpace Ω p) (hw0 : w ∈ zeroTraceSubspace Ω p)
    (hw : ∀ z : SobolevSpace Ω p, z ∈ zeroTraceSubspace Ω p →
      Integrable (fun x => dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (z.grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) * z.value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x) (WithLp.ofLp (z.grad x)))
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (hΨs : tsupport Ψ ⊆ (Ω : Set (Fin n → ℝ))) (hΨ01 : ∀ x, 0 ≤ Ψ x ∧ Ψ x ≤ 1)
    {L : ℝ} (hL : 1 ≤ L) :
    ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) *
        deriv (fun t : ℝ => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0)
          (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)),
        (max (min (w.value x + (1 - L)) 3) 0 + min (max (w.value x + (L - 1)) (-3)) 0) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))) +
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x *
        ((max (min (w.value x + (1 - L)) 3) 0 + min (max (w.value x + (L - 1)) (-3)) 0) *
          (1 - Ψ x))) +
      3 * (∫ x in (Ω : Set (Fin n → ℝ)), ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (|w.value x| - L + 2)) * Eg x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨hζl, hζ0, hζb, -, -, hζd, -, hζd0⟩ := DE1_wcut hL
  obtain ⟨hmc, hmb, hm1, -⟩ := DE1_mtcut
  set ζ : ℝ → ℝ := fun t => max (min (t + (1 - L)) 3) 0 + min (max (t + (L - 1)) (-3)) 0
    with hζdef
  have hζb' : ∀ t, |ζ t| ≤ 3 := hζb
  have hζd' : ∀ t, 0 ≤ deriv ζ t ∧ deriv ζ t ≤ 2 := hζd
  suffices H : ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * deriv ζ (w.value x) *
        (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
          dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), ζ (w.value x) *
          dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))) +
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (ζ (w.value x) * (1 - Ψ x))) +
      3 * (∫ x in (Ω : Set (Fin n → ℝ)), ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x)) +
      2 * ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (|w.value x| - L + 2)) * Eg x from H
  have hζ00 : ζ 0 = 0 := hζ0
  obtain ⟨hI1, hI2, hE⟩ := DE1_onesub_identity hΩ hp ha hk₀ hgrow w hw0 hw hζl hζ00 hζb' hΨ hΨc
    hΨs
  obtain ⟨hm, -, -⟩ := DE1_smooth_mem (p := p) hΨ hΨc hΨs
  have hwm : AEStronglyMeasurable (fun x => w.value x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    Lp.aestronglyMeasurable _
  have hζm : AEStronglyMeasurable (fun x => ζ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hζl.continuous.comp_aestronglyMeasurable hwm
  have hζdm : AEStronglyMeasurable (fun x => deriv ζ (w.value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((measurable_deriv ζ).comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
  have hΨm : AEStronglyMeasurable (fun x => 1 - Ψ x) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (continuous_const.sub hΨ.continuous).aestronglyMeasurable
  have hΨb : ∀ x, |1 - Ψ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [hΨ01 x], by linarith [hΨ01 x]⟩
  have hζΨ : ∀ x, |ζ (w.value x) * (1 - Ψ x)| ≤ 3 := fun x => by
    rw [abs_mul]
    nlinarith [hζb' (w.value x), hΨb x, abs_nonneg (ζ (w.value x)), abs_nonneg (1 - Ψ x)]
  have hdΨ : ∀ x, |deriv ζ (w.value x) * (1 - Ψ x)| ≤ 2 := fun x => by
    rw [abs_mul, abs_of_nonneg (hζd' _).1]
    nlinarith [hζd' (w.value x), hΨb x, abs_nonneg (1 - Ψ x)]
  have hgDw : Integrable (fun x => dot (g x) (WithLp.ofLp (w.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg
          (memSobolev_of_sobolevSpace w).2.1
  have hgDΨ : Integrable (fun x => dot (g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := DE1_integrable_dot hp hg hm.2.1
  have hdot := DE1_integrable_dot_flux hp ha hk₀ hgrow w
  have i1 : Integrable (fun x => fj x * (ζ (w.value x) * (1 - Ψ x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hfj (hζm.mul hΨm) (Eventually.of_forall hζΨ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i2 : Integrable (fun x => (ρP x : ℝ) * (ζ (w.value x) * (1 - Ψ x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρP (hζm.mul hΨm) (Eventually.of_forall hζΨ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i3 : Integrable (fun x => (ρM x : ℝ) * (ζ (w.value x) * (1 - Ψ x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul hρM (hζm.mul hΨm) (Eventually.of_forall hζΨ)).congr
      (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have i4 : Integrable (fun x => ζ (w.value x) * dot (g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDΨ hζm (Eventually.of_forall fun x => hζb' _)
  have i5 : Integrable (fun x => deriv ζ (w.value x) * (1 - Ψ x) *
      dot (g x) (WithLp.ofLp (w.grad x))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hgDw (hζdm.mul hΨm) (Eventually.of_forall hdΨ)
  have i6 : Integrable (fun x => deriv ζ (w.value x) * (1 - Ψ x) * Eg x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg (hζdm.mul hΨm) (Eventually.of_forall hdΨ)
  have i7 : Integrable (fun x => ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (DE1_integrable_bdd_mul (hρP.add hρM) hΨm (Eventually.of_forall hΨb)).congr
      (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have i8 : Integrable (fun x => max 0 (min 1 (|w.value x| - L + 2)) * Eg x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    DE1_integrable_bdd_mul hEg ((hmc L).comp_aestronglyMeasurable hwm)
      (Eventually.of_forall fun x => abs_le.2 ⟨by linarith [(hmb L (w.value x)).1],
        (hmb L (w.value x)).2⟩)
  -- the identity, split
  have eF : ∫ x in (Ω : Set (Fin n → ℝ)), (fj x + (ρP x : ℝ) - (ρM x : ℝ)) *
      (ζ (w.value x) * (1 - Ψ x)) =
      (∫ x in (Ω : Set (Fin n → ℝ)), fj x * (ζ (w.value x) * (1 - Ψ x))) +
        (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (ζ (w.value x) * (1 - Ψ x))) -
        ∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (ζ (w.value x) * (1 - Ψ x)) := by
    rw [← DE1_integral_add_sub i1 i2 i3]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have eG : ∫ x in (Ω : Set (Fin n → ℝ)), dot (g x)
      (ζ (w.value x) • (fun i => -fderiv ℝ Ψ x (Pi.single i 1)) +
        (1 - Ψ x) • (deriv ζ (w.value x) • WithLp.ofLp (w.grad x))) =
      -(∫ x in (Ω : Set (Fin n → ℝ)), ζ (w.value x) *
        dot (g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv ζ (w.value x) * (1 - Ψ x) *
        dot (g x) (WithLp.ofLp (w.grad x)) := by
    have i4n : Integrable (fun x => -(ζ (w.value x) *
        dot (g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1))))
        (volume.restrict (Ω : Set (Fin n → ℝ))) := i4.neg
    rw [← integral_neg, ← integral_add i4n i5]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_add_right, dot_smul, dot_smul, dot_smul,
      DE1_dot_neg_fun]
    ring
  have eA : ∫ x in (Ω : Set (Fin n → ℝ)), ζ (w.value x) *
      dot (a x (WithLp.ofLp (w.grad x)) - g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) =
      -(∫ x in (Ω : Set (Fin n → ℝ)), ζ (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => -fderiv ℝ Ψ x (Pi.single i 1))) -
      ∫ x in (Ω : Set (Fin n → ℝ)), ζ (w.value x) *
        dot (g x) (fun i => fderiv ℝ Ψ x (Pi.single i 1)) := by
    have hI2n : Integrable (fun x => -(ζ (w.value x) * dot (a x (WithLp.ofLp (w.grad x)))
        (fun i => -fderiv ℝ Ψ x (Pi.single i 1)))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      hI2.neg
    rw [← integral_neg, ← integral_sub hI2n i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [dot_sub_left, DE1_dot_neg_fun]
    ring
  have eY : ∫ x in (Ω : Set (Fin n → ℝ)), (1 - Ψ x) * deriv ζ (w.value x) *
      (dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x)) -
        dot (g x) (WithLp.ofLp (w.grad x)) + Eg x) =
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv ζ (w.value x) * (1 - Ψ x) *
        dot (a x (WithLp.ofLp (w.grad x))) (WithLp.ofLp (w.grad x))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), deriv ζ (w.value x) * (1 - Ψ x) *
        dot (g x) (WithLp.ofLp (w.grad x))) +
      ∫ x in (Ω : Set (Fin n → ℝ)), deriv ζ (w.value x) * (1 - Ψ x) * Eg x := by
    rw [← DE1_integral_sub_add hI1 i5 i6]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  -- the comparisons
  have c1 : (∫ x in (Ω : Set (Fin n → ℝ)), (ρP x : ℝ) * (ζ (w.value x) * (1 - Ψ x))) -
      (∫ x in (Ω : Set (Fin n → ℝ)), (ρM x : ℝ) * (ζ (w.value x) * (1 - Ψ x))) ≤
      3 * ∫ x in (Ω : Set (Fin n → ℝ)), ((ρP x : ℝ) + (ρM x : ℝ)) * (1 - Ψ x) := by
    rw [← integral_sub i2 i3, ← integral_const_mul]
    refine integral_mono (i2.sub i3) (i7.const_mul 3) fun x => ?_
    have h1 := abs_le.1 (hζb' (w.value x))
    have h2 : (0 : ℝ) ≤ ρP x := (ρP x).val_nonneg
    have h3 : (0 : ℝ) ≤ ρM x := (ρM x).val_nonneg
    have h4 : 0 ≤ 1 - Ψ x := by linarith [hΨ01 x]
    nlinarith [mul_nonneg h2 h4, mul_nonneg h3 h4, mul_nonneg (mul_nonneg h2 h4) (by linarith
        [h1.2] :
      (0 : ℝ) ≤ 3 - ζ (w.value x)), mul_nonneg (mul_nonneg h3 h4) (by linarith [h1.1] :
      (0 : ℝ) ≤ 3 + ζ (w.value x))]
  have c2 : ∫ x in (Ω : Set (Fin n → ℝ)), deriv ζ (w.value x) * (1 - Ψ x) * Eg x ≤
      2 * ∫ x in (Ω : Set (Fin n → ℝ)), max 0 (min 1 (|w.value x| - L + 2)) * Eg x := by
    rw [← integral_const_mul]
    refine integral_mono i6 (i8.const_mul 2) fun x => ?_
    simp only
    have h1 := hζd' (w.value x)
    have h4 : 0 ≤ 1 - Ψ x := by linarith [hΨ01 x]
    have h5 : 1 - Ψ x ≤ 1 := by linarith [hΨ01 x]
    have hE := hEg0 x
    by_cases hx : |w.value x| < L - 1
    · rw [hζd0 _ hx]
      simp only [zero_mul]
      exact mul_nonneg (by norm_num) (mul_nonneg (hmb L _).1 hE)
    · rw [hm1 L _ (not_lt.1 hx)]
      nlinarith [mul_nonneg h1.1 h4, mul_nonneg (mul_nonneg h1.1 h4) hE,
        mul_nonneg (mul_nonneg h1.1 (by linarith : (0 : ℝ) ≤ 1 - (1 - Ψ x))) hE,
        mul_nonneg (by linarith [h1.2] : (0 : ℝ) ≤ 2 - deriv ζ (w.value x)) hE]
  rw [eY]
  have := hE
  rw [eF, eG] at this
  linarith [eA]

end PLaplace.DMOP

end
