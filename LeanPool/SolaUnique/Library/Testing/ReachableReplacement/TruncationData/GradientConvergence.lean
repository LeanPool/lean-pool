/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.TruncationLimits
public import Mathlib.Topology.MetricSpace.Sequences
public import LeanPool.SolaUnique.Library.Common.Sobolev.EnergySolutions

/-!
# Almost-everywhere convergence of reaching gradients

A bound on the monotonicity defect and strict monotonicity give
almost-everywhere convergence on a subsequence.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Testing

variable {n : ℕ}

/-! ### Pointwise convergence from a vanishing defect -/

/-- A sequence whose defect against `η` tends to zero converges to `η`, for a continuous strictly
monotone field with a coercive lower bound on the defect. -/
theorem RR4_tendsto_of_defect (A : (Fin n → ℝ) → (Fin n → ℝ)) (hA : Continuous A)
    (hmono : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (A ξ - A η) (ξ - η))
    {p c B : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (η : EuclideanSpace ℝ (Fin n))
    (hlow : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ p ≤
      dot (A (WithLp.ofLp v) - A (WithLp.ofLp η)) (WithLp.ofLp v - WithLp.ofLp η) + B)
    (v : ℕ → EuclideanSpace ℝ (Fin n))
    (hv : Tendsto (fun k => dot (A (WithLp.ofLp (v k)) - A (WithLp.ofLp η))
      (WithLp.ofLp (v k) - WithLp.ofLp η)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 η) := by
  have hfc : Continuous fun w : EuclideanSpace ℝ (Fin n) =>
      dot (A (WithLp.ofLp w) - A (WithLp.ofLp η)) (WithLp.ofLp w - WithLp.ofLp η) := by
    simp only [dot]
    fun_prop
  have hR : ∀ᶠ k in atTop, ‖v k‖ ≤ max 1 ((1 + B) / c) := by
    filter_upwards [hv.eventually (eventually_le_nhds one_pos)] with k hk
    rcases le_or_gt ‖v k‖ 1 with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      have h1 : ‖v k‖ ≤ ‖v k‖ ^ p := Real.self_le_rpow_of_one_le h.le hp
      have h2 := hlow (v k)
      have h3 := mul_le_mul_of_nonneg_left h1 hc.le
      rw [le_div_iff₀ hc]
      linarith
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hfreq : ∃ᶠ k in atTop,
      v (ns k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max 1 ((1 + B) / c)) :=
    ((hns.eventually hR).mono fun k hk => by simpa using hk).frequently
  obtain ⟨b, -, φ, hφ, hb⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
  have hb0 : dot (A (WithLp.ofLp b) - A (WithLp.ofLp η)) (WithLp.ofLp b - WithLp.ofLp η) = 0 :=
    tendsto_nhds_unique ((hfc.tendsto b).comp hb) (hv.comp (hns.comp hφ.tendsto_atTop))
  have hbη : b = η := by
    by_contra hne
    have := hmono _ _ fun h => hne (WithLp.ofLp_injective 2 h)
    linarith
  subst hbη
  exact ⟨φ, hb⟩

/-- Sets that a.e. point eventually leaves have vanishing measure (finite measure). -/
theorem RR4_measureReal_tendsto_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (A : ℕ → Set α) (hA : ∀ j, NullMeasurableSet (A j) μ)
    (hev : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ A j) :
    Tendsto (fun j => μ.real (A j)) atTop (𝓝 0) := by
  have e : ∀ j, μ.real (A j) = ∫ x, (A j).indicator (fun _ => (1 : ℝ)) x ∂μ := fun j => by
    rw [integral_indicator₀ (hA j), setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [e]
  have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => ((integrable_const (1 : ℝ)).indicator₀ (hA j)).aestronglyMeasurable)
    (integrable_const 1) (fun j => Eventually.of_forall fun x => ?_) ?_
  · by_cases hx : x ∈ A j <;> simp [hx]
  · filter_upwards [hev] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with j hj
    simp [hj]

/-! ### Pointwise facts -/

/-- A strictly monotone field has a nonnegative monotonicity defect. -/
theorem RR4_defect_nonneg {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (A ξ - A η) (ξ - η)) (ξ η : Fin n → ℝ) :
    0 ≤ dot (A ξ - A η) (ξ - η) := by
  by_cases h : ξ = η
  · subst h
    simp [dot]
  · exact (hA ξ η h).le

/-- Real truncations converge when their arguments converge in the extended reals. -/
theorem RR4_tendsto_trunc_pt (k : ℝ) (hk : 0 < k) {t : ℕ → ℝ} {e : EReal}
    (ht : Tendsto (fun j => ((t j : ℝ) : EReal)) atTop (𝓝 e)) :
    Tendsto (fun j => trunc k hk (t j)) atTop
      (𝓝 (max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e)).toReal) := by
  have hcont : Continuous fun e : EReal => max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e) :=
    continuous_const.max (continuous_const.min continuous_id)
  have h := (hcont.tendsto e).comp ht
  rw [← EReal.coe_toReal (RR4_trunc_ne_top_bot k e).1 (RR4_trunc_ne_top_bot k e).2] at h
  refine EReal.tendsto_coe.1 (h.congr fun j => ?_)
  simp only [Function.comp_apply]
  rw [RR4_coe_trunc]

/-- `T_h(t - c) = T_h(T_{k+h} t - c)` when `|c| ≤ k`. -/
theorem RR4_trunc_sub_trunc {k h : ℝ} (hh : 0 < h) (hkh : 0 < k + h) {c : ℝ} (hc : |c| ≤ k)
    (t : ℝ) : trunc h hh (t - c) = trunc h hh (trunc (k + h) hkh t - c) := by
  have h1 := neg_abs_le c
  have h2 := le_abs_self c
  unfold trunc
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- The modulus of a real truncation is `< k` only below the height. -/
theorem RR4_abs_lt_of_trunc {k : ℝ} (hk : 0 < k) {t : ℝ} (h : |trunc k hk t| < k) : |t| < k := by
  by_contra hc
  rw [not_lt] at hc
  have := RR4_abs_trunc_sub_le hk hk le_rfl t
  unfold trunc at h
  rcases le_abs'.1 hc with h' | h'
  · rw [min_eq_left (by linarith), max_eq_left h', abs_neg, abs_of_pos hk] at h
    exact lt_irrefl _ h
  · rw [min_eq_right h', max_eq_right (by linarith), abs_of_pos hk] at h
    exact lt_irrefl _ h

/-- The extended-real truncation has modulus at most the height. -/
theorem RR4_abs_le_of_trunc {k τ : ℝ} (hk : 0 < k) {e : EReal}
    (h : ((τ : ℝ) : EReal) = max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) e)) : |τ| ≤ k := by
  rw [abs_le]
  constructor
  · have : ((-k : ℝ) : EReal) ≤ (τ : EReal) := by
      rw [h, EReal.coe_neg]
      exact le_max_left _ _
    exact EReal.coe_le_coe_iff.1 this
  · have : (τ : EReal) ≤ ((k : ℝ) : EReal) := by
      rw [h]
      refine max_le ?_ (min_le_left _ _)
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
      linarith
    exact EReal.coe_le_coe_iff.1 this

theorem RR4_dot_sub_left (ξ ξ' η : Fin n → ℝ) : dot (ξ - ξ') η = dot ξ η - dot ξ' η := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem RR4_dot_zero_left (η : Fin n → ℝ) : dot 0 η = 0 := by
  simp [dot]

/-- `T_k t = t` for `|t| ≤ k`. -/
theorem RR4_trunc_eq_self {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : |t| ≤ k) : trunc k hk t = t := by
  unfold trunc
  rw [min_eq_left (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]

/-- Pointwise comparison of the truncated defect with the tested defect. -/
theorem RR4_defect_pointwise {A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hA : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (A ξ - A η) (ξ - η))
    {P Q : Prop} [Decidable P] [Decidable Q] {dZ dv dW dz : EuclideanSpace ℝ (Fin n)}
    (hZ : dZ = if P then dv else 0) (hz : dz = if Q then dv - dW else 0) :
    (if P ∧ Q then dot (A (WithLp.ofLp dZ) - A (WithLp.ofLp dW))
        (WithLp.ofLp dZ - WithLp.ofLp dW) else 0) ≤
      dot (A (WithLp.ofLp dv) - A (WithLp.ofLp dW)) (WithLp.ofLp dz) := by
  subst hZ hz
  by_cases hQ : Q
  · by_cases hP : P
    · simp only [hP, hQ, and_self, ↓reduceIte, WithLp.ofLp_sub, le_refl]
    · simp only [hP, hQ, false_and, ↓reduceIte, WithLp.ofLp_sub]
      exact RR4_defect_nonneg hA _ _
  · simp only [hQ, and_false, ↓reduceIte, WithLp.ofLp_zero, RR4_dot_zero_right, le_refl]

/-- The truncation `T_h(y - w)` of a difference in `W^{1,p}_0(Ω)`, with its value and gradient. -/
theorem RR4_trunc_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (h : ℝ) (hh : 0 < h) (y w : zeroTraceSubspace Ω p) :
    ∃ z : zeroTraceSubspace Ω p,
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (z : SobolevSpace Ω p).value x =
        trunc h hh ((y : SobolevSpace Ω p).value x - (w : SobolevSpace Ω p).value x)) ∧
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (z : SobolevSpace Ω p).grad x =
        if |(y : SobolevSpace Ω p).value x - (w : SobolevSpace Ω p).value x| < h then
          (y : SobolevSpace Ω p).grad x - (w : SobolevSpace Ω p).grad x else 0) := by
  obtain ⟨zt, hzt⟩ :=
    (exists_truncation h hh ((y - w : zeroTraceSubspace Ω p) : SobolevSpace Ω p)).exists
  have e : ((y - w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).value =
      (y : SobolevSpace Ω p).value - (w : SobolevSpace Ω p).value := rfl
  have e' : ((y - w : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
      (y : SobolevSpace Ω p).grad - (w : SobolevSpace Ω p).grad := rfl
  refine ⟨⟨zt, RR4_truncW_mem_zero h hh (y - w).2 hzt⟩, ?_, ?_⟩
  · filter_upwards [hzt.1, Lp.coeFn_sub (y : SobolevSpace Ω p).value
      (w : SobolevSpace Ω p).value] with x h1 h2
    change zt.value x = _
    rw [h1, e, h2, Pi.sub_apply]
  · filter_upwards [hzt.2, Lp.coeFn_sub (y : SobolevSpace Ω p).value
      (w : SobolevSpace Ω p).value, Lp.coeFn_sub (y : SobolevSpace Ω p).grad
      (w : SobolevSpace Ω p).grad] with x h1 h2 h3
    change zt.grad x = _
    rw [h1, e, e', h2, h3, Pi.sub_apply, Pi.sub_apply]

/-- The remainder of the defect estimate: `∫ a(x, D T_k u)·D T_h(v j - T_k u) → 0`. The tests
`T_h(v j - T_k u)` are bounded and their values converge in `Lᵖ` to `T_h(T_{k+h} u - T_k u)`,
which vanishes where `|u| < k`; so they converge weakly to an element whose gradient vanishes
a.e. there (vanishing of the weak gradient on null preimages), while `a(x, D T_k u) = a(x, 0) = 0`
a.e. where `|u| ≥ k`. -/
theorem RR4_defect_remainder {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k h : ℝ) (hk : 0 < k) (hh : 0 < h) (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)))
    (ℓG : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓG : ∀ y : zeroTraceSubspace Ω p, ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x)) = ℓG y)
    (z : ℕ → zeroTraceSubspace Ω p)
    (hzv : ∀ j, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (z j : SobolevSpace Ω p).value x =
      trunc h hh ((v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x))
    {B : ℝ} (hzb : ∀ j, ‖(z j : SobolevSpace Ω p).grad‖ ≤ B) :
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hkh : 0 < k + h := add_pos hk hh
  have hτb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |(W : SobolevSpace Ω p).value x| ≤ k := hW.mono fun x hx => RR4_abs_le_of_trunc hk hx
  -- pointwise limit of the values
  obtain ⟨τ', hτ'⟩ : ∃ τ' : (Fin n → ℝ) → ℝ, τ' = fun x =>
      (max (-((k + h : ℝ) : EReal)) (min ((k + h : ℝ) : EReal) (u x))).toReal := ⟨_, rfl⟩
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (z j : SobolevSpace Ω p).value x) atTop
        (𝓝 (trunc h hh (τ' x - (W : SobolevSpace Ω p).value x))) := by
    filter_upwards [hlim, ae_all_iff.2 hzv, hτb] with x hx hzx hb
    have h1 : Tendsto (fun j => trunc (k + h) hkh ((v j : SobolevSpace Ω p).value x)) atTop
        (𝓝 (τ' x)) := by
      rw [hτ']
      exact RR4_tendsto_trunc_pt (k + h) hkh hx
    have h2 := ((continuous_trunc h hh).tendsto _).comp
      (h1.sub_const ((W : SobolevSpace Ω p).value x))
    refine h2.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [hzx j]
    exact (RR4_trunc_sub_trunc hh hkh hb _).symm
  have hfm : AEStronglyMeasurable (fun x => trunc h hh (τ' x - (W : SobolevSpace Ω p).value x))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => Lp.aestronglyMeasurable (z j : SobolevSpace Ω p).value) hpt
  have hfL : MemLp (fun x => trunc h hh (τ' x - (W : SobolevSpace Ω p).value x))
      (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    MemLp.of_bound hfm h (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_trunc_le_height h hh _)
  have hhL : MemLp (fun _ : Fin n → ℝ => h) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ))) := memLp_const h
  have hzLp : Tendsto (fun j => (z j : SobolevSpace Ω p).value) atTop (𝓝 (hfL.toLp _)) := by
    refine tendsto_Lp_of_dominated _ _ (hhL.toLp _) ?_ ?_
    · filter_upwards [ae_all_iff.2 hzv, hfL.coeFn_toLp, hhL.coeFn_toLp] with x hzx h1 h2
      refine ⟨fun j => ?_, ?_⟩
      · rw [hzx j, h2, Real.norm_eq_abs]
        exact abs_trunc_le_height h hh _
      · rw [h1, h2, Real.norm_eq_abs]
        exact abs_trunc_le_height h hh _
    · filter_upwards [hpt, hfL.coeFn_toLp] with x hx h1
      rw [h1]
      exact hx
  have hzval : ∀ j, ‖(z j : SobolevSpace Ω p).value‖ ≤
      (measureUnivNNReal (volume.restrict (Ω : Set (Fin n → ℝ))) : ℝ) ^
        (ENNReal.ofReal p).toReal⁻¹ * h := by
    intro j
    refine Lp.norm_le_of_ae_bound hh.le ?_
    filter_upwards [hzv j] with x hx
    rw [hx, Real.norm_eq_abs]
    exact abs_trunc_le_height h hh _
  obtain ⟨z₀, hz₀v, hz₀⟩ := RR4_weak_of_value hp z
    (fun j => (RR4_norm_le_value_grad (z j)).trans (add_le_add (hzval j) (hzb j))) hzLp
  have hlimQ := hz₀ ℓG
  have e1 : (fun j => ℓG (z j)) = fun j => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) := funext fun j => (hℓG _).symm
  have e2 : ℓG z₀ = 0 := by
    rw [← hℓG z₀]
    refine integral_eq_zero_of_ae ?_
    have hz₀f : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        (z₀ : SobolevSpace Ω p).value x = trunc h hh (τ' x - (W : SobolevSpace Ω p).value x) := by
      rw [hz₀v]
      exact hfL.coeFn_toLp
    filter_upwards [hz₀f, hW, hτb, RR4_grad_zero_level (W : SobolevSpace Ω p) k,
      RR4_grad_zero_level (z₀ : SobolevSpace Ω p) 0, ha0] with x hzx hWx hb hW0 hz0' hsx
    rcases lt_or_eq_of_le hb with hlt | heq
    · -- `|T_k u| < k`: there `u = T_k u = T_{k+h} u`, so `D z₀ = 0`
      have hu := RR4_eq_of_trunc_lt hWx hlt
      have hτ'x : τ' x = (W : SobolevSpace Ω p).value x := by
        rw [hτ']
        dsimp only
        rw [hu, ← RR4_coe_trunc (k + h) hkh, EReal.toReal_coe,
          RR4_trunc_eq_self hkh (by linarith)]
      have hzero : (z₀ : SobolevSpace Ω p).grad x = 0 := by
        refine hz0' ?_
        rw [hzx, hτ'x, sub_self]
        simp [trunc, hh.le]
      rw [hzero]
      simpa using RR4_dot_zero_right _
    · -- `|T_k u| = k`: there `D W = 0` and `a(x, 0) = 0`
      rw [hW0 heq]
      simp only [WithLp.ofLp_zero]
      rw [hsx]
      exact RR4_dot_zero_left _
  rw [e1, e2] at hlimQ
  exact hlimQ

/-! ### The defect estimate -/

/-- Main estimate behind the a.e. convergence of `D T_k v j` (DMM, proof of Theorem 2.5):
testing the equation of `v j` with `T_h(v j - T_k u)` gives, for every `ε > 0` and all large
`j`, `∫_{|v j| < k, |v j - T_k u| < h} (a(x, D T_k v j) - a(x, D T_k u))·(D T_k v j - D T_k u)
≤ h M + ε`. The remainder `∫ a(x, D T_k u)·D T_h(v j - T_k u)` tends to `0` because
`T_h(v j - T_k u)` converges weakly to an element whose gradient vanishes where `|u| < k`, while
`a(x, D T_k u) = 0` where `|u| ≥ k`. -/
theorem RR4_defect_bound {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧ a x 0 = 0 ∧
      (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k h : ℝ) (hk : 0 < k) (hh : 0 < h) (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)))
    (Z Z' : ℕ → zeroTraceSubspace Ω p)
    (hZ : ∀ j, IsTruncationOf k hk (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p))
    (hZ' : ∀ j, IsTruncationOf (k + h) (add_pos hk hh) (v j : SobolevSpace Ω p)
      (Z' j : SobolevSpace Ω p))
    {C : ℝ} (hC : ∀ j, ‖Z' j‖ ≤ C) :
    ∀ η > 0, ∀ ε > 0, ∀ᶠ j in atTop,
      η * (volume.restrict (Ω : Set (Fin n → ℝ))).real
        {x | (|(v j : SobolevSpace Ω p).value x| < k ∧
            |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h) ∧
          η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))} ≤ h * M + ε := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hkh : 0 < k + h := add_pos hk hh
  have hτb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |(W : SobolevSpace Ω p).value x| ≤ k := hW.mono fun x hx => RR4_abs_le_of_trunc hk hx
  -- the flux of `T_k u` and its functional
  obtain ⟨hGm, hGL⟩ := RR4_flux_memLp hp ha hc₁ ha₁
    (hstr.mono fun x hx => ⟨hx.1, hx.2.2.2⟩) (W : SobolevSpace Ω p).grad
  obtain ⟨ℓG, hℓG⟩ := exists_dual_of_vectorField hp _ hGm hGL
  -- the tests `z j = T_h(v j - W)`
  choose z hzv hzg using fun j => RR4_trunc_sub h hh (v j) W
  -- the gradient bound `‖D z j‖ ≤ C + ‖D W‖`
  have hzgb : ∀ j, ‖(z j : SobolevSpace Ω p).grad‖ ≤ C + ‖(W : SobolevSpace Ω p).grad‖ := by
    intro j
    have h1 : ‖(z j : SobolevSpace Ω p).grad‖ ≤
        ‖(Z' j : SobolevSpace Ω p).grad - (W : SobolevSpace Ω p).grad‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hzg j, (hZ' j).2, hτb, Lp.coeFn_sub (Z' j : SobolevSpace Ω p).grad
        (W : SobolevSpace Ω p).grad] with x hx hx' hb hs
      rw [hx, hs, Pi.sub_apply, hx']
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have := abs_sub_abs_le_abs_sub ((v j : SobolevSpace Ω p).value x)
          ((W : SobolevSpace Ω p).value x)
        linarith
      · simp
      · simp
    have h2 : ‖(Z' j : SobolevSpace Ω p).grad‖ ≤ ‖Z' j‖ :=
      WithLp.norm_snd_le _ ((Z' j : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
        (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
          Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (Fin n → ℝ)))))
    linarith [norm_sub_le (Z' j : SobolevSpace Ω p).grad (W : SobolevSpace Ω p).grad, hC j]
  -- the remainder `Q j = ∫ a(x, D W)·D z j` tends to `0`
  have hQ := RR4_defect_remainder hΩ hp (hstr.mono fun x hx => hx.2.1) u v hlim k h hk hh W hW
    ℓG (fun y => (hℓG y).2) z hzv hzgb
  -- the flux term
  have hFb : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (F j x) (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) ≤
      (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
        (C + ‖(W : SobolevSpace Ω p).grad‖) := by
    intro j
    have hH := (RR4_holder hp (hFc j).aestronglyMeasurable (hFm j)
      (z j : SobolevSpace Ω p).grad).2
    refine (le_abs_self _).trans (hH.trans (mul_le_mul_of_nonneg_left (hzgb j) ?_))
    exact Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _) _
  -- the error terms tend to `0`
  have hErr : Tendsto (fun j =>
      (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
        (C + ‖(W : SobolevSpace Ω p).grad‖) -
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))) atTop (𝓝 0) := by
    have := (hFN.mul_const (C + ‖(W : SobolevSpace Ω p).grad‖)).sub hQ
    simpa using this
  intro η hη ε hε
  filter_upwards [hErr.eventually (gt_mem_nhds hε)] with j hj
  obtain ⟨i1, i2, i3, heq⟩ := hv j (z j)
  have hQi := (hℓG (z j)).1
  -- the `g` term
  have hgz : ∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z j : SobolevSpace Ω p).value x ≤ h * M := by
    have hb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        ‖g j x * (z j : SobolevSpace Ω p).value x‖ ≤ h * |g j x| := by
      filter_upwards [hzv j] with x hzx
      rw [hzx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm h]
      exact mul_le_mul_of_nonneg_left (abs_trunc_le_height h hh _) (abs_nonneg _)
    calc ∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z j : SobolevSpace Ω p).value x
        ≤ ‖∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z j : SobolevSpace Ω p).value x‖ :=
          Real.le_norm_self _
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), h * |g j x| :=
          norm_integral_le_of_norm_le ((hgi j).abs.const_mul h) hb
      _ = h * ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| := integral_const_mul _ _
      _ ≤ h * M := mul_le_mul_of_nonneg_left (hM j) hh.le
  -- comparison with the tested defect `Φ`, and Markov's inequality
  have hpw : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      0 ≤ (if |(v j : SobolevSpace Ω p).value x| < k ∧
          |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h then
        dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((W : SobolevSpace Ω p).grad x)) else 0) ∧
      (if |(v j : SobolevSpace Ω p).value x| < k ∧
          |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h then
        dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((W : SobolevSpace Ω p).grad x)) else 0) ≤
        dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) -
          dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hstr, hzg j, (hZ j).2] with x hx hzx hZx
    refine ⟨?_, ?_⟩
    · split_ifs
      · exact RR4_defect_nonneg hx.2.2.1 _ _
      · exact le_rfl
    · rw [← RR4_dot_sub_left]
      exact RR4_defect_pointwise hx.2.2.1 hZx hzx
  have hΦint := i1.sub hQi
  have hΦ0 : 0 ≤ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x =>
      dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) -
        dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) :=
    hpw.mono fun x hx => hx.1.trans hx.2
  have hΦle : ∫ x in (Ω : Set (Fin n → ℝ)),
      (dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x)) -
        dot (a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))) ≤ h * M + ε := by
    rw [integral_sub i1 hQi, heq]
    linarith [hFb j]
  have hmk := mul_meas_ge_le_integral_of_nonneg hΦ0 hΦint η
  refine le_trans ?_ (hmk.trans hΦle)
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae ?_)) hη.le
  filter_upwards [hpw] with x hx hxS
  obtain ⟨hS, hηx⟩ := hxS
  rw [ite_eq_left_of_eq_true _ _ (eq_true hS)] at hx
  exact hηx.trans hx.2

/-- Pointwise case split for the defect of `T_k v` against `D W`. -/
theorem RR4_defect_cases {A : (Fin n → ℝ) → (Fin n → ℝ)} (hA0 : A 0 = 0)
    {k h η t τ zv : ℝ} (hk : 0 < k) {dZ dv dW : EuclideanSpace ℝ (Fin n)} (hη : 0 < η)
    (hzv : zv = trunc k hk t) (hZ : dZ = if |t| < k then dv else 0)
    (hd : η ≤ dot (A (WithLp.ofLp dZ) - A (WithLp.ofLp dW)) (WithLp.ofLp dZ - WithLp.ofLp dW)) :
    ((|t| < k ∧ |t - τ| < h) ∧
        η ≤ dot (A (WithLp.ofLp dZ) - A (WithLp.ofLp dW)) (WithLp.ofLp dZ - WithLp.ofLp dW)) ∨
      h ≤ |zv - τ| ∨ (k ≤ |t| ∧ dW ≠ 0) := by
  by_cases ht : |t| < k
  · by_cases hτ : |t - τ| < h
    · exact Or.inl ⟨⟨ht, hτ⟩, hd⟩
    · refine Or.inr (Or.inl ?_)
      rw [hzv, RR4_trunc_eq_self hk ht.le]
      exact not_lt.1 hτ
  · refine Or.inr (Or.inr ⟨not_lt.1 ht, fun hW0 => ?_⟩)
    rw [hZ, hW0] at hd
    simp only [ht, ↓reduceIte, WithLp.ofLp_zero, hA0, sub_self, RR4_dot_zero_right] at hd
    linarith

/-- The defect `(a(x, D T_k v j) - a(x, D T_k u))·(D T_k v j - D T_k u)` tends to `0` in measure
(DMM, proof of Theorem 2.5). Split `{η ≤ defect}` into the part controlled by
`RR4_defect_bound` (measure `≤ (h M + ε)/η`), the part where `|T_k v j - T_k u| ≥ h` (measure
`→ 0`, a.e. convergence), and the part where `|v j| ≥ k` and `D T_k u ≠ 0` (measure `→ 0`: there
`|u| < k`, so eventually `|v j| < k`). -/
theorem RR4_defect_measure {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k : ℝ) (hk : 0 < k) (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)))
    (Z : ℕ → zeroTraceSubspace Ω p)
    (hZ : ∀ j, IsTruncationOf k hk (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p)) :
    ∀ η > 0, Tendsto (fun j => (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))}) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  intro η hη
  have hM0 : 0 ≤ M := (integral_nonneg fun x => abs_nonneg _).trans (hM 0)
  have hτb : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |(W : SobolevSpace Ω p).value x| ≤ k := hW.mono fun x hx => RR4_abs_le_of_trunc hk hx
  -- the second exceptional set: `|T_k v j - T_k u| ≥ h`
  have hA2 : ∀ h > 0, Tendsto (fun j => (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | h ≤ |(Z j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x|}) atTop
        (𝓝 0) := by
    intro h hh
    refine RR4_measureReal_tendsto_zero _ (fun j => nullMeasurableSet_le
      aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable (Z j : SobolevSpace Ω p).value).aemeasurable.sub
          (Lp.aestronglyMeasurable (W : SobolevSpace Ω p).value).aemeasurable))) ?_
    filter_upwards [hlim, hW, ae_all_iff.2 fun j => (hZ j).1] with x hx hWx hZx
    have h1 := RR4_tendsto_trunc_pt k hk hx
    rw [← hWx, EReal.toReal_coe] at h1
    have h2 : Tendsto (fun j => |(Z j : SobolevSpace Ω p).value x -
        (W : SobolevSpace Ω p).value x|) atTop (𝓝 0) := by
      have := ((continuous_abs.tendsto _).comp (h1.sub_const ((W : SobolevSpace Ω p).value x)))
      rw [sub_self, abs_zero] at this
      refine this.congr fun j => ?_
      simp only [Function.comp_apply]
      rw [hZx j]
    filter_upwards [h2.eventually (gt_mem_nhds hh)] with j hj
    exact not_le.2 hj
  -- the third exceptional set: `|v j| ≥ k` where `D T_k u ≠ 0`
  have hA3 : Tendsto (fun j => (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | k ≤ |(v j : SobolevSpace Ω p).value x| ∧ (W : SobolevSpace Ω p).grad x ≠ 0}) atTop
        (𝓝 0) := by
    refine RR4_measureReal_tendsto_zero _ (fun j =>
      show NullMeasurableSet ({x | k ≤ |(v j : SobolevSpace Ω p).value x|} ∩
        ((fun x => (W : SobolevSpace Ω p).grad x) ⁻¹' {0}ᶜ)) _ from
      (nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (v j : SobolevSpace Ω p).value).aemeasurable)).inter
        ((Lp.aestronglyMeasurable (W : SobolevSpace Ω p).grad).aemeasurable.nullMeasurable
          (measurableSet_singleton 0).compl)) ?_
    · filter_upwards [hlim, hW, hτb, RR4_grad_zero_level (W : SobolevSpace Ω p) k] with x hx hWx hb
        hW0
      by_cases hg : (W : SobolevSpace Ω p).grad x = 0
      · exact Eventually.of_forall fun j hj => hj.2 hg
      · have hlt : |(W : SobolevSpace Ω p).value x| < k :=
          lt_of_le_of_ne hb fun heq => hg (hW0 heq)
        have hu := RR4_eq_of_trunc_lt hWx hlt
        rw [hu] at hx
        have h1 := (continuous_abs.tendsto _).comp (EReal.tendsto_coe.1 hx)
        filter_upwards [h1.eventually (gt_mem_nhds hlt)] with j hj hjA
        exact not_le.2 hj hjA.1
  -- the controlled part, for a small strip width
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun j => hb.trans_le measureReal_nonneg,
    fun δ hδ => ?_⟩
  set h : ℝ := δ * η / (4 * (M + 1)) with hhdef
  have hh : 0 < h := by positivity
  have hkh : 0 < k + h := add_pos hk hh
  obtain ⟨T', -, C, hC⟩ := RR4_trunc_limit hΩ hp a hc₀ ha₀
    (hstr.mono fun x hx => ⟨hx.1, fun ξ => (hx.2.2.2.2 ξ).1⟩) u v g F hgi hM hFm hv hlim
    (k + h) hkh
  choose z' hz' using fun j => (exists_truncation (k + h) hkh (v j : SobolevSpace Ω p)).exists
  let Z' : ℕ → zeroTraceSubspace Ω p := fun j => ⟨z' j, RR4_truncW_mem_zero _ hkh (v j).2 (hz' j)⟩
  have hD1 := RR4_defect_bound hΩ hp ha hc₁ ha₁
    (hstr.mono fun x hx => ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩)
    u v g F hgi hM hFc (fun j => (hFm j).1) hFN hv hlim k h hk hh W hW Z Z' hZ hz'
    (hC Z' hz').1 η hη (δ * η / 4) (by positivity)
  have hhM : h * M ≤ δ * η / 4 := by
    rw [hhdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : δ * η * M * 4 ≤ δ * η * (4 * (M + 1)) := by
      have := mul_pos hδ hη
      nlinarith
    linarith
  filter_upwards [hD1, (hA2 h hh).eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
    hA3.eventually (gt_mem_nhds (by positivity : 0 < δ / 4))] with j h1 h2 h3
  -- the inclusion
  have hsub : {x | η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))} ≤ᵐ[volume.restrict
        (Ω : Set (Fin n → ℝ))]
      ({x | (|(v j : SobolevSpace Ω p).value x| < k ∧
            |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h) ∧
          η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))} ∪
        {x | h ≤ |(Z j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x|}) ∪
        {x | k ≤ |(v j : SobolevSpace Ω p).value x| ∧ (W : SobolevSpace Ω p).grad x ≠ 0} := by
    filter_upwards [hstr, (hZ j).1, (hZ j).2] with x hx hzv hzg hxd
    rcases RR4_defect_cases hx.2.2.1 hk hη hzv hzg hxd with h' | h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'
  have hle := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hu1 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    ({x | (|(v j : SobolevSpace Ω p).value x| < k ∧
            |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h) ∧
          η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))} ∪
        {x | h ≤ |(Z j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x|})
    {x | k ≤ |(v j : SobolevSpace Ω p).value x| ∧ (W : SobolevSpace Ω p).grad x ≠ 0}
  have hu2 := measureReal_union_le (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
    {x | (|(v j : SobolevSpace Ω p).value x| < k ∧
            |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h) ∧
          η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))}
    {x | h ≤ |(Z j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x|}
  have hS1 : (volume.restrict (Ω : Set (Fin n → ℝ))).real
      {x | (|(v j : SobolevSpace Ω p).value x| < k ∧
            |(v j : SobolevSpace Ω p).value x - (W : SobolevSpace Ω p).value x| < h) ∧
          η ≤ dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
              a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
              WithLp.ofLp ((W : SobolevSpace Ω p).grad x))} ≤ δ / 2 := by
    rw [← mul_le_mul_iff_of_pos_left hη]
    linarith
  rw [← measureReal_def, ← measureReal_def] at hle
  linarith [hle, hu1, hu2]

/-- Gradients of truncations converge a.e. along a further subsequence of every subsequence
(DMM, Theorem 2.5): the defect tends to `0` in measure (`RR4_defect_measure`), a subsequence tends
to `0` a.e., and a vanishing defect forces convergence (`RR4_tendsto_of_defect`). -/
theorem RR4_grad_ae_subseq {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (u : (Fin n → ℝ) → EReal) (v : ℕ → zeroTraceSubspace Ω p)
    (g : ℕ → (Fin n → ℝ) → ℝ) (F : ℕ → (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : ∀ j, Integrable (g j) (volume.restrict (Ω : Set (Fin n → ℝ))))
    {M : ℝ} (hM : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), |g j x| ≤ M)
    (hFc : ∀ j, Continuous (F j))
    (hFm : ∀ j, MemLp (fun x => len (F j x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1)) ≤ 1)
    (hFN : Tendsto (fun j => (∫ x in (Ω : Set (Fin n → ℝ)), len (F j x) ^ (p / (p - 1))) ^
      (1 / (p / (p - 1)))) atTop (𝓝 0))
    (hv : ∀ j, ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g j x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((v j : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g j x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (F j x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (hlim : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun j => (((v j : SobolevSpace Ω p).value x : ℝ) : EReal)) atTop (𝓝 (u x)))
    (k : ℝ) (hk : 0 < k) (W : zeroTraceSubspace Ω p)
    (hW : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (((W : SobolevSpace Ω p).value x : ℝ) : EReal) =
        max (-((k : ℝ) : EReal)) (min ((k : ℝ) : EReal) (u x)))
    (Z : ℕ → zeroTraceSubspace Ω p)
    (hZ : ∀ j, IsTruncationOf k hk (v j : SobolevSpace Ω p) (Z j : SobolevSpace Ω p))
    (ns : ℕ → ℕ) (hns : StrictMono ns) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      Tendsto (fun i => (Z (ns (ψ i)) : SobolevSpace Ω p).grad x) atTop
        (𝓝 ((W : SobolevSpace Ω p).grad x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hm := RR4_defect_measure hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr u v g F hgi hM hFc hFm hFN hv hlim
    k hk W hW Z hZ
  -- the defect tends to `0` in measure
  have hTM : TendstoInMeasure (volume.restrict (Ω : Set (Fin n → ℝ)))
      (fun j x => dot (a x (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((Z j : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((W : SobolevSpace Ω p).grad x))) atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_norm]
    intro η hη
    have h1 := ENNReal.tendsto_ofReal (hm η hη)
    rw [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun j => ?_
    simp only
    rw [ofReal_measureReal (measure_ne_top _ _)]
    refine measure_mono_ae ?_
    filter_upwards [hstr] with x hx hxη
    simp only [sub_zero, Real.norm_eq_abs] at hxη ⊢
    rwa [abs_of_nonneg (RR4_defect_nonneg hx.2.2.2.1 _ _)] at hxη
  obtain ⟨ψ, hψ, hae⟩ := (hTM.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨K₁, K₂, -, -, hlow⟩ := exists_fluxDefect_lower_bound hp hc₀ hc₁
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hae, hstr, ha.2] with x hx hsx hcx
  refine RR4_tendsto_of_defect (a x) hcx hsx.2.2.2.1 hp.le (by positivity : 0 < c₀ / 2)
    ((W : SobolevSpace Ω p).grad x) (B := 2 * a₀ x +
      K₁ * len (WithLp.ofLp ((W : SobolevSpace Ω p).grad x)) ^ p + K₂ * a₁ x ^ (p / (p - 1)))
    (fun w => ?_) _ hx
  rw [norm_ofLp_eq_len]
  exact hlow (a x) (a₀ x) (a₁ x) hsx.1 hsx.2.1 hsx.2.2.2.2 _ _

end PLaplace.Testing
