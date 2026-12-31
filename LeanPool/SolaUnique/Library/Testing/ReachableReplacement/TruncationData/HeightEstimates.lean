/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Testing.ReachableReplacement.TruncationData.FluxLimits

/-!
# Strip and band estimates at a fixed height

Control the limiting level functional with strip tests, then bound its
flux and total variation using the corresponding band.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Testing

variable {n : ℕ}

/-- The strip term of the level estimate: `∫_{k-τ ≤ |w| < k+τ} |a(x, D w)·D w| ≤
2 τ ∫|g| + N(F) (‖D T_{k+τ} w‖ + ‖D T_{k-τ} w‖) + 2 ∫_{band} a₀` (`RR4_strip_energy` and
`|a(ξ)·ξ| ≤ a(ξ)·ξ + 2 a₀`). -/
theorem RR4_level_strip {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (w : zeroTraceSubspace Ω p) (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ)))) (hFc : Continuous F)
    (hFm : MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (heq : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (k τ : ℝ) (hkt : τ < k) (hk' : 0 < k + τ) (hτ : 0 ≤ τ)
    (Z' Zm : SobolevSpace Ω p)
    (hZ' : IsTruncationOf (k + τ) hk' (w : SobolevSpace Ω p) Z')
    (hZm : IsTruncationOf (k - τ) (sub_pos.2 hkt) (w : SobolevSpace Ω p) Zm) :
    ∫ x in (Ω : Set (Fin n → ℝ)), {x | k - τ ≤ |(w : SobolevSpace Ω p).value x| ∧
        |(w : SobolevSpace Ω p).value x| < k + τ}.indicator (fun x =>
      |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x ≤
      2 * τ * (∫ x in (Ω : Set (Fin n → ℝ)), |g x|) +
        (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          (‖Z'.grad‖ + ‖Zm.grad‖) +
        2 * ∫ x in (Ω : Set (Fin n → ℝ)), {x | k - τ ≤ |(w : SobolevSpace Ω p).value x| ∧
          |(w : SobolevSpace Ω p).value x| < k + τ}.indicator a₀ x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  set N := (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
    with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg (integral_nonneg fun x => by
    have := len_nonneg (F x); positivity) _
  set S := {x | k - τ ≤ |(w : SobolevSpace Ω p).value x| ∧
    |(w : SobolevSpace Ω p).value x| < k + τ} with hSdef
  have hwm : AEMeasurable (fun x => |(w : SobolevSpace Ω p).value x|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_abs.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
  have hSm : NullMeasurableSet S (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    show NullMeasurableSet ({x | k - τ ≤ |(w : SobolevSpace Ω p).value x|} ∩
      {x | |(w : SobolevSpace Ω p).value x| < k + τ}) _ from
    (nullMeasurableSet_le aemeasurable_const hwm).inter (nullMeasurableSet_lt hwm
        aemeasurable_const)
  have hwA := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (w : SobolevSpace Ω p).grad
  have hdwi := (RR4_holder hp hwA.1 hwA.2 (w : SobolevSpace Ω p).grad).1
  have hpt2 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), S.indicator (fun x =>
      |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x ≤
      S.indicator (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) x + 2 * S.indicator a₀ x := by
    filter_upwards [hstr] with x hx
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS]
      exact RR4_abs_dot_self_le hc₀ (len_nonneg _) hx.1 ((hx.2.2.2.2 _).1)
    · simp only [Set.indicator_of_notMem hxS, mul_zero, add_zero, le_refl]
  have hmono := integral_mono_ae (hdwi.abs.indicator₀ hSm)
    ((hdwi.indicator₀ hSm).add ((ha₀.indicator₀ hSm).const_mul 2)) hpt2
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hdwi.indicator₀ hSm) ((ha₀.indicator₀ hSm).const_mul 2),
    integral_const_mul] at hmono
  obtain ⟨Y, hY⟩ : ∃ Y : zeroTraceSubspace Ω p, (Y : SobolevSpace Ω p) = Z' - Zm :=
    ⟨⟨Z', RR4_truncW_mem_zero _ hk' w.property hZ'⟩ -
        ⟨Zm, RR4_truncW_mem_zero _ (sub_pos.2 hkt) w.property hZm⟩,
      rfl⟩
  obtain ⟨j1, j2, j3, je⟩ := heq Y
  rw [hY] at j1 j2 je
  have hse := RR4_strip_energy (z := Zm) (z' := Z') a (sub_pos.2 hkt) hk'
    (by linarith) hZm hZ' g F hgi j1 j2 je
  have hind : ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
      dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) x =
      ∫ x in (Ω : Set (Fin n → ℝ)),
        (if k - τ ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + τ then
          dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) else 0) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator_apply, hSdef, Set.mem_ofPred_eq]
  have hFs : ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((Z' - Zm).grad x)) ≤
      N * (‖Z'.grad‖ + ‖Zm.grad‖) := by
    refine (le_abs_self _).trans ((RR4_holder hp hFc.aestronglyMeasurable hFm _).2.trans
      (mul_le_mul_of_nonneg_left ?_ hN0))
    exact norm_sub_le _ _
  have h2τ : k + τ - (k - τ) = 2 * τ := by ring
  rw [h2τ] at hse
  linarith

/-- `‖D T_k(w + t φ)‖ₚ ≤ ‖D T_{k+τ} w‖ₚ + t ‖∇φ‖ₚ` for `τ = t sup |φ|`. -/
theorem RR4_shift_grad_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (k : ℝ) (t : ℝ) (ht : 0 < t) (w zφ : zeroTraceSubspace Ω p)
    {φ : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : ∀ x, |φ x| ≤ L) (hk' : 0 < k + t * L)
    (P : zeroTraceSubspace Ω p)
    (hPg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (P : SobolevSpace Ω p).grad x =
        if |(w : SobolevSpace Ω p).value x + t * (zφ : SobolevSpace Ω p).value x| < k then
          (w : SobolevSpace Ω p).grad x + t • (zφ : SobolevSpace Ω p).grad x else 0)
    (Z' : SobolevSpace Ω p) (hZ' : IsTruncationOf (k + t * L) hk' (w : SobolevSpace Ω p) Z')
    (hzv : ⇑(zφ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
    ‖(P : SobolevSpace Ω p).grad‖ ≤ ‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ := by
  refine RR4_Lp_norm_le_add _ _ _ ht.le ?_
  filter_upwards [hPg, hZ'.2, hzv] with x h1 h2 h3
  rw [h1, h2]
  by_cases hA : |(w : SobolevSpace Ω p).value x + t * (zφ : SobolevSpace Ω p).value x| < k
  · have hB : |(w : SobolevSpace Ω p).value x| < k + t * L := by
      have h4 := abs_sub ((w : SobolevSpace Ω p).value x +
        t * (zφ : SobolevSpace Ω p).value x) (t * (zφ : SobolevSpace Ω p).value x)
      rw [add_sub_cancel_right] at h4
      have h5 : |t * (zφ : SobolevSpace Ω p).value x| ≤ t * L := by
        rw [abs_mul, abs_of_pos ht, h3]
        exact mul_le_mul_of_nonneg_left (hL x) ht.le
      linarith
    rw [RR4_ite_pos hA, RR4_ite_pos hB]
    calc ‖(w : SobolevSpace Ω p).grad x + t • (zφ : SobolevSpace Ω p).grad x‖
        ≤ ‖(w : SobolevSpace Ω p).grad x‖ + ‖t • (zφ : SobolevSpace Ω p).grad x‖ :=
          norm_add_le _ _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  · rw [RR4_ite_neg hA, norm_zero]
    positivity

/-- The pointwise level inequality for the shifted test `y = T_k(w + t φ) - T_k w`. -/
theorem RR4_level_ae {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (k : ℝ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) (w zφ : zeroTraceSubspace Ω p)
    {φ : (Fin n → ℝ) → ℝ} {L L' : ℝ} (hL : ∀ x, |φ x| ≤ L)
    (hL' : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L')
    (hzv : ⇑(zφ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hzg : (fun x => WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1))
    (P : zeroTraceSubspace Ω p)
    (hPg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (P : SobolevSpace Ω p).grad x =
        if |(w : SobolevSpace Ω p).value x + t * (zφ : SobolevSpace Ω p).value x| < k then
          (w : SobolevSpace Ω p).grad x + t • (zφ : SobolevSpace Ω p).grad x else 0)
    (Z : SobolevSpace Ω p) (hZ : IsTruncationOf k hk (w : SobolevSpace Ω p) Z)
    (y : zeroTraceSubspace Ω p)
    (hygrad : (y : SobolevSpace Ω p).grad = (P : SobolevSpace Ω p).grad - Z.grad) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ‖dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((y : SobolevSpace Ω p).grad x)) -
        t * dot (a x (WithLp.ofLp (Z.grad x))) (fun i => fderiv ℝ φ x (Pi.single i 1))‖ ≤
      {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
          |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
        (fun x => |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))| +
        t * (L' * len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))) x := by
  have hyg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((y : SobolevSpace Ω p).grad x) =
        (if |(w : SobolevSpace Ω p).value x + t * φ x| < k then
          WithLp.ofLp ((w : SobolevSpace Ω p).grad x) + t • (fun i => fderiv ℝ φ x (Pi.single i 1))
          else 0) -
        (if |(w : SobolevSpace Ω p).value x| < k then
          WithLp.ofLp ((w : SobolevSpace Ω p).grad x) else 0) := by
    rw [hygrad]
    filter_upwards [Lp.coeFn_sub (P : SobolevSpace Ω p).grad Z.grad, hPg, hZ.2, hzv, hzg] with
      x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, WithLp.ofLp_sub, h2, h3, h4]
    congr 1
    · split_ifs
      · rw [WithLp.ofLp_add, WithLp.ofLp_smul, h5]
      · rfl
    · split_ifs <;> rfl
  filter_upwards [hyg, hZ.2, ha0] with x hx hZx hsx
  have hZx' : WithLp.ofLp (Z.grad x) = if |(w : SobolevSpace Ω p).value x| < k then
      WithLp.ofLp ((w : SobolevSpace Ω p).grad x) else 0 := by
    rw [hZx]
    split_ifs <;> rfl
  rw [hx, hZx', Real.norm_eq_abs]
  have hlp := RR4_level_pointwise hsx ht (hL x) (wv := (w : SobolevSpace Ω p).value x)
    (k := k) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
    (fun i => fderiv ℝ φ x (Pi.single i 1))
  have hdφ : |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      L' * len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) := by
    calc |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (fun i => fderiv ℝ φ x (Pi.single i 1))|
        ≤ len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) *
          len (fun i => fderiv ℝ φ x (Pi.single i 1)) := abs_dot_le _ _
      _ ≤ len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) * L' :=
          mul_le_mul_of_nonneg_left (hL' x) (len_nonneg _)
      _ = _ := mul_comm _ _
  by_cases hxS : x ∈ {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
      |(w : SobolevSpace Ω p).value x| < k + t * L}
  · have hxS' : (w : SobolevSpace Ω p).value x ∈
        {s : ℝ | k - t * L ≤ |s| ∧ |s| < k + t * L} := hxS
    rw [Set.indicator_of_mem hxS'] at hlp
    rw [Set.indicator_of_mem hxS]
    have := mul_le_mul_of_nonneg_left hdφ ht.le
    linarith
  · have hxS' : (w : SobolevSpace Ω p).value x ∉
        {s : ℝ | k - t * L ≤ |s| ∧ |s| < k + t * L} := hxS
    rw [Set.indicator_of_notMem hxS'] at hlp
    rw [Set.indicator_of_notMem hxS]
    exact hlp

/-- The level estimate for one solution (route steps 3 and 4): testing
`-div a(x, D w) = g - div F` with `T_k(w + t φ) - T_k(w)` and with the strip
`T_{k+τ} w - T_{k-τ} w`, `τ = t sup |φ|`, gives
`t |∫ a(x, D T_k w)·∇φ| ≤ 3 τ ∫|g| + N(F) (2‖D T_{k+τ} w‖ + t ‖∇φ‖ₚ + ‖D T_k w‖ + ‖D T_{k-τ} w‖)
  + 2 ∫_{band} a₀ + t sup|∇φ| ∫_{band} |a(x, D w)|`, with the band `{k - τ ≤ |w| < k + τ}`. -/
theorem RR4_level_estimate {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (w : zeroTraceSubspace Ω p) (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ)))) (hFc : Continuous F)
    (hFm : MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (heq : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    (φ : (Fin n → ℝ) → ℝ) (zφ : zeroTraceSubspace Ω p)
    (hzv : ⇑(zφ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hzg : (fun x => WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hΦm : AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    {L L' : ℝ} (hL : ∀ x, |φ x| ≤ L) (hL' : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L')
    (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (hkt : t * L < k) (hk' : 0 < k + t * L)
    (Z Z' Zm : SobolevSpace Ω p) (hZ : IsTruncationOf k hk (w : SobolevSpace Ω p) Z)
    (hZ' : IsTruncationOf (k + t * L) hk' (w : SobolevSpace Ω p) Z')
    (hZm : IsTruncationOf (k - t * L) (sub_pos.2 hkt) (w : SobolevSpace Ω p) Zm) :
    t * |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      3 * (t * L) * (∫ x in (Ω : Set (Fin n → ℝ)), |g x|) +
        (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          (2 * ‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖ + ‖Zm.grad‖) +
        2 * (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator a₀ x) +
        t * L' * (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))) x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hτ0 : 0 ≤ t * L := mul_nonneg ht.le hL0
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  set N := (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
    with hN
  have hN0 : 0 ≤ N := Real.rpow_nonneg (integral_nonneg fun x => by
    have := len_nonneg (F x); positivity) _
  set S := {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
    |(w : SobolevSpace Ω p).value x| < k + t * L} with hSdef
  have hwm : AEMeasurable (fun x => |(w : SobolevSpace Ω p).value x|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_abs.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
  have hSm : NullMeasurableSet S (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    show NullMeasurableSet ({x | k - t * L ≤ |(w : SobolevSpace Ω p).value x|} ∩
      {x | |(w : SobolevSpace Ω p).value x| < k + t * L}) _ from
    (nullMeasurableSet_le aemeasurable_const hwm).inter (nullMeasurableSet_lt hwm
        aemeasurable_const)
  -- the elements of `W^{1,p}_0(Ω)`
  obtain ⟨P, hPv, hPg⟩ := RR4_trunc_shift k hk t w zφ
  obtain ⟨y, hyval, hygrad⟩ : ∃ y : zeroTraceSubspace Ω p,
      (y : SobolevSpace Ω p).value = (P : SobolevSpace Ω p).value - Z.value ∧
      (y : SobolevSpace Ω p).grad = (P : SobolevSpace Ω p).grad - Z.grad :=
    ⟨P - ⟨Z, RR4_truncW_mem_zero k hk w.property hZ⟩, rfl, rfl⟩
  -- the fluxes
  have hwA := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (w : SobolevSpace Ω p).grad
  have hZA := RR4_flux_memLp hp ha hc₁ ha₁ hgrow Z.grad
  -- the shifted test `y = T_k(w + t φ) - T_k w`
  obtain ⟨i1, i2, i3, e⟩ := heq y
  have hyv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (y : SobolevSpace Ω p).value x =
        trunc k hk ((w : SobolevSpace Ω p).value x + t * φ x) -
          trunc k hk ((w : SobolevSpace Ω p).value x) := by
    rw [hyval]
    filter_upwards [Lp.coeFn_sub (P : SobolevSpace Ω p).value Z.value, hPv, hZ.1, hzv] with
      x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]
  -- pointwise level inequality
  have hpt := RR4_level_ae (hstr.mono fun x hx => hx.2.2.1) k hk t ht w zφ hL hL' hzv hzg P hPg
    Z hZ y hygrad
  -- integrability of the pieces
  have hI2 : Integrable (fun x => dot (a x (WithLp.ofLp (Z.grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1))) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    RR4_integrable_dot_bdd hΩ hp hZA.1 hZA.2 hΦm (Eventually.of_forall hL')
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  have hwwi : Integrable (fun x => |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
      (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (RR4_holder hp hwA.1 hwA.2 (w : SobolevSpace Ω p).grad).1.abs
  have hlenA : Integrable (fun x => len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hwA.2.integrable hq1
  have hbdi : Integrable (S.indicator (fun x =>
      |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))| +
        t * (L' * len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (hwwi.add ((hlenA.const_mul L').const_mul t)).indicator₀ hSm
  -- `|∫ a(Dw)·Dy - t ∫ a(DZ)·∇φ| ≤ ∫_S (|a(Dw)·Dw| + t L' |a(Dw)|)`
  have hdiff : |(∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω
      p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))) -
      t * ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
        |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))| +
        t * (L' * len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))) x := by
    rw [← integral_const_mul, ← integral_sub i1 (hI2.const_mul t), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hbdi hpt
  have hsplit : ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
        |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))| +
        t * (L' * len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))) x =
      (∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
        |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x) +
      t * L' * ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
        len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))) x := by
    rw [mul_assoc, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hwwi.indicator₀ hSm)
        (((hlenA.indicator₀ hSm).const_mul L').const_mul t)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]
  -- the load term
  have hgy : |∫ x in (Ω : Set (Fin n → ℝ)),
      g x * (y : SobolevSpace Ω p).value x| ≤
      t * L * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hgi.abs).const_mul _) ?_
    filter_upwards [hyv] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (t * L)]
    refine mul_le_mul_of_nonneg_left ((RR4_trunc_lip k hk _ _).trans ?_) (abs_nonneg _)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hL x) ht.le
  -- the flux term of the shifted test
  have hFy : |∫ x in (Ω : Set (Fin n → ℝ)),
      dot (F x) (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))| ≤
      N * (‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖) := by
    refine (RR4_holder hp hFc.aestronglyMeasurable hFm _).2.trans
      (mul_le_mul_of_nonneg_left ?_ hN0)
    have hPn := RR4_shift_grad_le k t ht w zφ hL hk' P hPg Z' hZ' hzv
    rw [hygrad]
    exact (norm_sub_le _ _).trans (by linarith)
  -- the strip term
  have hstrip := RR4_level_strip hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr w g F hgi hFc hFm heq k (t * L)
    hkt hk' hτ0 Z' Zm hZ' hZm
  -- assembly
  have hI1 : |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
      (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))| ≤
      t * L * (∫ x in (Ω : Set (Fin n → ℝ)), |g x|) +
        N * (‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖) := by
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hgy hFy)
  have htI : t * |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))| +
      |(∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))) -
      t * ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
    have := abs_sub_abs_le_abs_sub
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x)))
      (t * ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)))
    rw [abs_sub_comm] at this
    linarith [abs_sub_abs_le_abs_sub
      (t * ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x))),
      abs_sub_comm (t * ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((y : SobolevSpace Ω p).grad x)))]
  rw [hsplit] at hdiff
  rw [← hSdef, ← hN] at hstrip
  have hNd1 : N * (‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖) +
      N * (‖Z'.grad‖ + ‖Zm.grad‖) =
      N * (2 * ‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖ + ‖Zm.grad‖) := by ring
  linarith [hdiff, hI1, htI, hstrip, hNd1]

/-- The band integral of the flux, `∫_{band} |a(x, D w)| ≤ c₁ ((∫_{band} |a·Dw| + ∫_{band} a₀)/c₀
+ |band|) + ∫_{band} a₁`, from the growth and coercivity bounds and `s^{p-1} ≤ s^p + 1`. -/
theorem RR4_band_flux_le {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (w : zeroTraceSubspace Ω p) (S : Set (Fin n → ℝ))
    (hSm : NullMeasurableSet S (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator
        (fun x => len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))) x ≤
      c₁ * (((∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
          |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator a₀ x) / c₀ +
        ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun _ => (1 : ℝ)) x) +
      ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator a₁ x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hp1 : 0 < p - 1 := by linarith
  have hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x :=
    hstr.mono fun x hx => ⟨hx.2.1, fun ξ => (hx.2.2.2.2 ξ).2⟩
  have hwA := RR4_flux_memLp hp ha hc₁ ha₁ hgrow (w : SobolevSpace Ω p).grad
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ hp1]
    linarith
  have hlenA : Integrable (fun x => len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := hwA.2.integrable hq1
  have hdwi := (RR4_holder hp hwA.1 hwA.2 (w : SobolevSpace Ω p).grad).1
  have ha₁i : Integrable a₁ (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₁.integrable hq1
  have hrhs : Integrable (fun x => c₁ * ((S.indicator (fun x =>
      |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x + S.indicator a₀ x) / c₀ +
      S.indicator (fun _ => (1 : ℝ)) x) + S.indicator a₁ x)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((((hdwi.abs.indicator₀ hSm).add (ha₀.indicator₀ hSm)).div_const c₀).add
      ((integrable_const (1 : ℝ)).indicator₀ hSm)).const_mul c₁ |>.add (ha₁i.indicator₀ hSm)
  have hmono := integral_mono_ae (hlenA.indicator₀ hSm) hrhs (by
    filter_upwards [hstr] with x hx
    by_cases hxS : x ∈ S
    · simp only [Set.indicator_of_mem hxS]
      set ξ := WithLp.ofLp ((w : SobolevSpace Ω p).grad x)
      have hl := len_nonneg ξ
      have h1 := (hx.2.2.2.2 ξ).2
      have h2 := (hx.2.2.2.2 ξ).1
      have h3 : len ξ ^ (p - 1) ≤ len ξ ^ p + 1 := by
        have := RR4_rpow_split hp hl one_pos
        simpa using this
      have h4 : c₀ * len ξ ^ p ≤ |dot (a x ξ) ξ| + a₀ x := by
        linarith [le_abs_self (dot (a x ξ) ξ)]
      have h5 : len ξ ^ p ≤ (|dot (a x ξ) ξ| + a₀ x) / c₀ := by
        rw [le_div_iff₀ hc₀]
        linarith
      calc len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x := h1
        _ ≤ c₁ * (len ξ ^ p + 1) + a₁ x := by gcongr
        _ ≤ c₁ * ((|dot (a x ξ) ξ| + a₀ x) / c₀ + 1) + a₁ x := by gcongr
    · simp only [Set.indicator_of_notMem hxS, add_zero, zero_div, mul_zero, le_refl])
  refine hmono.trans (le_of_eq ?_)
  set fA : (Fin n → ℝ) → ℝ := S.indicator (fun x =>
    |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
      (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) with hfA
  set fB : (Fin n → ℝ) → ℝ := S.indicator a₀ with hfB
  set fC : (Fin n → ℝ) → ℝ := S.indicator (fun _ => (1 : ℝ)) with hfC
  set fD : (Fin n → ℝ) → ℝ := S.indicator a₁ with hfD
  have iA : Integrable fA (volume.restrict (Ω : Set (Fin n → ℝ))) := hdwi.abs.indicator₀ hSm
  have iB : Integrable fB (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₀.indicator₀ hSm
  have iC : Integrable fC (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (integrable_const (1 : ℝ)).indicator₀ hSm
  have iD : Integrable fD (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₁i.indicator₀ hSm
  rw [integral_add (f := fun x => c₁ * ((fA x + fB x) / c₀ + fC x)) (g := fD)
      (by exact (((iA.add iB).div_const c₀).add iC).const_mul c₁) iD, integral_const_mul,
    integral_add (f := fun x => (fA x + fB x) / c₀) (g := fC)
      (by exact (iA.add iB).div_const c₀) iC, integral_div,
    integral_add (f := fA) (g := fB) iA iB]

/-- The level estimate for one solution, with all band integrals bounded by the band integral
`I` of the weight `a₀ + a₁ + 1`:
`t |∫ a(x, D T_k w)·∇φ| ≤ 3 τ G + N B + 2 I + t L' (c₁ ((2 τ G + N B' + 3 I)/c₀ + I) + I)`. -/
theorem RR4_level_total {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₀ c₁ : ℝ} {a₀ a₁ : (Fin n → ℝ) → ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hstr : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₀ x ∧ 0 ≤ a₁ x ∧ a x 0 = 0 ∧
        (∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (a x ξ - a x η) (ξ - η)) ∧
        ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ ∧
          len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (w : zeroTraceSubspace Ω p) (g : (Fin n → ℝ) → ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hgi : Integrable g (volume.restrict (Ω : Set (Fin n → ℝ)))) (hFc : Continuous F)
    (hFm : MemLp (fun x => len (F x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (heq : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => g x * (z : SobolevSpace Ω p).value x)
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Integrable (fun x => dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        (∫ x in (Ω : Set (Fin n → ℝ)), g x * (z : SobolevSpace Ω p).value x) +
          ∫ x in (Ω : Set (Fin n → ℝ)), dot (F x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
    {G : ℝ} (hG : ∫ x in (Ω : Set (Fin n → ℝ)), |g x| ≤ G)
    (φ : (Fin n → ℝ) → ℝ) (zφ : zeroTraceSubspace Ω p)
    (hzv : ⇑(zφ : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ)
    (hzg : (fun x => WithLp.ofLp ((zφ : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1))
    (hΦm : AEStronglyMeasurable (fun x i => fderiv ℝ φ x (Pi.single i 1))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    {L L' : ℝ} (hL : ∀ x, |φ x| ≤ L) (hL' : ∀ x, len (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ L')
    (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (hkt : t * L < k) (hk' : 0 < k + t * L)
    (Z Z' Zm : SobolevSpace Ω p) (hZ : IsTruncationOf k hk (w : SobolevSpace Ω p) Z)
    (hZ' : IsTruncationOf (k + t * L) hk' (w : SobolevSpace Ω p) Z')
    (hZm : IsTruncationOf (k - t * L) (sub_pos.2 hkt) (w : SobolevSpace Ω p) Zm) :
    t * |∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (WithLp.ofLp (Z.grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1))| ≤
      3 * (t * L) * G +
        (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          (2 * ‖Z'.grad‖ + t * ‖(zφ : SobolevSpace Ω p).grad‖ + ‖Z.grad‖ + ‖Zm.grad‖) +
        2 * (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => a₀ x + a₁ x + 1) x) +
        t * L' * (c₁ * ((2 * (t * L) * G +
          (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
            (‖Z'.grad‖ + ‖Zm.grad‖) + 3 * (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => a₀ x + a₁ x + 1) x)) / c₀ + (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => a₀ x + a₁ x + 1) x)) + (∫ x in (Ω : Set (Fin n → ℝ)),
          {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
            |(w : SobolevSpace Ω p).value x| < k + t * L}.indicator
            (fun x => a₀ x + a₁ x + 1) x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hL'0 : 0 ≤ L' := (len_nonneg _).trans (hL' 0)
  have hτ0 : 0 ≤ t * L := mul_nonneg ht.le hL0
  set S := {x | k - t * L ≤ |(w : SobolevSpace Ω p).value x| ∧
    |(w : SobolevSpace Ω p).value x| < k + t * L} with hSdef
  have hwm : AEMeasurable (fun x => |(w : SobolevSpace Ω p).value x|)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    continuous_abs.measurable.comp_aemeasurable (Lp.aestronglyMeasurable _).aemeasurable
  have hSm : NullMeasurableSet S (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    show NullMeasurableSet ({x | k - t * L ≤ |(w : SobolevSpace Ω p).value x|} ∩
      {x | |(w : SobolevSpace Ω p).value x| < k + t * L}) _ from
    (nullMeasurableSet_le aemeasurable_const hwm).inter (nullMeasurableSet_lt hwm
        aemeasurable_const)
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith)]
    linarith
  have ha₁i : Integrable a₁ (volume.restrict (Ω : Set (Fin n → ℝ))) := ha₁.integrable hq1
  have hwi : Integrable (fun x => a₀ x + a₁ x + 1) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (ha₀.add ha₁i).add (integrable_const 1)
  set N := (∫ x in (Ω : Set (Fin n → ℝ)), len (F x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
    with hN
  set I := ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x => a₀ x + a₁ x + 1) x with hI
  -- each band integral is at most `I`
  have hcmp : ∀ f : (Fin n → ℝ) → ℝ, Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ f x ∧ f x ≤ a₀ x + a₁ x + 1) →
      ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator f x ≤ I := fun f hf hb =>
    integral_mono_ae (hf.indicator₀ hSm) (hwi.indicator₀ hSm) (by
      filter_upwards [hb] with x hx
      by_cases hxS : x ∈ S
      · simp only [Set.indicator_of_mem hxS]
        exact hx.2
      · simp only [Set.indicator_of_notMem hxS, le_refl])
  have hI0 := hcmp a₀ ha₀ (hstr.mono fun x hx => ⟨hx.1, by linarith [hx.2.1]⟩)
  have hI1 := hcmp a₁ ha₁i (hstr.mono fun x hx => ⟨hx.2.1, by linarith [hx.1]⟩)
  have hIc := hcmp (fun _ => (1 : ℝ)) (integrable_const 1)
    (hstr.mono fun x hx => ⟨zero_le_one, by linarith [hx.1, hx.2.1]⟩)
  have hest := RR4_level_estimate hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr w g F hgi hFc hFm heq φ zφ hzv
    hzg hΦm hL hL' k t hk ht hkt hk' Z Z' Zm hZ hZ' hZm
  have hstrip := RR4_level_strip hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr w g F hgi hFc hFm heq k (t * L)
    hkt hk' hτ0 Z' Zm hZ' hZm
  have hflux := RR4_band_flux_le hΩ hp ha hc₀ hc₁ ha₀ ha₁ hstr w S hSm
  rw [← hSdef, ← hN] at hest hstrip
  have hG0 : 0 ≤ G := (integral_nonneg fun x => abs_nonneg _).trans hG
  have hN0 : 0 ≤ N := Real.rpow_nonneg (integral_nonneg fun x => by
    have := len_nonneg (F x); positivity) _
  have hgG := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 3 * (t * L))
  have hgG2 := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ 2 * (t * L))
  -- the flux band integral
  have hlen : ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator
      (fun x => len (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))) x ≤
      c₁ * ((2 * (t * L) * G + N * (‖Z'.grad‖ + ‖Zm.grad‖) + 3 * I) / c₀ + I) + I := by
    refine hflux.trans ?_
    have h1 : ((∫ x in (Ω : Set (Fin n → ℝ)), S.indicator (fun x =>
        |dot (a x (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))|) x) +
        ∫ x in (Ω : Set (Fin n → ℝ)), S.indicator a₀ x) ≤
        2 * (t * L) * G + N * (‖Z'.grad‖ + ‖Zm.grad‖) + 3 * I := by linarith
    gcongr
  have hlen' := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ t * L')
  linarith

end PLaplace.Testing
