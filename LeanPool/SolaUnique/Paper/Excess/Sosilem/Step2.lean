/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallDomain
import LeanPool.SolaUnique.Library.Common.ScalarComposition
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
import LeanPool.SolaUnique.Library.Sobolev.Trace.Calculus
import LeanPool.SolaUnique.Library.Sobolev.Trace.Kernel

/-! # Sosilem: Step2 -/

public section

open MeasureTheory Topology TopologicalSpace

namespace PLaplace.Paper

section Comparison

variable {n : ℕ} {B : Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]

local notation "W" => SobolevSpace B p
local notation "V" => (zeroTraceSubspace B p : Type _)
local notation "mB" => volume.restrict (B : Set (Fin n → ℝ))

private theorem exists_positive_difference (hn : 2 ≤ n)
    (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    (hBL : IsLipschitzDomain (B : Set (Fin n → ℝ)))
    (u : V) (Y : W) (hY : ∀ᵐ x ∂mB, 0 ≤ Y.value x) :
    ∃ z : V,
      (∀ᵐ x ∂mB, (z : W).value x = max ((u : W).value x - Y.value x) 0) ∧
      (∀ᵐ x ∂mB, (z : W).grad x =
        if Y.value x < (u : W).value x then (u : W).grad x - Y.grad x else 0) := by
  let d : W := (u : W) - Y
  obtain ⟨z, hzv, hzg⟩ := exists_sobolev_lipschitz_comp d lipschitzWith_posPart abs_posPart_le
  obtain ⟨T, hT, _⟩ := existsUnique_trace hn B hB hBL p
  have hker := ker_trace hn B hB hBL p T hT
  have hTu : T (u : W) = 0 := by
    change (u : W) ∈ LinearMap.ker T.toLinearMap
    rw [hker]
    exact u.property
  have hTY : ∀ᵐ x ∂surfaceMeasure B, 0 ≤ T Y x := by
    have hc := trace_lipschitz_comp hn B hB hBL p T hT lipschitzWith_posPart Y Y
      (hY.mono fun _ hx => (max_eq_left hx).symm)
    exact hc.mono fun _ hx => hx ▸ le_max_right _ _
  have hTz : T z = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hc := trace_lipschitz_comp hn B hB hBL p T hT lipschitzWith_posPart d z hzv
    have hd : T d = -T Y := by rw [show d = (u : W) - Y from rfl, map_sub, hTu, zero_sub]
    rw [hd] at hc
    filter_upwards [hc, Lp.coeFn_neg (T Y), hTY] with x h1 h2 h3
    rw [h1, h2, Pi.neg_apply, max_eq_right (neg_nonpos.mpr h3)]
    rfl
  have hz : z ∈ zeroTraceSubspace B p := hker ▸ LinearMap.mem_ker.mpr hTz
  have hdv : ⇑d.value =ᵐ[mB] fun x => (u : W).value x - Y.value x := Lp.coeFn_sub _ _
  have hdg : ⇑d.grad =ᵐ[mB] fun x => (u : W).grad x - Y.grad x := Lp.coeFn_sub _ _
  refine ⟨⟨z, hz⟩, ?_, ?_⟩
  · filter_upwards [hzv, hdv] with x h1 h2
    rw [h1, h2]
  · filter_upwards [hzg, hdv, hdg] with x h1 h2 h3
    rw [h1, deriv_posPart, h2, h3]
    by_cases h : Y.value x < (u : W).value x
    · rw [ite_eq_left (sub_pos.mpr h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (fun h' => h (sub_pos.mp h')), ite_eq_right h, zero_smul]

private theorem gradient_norm_zero_of_comparison
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {ν : ℝ} (hν : 0 < ν)
    (hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η))
    (u Y : W) (z : V)
    (hzg : ∀ᵐ x ∂mB, (z : W).grad x =
      if Y.value x < u.value x then u.grad x - Y.grad x else 0)
    (hu : Integrable (fun x => dot (b x (WithLp.ofLp (u.grad x)))
      (WithLp.ofLp ((z : W).grad x))) mB)
    (hY : Integrable (fun x => dot (b x (WithLp.ofLp (Y.grad x)))
      (WithLp.ofLp ((z : W).grad x))) mB)
    (heq : (∫ x, dot (b x (WithLp.ofLp (u.grad x))) (WithLp.ofLp ((z : W).grad x)) ∂mB) =
      ∫ x, dot (b x (WithLp.ofLp (Y.grad x))) (WithLp.ofLp ((z : W).grad x)) ∂mB) :
    (z : W).grad = 0 := by
  have hlo : ν * ‖(z : W).grad‖ ^ p ≤
      (∫ x, dot (b x (WithLp.ofLp (u.grad x))) (WithLp.ofLp ((z : W).grad x)) ∂mB) -
        ∫ x, dot (b x (WithLp.ofLp (Y.grad x))) (WithLp.ofLp ((z : W).grad x)) ∂mB := by
    rw [← integral_Lp_norm_rpow, ← integral_const_mul, ← integral_sub hu hY]
    apply integral_mono_ae ((integrable_norm_rpow _).const_mul ν) (hu.sub hY)
    filter_upwards [hmono, hzg] with x hm hg
    by_cases h : Y.value x < u.value x
    · rw [Pi.sub_apply, ← dot_sub_left, hg, ite_eq_left h, norm_ofLp_eq_len, WithLp.ofLp_sub]
      exact hm _ _
    · rw [Pi.sub_apply, hg, ite_eq_right h, norm_zero,
        Real.zero_rpow (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))),
        mul_zero, WithLp.ofLp_zero]
      simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self, le_refl]
  rw [heq, sub_self] at hlo
  by_contra hn
  exact (not_lt_of_ge hlo) (mul_pos hν (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _))

end Comparison

/-- `sosilem#step2`: the first zero-trace comparison solution lies below
the nonnegative solution of the same equation, and hence is nonpositive on its inner zero set. -/
theorem sosilem.step2 {n : ℕ} (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure (euclidBall x₀ r) p hp hpn ν Λ b) :
    let B := euclidBall x₀ r
    let W := SobolevSpace B p
    let V := ↥(zeroTraceSubspace B p)
    let mB := volume.restrict (B : Set (Fin n → ℝ))
    let solves (L : V →L[ℝ] ℝ) (U : W) :=
      ∀ φ : V,
        let f := fun x => dot (b x (WithLp.ofLp (U.grad x)))
          (WithLp.ofLp ((φ : W).grad x))
        Integrable f mB ∧ ∫ x, f x ∂mB = L φ
    ∀ (L : V →L[ℝ] ℝ) (Y : W) (w' : V), solves L Y → solves L w' →
      (∀ᵐ x ∂mB, 0 ≤ Y.value x) →
      (∀ᵐ x ∂mB, (w' : W).value x ≤ Y.value x) ∧
      ∀ᵐ x ∂volume.restrict ({x | Y.value x = 0} ∩ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))),
        (w' : W).value x ≤ 0 := by
  dsimp only
  intro L Y w' hYeq hweq hY
  let B := euclidBall x₀ r
  let W := SobolevSpace B p
  let mB := volume.restrict (B : Set (Fin n → ℝ))
  have hB := Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  obtain ⟨hBL, _⟩ := (sosilem.ball_domain x₀ r hr p hp hpn ν Λ b hb).2.2
  obtain ⟨z, hzv, hzg⟩ := exists_positive_difference hn hB hBL w' Y hY
  have hmono : ∀ᵐ x ∂mB, ∀ ξ η : Fin n → ℝ,
      ν * len (ξ - η) ^ p ≤ dot (b x ξ - b x η) (ξ - η) :=
    hb.2.2.2.2.mono fun _ hx ξ η => (hx 0 ξ η).2
  have hzgrad := gradient_norm_zero_of_comparison hb.2.1 hmono (w' : W) Y z hzg
    (hweq z).1 (hYeq z).1 ((hweq z).2.trans (hYeq z).2.symm)
  obtain ⟨C, hC⟩ := norm_le_grad_of_memW10_boundedOpen (by omega : 1 ≤ n) p B hB
  have hznorm := hC z
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, hzgrad, eNorm_zero, mul_zero] at hznorm
  have hvzero : (z : W).value = 0 := eNorm_eq_zero.mp (le_antisymm hznorm bot_le)
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp hvzero
  have hwY : ∀ᵐ x ∂mB, (w' : W).value x ≤ Y.value x := by
    filter_upwards [hz, hzv] with x h0 hv
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq (hv.symm.trans h0))
  refine ⟨hwY, ?_⟩
  have hsub : {x | Y.value x = 0} ∩ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ)) ⊆ B :=
    Set.inter_subset_right.trans (euclidBall_mono x₀ (by linarith only [hr]))
  have hae := ae_mono (Measure.restrict_mono hsub le_rfl) hwY
  have hzero : ∀ᵐ x ∂volume.restrict
      ({x | Y.value x = 0} ∩ (euclidBall x₀ (r / 16) : Set (Fin n → ℝ))), Y.value x = 0 :=
    (ae_restrict_mem ((measurableSet_eq_fun (Lp.stronglyMeasurable Y.value).measurable
      measurable_const).inter (euclidBall x₀ (r / 16)).isOpen.measurableSet)).mono
      fun _ hx => hx.1
  filter_upwards [hae, hzero] with x hx h0
  exact hx.trans_eq h0

end PLaplace.Paper

end
