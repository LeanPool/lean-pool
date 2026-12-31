/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Flux pairings, energy bounds and coercivity
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped ContDiff
variable {n : ℕ}

/-- Coercivity from a lower bound `c₀ X^p - I ≤ Φ` with `‖u‖ ≤ K X u` and `p > 1`:
`Φ u / ‖u‖ → ∞` as `‖u‖ → ∞`. -/
theorem exists_coercive_radius {E : Type*} [SeminormedAddCommGroup E] {p K c₀ I : ℝ} (hp : 1 < p)
    (hK0 : 0 < K) (hc₀ : 0 < c₀) (hI : 0 ≤ I) (Φ X : E → ℝ) (hX : ∀ u, ‖u‖ ≤ K * X u)
    (hlow : ∀ u, c₀ * X u ^ p - I ≤ Φ u) (b : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : E, R ≤ ‖u‖ → b ≤ Φ u / ‖u‖ := by
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |b| + I + 1 := ⟨_, rfl⟩
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK0 p
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hp1).eventually_ge_atTop (B * K ^ p / c₀))
  refine ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u hu => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖u‖ := ⟨_, rfl⟩
  rw [← hr] at hu ⊢
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hu
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hC : B * K ^ p / c₀ ≤ r ^ (p - 1) := hR₀ r ((le_max_left _ _).trans hu)
  have hpow : r ^ p = r ^ (p - 1) * r := by
    rw [Real.rpow_sub_one hr0.ne', div_mul_cancel₀ _ hr0.ne']
  have hDu : r / K ≤ X u := by
    rw [div_le_iff₀ hK0, mul_comm, hr]
    exact hX u
  have hC' : B * K ^ p ≤ c₀ * r ^ (p - 1) := by
    rw [div_le_iff₀ hc₀] at hC
    linarith
  have key : B * r ≤ c₀ * X u ^ p := by
    have e : c₀ * (r / K) ^ p = c₀ * r ^ (p - 1) * r / K ^ p := by
      rw [Real.div_rpow hr0.le hK0.le, hpow]
      ring
    have h1 : B * r ≤ c₀ * (r / K) ^ p := by
      rw [e, le_div_iff₀ hKp]
      calc B * r * K ^ p = B * K ^ p * r := by ring
        _ ≤ c₀ * r ^ (p - 1) * r := mul_le_mul_of_nonneg_right hC' hr0.le
    have h2 : (r / K) ^ p ≤ X u ^ p :=
      Real.rpow_le_rpow (div_nonneg hr0.le hK0.le) hDu (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hc₀.le
    linarith
  rw [le_div_iff₀ hr0]
  have h1 : b * r ≤ |b| * r := mul_le_mul_of_nonneg_right (le_abs_self b) hr0.le
  have h2 : I ≤ I * r := le_mul_of_one_le_right hI hr1
  have h3 := hlow u
  have h4 : B * r = |b| * r + I * r + r := by rw [hB]; ring
  linarith

/-- Hemicontinuity of the flux: for `Lᵖ` gradient fields `G`, `H`, `W`, the map
`t ↦ ∫ a(x, G + t H)·W` is continuous (dominated convergence on bounded `t`-intervals). -/
theorem continuous_flux_pairing_along_line {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (G H W : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Continuous fun t : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp (G x + t • H x))) (WithLp.ofLp (W x)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  rw [continuous_iff_continuousAt]
  intro t₀
  set R : (Fin n → ℝ) → ℝ := fun x => ‖G x‖ + (|t₀| + 1) * ‖H x‖ with hR_def
  have hR : MemLp R (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp G).norm.add ((Lp.memLp H).norm.const_mul _)
  have hRp : MemLp (fun x => ‖R x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := hR.norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  have hB : Integrable (fun x => (c₁ * ‖R x‖ ^ (p - 1) + a₁ x) * ‖W x‖)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ((hRp.const_mul c₁).add ha₁).integrable_mul (Lp.memLp W).norm
  refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hB ?_
  · refine Eventually.of_forall fun t => ?_
    have hGt : AEStronglyMeasurable (fun x => WithLp.ofLp (G x + t • H x))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable G).add ((Lp.aestronglyMeasurable H).const_smul t))
    exact continuous_dot.comp_aestronglyMeasurable ((aestronglyMeasurable_caratheodory_comp ha
        hGt).prodMk
      ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable W)))
  · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    filter_upwards [hgrow] with x hx
    have htb : |t| ≤ |t₀| + 1 := by
      have h1 : |t - t₀| < 1 := by rw [← Real.dist_eq]; exact ht
      have h2 := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hlen : len (WithLp.ofLp (G x + t • H x)) ≤ ‖R x‖ := by
      rw [← norm_ofLp_eq_len, Real.norm_of_nonneg (by positivity)]
      calc ‖G x + t • H x‖ ≤ ‖G x‖ + ‖t • H x‖ := norm_add_le _ _
        _ = ‖G x‖ + |t| * ‖H x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖G x‖ + (|t₀| + 1) * ‖H x‖ := by gcongr
    have hpow : len (WithLp.ofLp (G x + t • H x)) ^ (p - 1) ≤ ‖R x‖ ^ (p - 1) :=
      Real.rpow_le_rpow (len_nonneg _) hlen hp1.le
    rw [Real.norm_eq_abs]
    calc |dot (a x (WithLp.ofLp (G x + t • H x))) (WithLp.ofLp (W x))|
        ≤ len (a x (WithLp.ofLp (G x + t • H x))) * len (WithLp.ofLp (W x)) :=
          abs_dot_le _ _
      _ ≤ (c₁ * ‖R x‖ ^ (p - 1) + a₁ x) * ‖W x‖ := by
          rw [← norm_ofLp_eq_len (W x)]
          refine mul_le_mul_of_nonneg_right ((hx.2 _).trans ?_) (norm_nonneg _)
          have := mul_le_mul_of_nonneg_left hpow hc₁.le
          linarith
  · filter_upwards [ha.2] with x hx
    have h1 : Continuous fun t : ℝ => a x (WithLp.ofLp (G x + t • H x)) :=
      hx.comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    exact (continuous_dot.comp (h1.prodMk continuous_const)).continuousAt

/-- The gradient of a difference in `W^{1,p}_0(Ω)`. -/
theorem zeroTrace_grad_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (w w' : zeroTraceSubspace Ω p) :
    ((w - w' : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
      (w : SobolevSpace Ω p).grad - (w' : SobolevSpace Ω p).grad := rfl

/-- Testing the difference of two equations with the difference of their solutions: the
monotonicity defect is integrable and its integral is `(ℓ' - ℓ)(U' - U)`. -/
theorem integral_fluxDefect_eq_dual_sub {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact
    (1 ≤ p)]
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ℓ ℓ' : StrongDual ℝ (zeroTraceSubspace Ω p)) (U U' : zeroTraceSubspace Ω p)
    (hU : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ z)
    (hU' : ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = ℓ' z) :
    Integrable (fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
            a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
            WithLp.ofLp ((U : SobolevSpace Ω p).grad x)) = (ℓ' - ℓ) (U' - U) := by
  obtain ⟨i1, e1⟩ := hU' (U' - U)
  obtain ⟨i2, e2⟩ := hU (U' - U)
  have hg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x =
        (U' : SobolevSpace Ω p).grad x - (U : SobolevSpace Ω p).grad x := by
    rw [zeroTrace_grad_sub]
    exact Lp.coeFn_sub _ _
  have heq : (fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)) -
          a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x) -
          WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x =>
      dot (a x (WithLp.ofLp ((U' : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp (((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x)) -
        dot (a x (WithLp.ofLp ((U : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp (((U' - U : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad x)) := by
    filter_upwards [hg] with x hx
    rw [hx, WithLp.ofLp_sub, dot_sub_left]
  refine ⟨(i1.sub i2).congr heq.symm, ?_⟩
  have h3 := integral_sub i1 i2
  rw [e1, e2] at h3
  rw [integral_congr_ae heq, h3, sub_apply]

/-- Hemicontinuity of the Leray–Lions operator: `t ↦ A(u + t v) w` is continuous. -/
theorem continuous_flux_dual_along_line {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact
    (1 ≤ p)]
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (A : zeroTraceSubspace Ω p → StrongDual ℝ (zeroTraceSubspace Ω p))
    (hA : ∀ u z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = A u z)
    (u v w : zeroTraceSubspace Ω p) : Continuous fun t : ℝ => A (u + t • v) w := by
  have e : (fun t : ℝ => A (u + t • v) w) = fun t => ∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x + t • (v : SobolevSpace Ω p).grad x)))
        (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)) := by
    funext t
    rw [← (hA (u + t • v) w).2]
    refine integral_congr_ae ?_
    have hgr : ((u + t • v : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
        (u : SobolevSpace Ω p).grad + t • (v : SobolevSpace Ω p).grad := rfl
    filter_upwards [Lp.coeFn_add (u : SobolevSpace Ω p).grad (t • (v : SobolevSpace Ω p).grad),
      Lp.coeFn_smul t (v : SobolevSpace Ω p).grad] with x h1 h2
    rw [hgr, h1, Pi.add_apply, h2, Pi.smul_apply]
  rw [e]
  exact continuous_flux_pairing_along_line hp ha hc₁ ha₁ hgrow _ _ _

/-- The coercive lower bound `A u u ≥ c₀ ‖Du‖ₚ^p - ∫ a₀`. -/
theorem flux_dual_apply_self_lower_bound {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact
    (1 ≤ p)]
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (A : zeroTraceSubspace Ω p → StrongDual ℝ (zeroTraceSubspace Ω p))
    (hA : ∀ u z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((u : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) = A u z)
    {c₀ : ℝ} {a₀ : (Fin n → ℝ) → ℝ} (ha₀ : Integrable a₀ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hcoer : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      ∀ ξ : Fin n → ℝ, c₀ * len ξ ^ p - a₀ x ≤ dot (a x ξ) ξ)
    (u : zeroTraceSubspace Ω p) :
    c₀ * ‖(u : SobolevSpace Ω p).grad‖ ^ p - ∫ x in (Ω : Set (Fin n → ℝ)), a₀ x ≤ A u u := by
  rw [← (hA u u).2, ← integral_Lp_norm_rpow, ← integral_const_mul,
    ← integral_sub ((integrable_norm_rpow _).const_mul c₀) ha₀]
  refine integral_mono_ae (((integrable_norm_rpow _).const_mul c₀).sub ha₀) (hA u u).1 ?_
  filter_upwards [hcoer] with x hx
  have h := hx (WithLp.ofLp ((u : SobolevSpace Ω p).grad x))
  rw [← norm_ofLp_eq_len] at h
  exact h

/-- An `L^{p'}` vector field `A` defines a continuous linear functional `z ↦ ∫ A·Dz` on
`W^{1,p}_0(Ω)` (Hölder). -/
theorem exists_dual_of_vectorField {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) (A : (Fin n → ℝ) → (Fin n → ℝ))
    (hAm : AEStronglyMeasurable A (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hA : MemLp (fun x => len (A x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        ℓ z := by
  have hp0 : 0 < p := by linarith
  have hpq : (p / (p - 1)).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    hpq.ennrealOfReal
  -- integrability and the Hölder bound for one element
  have hint : ∀ y : SobolevSpace Ω p,
      Integrable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))| ≤
        (∫ x in (Ω : Set (Fin n → ℝ)), len (A x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
          ‖y.grad‖ := by
    intro y
    have hm : AEStronglyMeasurable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      continuous_dot.comp_aestronglyMeasurable
        (hAm.prodMk ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable y.grad)))
    have hg : MemLp (fun x => ‖y.grad x‖) (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := (Lp.memLp y.grad).norm
    have hbound : ∀ x, ‖dot (A x) (WithLp.ofLp (y.grad x))‖ ≤ len (A x) * ‖y.grad x‖ := by
      intro x
      rw [Real.norm_eq_abs, norm_ofLp_eq_len]
      exact abs_dot_le _ _
    have hprod : Integrable (fun x => len (A x) * ‖y.grad x‖)
        (volume.restrict (Ω : Set (Fin n → ℝ))) := hA.integrable_mul hg
    have hI : Integrable (fun x => dot (A x) (WithLp.ofLp (y.grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      hprod.mono' hm (Eventually.of_forall hbound)
    refine ⟨hI, ?_⟩
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun x => len_nonneg (A x))
      (Eventually.of_forall fun x => norm_nonneg (y.grad x)) hA (by simpa using hg)
    have hgnorm : (∫ x in (Ω : Set (Fin n → ℝ)), ‖y.grad x‖ ^ p) ^ (1 / p) = ‖y.grad‖ := by
      rw [integral_Lp_norm_rpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne',
        Real.rpow_one]
    rw [hgnorm] at hH
    calc |∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))|
        = ‖∫ x in (Ω : Set (Fin n → ℝ)), dot (A x) (WithLp.ofLp (y.grad x))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (Ω : Set (Fin n → ℝ)), len (A x) * ‖y.grad x‖ :=
          norm_integral_le_of_norm_le hprod (Eventually.of_forall hbound)
      _ ≤ _ := hH
  set C : ℝ := (∫ x in (Ω : Set (Fin n → ℝ)), len (A x) ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  let L : zeroTraceSubspace Ω p →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (A x) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x))
      map_add' := fun z₁ z₂ => by
        have e : ((z₁ + z₂ : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
            (z₁ : SobolevSpace Ω p).grad + (z₂ : SobolevSpace Ω p).grad := rfl
        rw [← integral_add (hint _).1 (hint _).1]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_add (z₁ : SobolevSpace Ω p).grad
          (z₂ : SobolevSpace Ω p).grad] with x hx
        rw [hx, Pi.add_apply, WithLp.ofLp_add, dot_add_right]
      map_smul' := fun c z => by
        have e : ((c • z : zeroTraceSubspace Ω p) : SobolevSpace Ω p).grad =
            c • (z : SobolevSpace Ω p).grad := rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        rw [e]
        filter_upwards [Lp.coeFn_smul c (z : SobolevSpace Ω p).grad] with x hx
        rw [hx, Pi.smul_apply, WithLp.ofLp_smul, dot_smul] }
  have hLb : ∀ z : zeroTraceSubspace Ω p, ‖L z‖ ≤ C * ‖z‖ := by
    intro z
    rw [Real.norm_eq_abs]
    refine (hint _).2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (len_nonneg _) _) _))
    exact WithLp.norm_snd_le _ ((z : SobolevSpace Ω p) : WithLp (ENNReal.ofReal p)
      (Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))))
  exact ⟨L.mkContinuous C hLb, fun z => ⟨(hint _).1, rfl⟩⟩

/-- The flux `a(x, D T)` of an element `T` of `W^{1,p}(Ω)` lies in `L^{p'}` under the growth
bound, so `z ↦ ∫ a(x, D T)·Dz` is a continuous linear functional on `W^{1,p}_0(Ω)`. -/
theorem exists_dual_of_flux {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (ha : IsCaratheodory Ω a)
    {c₁ : ℝ} (hc₁ : 0 < c₁) {a₁ : (Fin n → ℝ) → ℝ}
    (ha₁ : MemLp a₁ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hgrow : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ a₁ x ∧
      ∀ ξ : Fin n → ℝ, len (a x ξ) ≤ c₁ * len ξ ^ (p - 1) + a₁ x)
    (T : SobolevSpace Ω p) :
    ∃ ℓ : StrongDual ℝ (zeroTraceSubspace Ω p), ∀ z : zeroTraceSubspace Ω p,
      Integrable (fun x => dot (a x (WithLp.ofLp (T.grad x)))
          (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp (T.grad x))) (WithLp.ofLp ((z : SobolevSpace Ω p).grad x)) =
        ℓ z := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hAm : AEStronglyMeasurable (fun x => a x (WithLp.ofLp (T.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    aestronglyMeasurable_caratheodory_comp ha ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable T.grad))
  have hlenm : AEStronglyMeasurable (fun x => len (a x (WithLp.ofLp (T.grad x))))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have hc : Continuous fun ξ : Fin n → ℝ => len ξ := by
      unfold len dot
      fun_prop
    exact hc.comp_aestronglyMeasurable hAm
  have hpow : MemLp (fun x => ‖T.grad x‖ ^ (p - 1)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    have h := (Lp.memLp T.grad).norm_rpow_div (q := ENNReal.ofReal (p - 1))
      (.inr (ENNReal.ofReal_pos.2 (by linarith)).ne') ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at h
    exact h
  have hbd : MemLp (fun x => c₁ * ‖T.grad x‖ ^ (p - 1) + a₁ x) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := (hpow.const_mul c₁).add ha₁
  refine exists_dual_of_vectorField hp _ hAm (hbd.of_le hlenm ?_)
  filter_upwards [hgrow] with x hx
  rw [norm_len, Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.rpow_nonneg (norm_nonneg (T.grad x)) (p - 1)
    nlinarith [hx.1]), norm_ofLp_eq_len]
  exact hx.2 _

end

end PLaplace

end
