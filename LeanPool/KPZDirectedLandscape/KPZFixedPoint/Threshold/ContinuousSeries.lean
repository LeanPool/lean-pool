/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.MqrCdf
public import LeanPool.KPZDirectedLandscape.Fredholm.Conjugation.Diagonal
public import LeanPool.KPZDirectedLandscape.Fredholm.Thresholds.Measure
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Threshold.CommonDomain
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Threshold.NullFaces
import LeanPool.KPZDirectedLandscape.Fredholm.Limit.Dominated
import Mathlib.Data.Fintype.Order

/-!
# Joint continuity of the finite-threshold MQR series

Near a given threshold vector the two cutoffs in equation (4.7) of the Acta
edition of MQR are placed on
one fixed lower domain for the series (A.1). Kernel entries stabilize for
every pair of points outside the union of the threshold faces, including
pairs with equal arguments.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Fredholm

private theorem taggedThresholdKernel_bound {m : ℕ} {a b : Fin m → ℝ} (hab : a ≤ b)
    {K : (Fin m × ℝ) → (Fin m × ℝ) → ℝ} {p q : Fin m × ℝ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hbound : ∀ x y, x ∈ thresholdSet a → y ∈ thresholdSet a → ‖K x y‖ ≤ p x * q y)
    (x y : Fin m × ℝ) : ‖taggedThresholdKernel b K x y‖ ≤ p x * q y := by
  by_cases hx : x ∈ thresholdSet b
  · by_cases hy : y ∈ thresholdSet b
    · simpa only [taggedThresholdKernel, taggedThresholdWeight, indicator_of_mem hx,
        indicator_of_mem hy, one_mul] using
        hbound x y ((hab x.1).trans_lt hx) ((hab y.1).trans_lt hy)
    · simpa only [taggedThresholdKernel, taggedThresholdWeight, indicator_of_notMem hy,
        mul_zero, zero_mul, norm_zero] using mul_nonneg (hp x) (hq y)
  · simpa only [taggedThresholdKernel, taggedThresholdWeight, indicator_of_notMem hx,
      zero_mul, norm_zero] using mul_nonneg (hp x) (hq y)

private theorem eventually_taggedThresholdWeight_eq {m : ℕ} {b : Fin m → ℝ} {x : Fin m × ℝ}
    (hx : x.2 ≠ b x.1) :
    ∀ᶠ t in 𝓝 b, taggedThresholdWeight t x = taggedThresholdWeight b x := by
  filter_upwards [eventually_mem_taggedThreshold_iff hx] with t ht
  by_cases hb : x ∈ thresholdSet b
  · simp only [taggedThresholdWeight, indicator_of_mem (ht.mpr hb), indicator_of_mem hb]
  · simp only [taggedThresholdWeight, indicator_of_notMem (hb ∘ ht.mp), indicator_of_notMem hb]

private theorem detOneSub_taggedThresholdKernel_eq_mqrCdf {m : ℕ}
    (h : FiniteWedge) (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    {a b : Fin m → ℝ} [SigmaFinite (fredholmMeasure a)] (hab : a ≤ b)
    (d : Fin m × ℝ → ℝˣ) (K : Kernel ℝ (fredholmMeasure a))
    (hK : K.val = taggedThresholdKernel b (conjugate d (mqrExtendedKernel h r ξ hξ))) :
    detOneSub K = mqrCdf h r ξ hξ b := by
  unfold detOneSub mqrCdf
  refine tsum_congr fun k => ?_
  rw [term, hK, integral_taggedThresholdKernel_minor hab]
  simp only [minor_conjugate]
  rfl

/-- Joint threshold continuity from the KP6-DOMAIN envelope and admissibility. -/
theorem continuous_mqrCdf_thresholds_of_inputs
    (h_exists_mqrExtendedKernel_common_envelope :
      ∀ {m : ℕ} (n : ℕ) (R M : ℝ)
        (r : TASEP.Positive) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ),
        ∃ (d : Fin m × ℝ → ℝˣ) (a c : Fin m × ℝ → ℝ),
          (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ c u) ∧
          Integrable (fun u => a u * c u) (fredholmMeasure b) ∧
          ∀ h : FiniteWedge, h.sites.card ≤ n →
            (∀ y : h.sites, |y.val| ≤ R ∧ h.height y ≤ M) →
            ∀ u v, b u.1 < u.2 → b v.1 < v.2 →
              ‖Fredholm.conjugate d (mqrExtendedKernel h r ξ hξ) u v‖ ≤ a u * c v)
    (h_isAdmissible_mqrExtendedKernel :
      ∀ {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
        (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (b : Fin m → ℝ),
        letI : SigmaFinite (fredholmMeasure b) := Fredholm.sigmaFinite_fredholmMeasure b
        Fredholm.IsAdmissible (fredholmMeasure b) (mqrExtendedKernel h r ξ hξ))
    {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive) (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Continuous (mqrCdf h r ξ hξ) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  let a : Fin m → ℝ := fun i => b i - 1
  let : SigmaFinite (fredholmMeasure a) := sigmaFinite_fredholmMeasure a
  obtain ⟨R, hR⟩ := Finite.bddAbove_range (fun y : h.sites => |y.val|)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range h.height
  obtain ⟨d, p, q, hp, hq, hpq, hbound⟩ :=
    h_exists_mqrExtendedKernel_common_envelope h.sites.card R M r ξ a hξ
  have hwedge (y : h.sites) : |y.val| ≤ R ∧ h.height y ≤ M :=
    ⟨hR (mem_range_self y), hM (mem_range_self y)⟩
  let Q := conjugate d (mqrExtendedKernel h r ξ hξ)
  have hQ : IsAdmissible (fredholmMeasure a) Q :=
    (isAdmissible_conjugate_iff d _).2 (h_isAdmissible_mqrExtendedKernel h r ξ hξ a)
  let cutoff (t : Fin m → ℝ) (i : Fin m) := max (a i) (t i)
  have hle (t : Fin m → ℝ) : a ≤ cutoff t := fun i => le_max_left _ _
  have hcutoff {t : Fin m → ℝ} (ht : a ≤ t) : cutoff t = t :=
    funext fun i => max_eq_right (ht i)
  let K (t : Fin m → ℝ) : Kernel ℝ (fredholmMeasure a) :=
    ⟨taggedThresholdKernel (cutoff t) Q, isAdmissible_taggedThresholdKernel _ hQ⟩
  have hab (i : Fin m) : a i < b i := sub_lt_self _ zero_lt_one
  have hnear := eventually_taggedThreshold_lower_le hab
  have hlim : Tendsto (fun t => detOneSub (K t)) (𝓝 b) (𝓝 (detOneSub (K b))) := by
    refine tendsto_detOneSub_of_bound (K := K) (s := {x | x.2 ≠ b x.1}) hp hq hpq
      (Eventually.of_forall fun t => taggedThresholdKernel_bound (hle t) hp hq
        (hbound h le_rfl hwedge))
      (by simpa only [Set.mem_ofPred_eq] using ae_ne_taggedThresholdFace a b) ?_
    intro x hx y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnear, eventually_taggedThresholdWeight_eq hx,
      eventually_taggedThresholdWeight_eq hy] with t ht hxt hyt
    change taggedThresholdKernel (cutoff b) Q x y = taggedThresholdKernel (cutoff t) Q x y
    rw [hcutoff (fun i => (hab i).le), hcutoff ht, taggedThresholdKernel, taggedThresholdKernel,
      hxt, hyt]
  have heq (t : Fin m → ℝ) (ht : a ≤ t) : detOneSub (K t) = mqrCdf h r ξ hξ t :=
    detOneSub_taggedThresholdKernel_eq_mqrCdf h r ξ hξ ht d (K t)
      (congrArg (fun s => taggedThresholdKernel s Q) (hcutoff ht))
  rw [heq b (fun i => (hab i).le)] at hlim
  exact hlim.congr' (hnear.mono heq)

end KPZDirectedLandscape.KPZFixedPoint
