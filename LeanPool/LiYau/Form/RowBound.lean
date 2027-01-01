/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Iterate
public import LeanPool.LiYau.Form.RowLip
public import LeanPool.LiYau.Form.RowApprox
public import LeanPool.LiYau.Form.EntropyPair

/-! # Row boundedness from local doubling and weak Bakry–Émery alone -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {s t : ℝ} {a b : F} {f g : X → ℝ} {u v : Lp ℝ 2 μ}
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
open Real
open Metric
variable {M N R C : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable {c : ℝ} (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR

theorem wbe_row_uniform :
    ∀ t > 0, t ≤ R^2 → ∀ s > 0, ∀ x y, p (t+s) x y ≤
      ShortTimeKernel.rowCost hc hC * (μ (ball x (√t))).toReal⁻¹ := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicShort h d m
  have b := G.row_smoothing_uniform hc Dbl hC (K.intrinsicShort_lip h d m W hC) hR
  intro t ht j s hs x y
  apply le_of_tendsto' (K.capped_limit hs y ht x)
  intro n
  let u := cappedHeat μ p s y n
  have a := K.capped_mem hs y n
  have r (v) (hv : 0 < v) : Continuous (u v) := K.pair_continuous hv a.coeFn_toLp
  have e (v) (hv : 0 < v) (z) : u v z ≤ p (v+s) y z := by
    rw [K.symm _ (add_pos hv hs) y z]
    exact (K.capped_dom hs y n hv z).2
  have i (v) (hv : 0 < v) : Integrable (u v) μ := by
    apply (K.integrable (add_pos hv hs) y).mono' (r v hv).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (K.capped_dom hs y n hv z).1]
    exact e v hv z
  apply b u n (by positivity) _ (fun v hv => (r v hv).measurable) i _ _ t ht j x
  · intro v hv z
    refine ⟨(K.capped_dom hs y n hv z).1,(le_abs_self _).trans (K.pair_bound a ?_ hv z)⟩
    intro w
    have q := K.capped_range hs y n w
    rw [abs_of_nonneg q.1]; exact q.2.1
  · intro v hv
    exact (integral_mono (i v hv) (K.integrable (add_pos hv hs) y) (e v hv)).trans
      (K.mass_le_one (add_pos hv hs) y)
  intro v hv z
  change (∫ w, (K.intrinsicHeat h d m).p v z w * u v w ∂μ) = _
  rw [K.intrinsicHeat_pos_eq h d m hv]
  exact K.capped_ck hs y n v hv z

theorem wbe_row_estimate :
    ∃ A : ℝ, ∀ t > 0, t ≤ R^2 → ∀ s > 0, ∀ x y, p (t+s) x y ≤
      A * ((μ (ball x (√t))).toReal⁻¹) := by
  exact ⟨_,K.wbe_row_uniform h d m hc Dbl hC W hR⟩

theorem rowBound_wbe : RowBound p := by
  obtain ⟨A,q⟩ := K.wbe_row_estimate h d m hc Dbl hC W hR
  intro t ht x
  let u := min (t/2) (R^2)
  have i : 0 < u := lt_min (half_pos ht) (sq_pos_of_pos hR)
  have k := sub_pos.mpr ((min_le_left (t/2) (R^2)).trans_lt (half_lt_self ht))
  have b := q u i (min_le_right _ _) (t-u) k x
  rw [add_sub_cancel] at b
  exact ⟨_,b⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
