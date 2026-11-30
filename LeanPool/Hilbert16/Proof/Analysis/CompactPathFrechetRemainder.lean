/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ContinuousCompactSuperposition
public import LeanPool.Hilbert16.Proof.Analysis.UniformFirstOrderRemainder

/-!
# Fréchet remainders for compact-coefficient path superposition

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–267;
`coord/PROOF_ROUTE.md`, Section 2, item 4. This expands steps 2–4 of
`G09A2B1B_CompactCoefficientSuperposition` on the parameter-dependent invariant-manifold route.

The bounded linear candidate is supplied with its evaluation formula. Its construction is the
separate coefficient-operator task. All compact sets below live in the finite-dimensional value
space, not the path space. No compactness or uniform continuity in the time variable is used.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology ContDiff

namespace Hilbert16

variable {T Q E F : Type*} [TopologicalSpace T]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform first-order remainder in the bounded-path sup norm, for any lift with the prescribed
pointwise values and any bounded linear candidate with the prescribed derivative values.

Source: parent compact-coefficient superposition, steps 2–4, expanding §2.4, lines 265–267.
Choose a closed parameter ball inside `V` and a state ball of radius `‖z.2‖ + 1`; their product
with `[0,1]` is compact and convex. Apply `uniformFirstOrderRemainder` there before choosing time
or a nearby path. Evaluation contracts the product norm, and the BCF norm criterion transfers
the resulting nonnegative bound to the supremum. Zero increments and empty time domains are
included. Continuity of `theta` and completeness of `F` are not needed once `N` is supplied.
-/
theorem compactPath_uniformRemainder
    (V : Set Q) (hV : IsOpen V) (theta : T → ℝ)
    (htheta_range : ∀ t : T, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : (Q × E) × ℝ → F)
    (hG : ContDiffOn ℝ 1 G ((V ×ˢ univ) ×ˢ univ))
    (N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F)
    (hN : ∀ p ∈ V, ∀ y : BoundedContinuousFunction T E, ∀ t : T,
      N (p, y) t = G ((p, y t), theta t))
    (z : Q × BoundedContinuousFunction T E) (hz : z.1 ∈ V)
    (L : (Q × BoundedContinuousFunction T E) →L[ℝ] BoundedContinuousFunction T F)
    (hL : ∀ (a : Q × BoundedContinuousFunction T E) (t : T),
      L a t = fderiv ℝ G ((z.1, z.2 t), theta t) ((a.1, a.2 t), 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : Q × BoundedContinuousFunction T E, ‖w - z‖ < δ →
        ‖N w - N z - L (w - z)‖ ≤ ε * ‖w - z‖ := by
  intro ε hε
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  have hrhalf : 0 < r / 2 := half_pos hr
  have hball : Metric.closedBall z.1 (r / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrV
  let K := (Metric.closedBall z.1 (r / 2) ×ˢ
    Metric.closedBall (0 : E) (‖z.2‖ + 1)) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K :=
    ((isCompact_closedBall z.1 (r / 2)).prod
      (isCompact_closedBall (0 : E) (‖z.2‖ + 1))).prod isCompact_Icc
  have hKconv : Convex ℝ K :=
    ((convex_closedBall z.1 (r / 2)).prod
      (convex_closedBall (0 : E) (‖z.2‖ + 1))).prod (convex_Icc 0 1)
  have hKU : K ⊆ ((V ×ˢ univ) ×ˢ univ) :=
    fun w hw ↦ ⟨⟨hball hw.1.1, mem_univ _⟩, mem_univ _⟩
  obtain ⟨η, hη, hrem⟩ := uniformFirstOrderRemainder
    ((V ×ˢ univ) ×ˢ univ) K G ((hV.prod isOpen_univ).prod isOpen_univ)
    hG hK hKconv hKU ε hε
  refine ⟨min (r / 2) (min 1 η), lt_min hrhalf (lt_min zero_lt_one hη), ?_⟩
  intro w hw
  have hwd : dist w z < min (r / 2) (min 1 η) := by
    simpa only [dist_eq_norm] using hw
  have hpdist : dist w.1 z.1 ≤ dist w z := le_max_left _ _
  have hydist : dist w.2 z.2 ≤ dist w z := le_max_right _ _
  have hwr : dist w.1 z.1 < r / 2 :=
    hpdist.trans_lt (hwd.trans_le (min_le_left _ _))
  have hw1 : dist w.2 z.2 < 1 :=
    hydist.trans_lt (hwd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hwη : dist w z < η :=
    hwd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwp : w.1 ∈ V := hball hwr.le
  have hwNorm : ‖w.2‖ ≤ ‖z.2‖ + 1 := norm_le_norm_add_const_of_dist_le hw1.le
  have hmem (q : Q) (y : BoundedContinuousFunction T E)
      (hq : dist q z.1 ≤ r / 2) (hy : ‖y‖ ≤ ‖z.2‖ + 1) (t : T) :
      ((q, y t), theta t) ∈ K := by
    exact ⟨⟨hq, by simpa only [Metric.mem_closedBall, dist_zero_right] using
      (y.norm_coe_le_norm t).trans hy⟩, htheta_range t⟩
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).2
  intro t
  have harg :
      ‖((w.1, w.2 t), theta t) - ((z.1, z.2 t), theta t)‖ ≤ ‖w - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_prod_same_right, Prod.dist_eq]
    exact max_le hpdist ((BoundedContinuousFunction.dist_coe_le_dist t).trans hydist)
  have hargη : ‖((w.1, w.2 t), theta t) - ((z.1, z.2 t), theta t)‖ < η :=
    harg.trans_lt (by simpa only [dist_eq_norm] using hwη)
  have hh := hrem _
    (hmem z.1 z.2 (by simpa only [dist_self] using hrhalf.le)
      (le_add_of_nonneg_right zero_le_one) t)
    _ (hmem w.1 w.2 hwr.le hwNorm t) hargη
  have hbound := hh.trans (mul_le_mul_of_nonneg_left harg hε.le)
  change ‖N (w.1, w.2) t - N (z.1, z.2) t - L (w - z) t‖ ≤ ε * ‖w - z‖
  rw [hN w.1 hwp w.2 t, hN z.1 hz z.2 t, hL]
  simpa only [Prod.mk_sub_mk, sub_self, Prod.fst_sub, Prod.snd_sub,
    sub_apply] using hbound

/-- The supplied pointwise derivative is the genuine Fréchet derivative of superposition.

Source: parent compact-coefficient superposition, step 4, expanding §2.4, lines 265–267.
Use `compactPath_uniformRemainder` for each positive tolerance. Its radius supplies a neighborhood
of zero on which the translated remainder is at most that tolerance times the increment norm;
the little-o characterization of `HasFDerivAt` then applies without dividing by the increment.
-/
theorem compactPath_hasFDerivAt
    (V : Set Q) (hV : IsOpen V) (theta : T → ℝ)
    (htheta_range : ∀ t : T, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : (Q × E) × ℝ → F)
    (hG : ContDiffOn ℝ 1 G ((V ×ˢ univ) ×ˢ univ))
    (N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F)
    (hN : ∀ p ∈ V, ∀ y : BoundedContinuousFunction T E, ∀ t : T,
      N (p, y) t = G ((p, y t), theta t))
    (z : Q × BoundedContinuousFunction T E) (hz : z.1 ∈ V)
    (L : (Q × BoundedContinuousFunction T E) →L[ℝ] BoundedContinuousFunction T F)
    (hL : ∀ (a : Q × BoundedContinuousFunction T E) (t : T),
      L a t = fderiv ℝ G ((z.1, z.2 t), theta t) ((a.1, a.2 t), 0)) :
    HasFDerivAt N L z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hrem⟩ :=
    compactPath_uniformRemainder V hV theta htheta_range G hG N hN z hz L hL ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Q × BoundedContinuousFunction T E) hδ]
    with a ha
  have ha' : ‖a‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  simpa only [add_sub_cancel_left] using
    hrem (z + a) (by simpa only [add_sub_cancel_left] using ha')

/-- A continuous compact-coefficient lift, together with the derivative criterion needed by the
parent's finite-order induction. The derivative operator's construction remains an explicit input.

Source: parent compact-coefficient superposition, steps 1–4, expanding §2.4, lines 265–267.
Obtain the continuous lift from `continuousCompactSuperposition` using the C¹ input's continuity.
At every point of the open path domain, apply `compactPath_hasFDerivAt` to any candidate with the
displayed formula. This packages exactly the integration point for the coefficient-operator worker;
it does not assume differentiability of the lift or claim higher-order smoothness.
-/
theorem continuousCompactSuperposition_with_hasFDerivAt
    (V : Set Q) (hV : IsOpen V) (theta : T → ℝ) (htheta : Continuous theta)
    (htheta_range : ∀ t : T, 0 ≤ theta t ∧ theta t ≤ 1)
    (G : (Q × E) × ℝ → F)
    (hG : ContDiffOn ℝ 1 G ((V ×ˢ univ) ×ˢ univ)) :
    ∃ N : Q × BoundedContinuousFunction T E → BoundedContinuousFunction T F,
      (∀ p ∈ V, ∀ y : BoundedContinuousFunction T E, ∀ t : T,
        N (p, y) t = G ((p, y t), theta t)) ∧
      ContinuousOn N (V ×ˢ univ) ∧
      (∀ z : Q × BoundedContinuousFunction T E, z.1 ∈ V →
        ∀ L : (Q × BoundedContinuousFunction T E) →L[ℝ] BoundedContinuousFunction T F,
        (∀ (a : Q × BoundedContinuousFunction T E) (t : T),
          L a t = fderiv ℝ G ((z.1, z.2 t), theta t) ((a.1, a.2 t), 0)) →
        HasFDerivAt N L z) := by
  obtain ⟨N, hN, hcont, _⟩ :=
    continuousCompactSuperposition V hV theta htheta htheta_range G hG.continuousOn
  exact ⟨N, hN, hcont, fun z hz L hL ↦
    compactPath_hasFDerivAt V hV theta htheta_range G hG N hN z hz L hL⟩

end Hilbert16
