/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CFCResolventHeat
public import LeanPool.C187.C187ComplexL2Resolvent
public import LeanPool.C187.C187ShiftedWeakResolvent
public import LeanPool.C187.C187StrongCFC

/-! The heat multiplier recovers the real native weak graph resolvents. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem shifted_positive_injective (R : H →L[ℂ] H) (hR : R.IsPositive)
    {q : ℝ} (hq : 0 ≤ q) :
    Function.Injective (fun x : H => x + q • R x) := by
  intro x y hxy
  let z := x - y
  have hz : z + q • R z = 0 := by
    calc
      _ = (x + q • R x) - (y + q • R y) := by
        simp only [z, map_sub, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hxy
  have hz' : z + (q : ℂ) • R z = 0 := hz
  have hinner := congrArg (fun v => RCLike.re ⟪v, z⟫_ℂ) hz'
  have hp := mul_nonneg hq (hR.re_inner_nonneg_left z)
  change RCLike.re ⟪z + (q : ℂ) • R z, z⟫_ℂ = RCLike.re ⟪0, z⟫_ℂ at hinner
  have hterm : RCLike.re ⟪(q : ℂ) • R z, z⟫_ℂ = q * RCLike.re ⟪R z, z⟫_ℂ := by
    exact congrArg RCLike.re (inner_smul_real_left (𝕜 := ℂ) (R z) z q) |>.trans
      (RCLike.smul_re _ _)
  rw [inner_add_left, map_add, hterm, inner_zero_left, map_zero,
    ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hinner
  have hnorm : ‖z‖ ^ 2 = 0 := le_antisymm (by linarith only [hinner, hp]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "R₂" => Lp ℝ 2 μ
local notation "C₂" => Lp ℂ 2 μ

private theorem cutoffRational_unique {A D : C₂ →L[ℂ] C₂}
    (hA : A.IsPositive) {q : ℝ} (hq : 0 < q)
    (hD : (1 + q • A) * D = A) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) • cutoffCFCHeat A t) = D := by
  apply ContinuousLinearMap.ext
  intro f
  apply shifted_positive_injective A hA hq.le
  have hmul := one_add_smul_cutoffCFCResolvent_mul A hA hq
  have he := congrArg (fun T : C₂ →L[ℂ] C₂ => T f) (hmul.trans hD.symm)
  have hint := integral_discount_cutoffCFCHeat A hA hq
  exact (congrArg (fun T : C₂ →L[ℂ] C₂ => T f + q • A (T f)) hint).trans he

/-- Recover the shifted exact real weak solver from the positive-time
functional calculus on the complexification of the same ambient L². -/
theorem integral_heat_eq_graph_resolvent
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : E →L[ℝ] R₂)
    (S T : R₂ →L[ℝ] E) {s d : ℝ} (hd : s < d)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ)
    (hT : ∀ f y, addGraphMass B J (d - s) (T f) y = ⟪f, J y⟫_ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) •
      (Real.exp (s * t) • cutoffCFCHeat (l2Complexify (J.comp S)) t)) =
      l2Complexify (J.comp T) := by
  let A : C₂ →L[ℂ] C₂ := l2Complexify (J.comp S)
  let D : C₂ →L[ℂ] C₂ := l2Complexify (J.comp T)
  let q := d - s
  have hA : A.IsPositive := l2Complexify_isPositive (weakGraph_ambient_positive hB hsym J S hS)
  have hq : 0 < q := sub_pos.mpr hd
  have hzero : ∀ f y, addGraphMass B J 0 (S f) y = ⟪f, J y⟫_ℝ := by
    intro f y
    rw [addGraphMass_apply, zero_mul, add_zero, hS]
  have hshift (f : R₂) : J (T f) + q • J (S (J (T f))) = J (S f) := by
    simpa only [sub_zero] using weakGraph_resolvent_shift hB J (a := 0) (b := q)
      le_rfl S T hzero hT f
  have hreal : (1 + q • J.comp S) * J.comp T = J.comp S := by
    apply ContinuousLinearMap.ext
    intro f
    exact hshift f
  have hD : (1 + q • A) * D = A := by
    have h := congrArg l2Complexify hreal
    simpa only [l2Complexify_mul, l2Complexify_add, l2Complexify_one, l2Complexify_real_smul,
      A, D] using h
  calc
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) • cutoffCFCHeat A t := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      change Real.exp (-d * t) • (Real.exp (s * t) • cutoffCFCHeat A t) =
        Real.exp (-q * t) • cutoffCFCHeat A t
      rw [smul_smul, ← Real.exp_add, show -d * t + s * t = -q * t by dsimp [q]; ring]
    _ = _ := cutoffRational_unique hA hq hD

/-- The real heat pairing between two states as a continuous linear functional of the operator. -/
noncomputable def heatPairCLM (f k : R₂) : (C₂ →L[ℂ] C₂) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ (l2OfReal k)).comp
    (ContinuousLinearMap.apply ℂ C₂ (l2OfReal f))).restrictScalars ℝ)

/-- A real scalar heat matrix element, with real data on the same measure. -/
noncomputable def realCutoffHeatPair (R : R₂ →L[ℝ] R₂) (s : ℝ) (f k : R₂) (t : ℝ) : ℝ :=
  Real.exp (s * t) * heatPairCLM f k (cutoffCFCHeat (l2Complexify R) t)

theorem continuousOn_realCutoffHeatPair (R : R₂ →L[ℝ] R₂) (hR : R.IsPositive)
    (s : ℝ) (f k : R₂) :
    ContinuousOn (realCutoffHeatPair R s f k) (Ioi (0 : ℝ)) :=
  (show Continuous (fun t : ℝ => Real.exp (s * t)) by fun_prop).continuousOn.mul
    ((heatPairCLM f k).continuous.comp_continuousOn
      (continuousOn_cutoffCFCHeat _ (l2Complexify_isPositive hR).isSelfAdjoint))

private theorem discount_realCutoffHeatPair (R : R₂ →L[ℝ] R₂) (s d : ℝ)
    (f k : R₂) (t : ℝ) :
    Real.exp (-d * t) * realCutoffHeatPair R s f k t =
      heatPairCLM f k (Real.exp (-(d - s) * t) • cutoffCFCHeat (l2Complexify R) t) := by
  rw [realCutoffHeatPair, map_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  rw [show -d * t + s * t = -(d - s) * t by ring]

theorem integrableOn_discount_realCutoffHeatPair (R : R₂ →L[ℝ] R₂) (hR : R.IsPositive)
    {s d : ℝ} (hd : s < d) (f k : R₂) :
    IntegrableOn (fun t => Real.exp (-d * t) * realCutoffHeatPair R s f k t) (Ioi 0) := by
  have hi := integrableOn_discount_cutoffCFCHeat _ (l2Complexify_isPositive hR).isSelfAdjoint
    (sub_pos.mpr hd)
  apply ((heatPairCLM f k).integrable_comp hi).congr
  exact ae_of_all _ (fun t => (discount_realCutoffHeatPair R s d f k t).symm)

theorem integral_discount_realCutoffHeatPair_eq_weak
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsCoercive B)
    (hsym : ∀ x y, B x y = B y x) (J : E →L[ℝ] R₂)
    (S T : R₂ →L[ℝ] E) {s d : ℝ} (hd : s < d)
    (hS : ∀ f y, B (S f) y = ⟪f, J y⟫_ℝ)
    (hT : ∀ f y, addGraphMass B J (d - s) (T f) y = ⟪f, J y⟫_ℝ) (f k : R₂) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * realCutoffHeatPair (J.comp S) s f k t) =
      ⟪J (T f), k⟫_ℝ := by
  let A : C₂ →L[ℂ] C₂ := l2Complexify (J.comp S)
  let L := heatPairCLM f k
  let Z (t : ℝ) := Real.exp (-(d - s) * t) • cutoffCFCHeat A t
  have hi : IntegrableOn Z (Ioi (0 : ℝ)) := integrableOn_discount_cutoffCFCHeat A
    (l2Complexify_isPositive (weakGraph_ambient_positive hB hsym J S hS)).isSelfAdjoint
    (sub_pos.mpr hd)
  calc
    _ = ∫ t in Ioi (0 : ℝ), L (Z t) := by
      apply integral_congr_ae
      exact ae_of_all _ (discount_realCutoffHeatPair (J.comp S) s d f k)
    _ = L (∫ t in Ioi (0 : ℝ), Z t) := L.integral_comp_comm hi
    _ = L (l2Complexify (J.comp T)) := by
      apply congrArg L
      calc
        _ = ∫ t in Ioi (0 : ℝ), Real.exp (-d * t) •
            (Real.exp (s * t) • cutoffCFCHeat A t) := by
          apply integral_congr_ae
          refine ae_of_all _ fun t => ?_
          change Real.exp (-(d - s) * t) • cutoffCFCHeat A t =
            Real.exp (-d * t) • (Real.exp (s * t) • cutoffCFCHeat A t)
          rw [smul_smul, ← Real.exp_add, show -d * t + s * t = -(d - s) * t by ring]
        _ = _ := integral_heat_eq_graph_resolvent hB hsym J S T hd hS hT
    _ = _ := by
      change (⟪l2OfReal k, l2Complexify (J.comp T) (l2OfReal f)⟫_ℂ).re = _
      rw [re_inner_l2_eq_parts, l2Re_ofReal, l2Re_complexify, l2Re_ofReal, l2Im_ofReal,
        inner_zero_left, add_zero]
      exact real_inner_comm _ _

/-- The scalar heat transform recovers the solution of the ambient
resolvent shift equation, including when the ambient operator has a kernel. -/
theorem integral_discount_realCutoffHeatPair_eq_of_shift
    (R : R₂ →L[ℝ] R₂) (hR : R.IsPositive) {s d : ℝ} (hd : s < d)
    (f k u : R₂) (hu : u + (d - s) • R u = R f) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) * realCutoffHeatPair R s f k t) = ⟪u, k⟫_ℝ := by
  let q := d - s
  let A : C₂ →L[ℂ] C₂ := l2Complexify R
  have hq : 0 < q := sub_pos.mpr hd
  have hA : A.IsPositive := l2Complexify_isPositive hR
  let Z (t : ℝ) := Real.exp (-q * t) • cutoffCFCHeat A t
  let D : C₂ →L[ℂ] C₂ := ∫ t in Ioi (0 : ℝ), Z t
  let L := heatPairCLM f k
  have hI : IntegrableOn Z (Ioi (0 : ℝ)) :=
    integrableOn_discount_cutoffCFCHeat A hA.isSelfAdjoint hq
  have hcomplex : l2OfReal u + q • A (l2OfReal u) = A (l2OfReal f) := by
    have he := congrArg l2OfReal hu
    simpa only [map_add, map_smul, A, l2Complexify_ofReal, q] using he
  have hD : D (l2OfReal f) + q • A (D (l2OfReal f)) = A (l2OfReal f) := by
    have hR := one_add_smul_cutoffCFCResolvent_mul A hA hq
    have hL := integral_discount_cutoffCFCHeat A hA hq
    have he := congrArg (fun T : C₂ →L[ℂ] C₂ => ((1 + q • A) * T) (l2OfReal f)) hL
    exact he.trans (congrArg (fun T : C₂ →L[ℂ] C₂ => T (l2OfReal f)) hR)
  have hDf : D (l2OfReal f) = l2OfReal u :=
    shifted_positive_injective A hA hq.le (hD.trans hcomplex.symm)
  calc
    _ = ∫ t in Ioi (0 : ℝ), L (Z t) := by
      apply integral_congr_ae
      exact ae_of_all _ (discount_realCutoffHeatPair R s d f k)
    _ = L D := L.integral_comp_comm hI
    _ = _ := by
      change (⟪l2OfReal k, D (l2OfReal f)⟫_ℂ).re = _
      rw [hDf, re_inner_l2_eq_parts, l2Re_ofReal, l2Re_ofReal, l2Im_ofReal,
          inner_zero_left, add_zero]
      exact real_inner_comm _ _

theorem realCutoffHeatPair_eq_re_inner (R : R₂ →L[ℝ] R₂) (s : ℝ) (f k : R₂) (t : ℝ) :
    realCutoffHeatPair R s f k t =
      (⟪l2OfReal k, (Real.exp (s * t) • cutoffCFCHeat (l2Complexify R) t)
        (l2OfReal f)⟫_ℂ).re := by
  change Real.exp (s * t) * heatPairCLM f k (cutoffCFCHeat (l2Complexify R) t) =
    heatPairCLM f k (Real.exp (s * t) • cutoffCFCHeat (l2Complexify R) t)
  rw [map_smul, smul_eq_mul]

/-- Strong convergence of the real weak resolvents implies convergence of
their actual positive-time heat matrix elements. -/
theorem tendsto_realCutoffHeatPair_of_strong {ι : Type*} {l : Filter ι}
    {R : ι → R₂ →L[ℝ] R₂} {T : R₂ →L[ℝ] R₂} {C : ℝ}
    (hR : ∀ i, (R i).IsPositive) (hT : T.IsPositive)
    (hRC : ∀ i, ‖R i‖ ≤ C) (hTC : ‖T‖ ≤ C)
    (hstrong : ∀ x, Tendsto (fun i => R i x) l (𝓝 (T x)))
    (s : ℝ) (f k : R₂) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => realCutoffHeatPair (R i) s f k t) l (𝓝 (realCutoffHeatPair T s f k t)) := by
  have hlim := tendsto_cfc_apply_of_strong
    (fun i => (l2Complexify_isPositive (hR i)).isSelfAdjoint)
        (l2Complexify_isPositive hT).isSelfAdjoint
    (fun i => (norm_l2Complexify_le (R i)).trans (hRC i)) ((norm_l2Complexify_le T).trans hTC)
    (tendsto_l2Complexify_apply hstrong) (cutoffHeatSymbol t)
    (continuous_cutoffHeatSymbol ht).continuousOn (l2OfReal f)
  have hcont : Continuous (fun y : C₂ => (⟪l2OfReal k, Real.exp (s * t) • y⟫_ℂ).re) := by
    exact Complex.continuous_re.comp
      ((innerSL ℂ (l2OfReal k)).continuous.comp
        ((continuous_const (y := Real.exp (s * t))).smul continuous_id))
  simp_rw [realCutoffHeatPair_eq_re_inner]
  exact (hcont.tendsto _).comp hlim

end C187.PassB
