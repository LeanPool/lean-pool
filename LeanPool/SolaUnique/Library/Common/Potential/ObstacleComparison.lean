/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Flux
public import LeanPool.SolaUnique.Library.Common.Potential.Supersolution
public import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs

/-!
# The obstacle variational inequality and comparison
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ContDiff ENNReal NNReal

namespace PLaplace

/-- The obstacle solution formulation gives the variational inequality with the Sobolev correction.
-/
theorem obstacleVI_of_sol {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hΛ : 0 ≤ Λ)
    (hb : StructureOn Q p ν Λ b) (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q)
    (hBb : Bornology.IsBounded (B : Set (Fin n → ℝ))) {ψ : (Fin n → ℝ) → ℝ} {K : NNReal}
    (hK : LipschitzWith K ψ) (w : zeroTraceSubspace B p)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ y in (B : Set (Fin n → ℝ)), dot (b y ((fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad y) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
    {h : (Fin n → ℝ) → ℝ}
    (hh : h =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] (fun y => ψ y +
      (w : SobolevSpace B p).value y)) :
    ∃ H : (Fin n → ℝ) → (Fin n → ℝ), MemSobolevLoc B p Fact.out h H ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (B : Set (Fin n → ℝ)) → (∀ y ∈ (B : Set (Fin n → ℝ)), ψ y ≤ h y + φ y) →
        Integrable (fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
            (volume.restrict (B : Set (Fin n → ℝ))) ∧
          0 ≤ ∫ y in (B : Set (Fin n → ℝ)),
            dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  set F0 : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => lineDeriv ℝ ψ y (Pi.single i 1) with hF0def
  have hF0 : MemLp F0 (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    PLaplace.memLp_lipschitzGrad hK _
  have hbB : StructureOn B p ν Λ b := PLaplace.structureOn_mono hb hBQ
  set H : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y => F0 y + (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y) with hHdef
  have hψm : MemLp ψ (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) := by
    obtain ⟨C, hC⟩ := hBb.isCompact_closure.exists_bound_of_continuousOn
      hK.continuous.continuousOn
    exact MemLp.of_bound hK.continuous.aestronglyMeasurable C
      ((ae_restrict_iff' hBm).2 (ae_of_all _ fun y hy => hC y (subset_closure hy)))
  have hhm : MemLp h (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    (hψm.add (Lp.memLp (w : SobolevSpace B p).value)).ae_eq hh.symm
  have hHm : MemLp H (ENNReal.ofReal p) (volume.restrict (B : Set (Fin n → ℝ))) :=
    hF0.add (PLaplace.memLp_gradField _)
  have hwg : HasWeakGradient B h H := by
    have h0 : HasWeakGradient B (⇑(w : SobolevSpace B p).value)
        (fun y i => (w : SobolevSpace B p).grad y i) := (w : SobolevSpace B p).property
    have h1 := PLaplace.hasWeakGradient_add (PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hK) h0
    exact PLaplace.hasWeakGradient_congr_ae_coord h1 hh.symm (ae_of_all _ fun y i => rfl)
  refine ⟨H, ⟨fun V _ hVB => hhm.mono_measure (Measure.restrict_mono
      (subset_closure.trans hVB) le_rfl), fun V _ hVB => hHm.mono_measure (Measure.restrict_mono
      (subset_closure.trans hVB) le_rfl), hwg⟩, fun φ hφ hφc hφs hadm => ?_⟩
  obtain ⟨zφ, hzv, hzg⟩ := PLaplace.exists_zeroTrace_test (Ω := B) (p := p) hφ hφc hφs
  have hDφ : ∀ᵐ y ∂(volume.restrict (B : Set (Fin n → ℝ))),
      (EuclideanSpace.equiv (Fin n) ℝ) ((zφ : SobolevSpace B p).grad y) =
        fun i => fderiv ℝ φ y (Pi.single i 1) := by
    filter_upwards [hzg] with y hy
    funext i
    exact hy i
  have hz0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      ⇑((w + (1 : ℝ) • zφ : zeroTraceSubspace B p) : SobolevSpace B p).value := by
    filter_upwards [PLaplace.value_add_smul w zφ 1, hzv, hh, ae_restrict_mem hBm] with y h1 h2 h3 hy
    rw [Pi.zero_apply, h1, h2, one_mul]
    have h4 := hadm y hy
    rw [h3] at h4
    linarith
  have hvz := hvi _ hz0
  have heq : (fun y => dot (b y (F0 y + (EuclideanSpace.equiv (Fin n) ℝ)
        ((w : SobolevSpace B p).grad y)))
        ((EuclideanSpace.equiv (Fin n) ℝ)
            (((w + (1 : ℝ) • zφ : zeroTraceSubspace B p) : SobolevSpace B p).grad y) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
      =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    filter_upwards [PLaplace.gradField_add_smul w zφ 1, hDφ] with y h1 h2
    rw [h1, one_smul, add_sub_cancel_left, h2]
  have hint : Integrable (fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
      (volume.restrict (B : Set (Fin n → ℝ))) := by
    refine (PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hbB hF0 (w : SobolevSpace B p))
      (PLaplace.memLp_gradField (zφ : SobolevSpace B p))).congr ?_
    filter_upwards [hDφ] with y hy
    rw [hy]
  exact ⟨hint, hvz.trans_eq (integral_congr_ae heq)⟩

/-- A continuous representative of a variational solution gives a solution in the comparison
formulation. -/
theorem obstacleSolvable_of_VI_sol {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ}
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hK : LipschitzWith K ψ) {h : (Fin n → ℝ) → ℝ}
    {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hjet : MemSobolevLoc ⟨Metric.ball x r, Metric.isOpen_ball⟩ p hp h H)
    (hcont : ContinuousOn h (Metric.closedBall x r))
    (hge : ∀ y ∈ Metric.closedBall x r, ψ y ≤ h y)
    (hvi : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball x r → (∀ y ∈ Metric.ball x r, ψ y ≤ h y + φ y) →
      Integrable (fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
          (volume.restrict (Metric.ball x r)) ∧
        0 ≤ ∫ y in Metric.ball x r, dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1))) :
    IsSupersolution ⟨Metric.ball x r, Metric.isOpen_ball⟩ p b h H ∧
      ∀ U : TopologicalSpace.Opens (Fin n → ℝ), (U : Set (Fin n → ℝ)) ⊆ Metric.ball x r →
        (∀ y ∈ (U : Set (Fin n → ℝ)), ψ y < h y) →
        ∃ H' : (Fin n → ℝ) → (Fin n → ℝ), IsSubsolution U p b h H' ∧
          IsSupersolution U p b h H' := by
  set B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x r, Metric.isOpen_ball⟩ with hB
  have hBm : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  -- the supersolution property
  have hsupB : IsSupersolution B p b h H := ⟨hp, hjet, fun φ hφ hφc hφs hφ0 =>
    hvi φ hφ hφc hφs fun y hy =>
      (hge y (Metric.ball_subset_closedBall hy)).trans (le_add_of_nonneg_right (hφ0 y))⟩
  refine ⟨hsupB, fun U hU hpos => ⟨H, ?_, ?_⟩⟩
  · -- the subsolution property on `U`
    obtain ⟨_, hjetU, -⟩ := PLaplace.isSupersolution_mono hsupB hU
    refine ⟨hp, hjetU, fun φ hφ hφc hφs hφ0 => ?_⟩
    have hφB : tsupport φ ⊆ Metric.ball x r := hφs.trans hU
    have z : ∀ y ∈ Metric.ball x r \ (U : Set (Fin n → ℝ)),
        dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := fun y hy => by
      have h0 : (fun i => fderiv ℝ φ y (Pi.single i 1)) = 0 := by
        funext i
        rw [PLaplace.fderiv_eq_zero_of_notMem hφs hy.2]
        simp
      rw [h0, PLaplace.dot_zero]
    obtain ⟨i1, -⟩ := hvi φ hφ hφc hφB fun y hy =>
      (hge y (Metric.ball_subset_closedBall hy)).trans (le_add_of_nonneg_right (hφ0 y))
    refine ⟨IntegrableOn.mono_set i1 hU, ?_⟩
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBm hU z]
    -- a positive gap between `h` and `ψ` on the support of `φ`
    obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ y ∈ tsupport φ, δ ≤ h y - ψ y := by
      rcases (tsupport φ).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact hy.elim⟩
      · have hc : ContinuousOn (fun y => h y - ψ y) (tsupport φ) :=
          (hcont.mono (hφB.trans Metric.ball_subset_closedBall)).sub hK.continuous.continuousOn
        obtain ⟨y0, hy0, hmin⟩ := hφc.isCompact.exists_isMinOn hne hc
        exact ⟨h y0 - ψ y0, sub_pos.2 (hpos y0 (hφs hy0)), fun y hy => isMinOn_iff.1 hmin y hy⟩
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    set t : ℝ := δ / (|Mφ| + 1) with ht
    have htpos : 0 < t := div_pos hδ (by positivity)
    have hφt : ContDiff ℝ ∞ (fun y => -t * φ y) := contDiff_const.mul hφ
    have hd : ∀ y, (fun i => fderiv ℝ (fun y => -t * φ y) y (Pi.single i 1)) =
        (-t) • (fun i => fderiv ℝ φ y (Pi.single i 1)) := fun y => by
      funext i
      rw [fderiv_const_mul (hφ.differentiable (by simp) y)]
      simp
    have hadm : ∀ y ∈ Metric.ball x r, ψ y ≤ h y + -t * φ y := fun y hy => by
      by_cases hys : y ∈ tsupport φ
      · have h1 := hgap y hys
        have h2 : t * φ y ≤ δ := by
          have hφy : φ y ≤ |Mφ| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMφ y).trans
            (le_abs_self _))
          calc t * φ y ≤ t * |Mφ| := mul_le_mul_of_nonneg_left hφy htpos.le
            _ ≤ t * (|Mφ| + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
            _ = δ := by rw [ht]; field_simp
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hys, mul_zero, add_zero]
        exact hge y (Metric.ball_subset_closedBall hy)
    obtain ⟨-, i2⟩ := hvi _ hφt hφc.mul_left ((tsupport_mul_subset_right).trans hφB) hadm
    simp only [hd, PLaplace.dot_smul] at i2
    rw [integral_const_mul] at i2
    nlinarith
  · exact PLaplace.isSupersolution_mono hsupB hU

/-- An obstacle solution is a weak supersolution. -/
theorem obstacle_isSupersolution {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x))) :
    IsSupersolution B p b (fun y => ψ y + (w : SobolevSpace B p).value y)
      (fun y => (fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)) := by
  have hp1 : 1 < p := by linarith
  have hp : 1 ≤ p := Fact.out
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hF0 : MemLp (fun x (i : Fin n) => lineDeriv ℝ ψ x (Pi.single i 1)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) := PLaplace.memLp_lipschitzGrad hψ _
  have hwg : HasWeakGradient B (fun y => ψ y + (w : SobolevSpace B p).value y)
      (fun y => (fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)) := by
    have h0 : HasWeakGradient B (⇑(w : SobolevSpace B p).value)
        (fun y i => (w : SobolevSpace B p).grad y i) := (w : SobolevSpace B p).property
    exact PLaplace.hasWeakGradient_congr_ae_coord
      (PLaplace.hasWeakGradient_add (PLaplace.hasWeakGradient_of_lipschitz (Ω := B) hψ) h0)
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun y i => rfl)
  refine ⟨hp, ⟨fun V hVc hVB => (PLaplace.memLp_of_continuous hψ.continuous hVc _).add
      ((Lp.memLp _).mono_measure (Measure.restrict_mono (subset_closure.trans hVB) le_rfl)),
    fun V _ hVB => (hF0.add (PLaplace.memLp_gradField _)).mono_measure
      (Measure.restrict_mono (subset_closure.trans hVB) le_rfl), hwg⟩,
    fun φ hφ hφc hφs hφ0 => ?_⟩
  obtain ⟨zφ, hzv, hzg⟩ := PLaplace.exists_zeroTrace_test (Ω := B) (p := p) hφ hφc hφs
  have hz0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      ⇑((w + (1 : ℝ) • zφ : zeroTraceSubspace B p) : SobolevSpace B p).value := by
    filter_upwards [PLaplace.value_add_smul w zφ 1, hzv, hw0] with y h1 h2 h3
    simp only [Pi.zero_apply] at h3 ⊢
    rw [h1, h2, one_mul]
    linarith [hφ0 y]
  have hvz := hvi _ hz0
  have heq : (fun y => dot (b y ((fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
        ((EuclideanSpace.equiv (Fin n) ℝ)
            (((w + (1 : ℝ) • zφ : zeroTraceSubspace B p) : SobolevSpace B p).grad y) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
      =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      fun y => dot (b y ((fun i => lineDeriv ℝ ψ y (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad y)))
        (fun i => fderiv ℝ φ y (Pi.single i 1)) := by
    filter_upwards [PLaplace.gradField_add_smul w zφ 1, hzg] with y h1 h2
    rw [h1, one_smul, add_sub_cancel_left]
    congr 1
    funext i
    exact h2 i
  have hint := (PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb hF0 (w :
      SobolevSpace B p))
    (PLaplace.memLp_gradField (zφ : SobolevSpace B p)))
  refine ⟨hint.congr ?_, hvz.trans_eq (integral_congr_ae heq)⟩
  filter_upwards [hzg] with y hy
  congr 1
  funext i
  exact hy i

/-- Subtracting or adding the positive-part difference gives admissible nonnegative competitors. -/
theorem competitors_nonneg {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {ψ₁ ψ₂ : (Fin n → ℝ) → ℝ} (hψ : ∀ x, ψ₁ x ≤ ψ₂ x)
    {w₁ w₂ d : zeroTraceSubspace B p}
    (hw₁ : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w₁ : SobolevSpace B p).value)
    (hw₂ : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w₂ : SobolevSpace B p).value)
    (hdv : ⇑(d : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      (fun x => max (((w₁ - w₂ : zeroTraceSubspace B p) : SobolevSpace B p).value x -
        (ψ₂ x - ψ₁ x) - 0) 0)) :
    0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        ⇑((w₁ - d : zeroTraceSubspace B p) : SobolevSpace B p).value ∧
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        ⇑((w₂ + (1 : ℝ) • d : zeroTraceSubspace B p) : SobolevSpace B p).value := by
  constructor
  · filter_upwards [PLaplace.value_sub w₁ d, hdv, PLaplace.value_sub w₁ w₂, hw₁, hw₂] with x h1
      h2 h3 h4 h5
    have h4' : (0 : ℝ) ≤ (w₁ : SobolevSpace B p).value x := h4
    have h5' : (0 : ℝ) ≤ (w₂ : SobolevSpace B p).value x := h5
    change (0 : ℝ) ≤ _
    rw [h1, h2, h3, sub_nonneg]
    have := hψ x
    exact max_le (by linarith) h4'
  · filter_upwards [PLaplace.value_add_smul w₂ d 1, hdv, hw₂] with x h1 h2 h3
    have h3' : (0 : ℝ) ≤ (w₂ : SobolevSpace B p).value x := h3
    change (0 : ℝ) ≤ _
    rw [h1, h2, one_mul]
    exact add_nonneg h3' (le_max_right _ _)

/-- The added positive-part competitor gives a nonnegative flux pairing. -/
theorem obstacle_VI_add_ge {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {A : (Fin n → ℝ) → (Fin n → ℝ)}
    {w d : zeroTraceSubspace B p}
    (hvi : 0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ)
          (((w + (1 : ℝ) • d : zeroTraceSubspace B p) : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x))) :
    0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x)) := by
  have heq : (fun x => dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ)
          (((w + (1 : ℝ) • d : zeroTraceSubspace B p) : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] fun x => dot (b x (A x))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x)) := by
    filter_upwards [PLaplace.gradField_add_smul w d 1] with x hx
    rw [hx, one_smul, add_sub_cancel_left]
  exact hvi.trans_eq (integral_congr_ae heq)

/-- The subtracted positive-part competitor gives a nonpositive flux pairing. -/
theorem obstacle_VI_sub_le {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {A : (Fin n → ℝ) → (Fin n → ℝ)}
    {w d : zeroTraceSubspace B p}
    (hvi : 0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ)
          (((w - d : zeroTraceSubspace B p) : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x))) :
    ∫ x in (B : Set (Fin n → ℝ)), dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x)) ≤ 0 := by
  have heq : (fun x => dot (b x (A x))
      ((EuclideanSpace.equiv (Fin n) ℝ)
          (((w - d : zeroTraceSubspace B p) : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] fun x => -dot (b x (A x))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((d : SobolevSpace B p).grad x)) := by
    filter_upwards [PLaplace.gradField_sub w d] with x hx
    rw [hx, sub_sub_cancel_left]
    simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have h := hvi.trans_eq (integral_congr_ae heq)
  rw [integral_neg] at h
  linarith

/-- The obstacle inequality bounds the flux pairing with a downward admissible test. -/
theorem obstacle_test_le {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {F0 : (Fin n → ℝ) → (Fin n → ℝ)} {w : zeroTraceSubspace B p}
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {t : ℝ} (ht0 : 0 < t) {P : zeroTraceSubspace B p}
    (hPw : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      t * (P : SobolevSpace B p).value x ≤ (w : SobolevSpace B p).value x) :
    ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x)) ≤ 0 := by
  have hZ0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      ⇑((w + (-t) • P : zeroTraceSubspace B p) : SobolevSpace B p).value := by
    filter_upwards [PLaplace.value_add_smul w P (-t), hPw] with x h1 h2
    simp only [Pi.zero_apply]
    rw [h1]
    linarith
  have hvz := hvi _ hZ0
  have e : ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((EuclideanSpace.equiv (Fin n) ℝ)
          (((w + (-t) • P : zeroTraceSubspace B p) : SobolevSpace B p).grad x) -
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)) =
      -t * ∫ x in (B : Set (Fin n → ℝ)), dot (b x (F0 x +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [PLaplace.gradField_add_smul w P (-t)] with x hx
    rw [hx, add_sub_cancel_left, PLaplace.dot_smul]
  rw [e] at hvz
  nlinarith

/-- An obstacle solution is bounded above by a superharmonic comparison function dominating the
obstacle. -/
theorem le_of_contact {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) {B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBc : IsCompact (closure (B : Set (Fin n → ℝ))))
    (hBQ : closure (B : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ))) {h ψ : (Fin n → ℝ) → ℝ}
    (hhc : ContinuousOn h (closure (B : Set (Fin n → ℝ))))
    (hψc : ContinuousOn ψ (closure (B : Set (Fin n → ℝ))))
    (hψu : ∀ x ∈ closure (B : Set (Fin n → ℝ)), (ψ x : EReal) ≤ u x)
    (hbdry : ∀ x ∈ frontier (B : Set (Fin n → ℝ)), h x ≤ ψ x)
    (hsol : ∀ U : TopologicalSpace.Opens (Fin n → ℝ), (U : Set (Fin n → ℝ)) ⊆ B →
      (∀ x ∈ (U : Set (Fin n → ℝ)), ψ x < h x) →
      ∃ H : (Fin n → ℝ) → (Fin n → ℝ), IsSubsolution U p b h H ∧ IsSupersolution U p b h H) :
    ∀ x ∈ (B : Set (Fin n → ℝ)), (h x : EReal) ≤ u x := by
  obtain ⟨-, -, -, -, -, hcomp⟩ := hu
  have hBo : IsOpen (B : Set (Fin n → ℝ)) := B.isOpen
  have hUo : IsOpen ((B : Set (Fin n → ℝ)) ∩ (fun x => h x - ψ x) ⁻¹' Set.Ioi 0) :=
    ((hhc.mono subset_closure).sub (hψc.mono subset_closure)).isOpen_inter_preimage hBo isOpen_Ioi
  set U : TopologicalSpace.Opens (Fin n → ℝ) := ⟨_, hUo⟩ with hU
  have hUB : (U : Set (Fin n → ℝ)) ⊆ B := Set.inter_subset_left
  have hclU : closure (U : Set (Fin n → ℝ)) ⊆ closure (B : Set (Fin n → ℝ)) := closure_mono hUB
  have hpos : ∀ x ∈ (U : Set (Fin n → ℝ)), ψ x < h x := fun x hx => sub_pos.1 hx.2
  obtain ⟨H, hsub, hsup⟩ := hsol U hUB hpos
  intro x hx
  by_cases hxψ : h x ≤ ψ x
  · exact (EReal.coe_le_coe_iff.2 hxψ).trans (hψu x (subset_closure hx))
  · have hxU : x ∈ (U : Set (Fin n → ℝ)) := ⟨hx, sub_pos.2 (not_le.1 hxψ)⟩
    refine hcomp U (hBc.of_isClosed_subset isClosed_closure hclU) (hclU.trans hBQ) h
      (hhc.mono hclU) ⟨H, hsub, hsup⟩ (fun y hy => ?_) x hxU
    have hyB : y ∈ closure (B : Set (Fin n → ℝ)) := hclU hy.1
    have hyle : h y ≤ ψ y := by
      by_cases hyB' : y ∈ (B : Set (Fin n → ℝ))
      · by_contra hlt
        push Not at hlt
        have hyU : y ∈ (U : Set (Fin n → ℝ)) := ⟨hyB', sub_pos.2 hlt⟩
        exact hy.2 (by rw [U.isOpen.interior_eq]; exact hyU)
      · exact hbdry y ⟨hyB, by rw [hBo.interior_eq]; exact hyB'⟩
    exact (EReal.coe_le_coe_iff.2 hyle).trans (hψu y hyB)

/-- The epsilon comparison argument orders a subsolution and supersolution from their boundary
values. -/
theorem le_of_comparison_eps {n : ℕ} (hn : 0 < n) {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn D p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {h v : (Fin n → ℝ) → ℝ} {H G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hsub : IsSubsolution D p b h H) (hsup : IsSupersolution D p b v G)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKD : K ⊆ (D : Set (Fin n → ℝ))) {ε : ℝ}
    (hoff : ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), y ∉ K → h y - ε ≤ v y) :
    ∀ᵐ y ∂(volume.restrict (D : Set (Fin n → ℝ))), h y ≤ v y + ε := by
  have hp1 : 1 < p := hb.1
  obtain ⟨hpv, hjh, htest⟩ := hsub
  obtain ⟨hpv', hjv, htest'⟩ := hsup
  have hjet : MemSobolevLoc D p hpv (fun x => max (h x - v x - ε) 0)
      (fun x => if ε < h x - v x then H x - G x else 0) :=
    PLaplace.posPart_locJet hpv (PLaplace.memSobolevLoc_sub hpv hjh hjv) ε
  obtain ⟨hwL, hWL, hwW⟩ := hjet
  set w : (Fin n → ℝ) → ℝ := fun x => max (h x - v x - ε) 0 with hw
  set W : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if ε < h x - v x then H x - G x else 0 with hW
  have hwx : ∀ x, w x = max (h x - v x - ε) 0 := fun x => rfl
  have hWx : ∀ x, W x = if ε < h x - v x then H x - G x else 0 := fun x => rfl
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hwK : w =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] K.indicator w := by
    filter_upwards [hoff] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hwx]
      exact max_eq_right (by linarith [hx hxK])
  have hWK : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ i, W x i = K.indicator W x i := by
    filter_upwards [hoff] with x hx i
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hWx, ite_eq_right (not_lt.2 (by linarith [hx hxK]))]
  have hgrad : HasWeakGradient D (K.indicator w) (K.indicator W) :=
    PLaplace.hasWeakGradient_congr_ae_coord hwW hwK hWK
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hψ : MemLp (K.indicator w) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 (PLaplace.memLp_of_isCompact hwL hK hKD)
  have hΨ : MemLp (K.indicator W) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 (PLaplace.memLp_of_isCompact hWL hK hKD)
  have hB : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (D : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (H x) - b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
          (volume.restrict (D : Set (Fin n → ℝ))) ∧
        ∫ x in (D : Set (Fin n → ℝ)),
          dot (b x (H x) - b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0 := by
    intro φ hφ hφc hφD hφ0
    obtain ⟨h1, h2⟩ := htest φ hφ hφc hφD hφ0
    obtain ⟨h1', h2'⟩ := htest' φ hφ hφc hφD hφ0
    have e : (fun x => dot (b x (H x) - b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =
        fun x => dot (b x (H x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) -
          dot (b x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      funext x
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [e]
    exact ⟨h1.sub h1', by rw [integral_sub h1 h1']; linarith⟩
  have hBq : ∀ L : Set (Fin n → ℝ), IsCompact L → L ⊆ (D : Set (Fin n → ℝ)) →
      MemLp (fun x => b x (H x) - b x (G x)) (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict L) := fun L hL hLD =>
    (PLaplace.memLp_flux_on_compact hb hΛ hjh.2.1 hL hLD).sub (PLaplace.memLp_flux_on_compact hb
        hΛ hjv.2.1 hL hLD)
  obtain ⟨hI, hle⟩ := PLaplace.integral_dot_nonpos_of_jet (Q := D)
    (B := fun x => b x (H x) - b x (G x)) hp1 hB hBq hK hKD
    (fun x => Set.indicator_nonneg (fun y _ => le_max_right _ _) x)
    (fun x hx => Set.indicator_of_notMem hx _) (fun x hx => Set.indicator_of_notMem hx _)
    (hψ.locallyIntegrable hp1') hΨ hgrad
  have hmon : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η) := by
    filter_upwards [hm] with x hx ξ η
    by_cases hξη : ξ = η
    · rw [hξη, sub_self, sub_self, PLaplace.dot_zero]
    · exact (hx ξ η hξη).le
  have hnn : 0 ≤ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x => dot (b x (H x) - b x (G x)) (K.indicator W x) := by
    filter_upwards [hmon] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, hWx]
      by_cases hc : ε < h x - v x
      · rw [ite_eq_left hc]
        exact hx _ _
      · rw [ite_eq_right hc, PLaplace.dot_zero]
        exact le_refl _
    · rw [Set.indicator_of_notMem hxK, PLaplace.dot_zero]
      exact le_refl _
  have hzero : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x) - b x (G x)) (K.indicator W x) = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 hzero
  have hΨ0D : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), K.indicator W x = 0 := by
    filter_upwards [hae0, hm] with x hx0 hx
    simp only [Pi.zero_apply] at hx0
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK] at hx0 ⊢
      rw [hWx] at hx0 ⊢
      by_cases hc : ε < h x - v x
      · rw [ite_eq_left hc] at hx0 ⊢
        by_contra hne
        have hHG : H x ≠ G x := fun e => hne (by rw [e, sub_self])
        have := hx (H x) (G x) hHG
        linarith
      · rw [ite_eq_right hc]
    · exact Set.indicator_of_notMem hxK _
  have hΨ0 : K.indicator W =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' D.isOpen.measurableSet] at hΨ0D
    filter_upwards [hΨ0D] with x hx
    by_cases hxD : x ∈ (D : Set (Fin n → ℝ))
    · exact hx hxD
    · exact Set.indicator_of_notMem (fun h' => hxD (hKD h')) _
  have hψ0 := PLaplace.ae_eq_zero_of_grad_ae_eq_zero hn hK hKD
    (fun x hx => Set.indicator_of_notMem hx _) (fun x hx => Set.indicator_of_notMem hx _)
    (hψ.locallyIntegrable hp1') (hΨ.locallyIntegrable hp1') hΨ0 hgrad
  filter_upwards [hwK, ae_restrict_of_ae hψ0] with x hx1 hx2
  rw [Pi.zero_apply, ← hx1, hwx] at hx2
  linarith [le_max_left (h x - v x - ε) 0]

/-- The weak maximum principle bounds a subsolution by its constant boundary upper bound. -/
theorem le_of_isSubsolution {n : ℕ} (hn : 0 < n) {D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hDc : IsCompact (closure (D : Set (Fin n → ℝ)))) {p ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hb : StructureOn D p ν Λ b)
    {h : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hc : ContinuousOn h (closure (D : Set (Fin n → ℝ)))) (hsub : IsSubsolution D p b h H)
    {k : ℝ} (hk : ∀ y ∈ frontier (D : Set (Fin n → ℝ)), h y ≤ k) :
    ∀ y ∈ (D : Set (Fin n → ℝ)), h y ≤ k := by
  have hp1 : 1 < p := hb.1
  have hp0 : 0 < p := by linarith
  obtain ⟨hpv, hjet, htest⟩ := hsub
  suffices hε : ∀ ε : ℝ, 0 < ε → ∀ y ∈ (D : Set (Fin n → ℝ)), h y ≤ k + ε by
    intro y hy
    exact le_of_forall_pos_le_add fun ε hε' => hε ε hε' y hy
  intro ε hε
  set c := k + ε with hc_def
  set K : Set (Fin n → ℝ) := closure (D : Set (Fin n → ℝ)) ∩ h ⁻¹' Set.Ici c with hK_def
  have hKc : IsClosed K := hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hK : IsCompact K := hDc.of_isClosed_subset hKc Set.inter_subset_left
  have hKm : MeasurableSet K := hKc.measurableSet
  have hKD : K ⊆ (D : Set (Fin n → ℝ)) := by
    rintro y ⟨hy1, hy2⟩
    by_contra hyD
    have hyf : y ∈ frontier (D : Set (Fin n → ℝ)) := by
      rw [frontier, D.isOpen.interior_eq]
      exact ⟨hy1, hyD⟩
    have h1 := hk y hyf
    have h2 : c ≤ h y := hy2
    linarith
  have hlt : ∀ x ∈ (D : Set (Fin n → ℝ)), x ∉ K → h x < c := by
    intro x hx hxK
    by_contra hlt
    exact hxK ⟨subset_closure hx, le_of_not_gt hlt⟩
  -- the test `(h - c)₊` restricted to `K`, and its gradient
  obtain ⟨hwL, hWL, hwW⟩ := PLaplace.posPart_locJet hpv hjet c
  set w : (Fin n → ℝ) → ℝ := fun x => max (h x - c) 0 with hw
  set W : (Fin n → ℝ) → (Fin n → ℝ) := fun x => if c < h x then H x else 0 with hW
  have hwx : ∀ x, w x = max (h x - c) 0 := fun x => rfl
  have hWx : ∀ x, W x = if c < h x then H x else 0 := fun x => rfl
  have hwK : ∀ x ∈ (D : Set (Fin n → ℝ)), w x = K.indicator w x := by
    intro x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hwx]
      exact max_eq_right (by linarith [hlt x hx hxK])
  have hWK : ∀ x ∈ (D : Set (Fin n → ℝ)), W x = K.indicator W x := by
    intro x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hWx]
      exact ite_eq_right (not_lt.2 (hlt x hx hxK).le)
  have hgrad : HasWeakGradient D (K.indicator w) (K.indicator W) :=
    PLaplace.hasWeakGradient_congrOn hwW hwK hWK
  have hp1' : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp1.le
  have hwKL : MemLp w (ENNReal.ofReal p) (volume.restrict K) :=
    PLaplace.memLp_of_isCompact hwL hK hKD
  have hWKL : MemLp W (ENNReal.ofReal p) (volume.restrict K) :=
    PLaplace.memLp_of_isCompact hWL hK hKD
  have hψ : MemLp (K.indicator w) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hwKL
  have hΨ : MemLp (K.indicator W) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hWKL
  -- the weak sign against the test
  obtain ⟨hI, hle⟩ := PLaplace.integral_dot_nonpos_of_jet (Q := D) (B := fun x => b x (H x)) hp1
    htest (fun L hL hLD => PLaplace.memLp_flux_on_compact hb hΛ hjet.2.1 hL hLD) hK hKD
    (fun x => Set.indicator_nonneg (fun y _ => le_max_right _ _) x)
    (fun x hx => Set.indicator_of_notMem hx _) (fun x hx => Set.indicator_of_notMem hx _)
    (hψ.locallyIntegrable hp1') hΨ hgrad
  -- coercivity: the integrand is nonnegative, so it vanishes a.e.
  have hcoer := hb.2.2
  have hnn : 0 ≤ᵐ[volume.restrict (D : Set (Fin n → ℝ))]
      fun x => dot (b x (H x)) (K.indicator W x) := by
    filter_upwards [hcoer] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, hWx]
      by_cases hcx : c < h x
      · rw [ite_eq_left hcx]
        exact le_trans (mul_nonneg hν.le (Real.rpow_nonneg (PLaplace.len_nonneg _) _)) (hx (H x)).1
      · rw [ite_eq_right hcx, PLaplace.dot_zero]
        exact le_refl _
    · rw [Set.indicator_of_notMem hxK, PLaplace.dot_zero]
      exact le_refl _
  have hzero : ∫ x in (D : Set (Fin n → ℝ)), dot (b x (H x)) (K.indicator W x) = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hI).1 hzero
  have hΨ0D : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), K.indicator W x = 0 := by
    filter_upwards [hae0, hcoer] with x hx0 hx
    simp only [Pi.zero_apply] at hx0
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK] at hx0 ⊢
      rw [hWx] at hx0 ⊢
      by_cases hcx : c < h x
      · rw [ite_eq_left hcx] at hx0 ⊢
        have hco : ν * len (H x) ^ p ≤ 0 := (hx (H x)).1.trans (le_of_eq hx0)
        have hl0 : len (H x) ^ p = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hco hν)
            (Real.rpow_nonneg (PLaplace.len_nonneg _) _)
        have hl : len (H x) = 0 :=
          ((Real.rpow_eq_zero_iff_of_nonneg (PLaplace.len_nonneg _)).1 hl0).1
        have hn0 : ‖H x‖ ≤ 0 := hl ▸ PLaplace.norm_le_len (H x)
        exact norm_le_zero_iff.1 hn0
      · rw [ite_eq_right hcx]
    · exact Set.indicator_of_notMem hxK _
  have hΨ0 : K.indicator W =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' D.isOpen.measurableSet] at hΨ0D
    filter_upwards [hΨ0D] with x hx
    by_cases hxD : x ∈ (D : Set (Fin n → ℝ))
    · exact hx hxD
    · exact Set.indicator_of_notMem (fun h' => hxD (hKD h')) _
  -- hence the test vanishes a.e., so `h ≤ c` a.e. in `D`
  have hψ0 := PLaplace.ae_eq_zero_of_grad_ae_eq_zero hn hK hKD
    (fun x hx => Set.indicator_of_notMem hx _) (fun x hx => Set.indicator_of_notMem hx _)
    (hψ.locallyIntegrable hp1') (hΨ.locallyIntegrable hp1') hΨ0 hgrad
  have hleD : ∀ᵐ x ∂volume, x ∈ (D : Set (Fin n → ℝ)) → h x ≤ c := by
    filter_upwards [hψ0] with x hx hxD
    rw [Pi.zero_apply, ← hwK x hxD, hwx] at hx
    have := le_max_left (h x - c) 0
    linarith
  -- continuity upgrades the a.e. bound
  intro y hy
  by_contra hcy
  push Not at hcy
  have hU : IsOpen ((D : Set (Fin n → ℝ)) ∩ h ⁻¹' Set.Ioi c) :=
    (hc.mono subset_closure).isOpen_inter_preimage D.isOpen isOpen_Ioi
  have hpos : 0 < volume ((D : Set (Fin n → ℝ)) ∩ h ⁻¹' Set.Ioi c) :=
    hU.measure_pos volume ⟨y, hy, hcy⟩
  have hnull : volume ((D : Set (Fin n → ℝ)) ∩ h ⁻¹' Set.Ioi c) = 0 := by
    rw [ae_iff] at hleD
    refine measure_mono_null (fun x hx => ?_) hleD
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨hx.1, hx.2⟩
  exact hpos.ne' hnull

/-- Solutions for ordered obstacles are ordered almost everywhere. -/
theorem obstacle_VI_le {n : ℕ} (hn : 1 ≤ n) {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hB : Bornology.IsBounded (B : Set (Fin n → ℝ)))
    {ν Λ : ℝ} (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {ψ₁ ψ₂ : (Fin n → ℝ) → ℝ} {K₁ K₂ : NNReal} (hψ₁ : LipschitzWith K₁ ψ₁)
    (hψ₂ : LipschitzWith K₂ ψ₂) (hψ : ∀ x, ψ₁ x ≤ ψ₂ x) {w₁ w₂ : zeroTraceSubspace B p}
    (hw₁ : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w₁ : SobolevSpace B p).value)
    (hw₂ : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w₂ : SobolevSpace B p).value)
    (hvi₁ : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ₁ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w₁ : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w₁ : SobolevSpace B p).grad x)))
    (hvi₂ : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ₂ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w₂ : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w₂ : SobolevSpace B p).grad x))) :
    ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      ψ₁ x + (w₁ : SobolevSpace B p).value x ≤ ψ₂ x + (w₂ : SobolevSpace B p).value x := by
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  obtain ⟨d, hdv, hGd⟩ := PLaplace.exists_posPart_diff hp1 hψ₁ hψ₂ hψ w₁ w₂
  obtain ⟨hz₁, hz₂⟩ := competitors_nonneg hψ hw₁ hw₂ hdv
  have hG0 := PLaplace.truncated_grad_eq_zero_of_monoDefect hm hGd
    (PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb (PLaplace.memLp_lipschitzGrad
        hψ₁ _)
      (w₁ : SobolevSpace B p)) (PLaplace.memLp_gradField (d : SobolevSpace B p)))
    (PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb (PLaplace.memLp_lipschitzGrad
        hψ₂ _)
      (w₂ : SobolevSpace B p)) (PLaplace.memLp_gradField (d : SobolevSpace B p)))
    ((obstacle_VI_sub_le (hvi₁ _ hz₁)).trans (obstacle_VI_add_ge (hvi₂ _ hz₂)))
  filter_upwards [hdv, PLaplace.value_eq_zero_of_grad hn hB hG0, PLaplace.value_sub w₁ w₂]
    with x h1 h2 h3
  rw [h2, h3] at h1
  have h4 := le_max_left ((w₁ : SobolevSpace B p).value x - (w₂ : SobolevSpace B p).value x -
    (ψ₂ x - ψ₁ x) - 0) 0
  rw [← h1] at h4
  linarith

/-- Capping a superharmonic function at a constant preserves superharmonicity. -/
theorem isSuperharmonic_min {n : ℕ} (hn : 0 < n) {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) (k : ℝ) :
    IsSuperharmonic Q p b (fun x => min (u x) (k : EReal)) := by
  obtain ⟨⟨ν, Λ, hν, hΛ, hS, hmono⟩, hp, hbot, hlsc, -, hcomp⟩ := hu
  have hne : ∀ x ∈ (Q : Set (Fin n → ℝ)), min (u x) (k : EReal) ≠ ⊥ := fun x hx =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot x hx)) (EReal.bot_lt_coe k)).ne'
  refine ⟨⟨ν, Λ, hν, hΛ, hS, hmono⟩, hp, hne, hlsc.inf lowerSemicontinuousOn_const, ?_, ?_⟩
  · intro x hx
    exact ⟨x, mem_connectedComponentIn hx, hne x hx,
      ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne⟩
  · intro D hDc hDQ h hh hsol hbd y hy
    obtain ⟨H, hsub, hsup⟩ := hsol
    have h1 : ∀ z ∈ frontier (D : Set (Fin n → ℝ)), (h z : EReal) ≤ u z := fun z hz =>
      (hbd z hz).trans (min_le_left _ _)
    have h2 : ∀ z ∈ frontier (D : Set (Fin n → ℝ)), h z ≤ k := fun z hz =>
      EReal.coe_le_coe_iff.1 ((hbd z hz).trans (min_le_right _ _))
    have h3 := le_of_isSubsolution hn hDc hν hΛ.le
      (PLaplace.structureOn_mono hS (subset_closure.trans hDQ)) hh hsub h2 y hy
    exact le_min (hcomp D hDc hDQ h hh ⟨H, hsub, hsup⟩ h1 y hy) (EReal.coe_le_coe_iff.2 h3)

end PLaplace
