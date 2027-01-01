/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoincareScale

/-! # Theorem A(d) on the form domain, including arbitrary representatives -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [CompleteSpace F] [SigmaFinite μ]
    [SecondCountableTopology X] [LocallyCompactSpace X] [μ.Regular] [BorelSpace X] in
theorem _root_.LiYau.FormData.LocalDomain.locallyIntegrableOn [IsLocallyFiniteMeasure μ]
    [OpensMeasurableSpace X] {U : Set X} (hf : D.LocalDomain U f) : LocallyIntegrableOn f U μ := by
  intro x hx
  obtain ⟨V,o,i,a,e⟩ := hf x hx
  obtain ⟨W,j,k⟩ := (Lp.memLp (D.j a)).locallyIntegrable (by norm_num) x
  refine ⟨V ∩ W,mem_nhdsWithin_of_mem_nhds (inter_mem (o.mem_nhds i) j),
    (k.mono_set inter_subset_right).congr_fun_ae ?_⟩
  apply ae_restrict_of_ae_restrict_of_subset inter_subset_left
  exact (ae_restrict_iff' o.measurableSet).mpr e

omit [CompleteSpace X] [μ.IsOpenPosMeasure] [CompleteSpace F] [SigmaFinite μ]
    [SecondCountableTopology X] [LocallyCompactSpace X] [μ.Regular] [BorelSpace X] in
theorem _root_.LiYau.FormData.LocalDomain.congr_open [OpensMeasurableSpace X]
    {U : Set X} {g : X → ℝ} (hf : D.LocalDomain U f) (o : IsOpen U)
    (e : f =ᵐ[μ.restrict U] g) : D.LocalDomain U g := by
  intro x hx
  obtain ⟨V,b,i,a,j⟩ := hf x hx
  refine ⟨V ∩ U,b.inter o,⟨i,hx⟩,a,?_⟩
  filter_upwards [j,(ae_restrict_iff' o.measurableSet).mp e] with y hy he h'
  exact (hy h'.1).trans (he h'.2)

namespace Kernel
variable {A Λ δ ε r R q : ℝ} {o : X}
include K m

theorem poincare_measurable (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r) (hq : 1 ≤ q)
    (hf : D.LocalDomain (ball o r) f) (b : Measurable f) (j : IntegrableOn f (ball o r) μ) :
    let C := ballConstant A δ (thetaA A)
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ q ∂μ ≤
      ENNReal.ofReal (C * r * exp (C * (√Λ * r))) ^ q *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ q ∂μ := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.intrinsicPoincare h d m
  have a : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,_,k⟩ := thetaA_spec hA
  have u : 0 ≤ √Λ * r := by positivity
  have l : Λ * r^2 ≤ (1 + √Λ * r)^2 := by
    calc
      _ = (√Λ * r)^2 := by rw [mul_pow,Real.sq_sqrt hΛ]
      _ ≤ _ := by gcongr; linarith
  exact (G.poincare_A_K hA hΛ hδ i k a (by linarith) hr l b hf j hq).trans
    (mul_le_mul_left (poincare_factor hA hδ i u hr hq) _)


theorem poincare_integral (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r) (hq : 1 ≤ q)
    (hf : D.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant A δ (thetaA A)
    ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ q ∂μ ≤
      ENNReal.ofReal (C * r * exp (C * (√Λ * r))) ^ q *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ q ∂μ := by
  let : ProperSpace X := h.intrinsic_proper d m
  have j := (hf.locallyIntegrableOn.integrableOn_isCompact
    (isCompact_closedBall o r |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
      ).mono_set subset_closure
  let g := j.aestronglyMeasurable.mk f
  have e : f =ᵐ[μ.restrict (ball o r)] g := j.aestronglyMeasurable.ae_eq_mk
  have i := K.poincare_measurable h d m hA hΛ hδ L hr hq
    ((hf.mono subset_closure).congr_open isOpen_ball e)
    j.aestronglyMeasurable.measurable_mk (j.congr_fun_ae e)
  have a : h.localGamma d f =ᵐ[μ.restrict (ball o r)] h.localGamma d g := by
    apply h.localGamma_local d isOpen_ball (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp e
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (i.trans (le_of_eq ?_))
  · filter_upwards [e] with x hx
    simp only [hx,average_congr e]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [a] with x hx
  rw [hx]

/-- The same ball occurs on both sides. The power form also allows infinite energy. -/
theorem poincare (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r) (hq : 1 ≤ q)
    (hf : D.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant A δ (thetaA A)
    ((μ (ball o r))⁻¹ *
      ∫⁻ x in ball o r, ENNReal.ofReal |f x - ⨍ y in ball o r, f y ∂μ| ^ q ∂μ) ^ q⁻¹ ≤
      ENNReal.ofReal (C * r * exp (C * (√Λ * r))) * ((μ (ball o r))⁻¹ *
        ∫⁻ x in ball o r, ENNReal.ofReal (√(h.localGamma d f x)) ^ q ∂μ) ^ q⁻¹ := by
  have a : 0 < q := by linarith
  have b := (inv_pos.mpr a).le
  refine le_trans (ENNReal.rpow_le_rpow
    (mul_le_mul_right (K.poincare_integral h d m hA hΛ hδ L hr hq hf) _) b) ?_
  rw [mul_left_comm,ENNReal.mul_rpow_of_nonneg _ _ b,← ENNReal.rpow_mul,
    mul_inv_cancel₀ a.ne',ENNReal.rpow_one]

end Kernel
end
end LiYau.FormData.IsDirichlet
