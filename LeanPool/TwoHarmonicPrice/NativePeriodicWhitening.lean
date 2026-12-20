/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeAngularGrid

/-! # Native Periodic Whitening -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

namespace Circle
variable {d : ℕ} {p : State d} {D : Fields p} {s : NativeCurrentSign} {X : Field Ω (Fin d)}

omit [IsFiniteMeasure P] in
theorem area_ad {a : Proc Ω} (ad : ∀ t, Measurable[F t] (a t))
    (c : ∀ ω, Continuous (fun t => a t ω)) (t : ℝ≥0) : StronglyMeasurable[F t] (area a t) := by
  let g := fun r : ℝ => a (min t r.toNNReal)
  have h :
    @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace _ _ _ (F t)) _ (fun z => g z.1 z.2) := by
    let : MeasurableSpace Ω := F t
    exact
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => (c ω).comp (continuous_const.min continuous_real_toNNReal))
        (fun r => (ad _).mono (F.mono (min_le_left t r.toNNReal)) le_rfl)
  have e : area a t = fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ), g r ω := by
    funext ω
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [g, min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  rw [e]
  let : MeasurableSpace Ω := F t
  exact h.stronglyMeasurable.integral_prod_left'

omit [IsFiniteMeasure P] in
theorem transport {J I : Proc Ω} (m : Martingale J F P)
    (ad : ∀ t, StronglyMeasurable[F t] (I t)) (ae : ∀ t, J t =ᵐ[P] I t) : Martingale I F P :=
  ⟨ad, fun s t st => (condExp_congr_ae (ae t).symm).trans ((m.condExp_ae_eq st).trans (ae s))⟩

theorem Periodic.lift (u : Periodic F P X D s) :
    VectorMG F P (noise X (D.drift s)) (covAt X D) := by
  obtain ⟨K, hk, _, bd⟩ := D.bounded s
  have c (i : Fin d) (ω : Ω) : Continuous (fun t => driftPath X (D.drift s) i t ω) :=
    (D.drift_smooth s i).continuous.comp (u.cont ω)
  have ad (i : Fin d) (t : ℝ≥0) : StronglyMeasurable[F t] (noise X (D.drift s) i t) := by
    have a :=
      area_ad (F := F) (a := driftPath X (D.drift s) i)
        (fun t => (D.drift_smooth s i).continuous.measurable.comp (u.ad t)) (c i) t
    exact
      ((((measurable_pi_apply i).comp (u.ad t)).sub
                  (((measurable_pi_apply i).comp (u.ad 0)).mono (F.mono bot_le) le_rfl)).sub
              a.measurable).div_const
          _ |>.stronglyMeasurable
  choose I h using fun i => allRows_exists u.vector (u.reg false i)
  refine
    ⟨fun i => transport (h i).mg (ad i) (u.read i (h i)), ?_, ?_, ?_, ?_,
      ⟨K, hk, fun t ω i j => bd _ _ _⟩, fun ω i j => (D.mc i j).continuous.comp (u.cont ω)⟩
  · exact
      ae_of_all _ fun ω i =>
        ((((continuous_apply i).comp (u.cont ω)).sub continuous_const).sub
              (area_cont (c i ω))).div_const
          _
  · exact fun i => ae_of_all _ fun ω => by simp [noise, area_zero]
  · intro i j
    have a := (h i).pair (h j) u.vector (u.reg false i) (u.reg false j)
    rw [row_cov] at a
    have ca (ω : Ω) : Continuous (fun t => entry (covAt X D) i j t ω) :=
      (D.mc i j).continuous.comp (u.cont ω)
    exact
      transport a
        (fun t =>
          ((ad i t).mul (ad j t)).sub
            (area_ad (F := F) (a := entry (covAt X D) i j)
              (fun r => (D.mc i j).continuous.measurable.comp (u.ad r)) ca t))
        (fun t => ((u.read i (h i) t).mul (u.read j (h j) t)).sub EventuallyEq.rfl)
  · exact fun i j =>
      (D.mc i j).continuous.measurable.comp
        (measurable_uncurry_of_continuous_of_measurable u.cont
          (fun t => (u.ad t).mono (F.le t) le_rfl))

theorem Periodic.whiten (u : Periodic F P X D s) (L : D.Factor) :
    ∃ W : Fin d → Proc Ω,
      VectorMG F P W (eye Ω (Fin d)) ∧
        ∀ i, AllRows F P (matRow (along X L.S) i) W (noise X (D.drift s) i) := by
  obtain ⟨C, _, _, hc, _, bs, _⟩ :=
    native_periodic_lift_euler_coefficients p D.pp (D.drift s) L.S (D.drift_smooth s) L.sc
      (fun x z => by
        funext i; rw [Fields.drift, nativeLiftSignedDrift, D.beta_per, D.vper]
        rfl)
      L.sp
  obtain ⟨K, hk, bd⟩ := L.bd
  obtain ⟨W, w, _, r⟩ :=
    whiten_reconstruct u.lift (along X L.S) (along X (fun x => (L.S x)⁻¹))
      (along_regular u.ad u.cont (fun i j => (L.sc i j).continuous) hc bs)
      (along_regular u.ad u.cont (fun i j => (L.dc i j).continuous) hk bd)
      (fun t ω => (L.eq _).symm) (fun t ω => L.inv _)
  exact ⟨W, w, r⟩

end Circle
end Bridge
end C201.AppendixB.Path
