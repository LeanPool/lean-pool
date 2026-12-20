/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorBoundedSampling

/-! # Native Selector Physical Character -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

theorem τ_bd {s t : ℝ≥0} (h : s ≤ t) (x : World ι) :
    τ R s x ≤ ((t : ℝ) / (R.B.floor * R.B.lo)).toNNReal := by
  apply NNReal.coe_le_coe.mp
  exact
    (inverseTime_le_div (op R) (speed R) (mul_pos R.B.hp R.B.hl)
          (fun z => R.B.density_lower ((R.γ, R.p), z)) s x).trans
      ((div_le_div_of_nonneg_right (show (s : ℝ) ≤ t from h) (mul_pos R.B.hp R.B.hl).le).trans
        (Real.le_coe_toNNReal _))

theorem timed_mg (h : IsProbabilityMeasure R.ν) :
    Martingale (fun t x => char R θ l (τ R t x) x) (filtration R) R.ν := by
  have m := char_mg R θ l h
  have c (x : World ι) : Continuous (char R θ l · x) :=
    (char_cont R θ l).comp (f := fun t => (t, x)) (continuous_id.prodMk continuous_const)
  apply of_sets
  · intro t
    exact
      native_adaptedContinuous_stopped_measurable (history R) (char R θ l) (char_ad R θ l) c
        (τ R t) (τ_stop R t)
  · intro t
    obtain ⟨K, k⟩ := char_bound R θ l ((t : ℝ) / (R.B.floor * R.B.lo)).toNNReal
    have v :=
      native_adaptedContinuous_stopped_measurable (history R) (char R θ l) (char_ad R θ l) c
        (τ R t) (τ_stop R t)
    exact
      Integrable.of_bound (v.mono (τ_stop R t).measurableSpace_le le_rfl).aestronglyMeasurable
        K (ae_of_all _ fun x => k _ (τ_bd R le_rfl x) _)
  · intro s t st A a
    let H := ((t : ℝ) / (R.B.floor * R.B.lo)).toNNReal
    exact
      (bounded_test m _ (τ_stop R s) H (τ_bd R st) a c (char_bound R θ l _)).trans
        (bounded_test m _ (τ_stop R t) H (τ_bd R le_rfl) ((filtration R).mono st A a) c
            (char_bound R θ l _)).symm

/-- The operational Fourier symbol divided by the local physical density. -/
def phi (q : Pt) :=
  (R.π q)⁻¹ • symbol R θ l q.2
theorem pi_pos (q : Pt) : 0 < R.π q := by
  simpa only [R.lift_rho, project_repr] using R.S.density_pos (reprPt q)

theorem phi_cont : Continuous (phi R θ l) :=
  ((Cells.rho_cont R.D R.k R.p).inv₀ fun q => (pi_pos R q).ne').smul
    ((sym_cont R θ l).comp continuous_snd)

theorem physical_compensation (t : ℝ≥0) (x : World ι) :
    costClock R θ l (τ R t x) x.2.1 =
      ∫ u in 0..(t : ℝ), phi R θ l (location R u.toNNReal x) := by
  let g := fun u : ℝ => speed R (op R u.toNNReal x)
  let f := fun u : ℝ => ∫ r in 0..u, g r
  let b := fun u : ℝ => phi R θ l (location R u.toNNReal x)
  have cg : Continuous g :=
    (speed R).continuous.comp ((op R).continuous continuous_real_toNNReal continuous_const)
  have co : Continuous (origin (ι := ι)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have cb : Continuous b :=
    (phi_cont R θ l).comp
      (co.comp ((process R).continuous continuous_real_toNNReal continuous_const))
  have der (u : ℝ) : HasDerivAt f (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 u)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have ft : f (τ R t x) = t := inverseTime_clock (op R) (speed R) _ _ t x
  have f0 : f 0 = 0 := by simp [f]
  have fst (u : ℝ≥0) :
    f u =
      liftedIso (op R) (speed R) (mul_pos R.B.hp R.B.hl)
        (fun z => R.B.density_lower ((R.γ, R.p), z)) (0, x) u := by
    change f u = ∫ r in 0..(u : ℝ), speed R (op R (r + 0).toNNReal x)
    simp only [add_zero]
    rfl
  have inv (u : ℝ≥0) : τ R (f u).toNNReal x = u := by
    let L :=
      liftedIso (op R) (speed R) (mul_pos R.B.hp R.B.hl)
        (fun z => R.B.density_lower ((R.γ, R.p), z)) (0, x)
    have h0 : 0 ≤ f u := by
      rw [fst]
      exact (liftedIso_zero _ _ _ _ _).ge.trans (L.monotone u.2)
    apply NNReal.eq
    change L.symm ((f u).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ h0, fst]
    exact L.symm_apply_apply _
  have e :=
    intervalIntegral.integral_deriv_smul_comp (a := 0) (b := (τ R t x : ℝ)) (fun u _ => der u)
      cg.continuousOn cb
  rw [ft, f0] at e
  rw [cumul, ← e]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (τ R t x).coe_nonneg] at hu
  have a : process R (f u).toNNReal x = op R u.toNNReal x := by
    change op R (τ R (f u).toNNReal x) x = _
    rw [show τ R (f u).toNNReal x = u.toNNReal from by
        simpa only [Real.coe_toNNReal _ hu.1] using inv u.toNNReal]
  simp only [Function.comp_apply, g, b, location, phi]
  rw [a, speed_eq, smul_smul, mul_inv_cancel₀ (pi_pos R _).ne', one_smul]
  rfl
end Restart
end C201.AppendixB.Selector.Common
