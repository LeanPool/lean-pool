/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorDivergence

/-! # Native Selector Generator Law -/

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

/-- The lifted physical position from the chosen initial representative and displacement. -/
def X (t : ℝ≥0) (x : World ι) : CoverPt :=
  reprPt (origin x) + move R t x

theorem X_ad (t : ℝ≥0) : Measurable[filtration R t] (X R t) :=
  (repr_meas.comp (origin_ad R t)).add (move_ad R t)

theorem X_cont (x : World ι) : Continuous (X R · x) :=
  continuous_const.add
    ((disp_cont R).comp (f := fun t => (τ R t x, x)) ((τ_cont R x).prodMk continuous_const))

theorem move_zero (x : World ι) : move R 0 x = 0 := by
  have e : τ R 0 x = 0 := inverseTime_zero (op R) (speed R) _ _ x
  unfold move
  rw [e]
  apply Prod.ext
  · exact clockedDisplacement_zero _ (selectorClock_zero _ _ _ _) _ _ _
  · change Real.sqrt (2 * R.γ) * x.2.1.2.1 0 = 0
    rw [x.2.1.2.2, mul_zero]

theorem X_origin (x : World ι) : X R 0 x = reprPt (origin x) := by rw [X, move_zero, add_zero]

theorem X_proj (t : ℝ≥0) (x : World ι) : projectPt (X R t x) = location R t x := by
  have a (u v : CoverPt) : projectPt (u + v) = projectPt u + projectPt v :=
    Prod.ext (_root_.map_add quotient u.1 v.1) (AddCircle.coe_add 1 u.2 v.2)
  rw [X, a, project_repr, loc_eq]

theorem X_char_factor (o : CoverPt) (t : ℝ≥0) (x : World ι) :
    test θ l o (X R t x) = test θ l o (X R 0 x) * Y R θ l t x := by
  rw [X_origin, X, test, test, Y, ← Complex.exp_add]
  simp [wave]
  congr 1
  ring

theorem generator_law (h : IsProbabilityMeasure R.ν) (o : CoverPt) :
    Martingale
      (fun t x =>
        test θ l o (X R t x) - ∫ u in 0..(t : ℝ), operator R (test θ l o) (X R u.toNNReal x))
      (filtration R) R.ν := by
  let Z := fun x => test θ l o (X R 0 x)
  let H := fun (t : ℝ≥0) x =>
    Y R θ l t x -
      ∫ u in 0..(t : ℝ), Y R θ l u.toNNReal x * phi R θ l (location R u.toNNReal x)
  have m : Martingale H (filtration R) R.ν := additive R θ l h
  have ct : Continuous (test θ l o) := by unfold test wave; fun_prop
  have z (t) : StronglyMeasurable[filtration R t] Z :=
    (ct.measurable.comp (X_ad R 0)).stronglyMeasurable.mono ((filtration R).mono bot_le)
  have iz (t) : Integrable (fun x => Z x * H t x) R.ν :=
    (m.integrable t).bdd_mul ((z t).mono ((filtration R).le _)).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have a : Martingale (fun t x => Z x * H t x) (filtration R) R.ν := by
    refine ⟨fun t => (z t).mul (m.stronglyMeasurable t), fun s t st => ?_⟩
    exact
      (condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (z s) (iz t)
            (m.integrable t)).trans
        ((EventuallyEq.refl (ae R.ν) Z).mul (m.condExp_ae_eq st))
  convert a using 1
  funext t x
  simp only [H, operator_test, X_proj, X_char_factor R θ l o t x, mul_sub,
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [X_char_factor, mul_assoc]

/-- The cosine of the first lifted coordinate increment averaged at an independent unit
exponential time. -/
def corr (n : ℕ) :=
  ∫ z : World ι × ℝ,
    Real.cos ((n : ℝ) * ((X R z.2.toNNReal z.1 - X R 0 z.1).1 0)) ∂R.ν.prod (expMeasure 1)

theorem corr_exact (n : ℕ) :
    corr R n =
      R.B.response R.J R.σ quotient continuous_quotient (ContinuousLinearMap.proj 0) haar n
        (R.γ, R.p) := by
  unfold corr
  simp_rw [X_origin, X, add_sub_cancel_left]
  rfl
end Restart
end C201.AppendixB.Selector.Common
