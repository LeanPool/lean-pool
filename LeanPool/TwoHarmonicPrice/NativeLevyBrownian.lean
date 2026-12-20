/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeLevyExponential

/-! # Native Levy Brownian -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

namespace C201.Levy

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → E}

/-- Factor the last increment off each finite family using measurability of all
the earlier increments in the original filtration. -/
theorem independent_increments (hw : Adapted F W)
    (hm : ∀ θ, Martingale (compensated W θ) F P) : HasIndepIncrements W P := by
  classical
  intro n τ hτ
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    intro sets hs
    have hS i (hi : i ∈ S) := hs i (Finset.mem_insert_of_mem hi)
    have ha := hs a (Finset.mem_insert_self a S)
    let A := ⋂ i ∈ S, (fun ω ↦ W (τ i.succ) ω - W (τ i.castSucc) ω) ⁻¹' sets i
    have hA : MeasurableSet[F (τ a.castSucc)] A := by
      refine S.measurableSet_biInter fun i hi ↦ ?_
      have his : i.succ ≤ a.castSucc := by
        have hh := hlt i hi
        change i.val + 1 ≤ a.val
        exact hh
      have hip : i.castSucc ≤ a.castSucc := le_trans (Fin.castSucc_le_succ i) his
      exact
        (((hw _).mono (F.mono (hτ his)) le_rfl).sub ((hw _).mono (F.mono (hτ hip)) le_rfl))
          (hS i hi)
    have hstep := indep_increment_original hw hm (hτ (Fin.castSucc_le_succ a))
    have hf := (Indep_iff ..).mp hstep A _ hA ⟨sets a, ha, rfl⟩
    have ham : a ∉ S := fun hi ↦ (lt_irrefl a) (hlt a hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert ham, inter_comm]
    change P (A ∩ _) = _
    rw [hf]
    change P (⋂ i ∈ S, _) * _ = _
    rw [ih hS, mul_comm]

/-- Joint finite-dimensional law of the increments as a product of genuine
isotropic Gaussian measures with elapsed-time variances. -/
theorem finite_increment_law (hw : Adapted F W) (hm : ∀ θ, Martingale (compensated W θ) F P)
    {n : ℕ} (τ : Fin (n + 1) → ℝ≥0) (hτ : Monotone τ) :
    P.map (fun ω i ↦ W (τ (Fin.succ i)) ω - W (τ (Fin.castSucc i)) ω) =
      Measure.pi (fun i ↦ incrementGaussian E (τ i.succ - τ i.castSucc)) := by
  have hL (i : Fin n) := law_increment hw hm (hτ (Fin.castSucc_le_succ i))
  exact
    ((independent_increments hw hm n τ hτ).map_fun_eq_pi_map
          (fun i ↦ (hL i).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i ↦ (hL i).map_eq))

theorem incrementGaussian_real (v : ℝ≥0) : incrementGaussian ℝ v = gaussianReal 0 v := by
  apply Measure.ext_of_charFun
  funext θ
  rw [charFun_incrementGaussian, charFun_gaussianReal, Real.norm_eq_abs, sq_abs]
  push_cast
  ring_nf

theorem isBrownianReal_of_exponential {B : ℝ≥0 → Ω → ℝ} (hw : Adapted F B)
    (hm : ∀ θ, Martingale (compensated B θ) F P) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) : IsBrownianReal B P := by
  refine
    ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ (independent_increments hw hm), hc⟩
  intro t
  have hL := law_increment hw hm (show (0 : ℝ≥0) ≤ t from zero_le)
  rw [tsub_zero, incrementGaussian_real] at hL
  exact hL.congr (h0.mono fun ω hω ↦ by simp [hω])

omit [FiniteDimensional ℝ E] in
/-- Every unit direction, hence each orthonormal coordinate, is an actual
Mathlib Brownian motion. The common vector law is given by finite_increment_law. -/
theorem isBrownianReal_projection (hw : Adapted F W)
    (hm : ∀ θ, Martingale (compensated W θ) F P) (h0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (u : E) (hu : ‖u‖ = 1) :
    IsBrownianReal (fun t ω ↦ ⟪W t ω, u⟫) P := by
  apply isBrownianReal_of_exponential (F := F)
  · intro t
    have ht := hw t
    fun_prop
  · intro r
    convert hm (r • u) using 1
    funext t ω
    simp [compensated, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs, mul_comm]
  · filter_upwards [h0] with ω hω
    simp [hω]
  · filter_upwards [hc] with ω hω
    exact hω.inner continuous_const

theorem isBrownianReal_coordinate {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hw : Adapted F X) (hm : ∀ θ, Martingale (compensated X θ) F P) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) (i : Fin d) : IsBrownianReal (fun t ω ↦ X t ω i) P := by
  simpa only [EuclideanSpace.inner_basisFun_real] using
    isBrownianReal_projection hw hm h0 hc (EuclideanSpace.basisFun (Fin d) ℝ i)
      ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i)

end C201.Levy
