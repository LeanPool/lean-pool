/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedHessianCell
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

/-! # Tested second moments of the actual fresh native driver
The joint law is taken on the original sample, with the whole increment vector
fresh from the physical past. Cross moments use the original distinct driver
coordinates. This does not construct a stochastic process from moments. -/
@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace C201.AppendixB.Path

private theorem integral_mul_from_joint_product {Ω E D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace D] (P : Measure Ω) [IsFiniteMeasure P] (past : Ω → E)
    (step : Ω → D) (hp : Measurable past) (hd : Measurable step)
    (law : P.map (fun ω => (past ω, step ω)) = (P.map past).prod (P.map step)) (A : E → ℝ)
    (F : D → ℝ) (ha : Measurable A) (hf : Measurable F) (Ai : Integrable A (P.map past))
    (Fi : Integrable F (P.map step)) :
    Integrable (fun ω => A (past ω) * F (step ω)) P ∧
      (∫ ω, A (past ω) * F (step ω) ∂P) = (∫ ω, A (past ω) ∂P) * ∫ ω, F (step ω) ∂P := by
  let f (y : E × D) := A y.1 * F y.2
  have fm : Measurable f := (ha.comp measurable_fst).mul (hf.comp measurable_snd)
  have fi : Integrable f (P.map (fun ω => (past ω, step ω))) := by
    rw [law]
    exact Ai.mul_prod Fi
  constructor
  · exact fi.comp_measurable (hp.prodMk hd)
  · change (∫ ω, f (past ω, step ω) ∂P) = _
    rw [← integral_map (hp.prodMk hd).aemeasurable fm.aestronglyMeasurable, law]
    change (∫ y, A y.1 * F y.2 ∂(P.map past).prod (P.map step)) = _
    rw [integral_prod_mul, integral_map hp.aemeasurable ha.aestronglyMeasurable,
      integral_map hd.aemeasurable hf.aestronglyMeasurable]

private theorem integrable_read_map {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (g : Ω → D) (f : D → ℝ) (gm : Measurable g) (fm : Measurable f)
    (hi : Integrable (fun ω => f (g ω)) P) : Integrable f (P.map g) :=
  (integrable_map_measure fm.aestronglyMeasurable gm.aemeasurable).2 hi

/-- A signed past test times a product of two **same-cell original** driver
increments is integrable, and its integral has exactly the diagonal time
payment. Inputs are fresh joint law of the full vector, product laws of
distinct coordinates, and untested scalar Brownian moments. -/
theorem native_signed_driver_pair_of_joint_law {Ω E ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [DecidableEq ι] (P : Measure Ω) [IsFiniteMeasure P] (past : Ω → E)
    (dW : ι → Ω → ℝ) (h : ℝ) (hp : Measurable past) (dm : ∀ k, Measurable (dW k))
    (fresh :
      P.map (fun ω => (past ω, fun k => dW k ω)) =
        (P.map past).prod (P.map (fun ω k => dW k ω)))
    (distinct :
      ∀ k l, k ≠ l → P.map (fun ω => (dW k ω, dW l ω)) = (P.map (dW k)).prod (P.map (dW l)))
    (oneInt : ∀ k, Integrable (dW k) P) (sqInt : ∀ k, Integrable (fun ω => (dW k ω) ^ 2) P)
    (mean : ∀ k, (∫ ω, dW k ω ∂P) = 0) (square : ∀ k, (∫ ω, (dW k ω) ^ 2 ∂P) = h) (k l : ι)
    (A : E → ℝ) (am : Measurable A) (Ai : Integrable A (P.map past)) :
    Integrable (fun ω => A (past ω) * (dW k ω * dW l ω)) P ∧
      (∫ ω, A (past ω) * (dW k ω * dW l ω) ∂P) =
        if k = l then h * (∫ ω, A (past ω) ∂P) else 0 := by
  let F (a : ι → ℝ) := a k * a l
  have fm : Measurable F := (measurable_pi_apply k).mul (measurable_pi_apply l)
  have wm : Measurable (fun ω j => dW j ω) := Measurable.of_eval dm
  have cov :
    Integrable (fun ω => dW k ω * dW l ω) P ∧
      (∫ ω, dW k ω * dW l ω ∂P) = if k = l then h else 0 := by
    by_cases e : k = l
    · subst l
      simpa only [pow_two, ite_true] using And.intro (sqInt k) (square k)
    · have p :=
        integral_mul_from_joint_product P (dW k) (dW l) (dm k) (dm l) (distinct k l e) id id
          measurable_id measurable_id
          (integrable_read_map P (dW k) id (dm k) measurable_id (oneInt k))
          (integrable_read_map P (dW l) id (dm l) measurable_id (oneInt l))
      refine ⟨p.1, ?_⟩
      simpa only [ite_eq_right e, id, mean, mul_zero] using p.2
  have inp :=
    integral_mul_from_joint_product P past (fun ω j => dW j ω) hp wm fresh A F am fm Ai
      (integrable_read_map P _ F wm fm cov.1)
  refine ⟨inp.1, ?_⟩
  rw [inp.2]
  change (∫ ω, A (past ω) ∂P) * (∫ ω, dW k ω * dW l ω ∂P) = _
  rw [cov.2]
  by_cases e : k = l
  · simp only [e, ite_true, mul_comm]
  · simp only [ite_eq_right e, mul_zero]

/-- On the physical interval [s,t], product laws and the scalar Brownian
variance t-s suffice for the exact entire row covariance on the native law.
The left-node matrix is obtained from the same past random element; its
coefficients need not be constant or independent of other cells. -/
theorem native_timed_frozen_covariance_of_driver_law {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsFiniteMeasure P] (past : Ω → E) (W : ℕ → ℝ → Ω → ℝ)
    (s t : ℝ) (hp : Measurable past) (m i j : ℕ) (σ : E → ℕ → ℕ → ℝ)
    (coeffMeas : ∀ k < m, ∀ l < m, Measurable (fun y => σ y i k * σ y j l))
    (coeffInt : ∀ k < m, ∀ l < m, Integrable (fun y => σ y i k * σ y j l) (P.map past))
    (dm : ∀ k : Fin m, Measurable (fun ω => W k t ω - W k s ω))
    (fresh :
      P.map (fun ω => (past ω, fun k : Fin m => W k t ω - W k s ω)) =
        (P.map past).prod (P.map (fun ω (k : Fin m) => W k t ω - W k s ω)))
    (distinct :
      ∀ k l : Fin m,
        k ≠ l →
          P.map (fun ω => (W k t ω - W k s ω, W l t ω - W l s ω)) =
            (P.map (fun ω => W k t ω - W k s ω)).prod (P.map (fun ω => W l t ω - W l s ω)))
    (oneInt : ∀ k : Fin m, Integrable (fun ω => W k t ω - W k s ω) P)
    (sqInt : ∀ k : Fin m, Integrable (fun ω => (W k t ω - W k s ω) ^ 2) P)
    (mean : ∀ k : Fin m, (∫ ω, (W k t ω - W k s ω) ∂P) = 0)
    (square : ∀ k : Fin m, (∫ ω, (W k t ω - W k s ω) ^ 2 ∂P) = t - s) :
    let dW := fun k ω => W k t ω - W k s ω
    let S := fun ω => σ (past ω)
    (∫ ω,
        (Real.sqrt 2 * frozenNativeNoise m S dW i ω) *
          (Real.sqrt 2 * frozenNativeNoise m S dW j ω) ∂P) =
      (2 * (t - s)) * ∫ ω, nativeNoiseCovariance m (S ω) i j ∂P := by
  let dW := fun k ω => W k t ω - W k s ω
  let S := fun ω => σ (past ω)
  have tested (k : ℕ) (hk : k < m) (l : ℕ) (hl : l < m) :
    Integrable (fun ω => (S ω i k * S ω j l) * (dW k ω * dW l ω)) P ∧
      (∫ ω, (S ω i k * S ω j l) * (dW k ω * dW l ω) ∂P) =
        if k = l then (t - s) * (∫ ω, S ω i k * S ω j l ∂P) else 0 := by
    have e : (⟨k, hk⟩ : Fin m) = ⟨l, hl⟩ ↔ k = l := Fin.ext_iff
    have r :=
      native_signed_driver_pair_of_joint_law P past (fun (q : Fin m) ω => dW q ω) (t - s) hp
        dm fresh distinct oneInt sqInt mean square ⟨k, hk⟩ ⟨l, hl⟩
        (fun y => σ y i k * σ y j l) (coeffMeas k hk l hl) (coeffInt k hk l hl)
    simpa only [e] using r
  exact
    frozen_native_physical_variance P m i j S dW (t - s)
      (fun k hk => (coeffInt k hk k hk).comp_measurable hp)
      (fun k hk l hl => (tested k hk l hl).1) (fun k hk l hl => (tested k hk l hl).2)

/-- The actual past sigma-field can test a signed coefficient without
choosing a finite-coordinate proxy or disintegrating the whole sample law. -/
theorem native_signed_adapted_driver_pair {Ω ι : Type*} [M : MeasurableSpace Ω]
    [DecidableEq ι] (P : Measure Ω) [IsFiniteMeasure P] (past : MeasurableSpace Ω)
    (sub : past ≤ M) (dW : ι → Ω → ℝ) (h : ℝ) (dm : ∀ k, @Measurable Ω ℝ M _ (dW k))
    (fresh :
      Indep past ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω k => dW k ω)) P)
    (axes : iIndepFun dW P) (oneInt : ∀ k, Integrable (dW k) P)
    (sqInt : ∀ k, Integrable (fun ω => (dW k ω) ^ 2) P) (mean : ∀ k, (∫ ω, dW k ω ∂P) = 0)
    (square : ∀ k, (∫ ω, (dW k ω) ^ 2 ∂P) = h) (k l : ι) (A : Ω → ℝ)
    (am : @Measurable Ω ℝ past _ A) (Ai : Integrable A P) :
    Integrable (fun ω => A ω * (dW k ω * dW l ω)) P ∧
      (∫ ω, A ω * (dW k ω * dW l ω) ∂P) = if k = l then h * (∫ ω, A ω ∂P) else 0 := by
  let : MeasurableSpace Ω := M
  have aM : @Measurable Ω ℝ M _ A := am.mono sub le_rfl
  have wM : Measurable (fun ω j => dW j ω) := Measurable.of_eval dm
  have ind : A ⟂ᵢ[P] (fun ω j => dW j ω) :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left fresh am.comap_le)
  exact
    native_signed_driver_pair_of_joint_law P A dW h aM dm
      (ind.map_prod_eq_prod_map_map aM.aemeasurable wM.aemeasurable)
      (fun a b ab =>
        (axes.indepFun ab).map_prod_eq_prod_map_map (dm a).aemeasurable (dm b).aemeasurable)
      oneInt sqInt mean square k l id measurable_id
      (integrable_read_map P A id aM measurable_id Ai)

/-- The signed test times the Hessian may be arbitrary and adapted to the
physical past. At the exact native times s,t its frozen Brownian Taylor term
is t-s times the true mobility contraction. Boundedness is only needed for
the coefficient product, not for the Brownian increments. -/
theorem native_timed_signed_hessian_of_adapted_driver {Ω : Type*} [M : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (past : MeasurableSpace Ω) (sub : past ≤ M) (d m : ℕ)
    (W : ℕ → ℝ → Ω → ℝ) (s t : ℝ) (A σ : Ω → ℕ → ℕ → ℝ) (C : ℝ)
    (coefMeas :
      ∀ i < d,
        ∀ j < d,
          ∀ k < m, ∀ l < m, @Measurable Ω ℝ past _ (fun ω => A ω i j * (σ ω i k * σ ω j l)))
    (coefBound : ∀ i < d, ∀ j < d, ∀ k < m, ∀ l < m, ∀ ω, ‖A ω i j * (σ ω i k * σ ω j l)‖ ≤ C)
    (dm : ∀ k : Fin m, @Measurable Ω ℝ M _ (fun ω => W k t ω - W k s ω))
    (fresh :
      Indep past
        ((inferInstance : MeasurableSpace (Fin m → ℝ)).comap
          (fun ω (k : Fin m) => W k t ω - W k s ω))
        P)
    (axes : iIndepFun (fun (k : Fin m) ω => W k t ω - W k s ω) P)
    (oneInt : ∀ k : Fin m, Integrable (fun ω => W k t ω - W k s ω) P)
    (sqInt : ∀ k : Fin m, Integrable (fun ω => (W k t ω - W k s ω) ^ 2) P)
    (mean : ∀ k : Fin m, (∫ ω, (W k t ω - W k s ω) ∂P) = 0)
    (square : ∀ k : Fin m, (∫ ω, (W k t ω - W k s ω) ^ 2 ∂P) = t - s) :
    let dW := fun k ω => W k t ω - W k s ω
    (∫ ω,
        (1 / 2 : ℝ) *
          ∑ i ∈ range d,
            ∑ j ∈ range d,
              A ω i j *
                ((Real.sqrt 2 * frozenNativeNoise m σ dW i ω) *
                  (Real.sqrt 2 * frozenNativeNoise m σ dW j ω)) ∂P) =
      (t - s) *
        ∫ ω, ∑ i ∈ range d, ∑ j ∈ range d, A ω i j * nativeNoiseCovariance m (σ ω) i j ∂P := by
  let : MeasurableSpace Ω := M
  let dW := fun k ω => W k t ω - W k s ω
  have cInt (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) (k : ℕ) (hk : k < m) (l : ℕ)
    (hl : l < m) : Integrable (fun ω => A ω i j * (σ ω i k * σ ω j l)) P :=
    (integrable_const C).mono'
      ((coefMeas i hi j hj k hk l hl).mono sub le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall (coefBound i hi j hj k hk l hl))
  have tests (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) (k : ℕ) (hk : k < m) (l : ℕ)
    (hl : l < m) :
    Integrable (fun ω => (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω)) P ∧
      (∫ ω, (A ω i j * (σ ω i k * σ ω j l)) * (dW k ω * dW l ω) ∂P) =
        if k = l then (t - s) * (∫ ω, A ω i j * (σ ω i k * σ ω j l) ∂P) else 0 := by
    have e : (⟨k, hk⟩ : Fin m) = ⟨l, hl⟩ ↔ k = l := Fin.ext_iff
    have hh :=
      native_signed_adapted_driver_pair P past sub (fun (q : Fin m) ω => dW q ω) (t - s) dm
        fresh axes oneInt sqInt mean square ⟨k, hk⟩ ⟨l, hl⟩
        (fun ω => A ω i j * (σ ω i k * σ ω j l)) (coefMeas i hi j hj k hk l hl)
        (cInt i hi j hj k hk l hl)
    simpa only [e] using hh
  exact
    frozen_native_signed_hessian_integral P d m σ dW (t - s) A
      (fun i hi j hj k hk => cInt i hi j hj k hk k hk)
      (fun i hi j hj k hk l hl => (tests i hi j hj k hk l hl).1)
      (fun i hi j hj k hk l hl => (tests i hi j hj k hk l hl).2)

end C201.AppendixB.Path
