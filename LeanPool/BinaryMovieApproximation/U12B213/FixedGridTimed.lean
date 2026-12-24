/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B213.SwapLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! At a fixed mesh the actual finite physically timed marked
observable transfers under finite-word convergence. Conditioning
on the same clock avoids imposing any raw competitor activity bound. -/

@[expose] public section
namespace U12B213
open Set Filter MeasureTheory U12B206 U12B209 U12B136
open A62U12.Ideal (Epochs epochLaw)
open scoped Topology ENNReal
noncomputable section




open scoped Classical in
theorem expectation_finite_word (P : Measure GridWord) [IsFiniteMeasure P]
    (A : Finset ℤ) (g : GridWord → ℝ)
    (loc : ∀ x y : GridWord,(∀ j∈A,x j=y j)→g x=g y) :
    ∫ x,g x ∂P=∑ w : A→Bool,finiteWordLaw P A w*g (fun j=>if hj :
      j∈A then w ⟨j,hj⟩ else false) := by
  let read (x : GridWord) (i : A) := x i
  let extn (o : A→Bool) : GridWord := fun j=>if hj : j∈A then o ⟨j,hj⟩ else false
  let H (w : A→Bool) := g (extn w)
  have mr : Measurable read := Measurable.of_eval fun j=>measurable_pi_apply (j:ℤ)
  have hm : Measurable H := measurable_of_countable H
  let I := P.map read
  have hI : IsFiniteMeasure I := Measure.isFiniteMeasure_map _ _
  have B : Integrable H I := Integrable.of_finite
  have gr : g=H ∘ read := funext (fun x=>loc x (extn (read x))
    (fun j hj=>by simp only [extn,dite_eq_left hj,read]))
  have M : (∫ x,g x ∂P)=∫ w,H w ∂I := calc
    _=∫ x,H (read x) ∂P := integral_congr_ae (Eventually.of_forall (congrFun gr))
    _=_ := (integral_map mr.aemeasurable hm.aestronglyMeasurable).symm
  rw [M,integral_fintype B]
  apply Finset.sum_congr rfl
  intro w _
  have es : read ⁻¹' {w}={x : GridWord | ∀ j : A,x j=w j} := by
    ext x
    exact ⟨fun h j=>congrFun (Set.mem_singleton_iff.mp h) j,
      fun h=>Set.mem_singleton_iff.mpr (funext h)⟩
  have e : I.real {w}=finiteWordLaw P A w := by
    unfold finiteWordLaw Measure.real
    rw [show I=P.map read by rfl,Measure.map_apply mr (measurableSet_singleton w),es]
  rw [smul_eq_mul,e]

open scoped Classical in
theorem fixed_clock_word_mean (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pₙ n)] [IsProbabilityMeasure P]
    (wc : WordConverges Pₙ P) (T s u : ℝ) (l r : ℕ)
    (G : Set (Fin (l + r) → ℝ)) (ω : Epochs) :
    Tendsto (fun n=>∫ x,fullTimed T s u l r G (x,ω) ∂Pₙ n)
      atTop (𝓝 (∫ x,fullTimed T s u l r G (x,ω) ∂P)) := by
  let A := Finset.Icc (0:ℤ) (ω.1:ℤ)
  let g (x : GridWord) := fullTimed T s u l r G (x,ω)
  have w : ∀ x y : GridWord,(∀ j∈A,x j=y j)→g x=g y :=
    fun x y h=>fixed_prefix_kernel_scope ω.1 h l r T G ω _
  change Tendsto (fun n=>∫ x,g x ∂Pₙ n) atTop (𝓝 (∫ x,g x ∂P))
  simp_rw [expectation_finite_word _ A g w]
  exact tendsto_finsetSum _ (fun _ _=>(wc _ _).mul_const _)

open scoped Classical in
theorem fixed_step_physical_clock_comparison (Pₙ : ℕ → Measure GridWord) (P : Measure GridWord)
    [∀ n, IsProbabilityMeasure (Pₙ n)] [IsProbabilityMeasure P]
    (wc : WordConverges Pₙ P) {T h : ℝ} (T0 : 0 < T) (h0 : 0 < h)
    (s u : ℝ) (l r : ℕ) {G : Set (Fin (l + r) → ℝ)} (mG : MeasurableSet G) :
    let ν := epochLaw (T/h).toNNReal
    Tendsto (fun n=>∫ p,fullTimed T s u l r G p ∂(Pₙ n).prod ν)
      atTop (𝓝 (∫ p,fullTimed T s u l r G p ∂P.prod ν)) := by
  dsimp only
  let ν := epochLaw (T/h).toNNReal
  let F := fullTimed T s u l r G
  have I (Q : Measure GridWord) [IsProbabilityMeasure Q] : Integrable F (Q.prod ν) :=
    fullTimed_integrable Q T0 h0 s u l r mG
  have Eq (Q : Measure GridWord) [IsProbabilityMeasure Q] :
      ∫ p,F p ∂Q.prod ν=∫ ω,∫ x,F (x,ω) ∂Q ∂ν :=
    integral_prod_symm _ (I Q)
  change Tendsto (fun n=>∫ p,F p ∂(Pₙ n).prod ν) atTop (𝓝 (∫ p,F p ∂P.prod ν))
  simp_rw [Eq]
  have point (p : GridWord×Epochs) : 0≤F p ∧ F p≤clockNumber p.2 := by
    have b := packets_bounds p.1 (flips p.1 p.2.1) l r T G p.2 (timeCut T s u p.2)
    exact ⟨b.1,b.2.trans (prefix_upper_clockNumber _ _ _ le_rfl)⟩
  have ff (Q : Measure GridWord) [IsProbabilityMeasure Q] (ω : Epochs) :
      Integrable (fun x=>F (x,ω)) Q := by
    have m : Measurable (fun x=>F (x,ω)) :=
      (fullTimed_measurable _ _ _ _ _ mG).comp (measurable_id.prodMk measurable_const)
    exact (integrable_const (clockNumber ω)).mono' m.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (point (x, ω)).1]
        exact (point (x, ω)).2)
  apply tendsto_integral_of_dominated_convergence clockNumber
    (fun n=>(I (Pₙ n)).integral_prod_right.aestronglyMeasurable)
    (finite_clockNumber T0 h0)
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x=>(point (x,ω)).1))]
    have b := integral_mono (ff (Pₙ n) ω) (integrable_const (clockNumber ω))
      (fun x=>(point (x,ω)).2)
    simpa only [integral_const,probReal_univ,one_smul] using b
  · exact Eventually.of_forall (fixed_clock_word_mean Pₙ P wc T s u l r G)

end
end U12B213
