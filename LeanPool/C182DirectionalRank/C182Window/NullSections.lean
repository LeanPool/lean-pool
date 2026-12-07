/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.DirectedFeatureLimit

/-! Dropping arbitrarily many null modes is legal even when neither the ONB
nor its zero eigenspace is countable. The proof compares each finite section
by Andréief, using only almost-everywhere vanishing, not pointwise support. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Finset C182Fredholm
open scoped ComplexConjugate Topology
namespace C182Window
variable {I X : Type*} [MeasurableSpace X]
theorem null_section_det (ν : Measure X) [IsFiniteMeasure ν] (φ : I → X → ℂ)
    (U : Set I) [DecidableEq I] [DecidableEq U] (s : Finset I)
    (hi : ∀ i j, Integrable (fun y => φ i y * conj (φ j y)) ν)
    (hz : ∀ i ∉ U, ∀ᵐ y ∂ν, φ i y = 0) :
    let t := s.preimage (Subtype.val : U → I) Subtype.val_injective.injOn
    (1 - sectionGram ν (fun j : U => φ j.val) t).det.re = (1 - sectionGram ν φ s).det.re := by
  classical
  let t := s.preimage (Subtype.val : U → I) Subtype.val_injective.injOn
  have good : ∀ᵐ y ∂ν, ∀ i ∈ s, i ∉ U → φ i y = 0 := by
    apply (eventually_all_finset s).mpr
    intro i _
    by_cases h : i ∈ U
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (hz i h).mono fun _ h' _ => h'
  have cc (n : ℕ) : coefficient ν (sectionKernel (fun j : U => φ j.val) t) n =
      coefficient ν (sectionKernel φ s) n := by
    unfold coefficient;congr 1
    apply integral_congr_ae
    have allgood : ∀ᵐ p ∂Measure.pi (fun _ : Fin n => ν), ∀ k : Fin n, ∀ i ∈ s, i ∉ U → φ i (p
        k) = 0 :=
      eventually_all.mpr fun k => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => ν)
          (i:=k)).eventually good
    filter_upwards [allgood] with p hp
    congr 1
    unfold corr;congr 1;ext a b
    simp only [Matrix.of_apply,sectionKernel_eq_sum]
    exact Finset.sum_preimage (Subtype.val : U → I) s _ (fun j => conj (φ j (p a)) * φ j (p
        b)) fun j hj hn => by
      have hju : j ∉ U := fun h => hn ⟨⟨j,h⟩,rfl⟩
      simp [hp a j hj hju]
  have h1 := finite_kernel_hole ν (fun j : t => φ j.val.val) (fun i j => hi _ _)
  have h2 := finite_kernel_hole ν (fun j : s => φ j.val) (fun i j => hi _ _)
  change HasSum (fun n => (-1:ℝ)^n * coefficient ν (sectionKernel (fun j : U => φ j.val) t)
      n) _ at h1
  simp_rw [cc] at h1
  dsimp only
  exact h1.unique h2
end C182Window
