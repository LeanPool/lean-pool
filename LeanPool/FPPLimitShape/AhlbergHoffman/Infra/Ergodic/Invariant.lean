/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Ergodic.Birkhoff

/-!
# Almost invariant sets and functions

Let `T` preserve the finite measure `μ`.

* `AhlbergHoffman.ae_forall_iterate`: a property holding almost everywhere holds almost everywhere
  along the whole forward orbit.
* `AhlbergHoffman.ae_iterate_mem_iff_of_preimage_ae_subset`: if `T⁻¹ E ⊆ E` up to a null set,
  then almost every point of `E` has its whole forward orbit in `E`, and conversely.
* `AhlbergHoffman.ae_eq_condExp_invariants_of_comp_ae_eq`: an integrable function `F` with
  `F ∘ T = F` almost everywhere is almost everywhere equal to its conditional expectation on the
  `T`-invariant σ-algebra (a consequence of Birkhoff's theorem).
-/

public section

namespace AhlbergHoffman

open MeasureTheory Filter Topology Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- Integrals are invariant under a measure-preserving map. -/
theorem integral_comp_eq (hT : MeasurePreserving T μ μ) {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) : ∫ x, F (T x) ∂μ = ∫ x, F x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hF), hT.map_eq]

/-- A property holding almost everywhere holds almost everywhere along the forward orbit. -/
theorem ae_forall_iterate (hT : MeasurePreserving T μ μ) {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ k, p (T^[k] x) :=
  ae_all_iff.2 fun k ↦ (hT.iterate k).quasiMeasurePreserving.ae hp

/-- If `T⁻¹ E ⊆ E` up to a null set, then for almost every `x`, every point `T^[j] x` of the
forward orbit lies in `E` if and only if `x` does. -/
theorem ae_iterate_mem_iff_of_preimage_ae_subset [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {E : Set α} (hE : MeasurableSet E) (hsub : T ⁻¹' E ≤ᵐ[μ] E) :
    ∀ᵐ x ∂μ, ∀ j, (T^[j] x ∈ E ↔ x ∈ E) := by
  have heq : T ⁻¹' E =ᵐ[μ] E :=
    ae_eq_of_ae_subset_of_measure_ge hsub (hT.measure_preimage hE.nullMeasurableSet).ge
      (hT.measurable hE).nullMeasurableSet (measure_ne_top μ E)
  have h1 : ∀ᵐ x ∂μ, (T x ∈ E ↔ x ∈ E) := Filter.eventuallyEqSet_iff.1 heq
  filter_upwards [ae_forall_iterate hT h1] with x hx j
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => rw [Function.iterate_succ_apply', hx j, ih]

/-- An integrable function which is almost everywhere `T`-invariant is almost everywhere equal to
its conditional expectation on the `T`-invariant σ-algebra. -/
theorem ae_eq_condExp_invariants_of_comp_ae_eq [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {F : α → ℝ} (hF : Integrable F μ) (hFT : F ∘ T =ᵐ[μ] F) :
    F =ᵐ[μ] μ[F | MeasurableSpace.invariants T] := by
  have h1 : ∀ᵐ x ∂μ, ∀ k, F (T (T^[k] x)) = F (T^[k] x) := ae_forall_iterate hT hFT
  have h2 : ∀ᵐ x ∂μ, ∀ k, F (T^[k] x) = F x := by
    filter_upwards [h1] with x hx k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hx k, ih]
  filter_upwards [h2, ae_tendsto_birkhoffAverage_condExp hT hF] with x hx hlim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
  have hS : birkhoffSum T F n x = n * F x := by simp [birkhoffSum, hx]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  change F x = birkhoffAverage ℝ T F n x
  rw [birkhoffAverage, hS, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

end AhlbergHoffman
