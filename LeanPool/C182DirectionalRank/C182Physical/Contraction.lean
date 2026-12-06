/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Physical.Plancherel
import Mathlib.Tactic.Linarith

/-! # Contraction -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace C182TriadOp
open U22V

theorem actual_aperture_energy {d : ℕ} (S : Finset (Fin 3)) (Ω : Fin 3 → Set (Site d))
    (A : Set (Site d)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R θ : ℝ) (f : H2 (probeMeasure S Ω)) :
    ‖taggedFourierX S Ω A bound hA R θ f‖ ^ 2 =
      ∑ s : Fin 3, ∫ x in A, ‖fullTaggedWave f R θ s x‖ ^ 2 := by
  let X := taggedFourierX S Ω A bound hA R θ
  let g := fun (y : ApertureSite d) => ‖fullTaggedWave f R θ y.1 y.2‖ ^ 2
  have eq : (fun y : ApertureSite d => ‖X f y‖^2) =ᵐ[spinApertureMeasure A] g := by
    filter_upwards [taggedFourierX_rep S Ω A bound hA R θ f] with y hy
    change X f y = _ at hy
    change ‖X f y‖^2 = ‖fullTaggedWave f R θ y.1 y.2‖^2
    simp only [hy,fullTaggedWave,Prod.mk.eta]
  have gi : Integrable g (spinApertureMeasure A) :=
    ((Lp.memLp (X f)).integrable_norm_pow (p := 2) (by decide)).congr eq
  change ‖X f‖^2 = _
  rw [energy_L2, integral_congr_ae eq]
  change (∫ y, g y ∂(Measure.count : Measure (Fin 3)).prod (volume.restrict A)) = _
  rw [integral_prod _ gi, integral_count]

/-- Exact Plancherel energy partition for the **same** original continuum operator.
The exterior integral is over the literal complement of the original aperture. -/
theorem actual_exterior_energy_split {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {R : ℝ} (hR : 0 < R)
    (θ : ℝ) (f : H2 (probeMeasure S Ω)) :
    ‖taggedFourierX S Ω A bound hA R θ f‖^2 +
        (∑ s : Fin 3, ∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖^2) = ‖f‖^2 := by
  rw [actual_aperture_energy, ← Finset.sum_add_distrib,
      ← fullTaggedWave_energy meas bound sep f hR θ]
  apply Finset.sum_congr rfl
  intro s _
  exact integral_add_compl ma (fullTaggedWave_row_energy_int meas bound f hR θ s)

/-- Contractivity of the physical tagged aperture synthesis is a consequence
of the exact full-space Fourier norm and physical restriction. -/
theorem actual_tagged_aperture_contraction {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖taggedFourierX S Ω A bound hA R θ‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have part := actual_exterior_energy_split S Ω A meas bound sep hA ma hR θ f
  have nonneg : 0 ≤ ∑ s : Fin 3, ∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖^2 :=
    Finset.sum_nonneg fun s _ => integral_nonneg fun _ => sq_nonneg _
  linarith

/-- The actual joint Gram deficiency is the exact exterior energy.
Strictness and a uniform gap are deliberately separate from this equality. -/
theorem actual_deficiency_form_eq_exterior {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) {R : ℝ} (hR : 0 < R)
    (θ : ℝ) (f : H2 (probeMeasure S Ω)) :
    let X := taggedFourierX S Ω A bound hA R θ
    (⟪f, f - X.adjoint (X f)⟫_ℂ).re =
      ∑ s : Fin 3, ∫ x in Aᶜ, ‖fullTaggedWave f R θ s x‖^2 := by
  dsimp only
  rw [inner_sub_right, adjoint_inner_right, Complex.sub_re]
  let X := taggedFourierX S Ω A bound hA R θ
  change RCLike.re (⟪f,f⟫_ℂ) - RCLike.re (⟪X f,X f⟫_ℂ) = _
  rw [← @norm_sq_eq_re_inner ℂ, ← @norm_sq_eq_re_inner ℂ]
  linarith only [actual_exterior_energy_split S Ω A meas bound sep hA ma hR θ f]

end C182TriadOp
