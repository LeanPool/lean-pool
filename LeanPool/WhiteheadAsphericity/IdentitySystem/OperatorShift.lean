/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.OAI.GroupTheory.Kervaire.ScalarOperators

/-!
The phase bound on an arbitrary finite set of darts. The entry conditions
express the interaction between the disk permutation and the scalar mixer.
Adapted from OpenAI's Kervaire.MixingOperators and Kervaire.Traversal
(Apache 2.0), replacing the single row by the forward entry identities.
-/
@[expose] public section

noncomputable section
namespace IdentitySystem.Diagrams
open OAI OAI.KervaireRegular OAI.KervaireSpectral OAI.KervaireMatrix OAI.KervaireFixed
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {D G : Type*} [Fintype D] [Group G]

/-- In the sum for the middle matrix, replace the column j by σ y.
The two translations then cancel on the support of the mixer. -/
theorem labelled_mul_mixer_mul_labelled (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹) :
    labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q *
      labelledShift σ (fun x => (c x)⁻¹) = scalarTensor Q := by
  ext f ⟨i, a⟩
  obtain ⟨x, rfl⟩ := σ.surjective i
  simp only [mul_apply_eq_comp, labelledShift_apply, scalarTensor_apply,
    Equiv.symm_apply_apply, inv_inv]
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro y _
  rw [σ.symm_apply_apply, ← hentry]
  by_cases h : Q (σ x) y = 0
  · simp [h]
  · rw [hcorner x y h, mul_inv_cancel_left]

theorem trace_labelled_mixer (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    KervaireMatrix.trace (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) = 0 := by
  classical
  rw [KervaireMatrix.trace_eq_coefficient]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨x, rfl⟩ := σ.surjective i
  simp only [mul_apply_eq_comp, labelledShift_apply, scalarTensor_apply, Equiv.symm_apply_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = σ x
  · rw [h, hdiag, zero_mul]
  · simp [delta, Prod.mk.injEq, h]

theorem labelled_mul_monomial (σ θ : Equiv.Perm D) (c : D → G) (u : D → ℂ) :
    labelledShift σ (fun x => (c x)⁻¹) * scalarTensor (monomial θ u) =
      weightedShift (σ * θ) u (fun d => (c (θ d))⁻¹) := by
  rw [scalarTensor_monomial, weightedShift, ← mul_assoc, labelledShift_mul]
  simp only [mul_one, weightedShift]

variable [Nonempty D]

open scoped Classical in
/-- The first factor is a trace-zero involution in the regular representation. -/
theorem phase_labelled_mixer (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hQ : Q ∈ unitary (Matrix D D ℂ)) (hQs : star Q = Q)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    let _ := isStarNormal_of_mem_unitary
      (mul_mem (labelledShift_unitary σ (fun x => (c x)⁻¹)) (scalarTensor_mem_unitary hQ))
    KervaireMatrix.phase (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) =
      (Fintype.card D : ℝ) / 4 := by
  have hU := mul_mem (labelledShift_unitary σ (fun x => (c x)⁻¹)) (scalarTensor_mem_unitary hQ)
  let _ := isStarNormal_of_mem_unitary hU
  have hsq : Q * Q = 1 := by simpa only [hQs] using hQ.1
  have hu : (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) ^ 2 = 1 := by
    rw [pow_two, ← mul_assoc, labelled_mul_mixer_mul_labelled σ c Q hentry hcorner,
      ← scalarTensor_mul, hsq, scalarTensor_one]
  rw [KervaireMatrix.phase, sumPhase_involution _ hU hu, ← trace_eq_vectorSum,
    KervaireMatrix.trace_one, trace_labelled_mixer σ c Q hdiag]
  simp

open scoped Classical in
/-- Subadditivity on (SQ)(QT), with the fixed-space estimate for QT
left in its exact form. No restriction is placed on the row lengths. -/
theorem phase_weightedShift_le (σ θ : Equiv.Perm D) (γ : D → ℝ) (c : D → G)
    (Q : Matrix D D ℂ) (hθ : ∀ d, θ (θ d) = d) (hγ : ∀ d, γ (θ d) = -γ d)
    (hQ : Q ∈ unitary (Matrix D D ℂ)) (hQs : star Q = Q)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) (fun _ => scalarRotation_unitary _))
    KervaireMatrix.phase (weightedShift (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹)) ≤
      (Fintype.card D : ℝ) / 4 +
        ((Fintype.card D : ℝ) - fixedDim (Q * monomial θ (fun d => scalarRotation (γ d)))) / 2 := by
  let S := labelledShift σ (fun x => (c x)⁻¹)
  let T := monomial θ (fun d => scalarRotation (γ d))
  have hS : S ∈ unitary (KervaireMatrix.Operator D G) := labelledShift_unitary _ _
  have hT : T ∈ unitary (Matrix D D ℂ) :=
    monomial_unitary θ _ (fun d => scalarRotation_unitary _)
  have hTs : star T = T :=
    monomial_selfadjoint θ hθ _ (fun d => by rw [hγ, star_scalarRotation])
  have hsq : Q * Q = 1 := by simpa only [hQs] using hQ.1
  have hconj : Q * (Q * T) * star Q = star (Q * T) := by
    rw [← mul_assoc, hsq, one_mul, star_mul, hTs]
  have hb := phase_scalar_le_codim (A := G) (Q * T) Q (mul_mem hQ hT) hQ hconj
  let U : KervaireMatrix.algebra (D := D) (A := G) :=
    ⟨S * scalarTensor Q, (mem_algebra _).mpr
      ((labelledShift_mem_commutant σ (fun x => (c x)⁻¹)).mul (scalarTensor_mem_commutant _))⟩
  let V : KervaireMatrix.algebra (D := D) (A := G) :=
    ⟨scalarTensor (Q * T), (mem_algebra _).mpr (scalarTensor_mem_commutant _)⟩
  have hU : U ∈ unitary (KervaireMatrix.algebra (D := D) (A := G)) :=
    (KervaireCentralizer.unitary_iff _ U).mpr (mul_mem hS (scalarTensor_mem_unitary hQ))
  have hV : V ∈ unitary (KervaireMatrix.algebra (D := D) (A := G)) :=
    (KervaireCentralizer.unitary_iff _ V).mpr (scalarTensor_mem_unitary (mul_mem hQ hT))
  have hUV : ((U * V : KervaireMatrix.algebra (D := D) (A := G)) :
      KervaireMatrix.Operator D G) = weightedShift (σ * θ)
        (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) := by
    change (S * scalarTensor Q) * scalarTensor (Q * T) = _
    rw [scalarTensor_mul, ← mul_assoc, mul_assoc S, ← scalarTensor_mul, hsq,
      scalarTensor_one, mul_one]
    exact labelled_mul_monomial σ θ c _
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (σ * θ)
    (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) (fun d => scalarRotation_unitary _))
  let _ := isStarNormal_of_mem_unitary (mul_mem hS (scalarTensor_mem_unitary hQ))
  let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := G) (mul_mem hQ hT))
  have hsub : KervaireMatrix.phase (weightedShift (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹)) ≤
      KervaireMatrix.phase (S * scalarTensor Q) +
        KervaireMatrix.phase (scalarTensor (A := G) (Q * T)) := by
    simpa only [hUV] using phase_mul_le U V hU hV
  exact hsub.trans (add_le_add (phase_labelled_mixer σ c Q hQ hQs hentry hcorner hdiag).le hb)

end IdentitySystem.Diagrams
