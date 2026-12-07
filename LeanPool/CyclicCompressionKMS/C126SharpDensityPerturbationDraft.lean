/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumJordanMixtureDraft
public import Mathlib.Analysis.Matrix.PosDef

/-!
Private DRE2 sharp density-perturbation interface.
Only the accepted sum-of-singular-values trace norm is used. The operator/order
bound is derived from the accepted traceless Jordan trace identities, rather
than supplied as a premise. All finite dimensions, including empty and singular
perturbations, are allowed. A trace-one density premise itself excludes an empty
index type; no nonempty assumption is hidden in the spectral argument.
-/

@[expose] public section

noncomputable section
namespace C126SharpDensityPerturbation
open Matrix C126TraceNormCore C126QuantumJordanMixture
open C126TypedCyclicPhysicalRealization
open scoped BigOperators ComplexOrder MatrixOrder

attribute [local instance] Classical.propDecidable

variable {A : Type} [Fintype A]

/-- A constant in the actual Hermitian functional calculus is that scalar times I. -/
lemma spectralMap_const {Y : Matrix A A ℂ} (hY : Y.IsHermitian) (r : ℝ) :
    spectralMap hY (fun _ => r) = r • (1 : Matrix A A ℂ) := by
  have hd : Matrix.diagonal (fun _ : A => (r : ℂ)) =
      r • (1 : Matrix A A ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp
  rw [spectralMap, hd, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  exact congrArg (fun Z : Matrix A A ℂ => r • Z)
    (Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.prop)

/-- Eigenvaluewise nonnegativity suffices; values outside the spectrum are irrelevant. -/
lemma spectralMap_posSemidef_of_eigenvalues {Y : Matrix A A ℂ} (hY : Y.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ i, 0 ≤ f (hY.eigenvalues i)) :
    (spectralMap hY f).PosSemidef := by
  have hd : (Matrix.diagonal (fun i => (f (hY.eigenvalues i) : ℂ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hf i))
  simpa only [spectralMap, Unitary.conjStarAlgAut_apply,
    Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      hd.mul_mul_conjTranspose_same (hY.eigenvectorUnitary : Matrix A A ℂ)

/-- The sharp half-trace-norm spectral bound for an actual traceless Hermitian matrix. -/
theorem eigenvalues_abs_le_half_traceNorm {Y : Matrix A A ℂ} (hY : Y.IsHermitian)
    (htr : Matrix.trace Y = 0) (i : A) :
    |hY.eigenvalues i| ≤ traceNorm Y / 2 := by
  have hp := (traceless_parts_traces hY htr).1
  have hn := (traceless_parts_traces hY htr).2
  have hp' : (∑ j, max (hY.eigenvalues j) 0) = traceNorm Y / 2 := by
    have hh := congrArg Complex.re hp
    simpa only [positivePart, trace_spectralMap, Complex.ofReal_re] using hh
  have hn' : (∑ j, max (-hY.eigenvalues j) 0) = traceNorm Y / 2 := by
    have hh := congrArg Complex.re hn
    simpa only [negativePart, trace_spectralMap, Complex.ofReal_re] using hh
  have hu : hY.eigenvalues i ≤ traceNorm Y / 2 := by
    calc
      hY.eigenvalues i ≤ max (hY.eigenvalues i) 0 := le_max_left _ _
      _ ≤ ∑ j, max (hY.eigenvalues j) 0 :=
        Finset.single_le_sum (f := fun j : A => max (hY.eigenvalues j) 0)
          (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      _ = traceNorm Y / 2 := hp'
  have hl : -hY.eigenvalues i ≤ traceNorm Y / 2 := by
    calc
      -hY.eigenvalues i ≤ max (-hY.eigenvalues i) 0 := le_max_left _ _
      _ ≤ ∑ j, max (-hY.eigenvalues j) 0 :=
        Finset.single_le_sum (f := fun j : A => max (-hY.eigenvalues j) 0)
          (fun j _ => le_max_right _ _) (Finset.mem_univ i)
      _ = traceNorm Y / 2 := hn'
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- Actual two-sided Loewner-order bound, including zero eigenvalues and the empty basis. -/
theorem traceless_order_bounds {Y : Matrix A A ℂ} (hY : Y.IsHermitian)
    (htr : Matrix.trace Y = 0) :
    -(traceNorm Y / 2) • (1 : Matrix A A ℂ) ≤ Y ∧
      Y ≤ (traceNorm Y / 2) • (1 : Matrix A A ℂ) := by
  have he := eigenvalues_abs_le_half_traceNorm hY htr
  have hl : (Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ)).PosSemidef := by
    have hs := spectralMap_posSemidef_of_eigenvalues hY
      (fun x => x + traceNorm Y / 2) (fun i => by
        have hi := (abs_le.mp (he i)).1
        linarith)
    have hm : spectralMap hY (fun x => x + traceNorm Y / 2) =
        Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ) := by
      calc
        _ = spectralMap hY id + spectralMap hY (fun _ => traceNorm Y / 2) :=
          spectralMap_add hY id (fun _ => traceNorm Y / 2)
        _ = _ := by rw [spectralMap_id, spectralMap_const]
    rwa [hm] at hs
  have hu : ((traceNorm Y / 2) • (1 : Matrix A A ℂ) - Y).PosSemidef := by
    have hs := spectralMap_posSemidef_of_eigenvalues hY
      (fun x => traceNorm Y / 2 - x) (fun i => by
        have hi := (abs_le.mp (he i)).2
        linarith)
    have hm : spectralMap hY (fun x => traceNorm Y / 2 - x) =
        (traceNorm Y / 2) • (1 : Matrix A A ℂ) - Y := by
      calc
        _ = spectralMap hY (fun _ => traceNorm Y / 2) - spectralMap hY id :=
          spectralMap_sub hY (fun _ => traceNorm Y / 2) id
        _ = _ := by rw [spectralMap_const, spectralMap_id]
    rwa [hm] at hs
  constructor
  · rw [Matrix.le_iff]
    simpa only [neg_smul, sub_neg_eq_add] using hl
  · exact hu

/-- The non-strict sharp perturbation bound gives an actual PSD corrected matrix. -/
theorem add_posSemidef_of_half_traceNorm_le (σ Y : Matrix A A ℂ) (lam : ℝ)
    (hY : Y.IsHermitian) (htr : Matrix.trace Y = 0)
    (hmargin : (σ - lam • (1 : Matrix A A ℂ)).PosSemidef)
    (hsmall : traceNorm Y / 2 ≤ lam) : (σ + Y).PosSemidef := by
  have hl : (Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ)).PosSemidef := by
    have hh := (traceless_order_bounds hY htr).1
    rw [Matrix.le_iff] at hh
    simpa only [neg_smul, sub_neg_eq_add] using hh
  have hr : ((lam - traceNorm Y / 2) • (1 : Matrix A A ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hsmall)
  have hh := (hmargin.add hl).add hr
  have heq : (σ - lam • (1 : Matrix A A ℂ)) +
      (Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ)) +
      (lam - traceNorm Y / 2) • (1 : Matrix A A ℂ) = σ + Y := by
    rw [sub_smul]
    abel
  rwa [heq] at hh

/-- Strict inequality leaves the explicit positive spectral margin lam−‖Y‖₁/2. -/
theorem add_posDef_of_half_traceNorm_lt (σ Y : Matrix A A ℂ) (lam : ℝ)
    (hY : Y.IsHermitian) (htr : Matrix.trace Y = 0)
    (hmargin : (σ - lam • (1 : Matrix A A ℂ)).PosSemidef)
    (hsmall : traceNorm Y / 2 < lam) : (σ + Y).PosDef := by
  have hl : (Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ)).PosSemidef := by
    have hh := (traceless_order_bounds hY htr).1
    rw [Matrix.le_iff] at hh
    simpa only [neg_smul, sub_neg_eq_add] using hh
  have hr : ((lam - traceNorm Y / 2) • (1 : Matrix A A ℂ)).PosDef :=
    Matrix.PosDef.one.smul (sub_pos.mpr hsmall)
  have hh := Matrix.PosDef.posSemidef_add (hmargin.add hl) hr
  have heq : (σ - lam • (1 : Matrix A A ℂ)) +
      (Y + (traceNorm Y / 2) • (1 : Matrix A A ℂ)) +
      (lam - traceNorm Y / 2) • (1 : Matrix A A ℂ) = σ + Y := by
    rw [sub_smul]
    abel
  rwa [heq] at hh

/-- Trace normalization survives a traceless perturbation exactly. -/
theorem trace_add_traceless (σ Y : Matrix A A ℂ)
    (hσ : Matrix.trace σ = 1) (hY : Matrix.trace Y = 0) :
    Matrix.trace (σ + Y) = 1 := by rw [Matrix.trace_add, hσ, hY, add_zero]

/-- A density with an actual lower spectral margin remains a density at the closed bound. -/
theorem density_add_of_half_traceNorm_le (σ Y : Matrix A A ℂ) (lam : ℝ)
    (hσ : Density σ) (hY : Y.IsHermitian) (htr : Matrix.trace Y = 0)
    (hmargin : (σ - lam • (1 : Matrix A A ℂ)).PosSemidef)
    (hsmall : traceNorm Y / 2 ≤ lam) : Density (σ + Y) :=
  ⟨add_posSemidef_of_half_traceNorm_le σ Y lam hY htr hmargin hsmall,
    trace_add_traceless σ Y hσ.2 htr⟩

/-- The corrected seed is a genuine trace-one density and is invertible/full rank.
No corrected-state physicalness, operator bound, or inverse norm is assumed. -/
theorem fullRank_density_add_of_half_traceNorm_lt (σ Y : Matrix A A ℂ) (lam : ℝ)
    (hσ : Density σ) (hY : Y.IsHermitian) (htr : Matrix.trace Y = 0)
    (hmargin : (σ - lam • (1 : Matrix A A ℂ)).PosSemidef)
    (hsmall : traceNorm Y / 2 < lam) :
    Density (σ + Y) ∧ (σ + Y).PosDef ∧ IsUnit (σ + Y) := by
  have hp := add_posDef_of_half_traceNorm_lt σ Y lam hY htr hmargin hsmall
  exact ⟨⟨hp.posSemidef, trace_add_traceless σ Y hσ.2 htr⟩, hp, hp.isUnit⟩

end C126SharpDensityPerturbation
