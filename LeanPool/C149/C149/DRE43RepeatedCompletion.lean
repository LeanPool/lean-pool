/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE43CappedPhysical

/-! # Completion for a repeated helper spectrum

Derive the physical completion and multiplier bounds for a helper with two repeated eigenvalues.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder

namespace C149.DRE43Completion
open C149.TwoEigenvalueGeometricWrapper
variable {I J I₀ J₀ : Type*} [Fintype I] [Fintype J] [Fintype I₀] [Fintype J₀]
  [DecidableEq I] [DecidableEq J] [DecidableEq I₀] [DecidableEq J₀]

/-- Actual spectral extrema of tau_N. No ambient Loewner bounds remain as
assumptions in the physical repeated-spectrum specialization. -/
theorem repeatedHelper_bounds (N : ℕ) (hN : 0 < N) (p q : ℝ) (hqp : q ≤ p) :
    (q/(N:ℝ)) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) ≤ repeatedHelper N p q ∧
      repeatedHelper N p q ≤ (p/(N:ℝ)) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hdiv : q/(N:ℝ) ≤ p/(N:ℝ) := (div_le_div_iff_of_pos_right hNp).mpr hqp
  constructor
  · apply Matrix.le_iff.mpr
    have hp : (diagonal (Sum.elim (fun _ : Fin N => ((p/(N:ℝ)-q/(N:ℝ):ℝ):ℂ))
        (fun _ : Fin N => (0:ℂ)))).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      cases i
      · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hdiv)
      · exact le_refl _
    convert hp using 1
    ext i j
    by_cases hij : i=j
    · subst j
      cases i <;> simp [repeatedHelper]
    · simp [repeatedHelper, hij]
  · apply Matrix.le_iff.mpr
    have hp : (diagonal (Sum.elim (fun _ : Fin N => (0:ℂ))
        (fun _ : Fin N => ((p/(N:ℝ)-q/(N:ℝ):ℝ):ℂ)))).PosSemidef := by
      apply Matrix.PosSemidef.diagonal
      intro i
      cases i
      · exact le_refl _
      · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hdiv)
    convert hp using 1
    ext i j
    by_cases hij : i=j
    · subst j
      cases i <;> simp [repeatedHelper]
    · simp [repeatedHelper, hij]

/-- Exact (43.7) for the source's physical tau_N at every positive mode
count, with arbitrary finite/empty labels and arbitrary partial selections. -/
theorem repeatedHelper_completion
    (N : ℕ) (hN : 0 < N) (p q c : ℝ) (hq : 0 < q) (hqp : q < p)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W) :
    -(C149.DRE43TraceScalar.chi (p/q) *
      ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2)) *
      (mass (repeatedHelper N p q) F - mass (repeatedHelper N p q) (F*E₀) +
        mass (repeatedHelper N p q) W - mass (repeatedHelper N p q) (W*E₁))) ≤
      bonus (repeatedHelper N p q) c F W -
        bonus (repeatedHelper N p q) c (F*E₀) (W*E₁) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨hlo,hhi⟩ := repeatedHelper_bounds N hN p q hqp.le
  have hratio : (p/(N:ℝ))/(q/(N:ℝ)) = p/q  := div_div_div_cancel_right₀ hNp.ne' p q
  have hangle : ((p/(N:ℝ)-q/(N:ℝ))/(p/(N:ℝ)+q/(N:ℝ))) = (p-q)/(p+q) := by
    rw [← sub_div, ← add_div, div_div_div_cancel_right₀ hNp.ne']
  simpa only [hratio, hangle] using lemma43_3_completion
    (repeatedHelper N p q) F W E₀ E₁ (q/(N:ℝ)) (p/(N:ℝ)) c
    (div_pos hq hNp) ((div_lt_div_iff_of_pos_right hNp).mpr hqp) hc hc1
    (repeatedHelper_posDef N hN p q (lt_trans hq hqp) hq) hF hW hE₀ hE₁ hComp
    (repeatedHelper_quadratic N p q) hlo hhi

omit [Fintype I₀] [DecidableEq I] in
/-- An actual selected orthonormal frame has isometric full-frame
coordinates. The projector equation is precisely inclusion in ran F. -/
theorem selected_coordinates {k : Type*} [Fintype k]
    (F : Matrix k I ℂ) (U : Matrix k I₀ ℂ)
    (hU : Uᴴ * U = 1) (hRange : F * Fᴴ * U = U) :
    ∃ E : Matrix I I₀ ℂ, Eᴴ*E=1 ∧ F*E=U := by
  refine ⟨Fᴴ*U, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      Uᴴ*F*(Fᴴ*U) = Uᴴ*(F*Fᴴ*U) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRange, hU]
  · simpa only [Matrix.mul_assoc] using hRange

/-- The source inequality for actual arbitrary U⊂F and Z⊂W, with inclusion
written as orthogonal-range projector equations. The selector is derived,
not a restriction on allowed subspaces. -/
theorem repeatedHelper_completion_subspaces
    (N : ℕ) (hN : 0 < N) (p q c : ℝ) (hq : 0 < q) (hqp : q < p)
    (hc : 0 ≤ c) (hc1 : c < 1)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (U : Matrix (Fin N ⊕ Fin N) I₀ ℂ) (Z : Matrix (Fin N ⊕ Fin N) J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (hUF : F * Fᴴ * U = U) (hZW : W * Wᴴ * Z = Z)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W) :
    -(C149.DRE43TraceScalar.chi (p/q) *
      ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2)) *
      (mass (repeatedHelper N p q) F - mass (repeatedHelper N p q) U +
        mass (repeatedHelper N p q) W - mass (repeatedHelper N p q) Z)) ≤
      bonus (repeatedHelper N p q) c F W - bonus (repeatedHelper N p q) c U Z := by
  obtain ⟨E₀,hE₀,hFE₀⟩ := selected_coordinates F U hU hUF
  obtain ⟨E₁,hE₁,hWE₁⟩ := selected_coordinates W Z hZ hZW
  simpa only [hFE₀,hWE₁] using
    repeatedHelper_completion N hN p q c hq hqp hc hc1 F W E₀ E₁ hF hW hE₀ hE₁ hComp

/-- The source multiplier domain is explicit. This is (43.8), not an
optimizer or all-input profile statement. The inequality itself also holds
beyond this domain, as shown by multiplier_of_completion. -/
theorem repeatedHelper_multiplier
    (N : ℕ) (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 < alpha) (_hbeta : alpha < beta)
    (_hlambda : 0 ≤ lambda) (_hlambda_a : lambda < 1 - c ^ 2)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W) :
    let delta := C149.DRE43TraceScalar.chi (p/q) *
      ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2))
    (beta*(1-c^2-lambda)-alpha*delta)*
      (mass (repeatedHelper N p q) F-mass (repeatedHelper N p q) (F*E₀)) +
      alpha*(1-c^2-lambda-delta)*
        (mass (repeatedHelper N p q) W-mass (repeatedHelper N p q) (W*E₁)) ≤
      objective (repeatedHelper N p q) c alpha beta lambda F W -
        objective (repeatedHelper N p q) c alpha beta lambda (F*E₀) (W*E₁) := by
  exact multiplier_of_completion (repeatedHelper N p q) c alpha beta lambda _
    F W E₀ E₁ halpha.le
    (by simpa only [neg_mul] using
      repeatedHelper_completion N hN p q c hq hqp hc hc1 F W E₀ E₁ hF hW hE₀ hE₁ hComp)

omit [DecidableEq I] in
/-- Missing helper mass of an isometric selected subspace is nonnegative. -/
theorem missing_mass_nonneg {k : Type*} [Fintype k]
    (tau : Matrix k k ℂ) (hTau : tau.PosSemidef)
    (F : Matrix k I ℂ) (E : Matrix I I₀ ℂ) (hE : Eᴴ * E = 1) :
    0 ≤ mass tau F-mass tau (F*E) := by
  classical
  have hp := C149.TwoEigenvalueBonus.frame_complement_posSemidef E hE
  have ht := C003B.BlockGap.rTr_mul_nonneg (hTau.conjTranspose_mul_mul_same F) hp
  have hsel : mass tau (F*E) = C003B.BlockGap.rTr ((Fᴴ*tau*F)*(E*Eᴴ)) := by
    rw [mass_eq_compressed_trace]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [C003B.BlockGap.rTr_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one, C003B.BlockGap.rTr_sub] at ht
  rw [mass_eq_compressed_trace, hsel]
  exact ht

/-- Simultaneous completion is valid on the native multiplier domain whenever
lambda≤a-delta. Both missing masses are proved nonnegative. -/
theorem repeatedHelper_simultaneous_completion
    (N : ℕ) (hN : 0 < N) (p q c alpha beta lambda : ℝ)
    (hq : 0 < q) (hqp : q < p) (hc : 0 ≤ c) (hc1 : c < 1)
    (halpha : 0 < alpha) (hbeta : alpha < beta)
    (hlambda : 0 ≤ lambda) (hlambda_a : lambda < 1 - c ^ 2)
    (F : Matrix (Fin N ⊕ Fin N) I ℂ) (W : Matrix (Fin N ⊕ Fin N) J ℂ)
    (E₀ : Matrix I I₀ ℂ) (E₁ : Matrix J J₀ ℂ)
    (hF : Fᴴ * F = 1) (hW : Wᴴ * W = 1) (hE₀ : E₀ᴴ * E₀ = 1) (hE₁ : E₁ᴴ * E₁ = 1)
    (hComp : FullWeightedComplement (repeatedHelper N p q) F W)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2))) :
    objective (repeatedHelper N p q) c alpha beta lambda (F*E₀) (W*E₁) ≤
      objective (repeatedHelper N p q) c alpha beta lambda F W := by
  let delta := C149.DRE43TraceScalar.chi (p/q) *
    ((1-c^2)/(1-c^2*((p-q)/(p+q))^2)-(1-c^2))
  have hm : 0 ≤ 1-c^2-lambda-delta := by dsimp [delta]; linarith
  have hcoef₀ : 0 ≤ beta*(1-c^2-lambda)-alpha*delta := by
    have hA : 0 ≤ 1-c^2-lambda := by linarith
    have hh := add_nonneg (mul_nonneg (sub_nonneg.mpr hbeta.le) hA)
      (mul_nonneg halpha.le hm)
    nlinarith
  have hcoef₁ := mul_nonneg halpha.le hm
  have hTau := (repeatedHelper_posDef N hN p q (lt_trans hq hqp) hq).posSemidef
  have hmiss₀ := missing_mass_nonneg (repeatedHelper N p q) hTau F E₀ hE₀
  have hmiss₁ := missing_mass_nonneg (repeatedHelper N p q) hTau W E₁ hE₁
  have hb := repeatedHelper_multiplier N hN p q c alpha beta lambda hq hqp hc hc1
    halpha hbeta hlambda hlambda_a F W E₀ E₁ hF hW hE₀ hE₁ hComp
  change (beta*(1-c^2-lambda)-alpha*delta)*_+alpha*(1-c^2-lambda-delta)*_ ≤ _ at hb
  have hh := add_nonneg (mul_nonneg hcoef₀ hmiss₀) (mul_nonneg hcoef₁ hmiss₁)
  linarith

end C149.DRE43Completion
