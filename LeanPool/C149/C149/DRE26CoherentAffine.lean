/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26PhysicalAffine
public import LeanPool.C149.C003B.BinaryPinchDPI

/-! Physical DRE26 affine converse for coherent measured-label inputs. The
comparison may be singular, while the reference remains faithful. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE26CoherentAffine
open C003B C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C003B.BinaryPinchDPI C149.PhysicalHS C149.ProfileRelativeEntropy
open C149.GraphEntropyExpansion

variable {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]

private theorem tendsto_relativeEntropy_fixed_reference
    {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Type*} {l : Filter ι} {A : ι → Matrix n n ℂ}
    {A₀ B : Matrix n n ℂ}
    (hA : Tendsto A l (𝓝 A₀))
    (hH : ∀ i, (A i).IsHermitian) (hH₀ : A₀.IsHermitian) :
    Tendsto (fun i => quantumRelEntropy (A i) B) l
      (𝓝 (quantumRelEntropy A₀ B)) := by
  have hEnt := tendsto_entropy_trace hA hH hH₀
  have hCross := tendsto_real_trace (hA.mul
    (tendsto_const_nhds (x := CFC.log B)))
  simpa only [CFC.log, quantumRelEntropy, matrixLog, rTr,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] using hEnt.sub hCross

omit [Nonempty k] in
/-- Actual measured-label pinching obeys Umegaki DPI when the comparison is
positive semidefinite and the reference is faithful. The existing faithful
DPI is extended by a genuine vanishing-noise limit, with CFC entropy
continuity at singular comparison matrices. -/
theorem quantumRelEntropy_binaryPinch_le_psd_faithful
    (R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ)
    (hR : R.PosSemidef) (hS : S.PosDef) :
    quantumRelEntropy (binaryPinch R) (binaryPinch S) ≤ quantumRelEntropy R S := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] (0 : ℝ)
  let A (t : ℝ) := R + t • S
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hA : Tendsto A l (𝓝 R) := by
    simpa only [A, zero_smul, add_zero] using
      (tendsto_const_nhds (x := R)).add (ht.smul (tendsto_const_nhds (x := S)))
  have hAH (t : ℝ) : (A t).IsHermitian :=
    hR.isHermitian.add (hS.isHermitian.smul (IsSelfAdjoint.all t))
  have hPinch : Tendsto (fun t => binaryPinch (A t)) l (𝓝 (binaryPinch R)) := by
    simp only [A, binaryPinch_add, binaryPinch_smul]
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := binaryPinch R)).add
        (ht.smul (tendsto_const_nhds (x := binaryPinch S)))
  have hPinchH (t : ℝ) : (binaryPinch (A t)).IsHermitian :=
    binaryPinch_isHermitian (hAH t)
  have hL := tendsto_relativeEntropy_fixed_reference hPinch hPinchH
    (binaryPinch_isHermitian hR.isHermitian) (B := binaryPinch S)
  have hU := tendsto_relativeEntropy_fixed_reference hA hAH hR.isHermitian (B := S)
  apply le_of_tendsto_of_tendsto hL hU
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hAt : (A t).PosDef := by
    change (R + t • S).PosDef
    exact Matrix.PosDef.posSemidef_add hR (hS.smul ht0)
  exact quantumRelEntropy_binaryPinch_le (A t) S hAt hS

/-- The literal DRE26 affine constant extends from measured-label diagonal
inputs to arbitrary coherent comparison/reference inputs with the same helper.
The reference is faithful; the comparison may be singular. This theorem does
not assert the supported singular-reference or ambient-compression cases. -/
theorem physical_coherent_affine_converse
    (R S : Matrix (Fin 2 × k) (Fin 2 × k) ℂ) (τ : Matrix k k ℂ)
    (hR : R.PosSemidef) (hS : S.PosDef)
    (hRτ : helperMarginal R = τ) (hSτ : helperMarginal S = τ)
    (hτTr : rTr τ = 1)
    (c m M : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (hm : 0 < m) (hmM : m ≤ M)
    (hlo : m • (1 : Matrix k k ℂ) ≤ τ)
    (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let K := M/m
    let r := (K-1)/(K+1)
    let b := (1-c^2)/(1-c^2*r^2)
    let J := b * (-(1/2 : ℝ)*Real.log b +
      c*r*(Real.artanh c - Real.artanh (c*r)))
    let E := binaryCQAction physicalPureZero (physicalPureOne c)
    quantumRelEntropy (E R) (E S) ≤ b*quantumRelEntropy R S +
      Real.log (2/(1-c)) + J + (1-b)*Real.log K := by
  intro K r b J E
  let A := physicalLabelBlock S 0
  let B := physicalLabelBlock S 1
  let C₀ := physicalLabelBlock R 0
  let C₁ := physicalLabelBlock R 1
  have hA : A.PosDef := physicalLabelBlock_posDef hS 0
  have hB : B.PosDef := physicalLabelBlock_posDef hS 1
  have hC₀ : C₀.PosSemidef := by
    change (R.submatrix (fun i => (0,i)) (fun i => (0,i))).PosSemidef
    exact hR.submatrix _
  have hC₁ : C₁.PosSemidef := by
    change (R.submatrix (fun i => (1,i)) (fun i => (1,i))).PosSemidef
    exact hR.submatrix _
  have hAB : A+B=τ := (physicalLabelBlock_sum S).trans hSτ
  have hC : C₀+C₁=τ := (physicalLabelBlock_sum R).trans hRτ
  have hPin := C149.DRE26PhysicalAffine.physical_pinched_affine_converse
    A B C₀ C₁ τ hA hB hC₀ hC₁ hAB hC hτTr
    c m M hc hc1 hm hmM hlo hhi
  change quantumRelEntropy
      (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ)
      (cqVectors c * reference A B * (cqVectors c)ᴴ) ≤
    b*quantumRelEntropy (reference C₀ C₁) (reference A B) +
      Real.log (2/(1-c)) + J + (1-b)*Real.log K at hPin
  have hOut : quantumRelEntropy (E R) (E S) =
      quantumRelEntropy
        (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ)
        (cqVectors c * reference A B * (cqVectors c)ᴴ) := by
    rw [← labelReindex_quantumRelEntropy
      ((reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same (cqVectors c)).isHermitian
      (cqOutput_posDef (reference_posDef hA hB) hc.le hc1).isHermitian]
    rw [physicalCQ_coordinates R hc.le hc1,
      physicalCQ_coordinates S hc.le hc1]
  have hIn : quantumRelEntropy (reference C₀ C₁) (reference A B) ≤
      quantumRelEntropy R S := by
    rw [← labelReindex_quantumRelEntropy
      (reference_posSemidef hC₀ hC₁).isHermitian
      (reference_posDef hA hB).isHermitian]
    rw [physicalPinch_coordinates, physicalPinch_coordinates]
    exact quantumRelEntropy_binaryPinch_le_psd_faithful R S hR hS
  have hK : 1 ≤ K := by
    change 1 ≤ M/m
    exact (one_le_div hm).mpr hmM
  have hb : 0 ≤ b := (C149.DRE26EntropyCancellation.source_coefficient_range
    c K hc hc1 hK).1.le
  rw [hOut]
  exact hPin.trans (by nlinarith [mul_le_mul_of_nonneg_left hIn hb])

end C149.DRE26CoherentAffine
