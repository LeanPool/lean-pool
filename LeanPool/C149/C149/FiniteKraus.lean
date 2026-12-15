/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SupportedSchurSlack
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Finite Kraus channels on rectangular helper blocks

Finite Kraus sums preserve positivity and transport the range and Schur slack
of a block matrix through the corresponding helper amplification.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
namespace C149.FiniteKraus
variable {k d e a b : Type*} [Fintype k] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Explicit finite Kraus realization. A general CP-map representation theorem is not assumed. -/
def channel (V : k → Matrix e d ℂ) (X : Matrix d d ℂ) : Matrix e e ℂ :=
  ∑ j, V j * X * (V j)ᴴ

/-- Tensor the Kraus matrix with the identity on the helper index. -/
def lift (a : Type*) [DecidableEq a] (V : Matrix e d ℂ) :
    Matrix (a × e) (a × d) ℂ := (1 : Matrix a a ℂ) ⊗ₖ V

/-- The rectangular helper amplification, using the same Kraus family on both sides. -/
def rectangular (V : k → Matrix e d ℂ) (X : Matrix (a × d) (b × d) ℂ) :
    Matrix (a × e) (b × e) ℂ := ∑ j, lift a (V j) * X * (lift b (V j))ᴴ

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma channel_posSemidef (V : k → Matrix e d ℂ) {X : Matrix d d ℂ}
    (hX : X.PosSemidef) : (channel V X).PosSemidef := by
  exact posSemidef_sum _ (fun j _ => hX.mul_mul_conjTranspose_same (V j))

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma channel_add (V : k → Matrix e d ℂ) (X Y : Matrix d d ℂ) :
    channel V (X+Y) = channel V X + channel V Y := by
  simp [channel, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma channel_sub (V : k → Matrix e d ℂ) (X Y : Matrix d d ℂ) :
    channel V (X-Y) = channel V X - channel V Y := by
  simp [channel, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma channel_smul (V : k → Matrix e d ℂ) (c : ℝ) (X : Matrix d d ℂ) :
    channel V (c • X) = c • channel V X := by
  simp [channel, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma channel_conjTranspose (V : k → Matrix e d ℂ) (X : Matrix d d ℂ) :
    channel V Xᴴ = (channel V X)ᴴ := by
  simp [channel, conjTranspose_sum, conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq e] in
lemma channel_trace (V : k → Matrix e d ℂ) (hTP : ∑ j, (V j)ᴴ * V j = 1)
    (X : Matrix d d ℂ) : trace (channel V X) = trace X := by
  simp only [channel, trace_sum]
  conv_lhs => arg 2; ext j; rw [trace_mul_cycle]
  rw [← trace_sum, ← Matrix.sum_mul, hTP, Matrix.one_mul]

omit [Fintype a] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma lift_conjTranspose (V : Matrix e d ℂ) : (lift a V)ᴴ = lift a Vᴴ := by
  simp [lift, conjTranspose_kronecker]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma lift_mul {f : Type*}
    (V : Matrix e d ℂ) (W : Matrix d f ℂ) : lift a V * lift a W = lift a (V*W) := by
  simp [lift, ← mul_kronecker_mul]

omit [Fintype a] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma lift_sum (V : k → Matrix e d ℂ) : (∑ j, lift a (V j)) = lift a (∑ j, V j) := by
  ext i l
  simp [lift, Matrix.sum_apply, ← Finset.mul_sum]

omit [Fintype a] [Fintype d] in
lemma lift_one : lift a (1 : Matrix d d ℂ) = 1 := by simp [lift]

omit [Fintype d] [DecidableEq e] in
lemma lift_normalization (V : k → Matrix e d ℂ) (hTP : ∑ j, (V j)ᴴ * V j = 1) :
    ∑ j, (lift a (V j))ᴴ * lift a (V j) = 1 := by
  simp_rw [lift_conjTranspose, lift_mul]
  rw [lift_sum, hTP, lift_one]

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_eq_channel (V : k → Matrix e d ℂ) (X : Matrix (a × d) (a × d) ℂ) :
    rectangular V X = channel (fun j => lift a (V j)) X := rfl

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_posSemidef (V : k → Matrix e d ℂ) {X : Matrix (a × d) (a × d) ℂ}
    (hX : X.PosSemidef) : (rectangular V X).PosSemidef :=
  channel_posSemidef _ hX

omit [DecidableEq e] in
lemma rectangular_trace (V : k → Matrix e d ℂ) (hTP : ∑ j, (V j)ᴴ * V j = 1)
    (X : Matrix (a × d) (a × d) ℂ) : trace (rectangular V X) = trace X :=
  channel_trace _ (lift_normalization V hTP) X

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma rectangular_conjTranspose (V : k → Matrix e d ℂ) (X : Matrix (a × d) (b × d) ℂ) :
    rectangular V Xᴴ = (rectangular V X)ᴴ := by
  simp [rectangular, conjTranspose_sum, conjTranspose_mul, Matrix.mul_assoc]

/-- Actual Kraus action on the sum of the two rectangular helper blocks. -/
def blockLift (V : Matrix e d ℂ) :
    Matrix ((a × e) ⊕ (b × e)) ((a × d) ⊕ (b × d)) ℂ :=
  fromBlocks (lift a V) 0 0 (lift b V)

omit [DecidableEq d] [Fintype e] [DecidableEq e] in
lemma block_channel (V : k → Matrix e d ℂ) (F : Matrix (a × d) (a × d) ℂ)
    (T : Matrix (a × d) (b × d) ℂ) (D : Matrix (b × d) (b × d) ℂ) :
    channel (fun j => blockLift (a := a) (b := b) (V j)) (fromBlocks F T Tᴴ D) =
      fromBlocks (rectangular V F) (rectangular V T) (rectangular V T)ᴴ (rectangular V D) := by
  simp only [channel, blockLift, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← rectangular_conjTranspose]
  ext (i|i) (l|l) <;> simp [rectangular, Matrix.sum_apply]

omit [DecidableEq d] in
/-- Complete positivity of the literal rectangular amplification supplies range and slack. -/
theorem output_range_and_slack (V : k → Matrix e d ℂ)
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (A : Matrix (a × d) (b × d) ℂ) :
    let _F' := rectangular V F
    let T' := rectangular V (F*A)
    let D' := rectangular V (SchurGraph.C F A)
    SchurGraph.K (rectangular_posSemidef V hF).isHermitian * T' = 0 ∧
      (D' - T'ᴴ * SchurGraph.pinv (rectangular_posSemidef V hF).isHermitian * T').PosSemidef := by
  dsimp
  have hb := channel_posSemidef (fun j => blockLift (a := a) (b := b) (V j))
    (SchurGraph.S_posSemidef hF A 1)
  have he : SchurGraph.S F A 1 = fromBlocks F (F*A) (F*A)ᴴ (SchurGraph.C F A) := by
    simp [SchurGraph.S, conjTranspose_mul, hF.isHermitian.eq]
  rw [he, block_channel] at hb
  exact ⟨SchurGraph.positive_block_range _ hb, SchurGraph.positive_block_schur_slack _ hb⟩

end C149.FiniteKraus
