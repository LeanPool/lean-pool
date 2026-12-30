/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.Construction.ThetaFunctional

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see Lib.Weil.MixedModel.ZeroTermLaw).

This file: Framed hyperbolic space; matrices unitary at infinity and integral at finite places. -/

@[expose] public section

namespace GRH

open stdLattice MatMul Matrix

variable {E : Type _} [Field E] [CMType E] [WeilData E]
  {n : Type _} [Fintype n] {p : Type _} [Fintype p] {m q : Type _} [Fintype m]

/-- The sign function on two copies of p that is +1 on the first copy and −1 on the second. -/
abbrev hypSigns p : p ⊕ p → ℤˣ := 1 ⊕ᵥ -1

attribute [local simp ←] Complex.ofReal_mul Int.cast_mul ext_iff mul_assoc mul_inv

attribute [local simp] diagonal_apply Matrix.mul_apply mul_mem

variable (E p) in
/-- Hyperbolic space of rank 2p: Gram matrix with blocks (0, 1; 1, 0), signs +1 on the first p
and −1 on the last p coordinates, with an explicit adelic frame. -/
@[simps J]
noncomputable def hypSpace : Space E (p ⊕ p) (hypSigns p) :=
  -- At the finite places, c has norm −1 and traceElement has trace 1.
  let c := Weil.normNegOne.val.val
  let traceElement : 𝔸f E := traceOneAdele
  { J := fromBlocks 0 1 1 0
    x := mkAdelicGL
      (fun _ ↦
        { val := (√2 : ℂ)⁻¹ • fromBlocks 1 (-1) 1 1
          inv := (√2 : ℂ)⁻¹ • fromBlocks 1 1 (-1) 1
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind },
        { val := fromBlocks 1 (-c • 1) (traceElement • 1) ((c * star traceElement) • 1)
          inv := fromBlocks (star traceElement • 1) 1 ((star c * traceElement) • 1) (-star c • 1)
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self]
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self] })
    gram_point := by
      refine gram_mkAdelicGL ?_ ?_
      · simp [signMatrix, fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, diagonal_apply, Matrix.one_apply]
        grind
      · simp [fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          Matrix.one_apply, ← mul_assoc]
        grind [star_normNegOne_mul_self] }

lemma signs_comp_refl {m} {t : m → ℤˣ} : t ∘ Equiv.refl m = t := rfl

/-- The condition on an adelic matrix M that M_τ* M_τ = 1 at every infinite place τ and that all
entries have integral finite part. -/
@[local simp] def IsOrthoIntegral {E : Type _} [Field E] [NumberField E] {n m : Type _} [Fintype m]
    (M : Matrix m n _) := (∀ w,
  (M.map (evalInf w))ᴴ * M.map (evalInf w) = 1) ∧ ∀ i k, (M i k).2 ∈ Ô E

lemma isOrthoIntegral_hypSpace : IsOrthoIntegral (hypSpace E p).x.val ∧ IsOrthoIntegral (hypSpace E
  p).x⁻¹.val := by simp [hypSpace, ← map_inv, ite_mem, star_mem_Ô, traceOneAdele_mem]; grind

omit [WeilData E] in
lemma IsOrthoIntegral.of_stdForm s :
  IsOrthoIntegral (n := n) (stdForm E s) := by simp [stdForm, apply_ite]

omit [WeilData E] in
lemma IsOrthoIntegral.one : IsOrthoIntegral (1 : Matrix n n (𝔸 E)) := by aesop

variable {A : Matrix m n (𝔸 E)} (hA : IsOrthoIntegral A)

include hA

section

omit [WeilData E]

lemma IsOrthoIntegral.mul {B : Matrix n q (𝔸 E)} : IsOrthoIntegral B → IsOrthoIntegral (A * B) := by
  simp_all [-ext_iff, ← (A.map _)ᴴ.mul_assoc, Prod.snd_sum, sum_mem]

omit [Fintype n] in
lemma IsOrthoIntegral.block_diag {B : Matrix p q _} : IsOrthoIntegral B →
  IsOrthoIntegral (fromBlocks A 0 0 B) := by simp_all

omit [Fintype n] in
lemma IsOrthoIntegral.of_eq_submatrix_mul {C : Matrix p q (𝔸 E)} (e : p → n) (hC :
  IsOrthoIntegral C) {B} (h : B = A.submatrix id e * C)
  (he : e.Injective := by simp [Function.Injective]) : IsOrthoIntegral B := h ▸ mul (by aesop) hC

end

end GRH
