/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Adelic.Adeles.AdditiveCharBasic

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Self-duality of a number field in its adeles; strong approximation; Poisson inequality
(known result; see Lib.Adelic.Adeles.OneSidedPoisson).

This file: Rational scalars and matrices are their own annihilators in the adeles. -/

@[expose] public section

namespace GRH

open NumberField Matrix Circle


variable {E m n : Type _} [Field E] [NumberField E]
attribute [local simp] AddChar.map_add_eq_mul norm_coe coe_eq_one add_mul mul_add ratAdeles
  ratMatrices
attribute [local simp ←] map_mul map_sum
seal stdAddChar

lemma ψf_half [IsCMField E] x : ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x := by
  simpa [ψf_star (_ * star _)] using congr(ψf E ($(add_halves (1 : E)) * x))

lemma stdAddChar_half {E : Type _} [Field E] [CMType E]
    x : stdAddChar E (toAdele 2⁻¹ * (x + star x)) =
  stdAddChar E x := by simp [stdAddChar, ψf_half, -mul_add, ← two_mul, map_ofNat]

variable [IsTotallyComplex E] [PlaceEmbedding E] [Fintype m] [Fintype n]

/-- Self-duality of the adeles (Tate): a ↦ (x ↦ ψ(ax)) is an injective homomorphism from E to
continuous unitary characters of the adeles trivial on E, and the common kernel lies in E.

Known result: self-duality of a number field in its adeles. -/
instance isDualFamily_ratAdeles :
    IsDualFamily (ratAdeles E) (fun (a : E) (x : 𝔸 E) ↦ stdAddChar E (toAdele a * x)) where
  periodic a := ⟨by fun_prop,
    by simp [ratAdeles, mul_add, AddChar.map_add_eq_mul, ← map_mul]⟩
  add_left := by simp [add_mul, AddChar.map_add_eq_mul]
  add_right := by simp [mul_add, AddChar.map_add_eq_mul]
  norm_eq_one := by simp
  -- the annihilator of `E` lies in `E`, and the pairing is nondegenerate
  mem_of_forall_eq_one x hx := mem_ratAdeles_of_psi fun a ↦ coe_eq_one.1 (hx a)
  eq_zero_of_forall_eq_one a ha := (map_eq_zero toAdele).1 <|
    eq_zero_of_forall_stdAddChar_eq_one fun u ↦ by simpa [mul_comm u, coe_eq_one] using ha u

open scoped Classical in
/-- Self-duality for matrices. Let `ψ = stdAddChar E` be the standard character of the adeles. For
an `n × m` matrix `a` over `E`, consider the character `x ↦ ψ (tr (a x))` of the `m × n` adelic
matrices. These characters form a dual family (continuous unitary characters depending additively
and injectively on `a`) for the image `ratMatrices E m n` of the `m × n` matrices over `E`: they are
trivial on it, and their common kernel lies in it. -/
instance isDualFamily_ratMatrices :
    IsDualFamily (ratMatrices E m n) (fun (a : Matrix n m E) (x : Matrix m n (𝔸 E)) ↦
      stdAddChar E (trace (a.map toAdele * x))) where
  periodic a := by
    refine ⟨by fun_prop, ?_⟩
    -- for a rational matrix `γ` the trace of `a γ` lies in `E`, where `ψ` is trivial
    rintro _ ⟨r, rfl⟩ x
    change (↑(stdAddChar E (trace (a.map toAdele * (r.map toAdele + x)))) : ℂ) = _
    have traceMap : Matrix.trace ((a * r).map toAdele) = toAdele (Matrix.trace (a * r)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, _root_.map_sum]
    simp only [Matrix.mul_add, Matrix.trace_add, AddChar.map_add_eq_mul, ← Matrix.map_mul,
      traceMap, psi_toAdele, one_mul]
  add_left := by
    simp [Matrix.map_add, Matrix.add_mul, Matrix.trace_add]
  add_right := by
    simp [Matrix.mul_add, Matrix.trace_add]
  norm_eq_one := by simp
  -- Both claims reduce to one entry: the trace pairing with a matrix supported at `(j, i)`
  -- picks out the entry `(i, j)`.
  mem_of_forall_eq_one x hx := mem_ratMatrices.2 fun i j ↦
    mem_ratAdeles_of_psi fun a ↦ by
    simpa only [Matrix.map_single, Matrix.trace_single_mul, smul_eq_mul, coe_eq_one] using
      hx (.single j i a)
  eq_zero_of_forall_eq_one a ha := Matrix.ext fun i j ↦
    isDualFamily_ratAdeles.eq_zero_of_forall_eq_one (a i j) fun x ↦ by
      simpa [Matrix.trace_mul_single, MulOpposite.smul_eq_mul_unop] using
        ha (.single j i x)


end GRH
