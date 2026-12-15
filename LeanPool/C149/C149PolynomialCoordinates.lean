/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialNativeObjective
public import LeanPool.C149.C149FirstOrderPolynomialFormula
public import Mathlib.Tactic.DeriveFintype

/-! Finite real public and witness coordinates for arbitrary finite helper
spaces. Both directions of coordinate reconstruction are explicit. -/

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace C149.PolynomialCoordinates
open C149.RealPolynomialMatrixEncoding C149.PolynomialNativeObjective
open C149.FinitePolynomialRateCells

/-- The real coordinate labels for helper entries, overlap, rate caps, budget, and output. -/
inductive Public (H : Type) where
  | entry : Bool → H → H → Public H
  | c | alpha | beta | xi | output
  deriving DecidableEq, Fintype

/-- The public parameters with the helper entries assembled into a complex matrix. -/
structure Parameters (H : Type) where
  /-- The complex helper marginal encoded by the public matrix coordinates. -/
  tau : Matrix H H ℂ
  /-- The public overlap parameter for the two preparation columns. -/
  c : ℝ
  /-- The public rate cap for label one. -/
  alpha : ℝ
  /-- The public rate cap for label zero. -/
  beta : ℝ
  /-- The public upper bound on the trace-pairing input cost. -/
  xi : ℝ
  /-- The public target value to be matched by the native output polynomial. -/
  output : ℝ

/-- Select the imaginary part of `z` for `true` and its real part for `false`. -/
def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

/-- Split the complex helper into real and imaginary coordinates and copy the scalar parameters. -/
def Parameters.encode {H : Type} (p : Parameters H) : Public H → ℝ
  | .entry b i j => part b (p.tau i j)
  | .c => p.c
  | .alpha => p.alpha
  | .beta => p.beta
  | .xi => p.xi
  | .output => p.output

/-- Reconstruct the complex helper and scalar parameters from their real coordinates. -/
def decodePublic {H : Type} (x : Public H → ℝ) : Parameters H where
  tau := fun i j => ⟨x (.entry false i j),x (.entry true i j)⟩
  c := x .c
  alpha := x .alpha
  beta := x .beta
  xi := x .xi
  output := x .output

@[simp] theorem decode_encode {H : Type} (p : Parameters H) :
    decodePublic p.encode=p := by
  cases p
  congr

@[simp] theorem encode_decode {H : Type} (x : Public H → ℝ) :
    (decodePublic x).encode=x := by
  funext i
  cases i with
  | entry b i j => cases b <;> rfl
  | _ => rfl

/-- Every assignment to the public real coordinates represents a unique
complex helper and real scalar controls. -/
theorem public_coordinate_surjective {H : Type} :
    Function.Surjective (Parameters.encode (H:=H)) :=
  fun x => ⟨decodePublic x,encode_decode x⟩

/-- Identify the comparison matrix, the two frames, and the two Gram factors. -/
inductive MatrixSlot where
  | comparison | frame0 | frame1 | gram0 | gram1
  deriving DecidableEq

instance : Fintype MatrixSlot := Fintype.ofList
  [.comparison,.frame0,.frame1,.gram0,.gram1] (by intro s; cases s <;> simp)

/-- The disjoint union of the two label index sets in a proper rate prefix. -/
abbrev PrefixIndex {H : Type} [Fintype H] {n : ℕ}
    (e : (H ⊕ H) ≃ Fin (n + 1)) (j : Fin n) :=
  ↥(prefixes e j.val).1 ⊕ ↥(prefixes e j.val).2

/-- Real coordinate labels for matrix entries, rates, and Gram-inverse entries. -/
inductive Witness (H : Type) [Fintype H] {n : ℕ}
    (e : (H ⊕ H) ≃ Fin (n + 1)) where
  | matrix : MatrixSlot → Bool → H → H → Witness H e
  | rate : Bool → H → Witness H e
  | fullInverse : Bool → (FullIndex H ⊕ FullIndex H) →
      (FullIndex H ⊕ FullIndex H) → Witness H e
  | prefixInverse : ((j : Fin n) × (Bool × PrefixIndex e j × PrefixIndex e j)) →
      Witness H e

instance {H : Type} [Fintype H] {n : ℕ}
    {e : (H ⊕ H) ≃ Fin (n + 1)} : DecidableEq (Witness H e) := Classical.decEq _

instance {H : Type} [Fintype H] {n : ℕ}
    {e : (H ⊕ H) ≃ Fin (n + 1)} : Fintype (Witness H e) := derive_fintype% _

/-- The witness coordinates assembled as complex matrices and real rates. -/
structure WitnessData {H : Type} [Fintype H] {n : ℕ}
    (e : (H ⊕ H) ≃ Fin (n + 1)) where
  /-- The comparison, frame, and Gram-factor matrices indexed by slot. -/
  matrix : MatrixSlot → Matrix H H ℂ
  /-- One real rate per label and helper index. -/
  rate : Bool → H → ℝ
  /-- The candidate Gram inverse for the full cut. -/
  fullInverse : Matrix (FullIndex H ⊕ FullIndex H) (FullIndex H ⊕ FullIndex H) ℂ
  /-- The candidate Gram inverse for each proper prefix cut. -/
  prefixInverse : (j : Fin n) → Matrix (PrefixIndex e j) (PrefixIndex e j) ℂ

/-- Split the witness matrices into real and imaginary coordinates and copy the rates. -/
def WitnessData.encode {H : Type} [Fintype H] {n : ℕ}
    {e : (H ⊕ H) ≃ Fin (n + 1)} (w : WitnessData e) : Witness H e → ℝ
  | .matrix s b i j => part b (w.matrix s i j)
  | .rate b i => w.rate b i
  | .fullInverse b i j => part b (w.fullInverse i j)
  | .prefixInverse ⟨j,b,i,k⟩ => part b (w.prefixInverse j i k)

/-- Reassemble the witness matrices and the rate functions from their real coordinates. -/
def decodeWitness {H : Type} [Fintype H] {n : ℕ}
    {e : (H ⊕ H) ≃ Fin (n + 1)} (x : Witness H e → ℝ) : WitnessData e where
  matrix := fun s i j => ⟨x (.matrix s false i j),x (.matrix s true i j)⟩
  rate := fun b i => x (.rate b i)
  fullInverse := fun i j => ⟨x (.fullInverse false i j),x (.fullInverse true i j)⟩
  prefixInverse := fun j i k =>
    ⟨x (.prefixInverse ⟨j,false,i,k⟩),x (.prefixInverse ⟨j,true,i,k⟩)⟩

@[simp] theorem witness_encode_decode {H : Type} [Fintype H] {n : ℕ}
    {e : (H ⊕ H) ≃ Fin (n + 1)} (x : Witness H e → ℝ) :
    (decodeWitness x).encode=x := by
  funext i
  cases i with
  | matrix s b i j => cases b <;> rfl
  | rate b i => rfl
  | fullInverse b i j => cases b <;> rfl
  | prefixInverse q => rcases q with ⟨j,b,i,k⟩; cases b <;> rfl

/-- No hidden coordinate restrictions are imposed on any complex comparison,
frame, Gram factor or inverse witness. -/
theorem witness_coordinate_surjective {H : Type} [Fintype H] {n : ℕ}
    (e : (H ⊕ H) ≃ Fin (n + 1)) :
    Function.Surjective (WitnessData.encode (e:=e)) :=
  fun x => ⟨decodeWitness x,witness_encode_decode x⟩

/-- Use the variable indexed by `f` for each real or imaginary component of a matrix entry. -/
def varMatrix {σ I J : Type} (f : Bool → I → J → σ) : PMatrix σ I J :=
  ⟨fun i j => MvPolynomial.X (f false i j),fun i j => MvPolynomial.X (f true i j)⟩

@[simp] theorem eval_varMatrix {σ I J : Type} (f : Bool → I → J → σ)
    (x : σ → ℝ) :
    (varMatrix f).eval x=fun i j => ⟨x (f false i j),x (f true i j)⟩ := by
  funext i j
  apply Complex.ext <;> simp [varMatrix,PMatrix.eval,peval]

variable {H : Type} [Fintype H] {n : ℕ}

/-- The polynomial matrix whose entries are the public helper variables. -/
def tauPoly (e : (H ⊕ H) ≃ Fin (n + 1)) : PMatrix (Public H ⊕ Witness H e) H H :=
  varMatrix (fun b i j => .inl (.entry b i j))

/-- The polynomial variable for a given public coordinate. -/
def controlPoly (e : (H ⊕ H) ≃ Fin (n + 1)) (i : Public H) :
    RealPolynomialMatrixEncoding.Poly (Public H ⊕ Witness H e) := MvPolynomial.X (.inl i)

/-- The polynomial matrix formed from the variables in witness slot `s`. -/
def matrixPoly (e : (H ⊕ H) ≃ Fin (n + 1)) (s : MatrixSlot) :
    PMatrix (Public H ⊕ Witness H e) H H :=
  varMatrix (fun b i j => .inr (.matrix s b i j))

/-- The polynomial variable for the witness rate at label `b` and index `i`. -/
def ratePoly (e : (H ⊕ H) ≃ Fin (n + 1)) (b : Bool) (i : H) :
    RealPolynomialMatrixEncoding.Poly (Public H ⊕ Witness H e) := MvPolynomial.X (.inr (.rate b i))

/-- The polynomial matrix of candidate Gram-inverse entries for the full cut. -/
def fullInversePoly (e : (H ⊕ H) ≃ Fin (n + 1)) :
    PMatrix (Public H ⊕ Witness H e)
      (FullIndex H ⊕ FullIndex H) (FullIndex H ⊕ FullIndex H) :=
  varMatrix (fun b i j => .inr (.fullInverse b i j))

/-- The polynomial matrix of candidate Gram-inverse entries for prefix `j`. -/
def prefixInversePoly (e : (H ⊕ H) ≃ Fin (n + 1)) (j : Fin n) :
    PMatrix (Public H ⊕ Witness H e) (PrefixIndex e j) (PrefixIndex e j) :=
  varMatrix (fun b i k => .inr (.prefixInverse ⟨j,b,i,k⟩))

@[simp] theorem eval_tauPoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) :
    (tauPoly e).eval (Sum.elim p.encode w.encode)=p.tau := by
  funext i j
  apply Complex.ext <;> simp [tauPoly,Parameters.encode,part]

@[simp] theorem eval_controlPoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (i : Public H) :
    peval (Sum.elim p.encode w.encode) (controlPoly e i)=p.encode i := by
  simp [controlPoly,peval]

@[simp] theorem eval_matrixPoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (s : MatrixSlot) :
    (matrixPoly e s).eval (Sum.elim p.encode w.encode)=w.matrix s := by
  funext i j
  apply Complex.ext <;> simp [matrixPoly,WitnessData.encode,part]

@[simp] theorem eval_ratePoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (b : Bool) (i : H) :
    peval (Sum.elim p.encode w.encode) (ratePoly e b i)=w.rate b i := by
  simp [ratePoly,peval,WitnessData.encode]

@[simp] theorem eval_fullInversePoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) :
    (fullInversePoly e).eval (Sum.elim p.encode w.encode)=w.fullInverse := by
  funext i j
  apply Complex.ext <;> simp [fullInversePoly,WitnessData.encode,part]

@[simp] theorem eval_prefixInversePoly (e : (H ⊕ H) ≃ Fin (n + 1))
    (p : Parameters H) (w : WitnessData e) (j : Fin n) :
    (prefixInversePoly e j).eval (Sum.elim p.encode w.encode)=w.prefixInverse j := by
  funext i k
  apply Complex.ext <;> simp [prefixInversePoly,WitnessData.encode,part]

end C149.PolynomialCoordinates
