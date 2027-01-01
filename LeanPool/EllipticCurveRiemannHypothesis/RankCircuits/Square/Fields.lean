/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.RowPrice
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Analytic

/-! # Internal field objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA
open scoped NumberField

/-- Arithmetic passes in this bundle when abstracting over
internal number fields. Most other ordinary-stage APIs can stick
to unbundled `{K} [Field K] [NumberField K] ...`. -/
structure StationField where
  /-- The type of the internal number field, Galois over `ℚ`. -/
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

attribute [instance] StationField.field StationField.nf StationField.gal

/-- The hyper-natural field type `Hy StationField`. -/
abbrev NF := Hy StationField
/-- The hyper-natural primes `Hy Nat.Primes`. -/
abbrev HPri := Hy Nat.Primes

namespace NF
variable (k : NF)

/-- The internal object of the station field. -/
@[internal] def K : Obj := ★(k.K)
/-- The internal object of its ring of integers. -/
@[internal] def O : Obj := ★(𝓞 k.K)
/-- The internal object of matrices over the station field with rows `I` and columns `J`. -/
@[internal] def mat (I J : Obj) : Obj := ★(Matrix I J k.K)
/-- The internal object of the Galois group of the station field over `ℚ`. -/
@[internal] def Gal : Obj := ★(k.K ≃ₐ[ℚ] k.K)
/-- The internal object of archimedean embeddings of the station field. -/
@[internal] def arch : Obj := ★(Arch k.K)
/-- The internal object of finite embeddings of the station field at `p`. -/
@[internal] def fin (p : HPri) : Obj := ★(FinEmb k.K p)

instance : HFinite k.Gal := by standardize; infer_instance
instance : Nonempty k.Gal := by standardize; infer_instance
instance : HFinite k.arch := by standardize; infer_instance
instance (p : HPri) : HFinite (k.fin p) := by standardize; infer_instance

instance : Zero k.K := ⟨★(0)⟩
instance : One k.K := ⟨★(1)⟩
instance : Add k.K := ⟨fun x y => ★(x+y)⟩
instance : Sub k.K := ⟨fun x y => ★(x-y)⟩
instance : Neg k.K := ⟨fun x => ★(-x)⟩
instance : Mul k.K := ⟨fun x y => ★(x*y)⟩
instance : Inv k.K := ⟨fun x => ★(x⁻¹)⟩
instance : Div k.K := ⟨fun x y => ★(x/y)⟩

variable (I J : Obj)

instance : Zero (k.mat I J) := ⟨★(0)⟩
open Classical in
instance : One (k.mat I I) := ⟨★(1)⟩
instance : Add (k.mat I J) := ⟨fun x y => ★(x+y)⟩
instance : Sub (k.mat I J) := ⟨fun x y => ★(x-y)⟩
instance : Neg (k.mat I J) := ⟨fun x => ★(-x)⟩
instance : SMul k.K (k.mat I J) := ⟨fun x y => ★(x • y)⟩
instance (L : Obj) [h : HFinite J] : HMul (k.mat I J) (k.mat J L) (k.mat I L) :=
  ⟨fun x y => ★(letI := h; letI := Fintype.ofFinite J; x*y)⟩

variable {k I J}

instance : CoeFun (k.mat I J) (fun _ => I → J → k.K) where
  coe A i j := ★(A i j)

/-- The scalar matrix `x • 1` on `I`. -/
@[internal] def scalar (I : Obj) (x : k.K) : k.mat I I := x • 1
/-- The internal statement that `x` is integral over `ℤ`. -/
@[internal] def Whole (x : k.K) := ★(IsIntegral ℤ x)
/-- The nonstandard real house of `x`. -/
@[internal] def home (x : k.K) : ℝˢ := ★(house x)
/-- The internal statement that `A` has integral entries. -/
@[internal] def OK (A : k.mat I J) := ★(Integral A)
/-- The nonstandard real height of the matrix `A`. -/
@[internal] def ht (A : k.mat I J) : ℝˢ := ★(rowHt A)
/-- The nonstandard real price of the matrix `A`. -/
@[internal] def price (A : k.mat I J) : ℝˢ := ★(rowPrice A)
/-- The nonstandard common price of a family of matrices. -/
@[internal] def total {P : Obj} (f : P ⟶ᵢ k.mat I J) : ℝˢ := ★(commonPrice f)

/-- The internal statement that `A.mulVec` is injective. -/
@[internal] def Full [h : HFinite I] (A : k.mat I I) :=
  ★(letI := h; letI := Fintype.ofFinite I; Function.Injective A.mulVec)

variable (k) in
/-- The image of an internal integer `n` in the station field. -/
@[internal] def nz (n : ℤˢ) : k.K := ★((n: k.K))
variable (k) in
/-- The image of an internal natural number `n` in the station field. -/
@[internal] def nn (n : ℕˢ) : k.K := ★((n: k.K))

theorem price_nonneg [i : HFinite I] [j : HFinite J] (A : k.mat I J) : 0 ≤ price A := by
  standardize with i j; exact rowPrice_nonneg _

theorem price_mul [i : HFinite I] [j : HFinite J] {L : Obj} [l : HFinite L]
    (A : k.mat I J) (B : k.mat J L) :
    price (A * B) ≤ price A + price B := by
  standardize with i j l
  let := Fintype.ofFinite J
  exact rowPrice_mul ..

end NF

end OAI.NumberTheory.RankCircuits.Square
