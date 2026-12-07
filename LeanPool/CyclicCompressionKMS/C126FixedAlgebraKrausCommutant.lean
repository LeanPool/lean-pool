/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126PsdPurificationInterfaces
public import Mathlib.Algebra.Star.Subalgebra

/-!
# C126: actual restricted fixed algebra and actual Kraus commutant

The input is the restricted Stinespring matrix W and a positive-definite
stationary matrix sigma. The fixed algebra and Kraus commutant are obtained
from these inputs without assuming sector separation, central projections,
a noiseless tensor decomposition, or a stabilizer result.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126FixedAlgebraKrausCommutant

open C126FaithfulSector C126PsdPurification

variable {n e : Type*}
variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

/-- The actual environment slice, with the same row/input ordering as W. -/
def krausSlice (W : Matrix (n × e) n ℂ) (a : e) : Op n :=
  fun c d => W (c, a) d

omit [DecidableEq n] in
/-- Direct complex linearity of the actual restricted dual. -/
theorem dual_zero (W : Matrix (n × e) n ℂ) : dual W 0 = 0 := by
  simp only [dual, lift, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq n] in
theorem dual_add (W : Matrix (n × e) n ℂ) (X Y : Op n) :
    dual W (X + Y) = dual W X + dual W Y := by
  simp only [dual, lift, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq n] in
theorem dual_smul (W : Matrix (n × e) n ℂ) (z : ℂ) (X : Op n) :
    dual W (z • X) = z • dual W X := by
  simp only [dual, lift, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitality comes from the actual isometry equation. -/
theorem dual_one (W : Matrix (n × e) n ℂ) (hW : Isometry W) :
    dual W 1 = 1 := by
  change Wᴴ * W = 1 at hW
  simpa only [dual, lift, Matrix.one_kronecker_one, Matrix.mul_one] using hW

omit [DecidableEq n] in
/-- Adjoint preservation comes directly from the actual dual formula. -/
theorem dual_conjTranspose (W : Matrix (n × e) n ℂ) (X : Op n) :
    dual W Xᴴ = (dual W X)ᴴ := by
  simp only [dual, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    C126FaithfulSector.lift_conjTranspose, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem fixed_add (W : Matrix (n × e) n ℂ) (X Y : Op n)
    (hX : dual W X = X) (hY : dual W Y = Y) :
    dual W (X + Y) = X + Y := by
  rw [dual_add, hX, hY]

omit [DecidableEq n] in
theorem fixed_smul (W : Matrix (n × e) n ℂ) (z : ℂ) (X : Op n)
    (hX : dual W X = X) : dual W (z • X) = z • X := by
  rw [dual_smul, hX]

omit [DecidableEq n] in
theorem fixed_conjTranspose (W : Matrix (n × e) n ℂ) (X : Op n)
    (hX : dual W X = X) : dual W Xᴴ = Xᴴ := by
  rw [dual_conjTranspose, hX]

/-- The accepted product theorem is applied to the actual sigma; its square
factor is supplied by the accepted PSD purification interface. -/
theorem faithful_fixed_product
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X Y : Op n) (hX : dual W X = X) (hY : dual W Y = Y) :
    dual W (X * Y) = X * Y := by
  apply C126FaithfulSector.fixed_product W hW
    (purificationFactor σ) (purificationFactor σ)⁻¹
    (faithfulFactor_right_inverse σ hσ)
  · intro Z
    simpa only [purificationFactor_factorization σ hσ.posSemidef] using hstationary Z
  · exact hX
  · exact hY

/-- A fixed algebra is constructed from the actual fixed-point predicate.
The carrier is not a supplied algebra or a commutant premise. -/
def fixedStarSubalgebra
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    StarSubalgebra ℂ (Op n) where
  carrier := {X | dual W X = X}
  zero_mem' := dual_zero W
  one_mem' := dual_one W hW
  add_mem' := by
    intro X Y hX hY
    exact fixed_add W X Y hX hY
  mul_mem' := by
    intro X Y hX hY
    exact faithful_fixed_product σ hσ W hW hstationary X Y hX hY
  algebraMap_mem' := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one]
    exact fixed_smul W z 1 (dual_one W hW)
  star_mem' := by
    intro X hX
    change dual W Xᴴ = Xᴴ
    exact fixed_conjTranspose W X hX

@[simp]
theorem mem_fixedStarSubalgebra
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    X ∈ fixedStarSubalgebra σ hσ W hW hstationary ↔ dual W X = X :=
  Iff.rfl

/-- This reverse implication uses only the actual isometry, not faithfulness. -/
theorem fixed_of_intertwining
    (W : Matrix (n × e) n ℂ) (hW : Isometry W) (X : Op n)
    (hintertwining : lift X * W = W * X) : dual W X = X := by
  have hW' : Wᴴ * W = 1 := hW
  change Wᴴ * lift X * W = X
  calc
    Wᴴ * lift X * W = Wᴴ * (lift X * W) := Matrix.mul_assoc _ _ _
    _ = Wᴴ * (W * X) := congrArg (fun Z => Wᴴ * Z) hintertwining
    _ = (Wᴴ * W) * X := (Matrix.mul_assoc _ _ _).symm
    _ = X := by rw [hW', Matrix.one_mul]

/-- The accepted faithful fixed-observable theorem and the direct isometry
calculation give an exact iff for the actual W. -/
theorem fixed_iff_intertwining
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    dual W X = X ↔ lift X * W = W * X := by
  constructor
  · exact C126PsdPurificationInterfaces.faithful_fixed_observable_intertwining
      σ hσ W hW hstationary X
  · exact fixed_of_intertwining W hW X

omit [DecidableEq n] in
/-- The left Stinespring product is exactly left multiplication of each
actual Kraus slice. There is no independent Kraus family parameter. -/
theorem lift_mul_apply
    (W : Matrix (n × e) n ℂ) (X : Op n) (c : n) (a : e) (d : n) :
    (lift (e := e) X * W) (c, a) d = (X * krausSlice W a) c d := by
  calc
    (lift (e := e) X * W) (c, a) d =
        ∑ b, ∑ t, (if a = t then X c b else 0) * W (b, t) d := by
      simp only [Matrix.mul_apply, lift, Matrix.kronecker_one,
        Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
    _ = ∑ b, X c b * W (b, a) d := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = (X * krausSlice W a) c d := by
      simp only [Matrix.mul_apply, krausSlice]

omit [Fintype e] [DecidableEq n] [DecidableEq e] in
/-- The right Stinespring product is exactly right multiplication of each
actual Kraus slice, with no transpose or environmental orientation change. -/
theorem mul_apply_krausSlice
    (W : Matrix (n × e) n ℂ) (X : Op n) (c : n) (a : e) (d : n) :
    (W * X) (c, a) d = (krausSlice W a * X) c d := by
  simp only [Matrix.mul_apply, krausSlice]

omit [DecidableEq n] in
/-- Equality of Stinespring matrices is equivalent to commutation with every
actual environment slice, by matrix extensionality. -/
theorem intertwining_iff_commutes_kraus
    (W : Matrix (n × e) n ℂ) (X : Op n) :
    lift X * W = W * X ↔ ∀ a : e, X * krausSlice W a = krausSlice W a * X := by
  constructor
  · intro h a
    apply Matrix.ext
    intro c d
    have hcd := congrArg (fun Z : Matrix (n × e) n ℂ => Z (c, a) d) h
    simpa only [lift_mul_apply, mul_apply_krausSlice] using hcd
  · intro h
    apply Matrix.ext
    intro p d
    rcases p with ⟨c, a⟩
    rw [lift_mul_apply, mul_apply_krausSlice, h a]

/-- The actual fixed observables are exactly the simultaneous commutant of
all actual Kraus matrices. Faithfulness is used only in the forward direction. -/
theorem fixed_iff_commutes_kraus
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    dual W X = X ↔ ∀ a : e, X * krausSlice W a = krausSlice W a * X := by
  exact (fixed_iff_intertwining σ hσ W hW hstationary X).trans
    (intertwining_iff_commutes_kraus W X)

/-- Adjoint closure supplies commutation with Kraus adjoints as a conclusion.
It is not an extra hypothesis in fixed_iff_commutes_kraus. -/
theorem fixed_commutes_kraus_adjoint
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X : Op n) (hX : dual W X = X) (a : e) :
    X * (krausSlice W a)ᴴ = (krausSlice W a)ᴴ * X := by
  have hstar := (fixed_iff_commutes_kraus σ hσ W hW hstationary Xᴴ).mp
    (fixed_conjTranspose W X hX) a
  have hc := congrArg Matrix.conjTranspose hstar
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using hc.symm

/-- Equality with the ordinary commutant as actual complex subalgebras. -/
theorem fixed_toSubalgebra_eq_kraus_centralizer
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    (fixedStarSubalgebra σ hσ W hW hstationary).toSubalgebra =
      Subalgebra.centralizer ℂ (Set.range (krausSlice W)) := by
  apply Subalgebra.ext
  intro X
  change dual W X = X ↔ X ∈ Subalgebra.centralizer ℂ (Set.range (krausSlice W))
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h K hK
    rcases hK with ⟨a, rfl⟩
    exact ((fixed_iff_commutes_kraus σ hσ W hW hstationary X).mp h a).symm
  · intro h
    apply (fixed_iff_commutes_kraus σ hσ W hW hstationary X).mpr
    intro a
    exact (h (krausSlice W a) ⟨a, rfl⟩).symm

/-- Mathlib's star centralizer commutes with both the supplied set and its
adjoints. The second half is derived above, so this equality assumes no
star-algebra or desired sector conclusion. -/
theorem fixedStarSubalgebra_eq_kraus_starCentralizer
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    fixedStarSubalgebra σ hσ W hW hstationary =
      StarSubalgebra.centralizer ℂ (Set.range (krausSlice W)) := by
  apply StarSubalgebra.ext
  intro X
  change dual W X = X ↔ X ∈ StarSubalgebra.centralizer ℂ (Set.range (krausSlice W))
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h K hK
    rcases hK with ⟨a, rfl⟩
    constructor
    · exact ((fixed_iff_commutes_kraus σ hσ W hW hstationary X).mp h a).symm
    · simpa only [Matrix.star_eq_conjTranspose] using
        (fixed_commutes_kraus_adjoint σ hσ W hW hstationary X h a).symm
  · intro h
    apply (fixed_iff_commutes_kraus σ hσ W hW hstationary X).mpr
    intro a
    exact (h (krausSlice W a) ⟨a, rfl⟩).1.symm

end C126FixedAlgebraKrausCommutant
