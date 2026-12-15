/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Fredholm.SignIsomorphism
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Topology.Order

/-!
# Sign torsors of orientations

`LinearOrientation V` for a finite-dimensional real vector space `V` is the sign torsor of
orientations (its scalar group is `ℤˣ`). It is covariant under linear
isomorphisms. The convention is that the orientation on a product uses
the first factor's basis **first**. Short exact sequence convention puts
the subspace first and then lifts of the quotient basis. Dimension zero
still has two orientations; the positive orientation corresponds to the
empty basis.

`LinearOrientation` is mathematically `Orientation ℝ V (Fin (finrank ℝ V))`; the
different implementation here keeps universes down and avoids explicit
casts of the carrier type.

We also define these sign torsors when `V` is infinite-dimensional, so
that operations do not need finite-dimensionality proofs in their
signatures. Many lemmas then assume finite-dimensionality.

See `ExoticFourSphere.Yamabe.Fredholm.OrientationMaps` for the induced maps.
-/

namespace ExoticFourSphere

noncomputable section

namespace Yamabe.Fredholm

open Module

private structure OrientationSign (_ : Type*) where
  sign : ℤˣ

public section

/-- Orientation sign torsor of a real vector space (intended for
finite-dimensional spaces). -/
def LinearOrientation (V : Type*) : Type := OrientationSign V

@[no_expose]
instance (V : Type*) : Torsor ℤˣ (LinearOrientation V) where
  nonempty := ⟨(⟨1⟩ : OrientationSign V)⟩
  smul g o := (⟨g * (o : OrientationSign V).sign⟩ : OrientationSign V)
  one_smul o := congrArg OrientationSign.mk (one_mul (o : OrientationSign V).sign)
  mul_smul g h o := congrArg OrientationSign.mk (mul_assoc g h (o : OrientationSign V).sign)
  sdiv o p := (o : OrientationSign V).sign / (p : OrientationSign V).sign
  sdiv_smul' o p :=
    congrArg OrientationSign.mk
      (div_mul_cancel (o : OrientationSign V).sign (p : OrientationSign V).sign)
  smul_sdiv' g o := mul_div_cancel_right g (o : OrientationSign V).sign

namespace LinearOrientation

/-- A choice of orientation. For a zero-dimensional space, the
orientation of the empty basis; otherwise not canonical. -/
def pos (V : Type*) : LinearOrientation V := Classical.arbitrary _

end LinearOrientation
end

@[expose] public section

namespace LinearOrientation

variable {U V W : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

instance : TopologicalSpace (LinearOrientation V) := ⊥
instance : DiscreteTopology (LinearOrientation V) := ⟨rfl⟩

/-- `ℤˣ`-valued sign (intended for nonzero reals). -/
def sign (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

/-- Orientation for which the ordered basis `b` is positive. -/
@[irreducible]
def basis {n : ℕ} (b : Basis (Fin n) ℝ V) : LinearOrientation V :=
  letI := Module.Finite.of_basis b
  have hr : finrank ℝ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  sign (((finBasis ℝ V).reindex (finCongr hr)).det b) • pos V

/-- Push-forward of orientations. -/
@[irreducible]
def map (e : V ≃ₗ[ℝ] W) : LinearOrientation V →ₛ LinearOrientation W := by
  classical
  exact if _h : FiniteDimensional ℝ V then SignEquiv.pair (pos V) (basis ((finBasis ℝ V).map e))
  else SignEquiv.pair (pos V) (pos W)

/-- Push-forward of orientations by a bijective linear map,
totalized to all linear maps. -/
@[irreducible]
def fmap (f : V →ₗ[ℝ] W) : LinearOrientation V →ₛ LinearOrientation W := by
  classical
  exact if h : Function.Bijective f then map (.ofBijective f h)
  else SignEquiv.pair (pos V) (pos W)

/-- Concatenation of bases. -/
def basisProd {n m : ℕ} (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) :
    Basis (Fin (n + m)) ℝ (V × W) :=
  (b.prod c).reindex finSumFinEquiv

/-- Product orientation: first factor first. -/
@[irreducible]
def prod : LinearOrientation V →ₛ LinearOrientation W →ₛ LinearOrientation (V × W) := by
  classical
  exact SignEquiv.pair (pos V) (SignEquiv.pair (pos W)
    (if _ : FiniteDimensional ℝ V then
      if _ : FiniteDimensional ℝ W then
        basis (basisProd (finBasis ℝ V) (finBasis ℝ W))
      else pos (V × W)
    else pos (V × W)))

/-- Orientation associated to a short exact sequence, with the
subspace first. -/
@[irreducible]
def exactSequence (i : U →ₗ[ℝ] V) (p : V →ₗ[ℝ] W) :
    LinearOrientation U →ₛ LinearOrientation W →ₛ LinearOrientation V :=
  let j : W →ₗ[ℝ] V := Classical.epsilon fun j => ∀ w, p (j w) = w
  SignEquiv.mk₂ (fun k b => fmap (i.coprod j) (prod k b))
    (fun s k b => by rw [SignEquiv.map_smul, SignEquiv.smul_apply, SignEquiv.map_smul])
    (fun s k b => by rw [SignEquiv.map_smul, SignEquiv.map_smul])

/-- Complex orientation (intended when `J` squares to minus identity).
Positive ordered basis given in pairs `v, Jv`. -/
@[irreducible]
def complex (J : V →ₗ[ℝ] V) : LinearOrientation V :=
  Classical.epsilon fun o =>
    ∃ (n : ℕ) (b : Basis (Fin (n*2)) ℝ V), o = basis b ∧
      ∀ i : Fin n, J (b (finProdFinEquiv (i,0))) = b (finProdFinEquiv (i,1))

/-- Standard orientation on the reals. -/
def real : LinearOrientation ℝ :=
  basis (Basis.singleton (Fin 1) ℝ)

/-- Standard orientation on `ℝⁿ`. -/
def standard (n : ℕ) : LinearOrientation (Fin n → ℝ) :=
  basis (Pi.basisFun ℝ (Fin n))

/-- Standard orientation on Euclidean space. -/
def euclidean (n : ℕ) : LinearOrientation (WithLp 2 (Fin n → ℝ)) :=
  map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (standard n)

end LinearOrientation
end

end Yamabe.Fredholm

end

end ExoticFourSphere
