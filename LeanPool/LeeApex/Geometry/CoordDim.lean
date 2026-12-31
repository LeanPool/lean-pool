/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.BezoutDim
public import LeanPool.LeeApex.Geometry.LeadCoords
public import Mathlib.Logic.Equiv.Prod

/-! Coordinate dimensions of prime quotients and evaluation of bounded-degree polynomials. -/

@[expose] public section

noncomputable section
namespace Thresholds.Clean

open MvPolynomial

/-- Regard the two coordinate blocks of a point as a function on the variable indices. -/
def Point.toFunction {K : Type*} {L B : ℕ} : Point K L B ≃ (Fin L ⊕ Fin B → K) :=
  (Equiv.sumArrowEquivProdArrow (Fin L) (Fin B) K).symm

variable {K : Type*} [Field K] {L B w d : ℕ}

open scoped Classical in
/-- Polynomials whose variables are indexed by the two coordinate blocks of a point. -/
abbrev Poly (K : Type*) [Field K] (L B : ℕ) := MvPolynomial (Fin L ⊕ Fin B) K

open scoped Classical in
/-- Algebra homomorphism evaluating such a polynomial on the two coordinate blocks. -/
def polyEval (K : Type*) [Field K] (L B : ℕ) :
    Poly K L B →ₐ[K] (Point K L B → K) :=
  AlgHom.pi (A := fun _ : Point K L B => K) (fun x => aeval (Point.toFunction x))

open scoped Classical in
theorem polyEval_apply (f : Poly K L B) (x : Point K L B) :
    polyEval K L B f x = eval (Point.toFunction x) f := by
  rw [polyEval, AlgHom.pi_apply, aeval_eq_eval]

open scoped Classical in
/-- The subspace of polynomials with total degree at most the given bound. -/
def polyT (K : Type*) [Field K] (L B d : ℕ) : Submodule K (Poly K L B) :=
  restrictTotalDegree (Fin L ⊕ Fin B) K d

open scoped Classical in
instance polyT_finite (K : Type*) [Field K] (L B d : ℕ) :
    FiniteDimensional K (polyT K L B d) := by
  unfold polyT
  infer_instance

end Thresholds.Clean
end

namespace Thresholds.Geo

open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ] {p q : Ideal (MvPolynomial σ K)}

open scoped Classical in
/-- Existence of an algebraically independent family of the given size among coordinate classes. -/
def hasCoords (p : Ideal (MvPolynomial σ K)) (u : ℕ) : Prop :=
  indepOn p id u

open scoped Classical in
/-- Largest size of an algebraically independent family of coordinate classes. -/
noncomputable def dim (p : Ideal (MvPolynomial σ K)) : ℕ :=
  Nat.findGreatest (hasCoords p) (Fintype.card σ)

open scoped Classical in
theorem dim_le (p : Ideal (MvPolynomial σ K)) : dim p ≤ Fintype.card σ :=
  Nat.findGreatest_le _

open scoped Classical in
theorem coords (hp : p.IsPrime) :
    ∃ c : Fin (dim p) → σ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (c i))) := by
  exact Nat.findGreatest_spec (P := hasCoords p) (Nat.zero_le (Fintype.card σ))
    ⟨Fin.elim0, algebraicIndependent_empty_type⟩

open scoped Classical in
theorem le_dim {u : ℕ} {c : Fin u → σ}
    (hc : AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (c i)))) : u ≤ dim p := by
  have hinj : Function.Injective c := by
    intro i j hij
    exact hc.injective (by rw [hij])
  refine Nat.le_findGreatest ?_ ⟨c, hc⟩
  simpa using Fintype.card_le_of_injective c hinj

open scoped Classical in
theorem dim_strict (hp : p.IsPrime) (hq : q.IsPrime) (h : p < q) : dim q < dim p := by
  obtain ⟨c, hc⟩ := coords hq
  obtain ⟨d, hd⟩ := Quad.coordinate_jump hp h c hc
  exact le_dim hd

open scoped Classical in
theorem dim_zero_point [IsAlgClosed K] (hp : p.IsPrime) (h : dim p = 0) :
    ∃ x : σ → K, p = pointIdeal x := by
  have hnonempty : (zeroLocus K p).Nonempty := by
    by_contra hne
    apply hp.ne_top
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) p,
      Set.not_nonempty_iff_eq_empty.mp hne, vanishingIdeal_empty]
  obtain ⟨x, hx⟩ := hnonempty
  have hle : p ≤ pointIdeal x := by
    intro f hf
    rw [mem_pointIdeal, ← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hx f hf
  refine ⟨x, ?_⟩
  by_contra hne
  exact Nat.not_lt_zero _ ((dim_strict hp inferInstance (lt_of_le_of_ne hle hne)).trans_eq h)

end Thresholds.Geo

noncomputable section
namespace Thresholds.Geo
open MvPolynomial Thresholds.Clean

open scoped Classical in
theorem dimension_of_cuts {L σ ι : Type*} [Field L] [IsAlgClosed L] [Fintype σ] [Fintype ι]
    (f : ι → MvPolynomial σ L) {p : Ideal (MvPolynomial σ L)}
    (hp : p ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    Fintype.card σ - Fintype.card ι ≤ dim p := by
  classical
  have hg : Bezout.generated (Ideal.span (Set.range f)) (Fintype.card ι) :=
    ⟨Finset.univ.image f, Finset.card_image_le.trans_eq Finset.card_univ, by simp⟩
  obtain ⟨_, hc⟩ := Bezout.min_coords hg hp
  exact le_dim hc

end Thresholds.Geo
end
