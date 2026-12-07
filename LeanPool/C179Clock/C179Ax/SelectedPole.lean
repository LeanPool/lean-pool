/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.NativeTraceNorm
public import LeanPool.C179Clock.C179Analytic.RationalLinearObstruction
public import LeanPool.C179Clock.C179Winding.FractionTransport
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Selected Pole

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.SelectedPole
open Polynomial C179Analytic C179Winding.FractionTransport Module Algebra
variable {k E α ι : Type*} [Field k] [CharZero k] [Field E] [Algebra (RatFunc k) E]
    [Fintype α] [Fintype ι] [DecidableEq ι]
local notation "A" => RatFunc k
local notation "j" => algebraMap k[X] A

/-- The actual rational-coordinate derivative, not a chosen abstract logarithmic relation. -/
@[expose] def coordD (k : Type*) [Field k] : Derivation k (RatFunc k) (RatFunc k) :=
  extend (K:=RatFunc k) Polynomial.derivative'

theorem d_eq (v : A) : coordD k v = rationalDerivative v := by
  conv_lhs => rw [← v.num_div_denom]
  rw [Derivation.leibniz_div]
  simp only [coordD,extends_base,derivative'_apply,smul_eq_mul,rationalDerivative,
    map_sub,map_mul,map_pow,div_eq_mul_inv,inv_pow]
  ring

theorem ld_eq (v : A) (hn : v ≠ 0) : coordD k v / v = rationalLogDerivative v := by
  rw [d_eq]
  conv_lhs => rhs; rw [← v.num_div_denom]
  have ha := RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hn)
  have hb := RatFunc.algebraMap_ne_zero v.denom_ne_zero
  simp only [rationalLogDerivative,rationalDerivative,map_sub,map_mul,map_pow]
  field_simp [ha,hb]

/-- The order at zero of a rational function, computed from its numerator and denominator. -/
@[expose] def order (v : A) : ℤ :=
  rootMultiplicity (0:k) v.num - (rootMultiplicity (0:k) v.denom : ℤ)

omit [CharZero k] in
theorem order_X_pow (n : ℕ) : order ((RatFunc.X : A)^n)=n := by
  have hv : (RatFunc.X : A)^n = j (X^n) := by rw [map_pow,RatFunc.algebraMap_X]
  have hn : rootMultiplicity (0:k) ((X:k[X])^n)=n := by
    simpa using (rootMultiplicity_X_sub_C_pow (0:k) n)
  rw [order,hv,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,hn]
  have hz : rootMultiplicity (0:k) (1:k[X])=0 := by rw [← C_1,rootMultiplicity_C]
  simp [hz]

variable [Algebra k E] [IsScalarTower k (RatFunc k) E]
omit [Fintype ι] [DecidableEq ι] in
/-- Native selected-variable pole contradiction for every finite extension,
not necessarily Galois. The selected product must be the actual rational
coordinate X; trace and every individual norm refer to these same inputs. -/
theorem selected_coordinate_impossible [Finite ι] (b : Basis ι A E) (D : Derivation k E E)
    (hExt : ∀ t : A, D (algebraMap A E t)=algebraMap A E (coordD k t))
    (w : α → k) (hw : LinearIndependent ℚ w) (u : α → E) (hu : ∀ i, u i≠0)
    (q : α) (hX : u q=algebraMap A E (RatFunc.X : A)) (v : E)
    (he : D v = ∑ i, algebraMap k E (w i)*(D (u i)/u i)) : False := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let N : α → A := fun i => norm A (u i)
  have hN i : N i≠0 := by
    change norm A (u i)≠0
    exact (IsUnit.map (norm A) (isUnit_iff_ne_zero.mpr (hu i))).ne_zero
  have rel : rationalDerivative (Algebra.trace A E v)=∑ i, RatFunc.C (w i)*rationalLogDerivative (N
    i) := by
    rw [← d_eq,NativeTraceNorm.d_trace (coordD k) D hExt b,he,map_sum]
    apply Finset.sum_congr rfl; intro i _
    have hd := NativeTraceNorm.d_norm (coordD k) D hExt b (u i) (hu i)
    have hn : Algebra.trace A E (D (u i)/u i)=rationalLogDerivative (N i) := by
      rw [← ld_eq _ (hN i)]
      change Algebra.trace A E (D (u i)/u i) = _ / norm A (u i)
      rw [hd,mul_div_cancel_left₀ _ (hN i)]
    rw [IsScalarTower.algebraMap_apply k A E,← Algebra.smul_def,map_smul,smul_eq_mul,hn]
    rfl
  have hzero := sum_weighted_ordersAtZero_eq_zero_of_rationalDerivative_eq Finset.univ N w
    (fun i _ => hN i) rel
  have hs : ∑ i, ((order (N i) : ℤ) : ℚ) • w i=0 := by
    simpa only [Algebra.smul_def,eq_ratCast,Rat.cast_intCast,mul_comm,order] using hzero
  have hq := Fintype.linearIndependent_iff.mp hw (fun i => ((order (N i):ℤ):ℚ)) hs q
  have pick : N q=(RatFunc.X : A)^Fintype.card ι := by
    dsimp [N]; rw [hX,Algebra.norm_algebraMap_of_basis b]
  rw [pick,order_X_pow] at hq
  have : Nonempty ι := b.index_nonempty
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card ι : ℚ)≠0) (by exact_mod_cast hq)

end C179Ax.SelectedPole
