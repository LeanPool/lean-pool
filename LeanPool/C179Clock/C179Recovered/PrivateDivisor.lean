/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.OrderWitness
public import LeanPool.C179Clock.C179Analytic.RatFuncEvalCore
public import Mathlib.Algebra.Polynomial.RingDivision

/-! Concrete private simple zeros in the rational function field. No preassigned
valuation maps, factor independence, or parity test are inputs. -/

@[expose] public section

namespace A62U5.RoundTwo
open Polynomial
variable {F J : Type*} [Field F]

/-- The numerator multiplicity minus the denominator multiplicity at the selected point. -/
noncomputable def fracOrder (a : F) (u : RatFunc F) : ℤ :=
  (u.num.rootMultiplicity a : ℤ) - u.denom.rootMultiplicity a

private theorem fracOrder_mul (a : F) {u v : RatFunc F} (hu : u ≠ 0) (hv : v ≠ 0) :
    fracOrder a (u*v) = fracOrder a u + fracOrder a v := by
  have h := congrArg (Polynomial.rootMultiplicity a) (RatFunc.num_denom_mul u v)
  simp only [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero (mul_ne_zero hu hv))
    (mul_ne_zero (RatFunc.denom_ne_zero u) (RatFunc.denom_ne_zero v))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (RatFunc.num_ne_zero hu)
    (RatFunc.num_ne_zero hv)) (RatFunc.denom_ne_zero (u*v))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hu) (RatFunc.num_ne_zero hv)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.denom_ne_zero u) (RatFunc.denom_ne_zero
      v))] at h
  unfold fracOrder
  omega

/-- The multiplicative presentation of order at a point for nonzero rational functions. -/
noncomputable def privateOrder (a : F) : (RatFunc F)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (fracOrder a u)
  map_one' := by change fracOrder a 1 = 0; simp [fracOrder]
  map_mul' := by
    intro u v
    exact fracOrder_mul a u.ne_zero v.ne_zero

private theorem order_of_presentation (a : F) {u : RatFunc F} {P Q : F[X]}
    (hu : u ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (fit : u = algebraMap _ _ P / algebraMap _ _ Q) :
    fracOrder a u = (P.rootMultiplicity a : ℤ) - Q.rootMultiplicity a := by
  have h := congrArg (Polynomial.rootMultiplicity a) ((RatFunc.num_mul_eq_mul_denom_iff hq).mpr fit)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero hu) hq),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp (RatFunc.denom_ne_zero u))] at h
  unfold fracOrder; omega

/-- A chart over any field: the numerator at k factors as a nonzero constant
times (T-aₖ)(T-bₖ). A private first root, not zero, avoids every second root.
The denominator here is T; scalar denominator factors go into the coefficient. -/
noncomputable def quadCell (a b c : J → F) (k : J) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (C (c k) * (X-C (a k)) * (X-C (b k))) /
    algebraMap F[X] (RatFunc F) X

theorem quadCell_ne (a b c : J → F) (cn : ∀ k, c k ≠ 0) (k : J) : quadCell a b c k ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero (mul_ne_zero
    (mul_ne_zero (C_ne_zero.mpr (cn k)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)))
    (RatFunc.algebraMap_ne_zero X_ne_zero)

theorem private_quad_orders [DecidableEq J] (a b c : J → F)
    (cn : ∀ k, c k ≠ 0) (an : ∀ k, a k ≠ 0) (ai : Function.Injective a)
    (dis : ∀ j k, a j ≠ b k) : HasOrders (quadCell a b c) (quadCell_ne a b c cn) 1 := by
  classical
  intro j
  refine ⟨privateOrder (a j),?_⟩
  intro k
  change fracOrder (a j) (quadCell a b c k) = _
  rw [order_of_presentation (a j) (quadCell_ne a b c cn k)
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (cn k)) (X_sub_C_ne_zero (a k))) (X_sub_C_ne_zero (b
      k)))
    X_ne_zero rfl]
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (cn k))
     (X_sub_C_ne_zero (a k))) (X_sub_C_ne_zero (b k))),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (cn k)) (X_sub_C_ne_zero (a k)))]
  have rc : rootMultiplicity (a j) (C (c k)) = 0 :=
    rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using cn k)
  have rx : rootMultiplicity (a j) X = 0 :=
    rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using an j)
  by_cases e : k = j
  · subst k; simp [rc,rx,rootMultiplicity_X_sub_C,dis]
  · have distinct : a j ≠ a k := fun h => e (ai h).symm
    simp [rc, rx, rootMultiplicity_X_sub_C, dis, e, distinct]

end A62U5.RoundTwo
